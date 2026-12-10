/*
 * DRAT proof checker in C11 (backward core-first RUP with forward RAT fallback).
 *
 * Usage:
 *   drat_checker <dimacs_cnf> <drat_file_or_->
 *
 * Exit codes:
 *   0 : VERIFIED UNSAT
 *   1 : REJECTED (invalid step, parse error, or empty clause not derived)
 *   2 : Usage, I/O, or out-of-memory error
 */

#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#define FLAG_ACTIVE      1u
#define FLAG_CORE        2u
#define FLAG_WATCHED     4u
#define FLAG_ROOT_REASON 8u

#define READER_BUF_SIZE (1u << 20)
#define MAX_DIMACS_VAR  500000000
#define MAX_HEADER_HINT (1 << 24)

static void *xmalloc(size_t n) {
    void *p = malloc(n ? n : 1);
    if (!p) {
        fprintf(stderr, "out of memory\n");
        exit(2);
    }
    return p;
}

static void *xrealloc(void *ptr, size_t n) {
    void *p = realloc(ptr, n ? n : 1);
    if (!p) {
        fprintf(stderr, "out of memory\n");
        exit(2);
    }
    return p;
}

typedef struct {
    int *data;
    int len;
    int cap;
} IntVec;

typedef struct {
    int cid;
    int blocker; /* >= 0: blocking literal; < 0: ~other_lit for binary clauses */
} Watch;

typedef struct {
    Watch *data;
    int len;
    int cap;
} WatchVec;

static inline void vec_push(IntVec *v, int x) {
    if (v->len == v->cap) {
        v->cap = v->cap ? v->cap * 2 : 16;
        v->data = (int *)xrealloc(v->data, (size_t)v->cap * sizeof(int));
    }
    v->data[v->len++] = x;
}

static inline void vec_free(IntVec *v) {
    free(v->data);
    v->data = NULL;
    v->len = v->cap = 0;
}

static inline void watch_push(WatchVec *v, int cid, int blocker) {
    if (v->len == v->cap) {
        v->cap = v->cap ? v->cap * 2 : 8;
        v->data = (Watch *)xrealloc(v->data, (size_t)v->cap * sizeof(Watch));
    }
    v->data[v->len++] = (Watch){cid, blocker};
}

static inline void wvec_free(WatchVec *v) {
    free(v->data);
    v->data = NULL;
    v->len = v->cap = 0;
}

typedef struct {
    int offset;
    int size;
    int pivot;
    uint32_t hash;
    int next_in_bucket;
    uint16_t search_pos;
    uint16_t pad;
} Clause;

typedef struct {
    int op; /* 1 = ADD, 2 = DEL */
    int cid;
} ProofEvent;

static inline uint32_t mix_lit32(uint32_t x) {
    x += 0x9e3779b9u;
    x = (x ^ (x >> 16)) * 0x85ebca6bu;
    x = (x ^ (x >> 13)) * 0xc2b2ae35u;
    return x ^ (x >> 16);
}

static inline int to_lit(int dimacs_lit) {
    return (dimacs_lit > 0) ? (2 * dimacs_lit) : (2 * (-dimacs_lit) + 1);
}

typedef struct {
    int max_var;
    int lit_cap;
    unsigned char *val;
    uint32_t *stamp;
    uint32_t cur_stamp;
    int *reason;

    int *trail;
    int trail_len;
    int forced_len;
    int root_conflict_cid;
    int qhead;

    WatchVec *core_watches;
    WatchVec *noncore_watches;
    IntVec unit_cids;

    int *arena;
    int arena_len;
    int arena_cap;

    Clause *clauses;
    uint8_t *cflags;
    int clauses_len;
    int clauses_cap;
    int num_input_clauses;

    ProofEvent *events;
    int events_len;
    int events_cap;

    int *buckets;
    int num_buckets;
} Checker;

static void ensure_var_slow(Checker *chk, int v) {
    int needed_lit = 2 * v + 4;
    if (needed_lit > chk->lit_cap) {
        int ncap = chk->lit_cap ? chk->lit_cap : 2048;
        while (ncap < needed_lit) ncap *= 2;
        int var_cap = ncap / 2 + 2;

        chk->val = (unsigned char *)xrealloc(chk->val, (size_t)ncap);
        chk->stamp = (uint32_t *)xrealloc(chk->stamp, (size_t)ncap * sizeof(uint32_t));
        chk->reason = (int *)xrealloc(chk->reason, (size_t)var_cap * sizeof(int));
        chk->core_watches = (WatchVec *)xrealloc(chk->core_watches, (size_t)ncap * sizeof(WatchVec));
        chk->noncore_watches = (WatchVec *)xrealloc(chk->noncore_watches, (size_t)ncap * sizeof(WatchVec));
        chk->trail = (int *)xrealloc(chk->trail, (size_t)var_cap * sizeof(int));

        size_t added = (size_t)(ncap - chk->lit_cap);
        memset(chk->val + chk->lit_cap, 0, added);
        memset(chk->stamp + chk->lit_cap, 0, added * sizeof(uint32_t));
        memset(chk->core_watches + chk->lit_cap, 0, added * sizeof(WatchVec));
        memset(chk->noncore_watches + chk->lit_cap, 0, added * sizeof(WatchVec));
        chk->lit_cap = ncap;
    }
    chk->max_var = v;
}

static inline void ensure_var(Checker *chk, int v) {
    if (v > chk->max_var) ensure_var_slow(chk, v);
}

static inline uint32_t next_stamp(Checker *chk) {
    if (++chk->cur_stamp == 0) {
        memset(chk->stamp, 0, (size_t)chk->lit_cap * sizeof(uint32_t));
        chk->cur_stamp = 1;
    }
    return chk->cur_stamp;
}

static void checker_init(Checker *chk) {
    memset(chk, 0, sizeof(*chk));
    chk->num_buckets = 1 << 20;
    chk->buckets = (int *)xmalloc((size_t)chk->num_buckets * sizeof(int));
    memset(chk->buckets, 0xff, (size_t)chk->num_buckets * sizeof(int));
    chk->root_conflict_cid = -1;
    ensure_var_slow(chk, 1024);
}

static void checker_free(Checker *chk) {
    for (int i = 0; i < chk->lit_cap; ++i) {
        wvec_free(&chk->core_watches[i]);
        wvec_free(&chk->noncore_watches[i]);
    }
    vec_free(&chk->unit_cids);
    free(chk->val);
    free(chk->stamp);
    free(chk->reason);
    free(chk->core_watches);
    free(chk->noncore_watches);
    free(chk->trail);
    free(chk->arena);
    free(chk->clauses);
    free(chk->cflags);
    free(chk->events);
    free(chk->buckets);
}

static void reserve_clauses(Checker *chk, int hint) {
    if (hint <= 0) return;
    if (hint > MAX_HEADER_HINT) hint = MAX_HEADER_HINT;
    if (hint > chk->clauses_cap) {
        int ncap = chk->clauses_cap ? chk->clauses_cap : (1 << 18);
        while (ncap < hint) ncap *= 2;
        chk->clauses = (Clause *)xrealloc(chk->clauses, (size_t)ncap * sizeof(Clause));
        chk->cflags = (uint8_t *)xrealloc(chk->cflags, (size_t)ncap);
        chk->clauses_cap = ncap;
    }
    int arena_hint = (hint <= MAX_HEADER_HINT / 4) ? hint * 4 : MAX_HEADER_HINT;
    if (arena_hint > chk->arena_cap) {
        int ncap = chk->arena_cap ? chk->arena_cap : (1 << 20);
        while (ncap < arena_hint) ncap *= 2;
        chk->arena = (int *)xrealloc(chk->arena, (size_t)ncap * sizeof(int));
        chk->arena_cap = ncap;
    }
}

static inline void push_event(Checker *chk, int op, int cid) {
    if (chk->events_len == chk->events_cap) {
        chk->events_cap = chk->events_cap ? chk->events_cap * 2 : (1 << 19);
        chk->events = (ProofEvent *)xrealloc(
            chk->events, (size_t)chk->events_cap * sizeof(ProofEvent)
        );
    }
    chk->events[chk->events_len++] = (ProofEvent){op, cid};
}

/* Deduplicate literals while keeping lits[0] (the RAT pivot) in place. Returns -1 on tautology. */
static inline int canonicalize_clause(Checker *chk, int *lits, int len, uint32_t *out_hash) {
    uint32_t st = next_stamp(chk);
    int out = 0;
    uint32_t h = 0;
    for (int i = 0; i < len; ++i) {
        int u = lits[i];
        ensure_var(chk, u >> 1);
        if (chk->stamp[u ^ 1] == st) return -1;
        if (chk->stamp[u] == st) continue;
        chk->stamp[u] = st;
        lits[out++] = u;
        h += mix_lit32((uint32_t)u);
    }
    *out_hash = h;
    return out;
}

static int alloc_clause(Checker *chk, const int *lits, int len, uint32_t hash, int insert_hash) {
    if (chk->arena_len + len > chk->arena_cap) {
        int ncap = chk->arena_cap ? chk->arena_cap * 2 : (1 << 20);
        while (ncap < chk->arena_len + len) ncap *= 2;
        chk->arena = (int *)xrealloc(chk->arena, (size_t)ncap * sizeof(int));
        chk->arena_cap = ncap;
    }
    if (chk->clauses_len == chk->clauses_cap) {
        int ncap = chk->clauses_cap ? chk->clauses_cap * 2 : (1 << 18);
        chk->clauses = (Clause *)xrealloc(chk->clauses, (size_t)ncap * sizeof(Clause));
        chk->cflags = (uint8_t *)xrealloc(chk->cflags, (size_t)ncap);
        chk->clauses_cap = ncap;
    }

    int cid = chk->clauses_len++;
    int off = chk->arena_len;
    if (len > 0) {
        memcpy(chk->arena + off, lits, (size_t)len * sizeof(int));
        chk->arena_len += len;
    }

    Clause *c = &chk->clauses[cid];
    c->offset = off;
    c->size = len;
    c->pivot = (len > 0) ? lits[0] : 0;
    c->hash = hash;
    c->next_in_bucket = -1;
    c->search_pos = 2;
    c->pad = 0;
    chk->cflags[cid] = FLAG_ACTIVE;

    if (len == 1) {
        vec_push(&chk->unit_cids, cid);
    }
    if (insert_hash && len >= 2) {
        int b = (int)(hash & (uint32_t)(chk->num_buckets - 1));
        c->next_in_bucket = chk->buckets[b];
        chk->buckets[b] = cid;
    }
    return cid;
}

static int match_and_deactivate(Checker *chk, const int *lits, int len, uint32_t hash) {
    if (len < 2) return -1;
    int b = (int)(hash & (uint32_t)(chk->num_buckets - 1));
    int prev = -1;
    int cur = chk->buckets[b];
    uint32_t st = 0;

    while (cur != -1) {
        Clause *c = &chk->clauses[cur];
        if ((chk->cflags[cur] & FLAG_ACTIVE) && c->size == len && c->hash == hash) {
            if (!st) {
                st = next_stamp(chk);
                for (int i = 0; i < len; ++i) chk->stamp[lits[i]] = st;
            }
            const int *cl = chk->arena + c->offset;
            int match = 1;
            for (int k = 0; k < len; ++k) {
                if (chk->stamp[cl[k]] != st) {
                    match = 0;
                    break;
                }
            }
            if (match) {
                chk->cflags[cur] &= (uint8_t)~FLAG_ACTIVE;
                if (prev == -1) chk->buckets[b] = c->next_in_bucket;
                else chk->clauses[prev].next_in_bucket = c->next_in_bucket;
                return cur;
            }
        }
        prev = cur;
        cur = c->next_in_bucket;
    }
    return -1;
}

static inline void attach_watch_pair(WatchVec *table, int cid, int sz, int l0, int l1) {
    if (sz == 2) {
        watch_push(&table[l0], cid, ~l1);
        watch_push(&table[l1], cid, ~l0);
    } else {
        watch_push(&table[l0], cid, l1);
        watch_push(&table[l1], cid, l0);
    }
}

static inline void mark_core(Checker *chk, int cid) {
    uint8_t fl = chk->cflags[cid];
    if (fl & FLAG_CORE) return;
    chk->cflags[cid] = (uint8_t)(fl | FLAG_CORE);
    Clause *c = &chk->clauses[cid];
    if ((fl & FLAG_WATCHED) && c->size >= 2) {
        const int *cl = chk->arena + c->offset;
        attach_watch_pair(chk->core_watches, cid, c->size, cl[0], cl[1]);
    }
}

/*
 * Sweep table[false_lit]. Checking val[other] before cflags[w.cid] avoids random flag loads
 * on satisfied watches; deactivated or promoted entries are dropped lazily once val[other] == 0.
 */
static int sweep_watches(
    Checker *chk,
    WatchVec *table,
    int false_lit,
    uint8_t mask,
    uint8_t want
) {
    WatchVec *ws = &table[false_lit];
    int i = 0, j = 0, n = ws->len;
    Watch *wdata = ws->data;
    unsigned char *val = chk->val;
    const uint8_t *cflags = chk->cflags;
    Clause *clauses = chk->clauses;
    int *arena = chk->arena;
    int conflict_cid = -1;

    while (i < n) {
        Watch w = wdata[i++];
        int blk = w.blocker;
        int other = (blk < 0) ? ~blk : blk;
        if (val[other]) {
            wdata[j++] = w;
            continue;
        }
        if ((cflags[w.cid] & mask) != want) {
            continue;
        }
        if (blk < 0) {
            wdata[j++] = w;
            if (val[other ^ 1]) {
                conflict_cid = w.cid;
                if (i < n) {
                    memmove(wdata + j, wdata + i, (size_t)(n - i) * sizeof(Watch));
                    j += n - i;
                }
                break;
            }
            val[other] = 1;
            chk->reason[other >> 1] = w.cid;
            chk->trail[chk->trail_len++] = other;
            continue;
        }

        Clause *c = &clauses[w.cid];
        int *lits = arena + c->offset;
        if (lits[0] == false_lit) {
            lits[0] = lits[1];
            lits[1] = false_lit;
        }
        int first = lits[0];
        if (val[first]) {
            wdata[j++] = (Watch){w.cid, first};
            continue;
        }

        int sz = c->size;
        int start = c->search_pos;
        if (start < 2 || start >= sz) start = 2;
        int rep = -1;
        for (int k = start; k < sz; ++k) {
            if (!val[lits[k] ^ 1]) {
                rep = k;
                break;
            }
        }
        if (rep < 0) {
            for (int k = 2; k < start; ++k) {
                if (!val[lits[k] ^ 1]) {
                    rep = k;
                    break;
                }
            }
        }
        if (rep >= 0) {
            int lk = lits[rep];
            lits[1] = lk;
            lits[rep] = false_lit;
            c->search_pos = (rep < 65535) ? (uint16_t)rep : 2;
            watch_push(&table[lk], w.cid, first);
            continue;
        }

        wdata[j++] = (Watch){w.cid, first};
        if (val[first ^ 1]) {
            conflict_cid = w.cid;
            if (i < n) {
                memmove(wdata + j, wdata + i, (size_t)(n - i) * sizeof(Watch));
                j += n - i;
            }
            break;
        }
        val[first] = 1;
        chk->reason[first >> 1] = w.cid;
        chk->trail[chk->trail_len++] = first;
    }
    ws->len = j;
    return conflict_cid;
}

static int propagate_core_first(Checker *chk, int start_idx) {
    int q_core = start_idx;
    int q_noncore = start_idx;
    const uint8_t both = (uint8_t)(FLAG_ACTIVE | FLAG_CORE);

    while (q_core < chk->trail_len || q_noncore < chk->trail_len) {
        while (q_core < chk->trail_len) {
            int p = chk->trail[q_core++];
            int conf = sweep_watches(chk, chk->core_watches, p ^ 1, both, both);
            if (conf >= 0) return conf;
        }
        if (q_noncore < chk->trail_len) {
            int p = chk->trail[q_noncore++];
            int conf = sweep_watches(chk, chk->noncore_watches, p ^ 1, both, FLAG_ACTIVE);
            if (conf >= 0) return conf;
        }
    }
    return -1;
}

static inline void mark_root_reasons(Checker *chk, int start_idx) {
    for (int t = start_idx; t < chk->trail_len; ++t) {
        int rcid = chk->reason[chk->trail[t] >> 1];
        if (rcid >= 0) chk->cflags[rcid] |= FLAG_ROOT_REASON;
    }
    chk->forced_len = chk->trail_len;
    if (chk->root_conflict_cid >= 0) {
        chk->cflags[chk->root_conflict_cid] |= FLAG_ROOT_REASON;
    }
}

/* Recompute level-0 unit implications; called only when a FLAG_ROOT_REASON clause disappears. */
static void rebuild_root(Checker *chk) {
    for (int t = 0; t < chk->trail_len; ++t) {
        int u = chk->trail[t];
        chk->val[u] = 0;
        int rcid = chk->reason[u >> 1];
        if (rcid >= 0) chk->cflags[rcid] &= (uint8_t)~FLAG_ROOT_REASON;
    }
    if (chk->root_conflict_cid >= 0) {
        chk->cflags[chk->root_conflict_cid] &= (uint8_t)~FLAG_ROOT_REASON;
        chk->root_conflict_cid = -1;
    }
    chk->trail_len = 0;
    chk->forced_len = 0;

    for (int pass = 0; pass < 2 && chk->root_conflict_cid < 0; ++pass) {
        uint8_t want = (pass == 0) ? (uint8_t)(FLAG_ACTIVE | FLAG_CORE) : FLAG_ACTIVE;
        for (int i = 0; i < chk->unit_cids.len; ++i) {
            int ucid = chk->unit_cids.data[i];
            if ((chk->cflags[ucid] & (FLAG_ACTIVE | FLAG_CORE)) != want) continue;
            int u = chk->arena[chk->clauses[ucid].offset];
            if (chk->val[u ^ 1]) {
                chk->root_conflict_cid = ucid;
                break;
            }
            if (!chk->val[u]) {
                chk->val[u] = 1;
                chk->reason[u >> 1] = ucid;
                chk->trail[chk->trail_len++] = u;
            }
        }
    }

    if (chk->root_conflict_cid < 0) {
        chk->root_conflict_cid = propagate_core_first(chk, 0);
    }
    mark_root_reasons(chk, 0);
}

static void attach_at_root(Checker *chk, int cid) {
    Clause *c = &chk->clauses[cid];
    uint8_t fl = chk->cflags[cid];
    if (c->size < 2 || (fl & FLAG_WATCHED)) return;

    int *cl = chk->arena + c->offset;
    int sz = c->size;
    int placed = 0;
    if (chk->forced_len > 0) {
        for (int k = 0; k < sz && placed < 2; ++k) {
            if (!chk->val[cl[k] ^ 1]) {
                int tmp = cl[placed];
                cl[placed] = cl[k];
                cl[k] = tmp;
                placed++;
            }
        }
    } else {
        placed = 2;
    }

    WatchVec *table = (fl & FLAG_CORE) ? chk->core_watches : chk->noncore_watches;
    attach_watch_pair(table, cid, sz, cl[0], cl[1]);
    chk->cflags[cid] = (uint8_t)(fl | FLAG_WATCHED);

    if (chk->root_conflict_cid < 0) {
        if (placed == 0) {
            chk->root_conflict_cid = cid;
            chk->cflags[cid] |= FLAG_ROOT_REASON;
        } else if (placed == 1 && !chk->val[cl[0]]) {
            int old_forced = chk->forced_len;
            chk->val[cl[0]] = 1;
            chk->reason[cl[0] >> 1] = cid;
            chk->trail[chk->trail_len++] = cl[0];
            chk->root_conflict_cid = propagate_core_first(chk, old_forced);
            mark_root_reasons(chk, old_forced);
        }
    }
}

static inline int promote_and_stamp(Checker *chk, int cid, uint32_t st) {
    int added = 0;
    mark_core(chk, cid);
    const int *lits = chk->arena + chk->clauses[cid].offset;
    int sz = chk->clauses[cid].size;
    for (int k = 0; k < sz; ++k) {
        int v = lits[k] >> 1;
        if (chk->stamp[v] != st) {
            chk->stamp[v] = st;
            added++;
        }
    }
    return added;
}

static void trace_root_reasons(Checker *chk, uint32_t st, int pending) {
    for (int t = chk->forced_len - 1; t >= 0 && pending > 0; --t) {
        int v = chk->trail[t] >> 1;
        if (chk->stamp[v] == st) {
            pending--;
            int rcid = chk->reason[v];
            if (rcid >= 0) {
                pending += promote_and_stamp(chk, rcid, st);
            }
        }
    }
}

static int verify_rup_step(Checker *chk, int target_cid) {
    if (chk->root_conflict_cid >= 0) {
        uint32_t st = next_stamp(chk);
        int pending = promote_and_stamp(chk, chk->root_conflict_cid, st);
        trace_root_reasons(chk, st, pending);
        return 1;
    }

    const int *target_lits = chk->arena + chk->clauses[target_cid].offset;
    int target_len = chk->clauses[target_cid].size;
    chk->trail_len = chk->forced_len;
    int conflict_cid = -1;
    int root_clash_var = -1;

    for (int i = 0; i < target_len; ++i) {
        int lit = target_lits[i];
        if (chk->val[lit]) {
            root_clash_var = lit >> 1;
            break;
        }
        int neg = lit ^ 1;
        if (!chk->val[neg]) {
            chk->val[neg] = 1;
            chk->reason[neg >> 1] = -1;
            chk->trail[chk->trail_len++] = neg;
        }
    }

    if (root_clash_var < 0) {
        conflict_cid = propagate_core_first(chk, chk->forced_len);
        if (conflict_cid < 0) {
            for (int t = chk->forced_len; t < chk->trail_len; ++t) {
                chk->val[chk->trail[t]] = 0;
            }
            chk->trail_len = chk->forced_len;
            return 0;
        }
    }

    uint32_t st = next_stamp(chk);
    int pending = 0;
    if (root_clash_var >= 0) {
        chk->stamp[root_clash_var] = st;
        pending = 1;
    } else {
        pending = promote_and_stamp(chk, conflict_cid, st);
    }

    for (int t = chk->trail_len - 1; t >= chk->forced_len; --t) {
        int u = chk->trail[t];
        int v = u >> 1;
        if (chk->stamp[v] == st) {
            pending--;
            int rcid = chk->reason[v];
            if (rcid >= 0) {
                pending += promote_and_stamp(chk, rcid, st);
            }
        }
        chk->val[u] = 0;
    }
    chk->trail_len = chk->forced_len;

    trace_root_reasons(chk, st, pending);
    return 1;
}

static int verify_backward_rup(Checker *chk, long *out_core_verified) {
    for (int cid = 0; cid < chk->num_input_clauses; ++cid) {
        chk->cflags[cid] |= FLAG_CORE;
    }
    for (int cid = 0; cid < chk->clauses_len; ++cid) {
        Clause *c = &chk->clauses[cid];
        if (c->size == 0 && cid < chk->num_input_clauses && (chk->cflags[cid] & FLAG_ACTIVE)) {
            *out_core_verified = 0;
            return 1;
        }
        if (chk->cflags[cid] & FLAG_ACTIVE) {
            attach_at_root(chk, cid);
        }
    }

    if (chk->events_len == 0) return 0;
    ProofEvent last_ev = chk->events[chk->events_len - 1];
    if (last_ev.op != 1 || chk->clauses[last_ev.cid].size != 0) return 0;
    chk->cflags[last_ev.cid] |= FLAG_CORE;

    rebuild_root(chk);

    long core_checked = 0;
    for (int e = chk->events_len - 1; e >= 0; --e) {
        int op = chk->events[e].op;
        int cid = chk->events[e].cid;
        Clause *c = &chk->clauses[cid];
        if (op == 2) {
            chk->cflags[cid] |= FLAG_ACTIVE;
            attach_at_root(chk, cid);
        } else {
            chk->cflags[cid] &= (uint8_t)~FLAG_ACTIVE;
            if (c->size == 1 && chk->unit_cids.len > 0 &&
                chk->unit_cids.data[chk->unit_cids.len - 1] == cid) {
                chk->unit_cids.len--;
            }
            if (chk->cflags[cid] & FLAG_ROOT_REASON) {
                rebuild_root(chk);
            }
            if (!(chk->cflags[cid] & FLAG_CORE)) continue;
            if (!verify_rup_step(chk, cid)) return 0;
            core_checked++;
        }
    }

    *out_core_verified = core_checked;
    return 1;
}

/* Forward RUP+RAT fallback (all watches placed in core_watches). */
static int propagate_plain(Checker *chk) {
    while (chk->qhead < chk->trail_len) {
        int p = chk->trail[chk->qhead++];
        int conf = sweep_watches(chk, chk->core_watches, p ^ 1, FLAG_ACTIVE, FLAG_ACTIVE);
        if (conf >= 0) return conf;
    }
    return -1;
}

static inline int enqueue_plain(Checker *chk, int u) {
    if (chk->val[u ^ 1]) return 1;
    if (chk->val[u]) return 0;
    chk->val[u] = 1;
    chk->trail[chk->trail_len++] = u;
    return 0;
}

static inline void backtrack_plain(Checker *chk, int target) {
    while (chk->trail_len > target) {
        chk->val[chk->trail[--chk->trail_len]] = 0;
    }
    chk->qhead = target;
}

static void forward_activate(Checker *chk, int cid, int *root_len, int *root_conflict) {
    Clause *c = &chk->clauses[cid];
    chk->cflags[cid] |= FLAG_ACTIVE;
    if (*root_conflict) return;

    if (c->size == 0) {
        *root_conflict = 1;
    } else if (c->size == 1) {
        int u = chk->arena[c->offset];
        if (enqueue_plain(chk, u) || propagate_plain(chk) >= 0) *root_conflict = 1;
        else *root_len = chk->trail_len;
    } else {
        int *cl = chk->arena + c->offset;
        int placed = 0;
        for (int k = 0; k < c->size && placed < 2; ++k) {
            if (!chk->val[cl[k] ^ 1]) {
                int tmp = cl[placed];
                cl[placed] = cl[k];
                cl[k] = tmp;
                placed++;
            }
        }
        if (placed == 0) {
            *root_conflict = 1;
        } else if (placed == 1 && !chk->val[cl[0]]) {
            if (enqueue_plain(chk, cl[0]) || propagate_plain(chk) >= 0) *root_conflict = 1;
            else *root_len = chk->trail_len;
        }
        attach_watch_pair(chk->core_watches, cid, c->size, cl[0], cl[1]);
        chk->cflags[cid] |= FLAG_WATCHED;
    }
}

static int verify_forward_rat(Checker *chk, int *out_rat_steps) {
    for (int i = 0; i < chk->lit_cap; ++i) {
        chk->core_watches[i].len = 0;
        chk->noncore_watches[i].len = 0;
        chk->val[i] = 0;
    }
    chk->trail_len = 0;
    chk->forced_len = 0;
    chk->root_conflict_cid = -1;
    chk->qhead = 0;
    if (chk->clauses_len > 0) {
        memset(chk->cflags, 0, (size_t)chk->clauses_len);
    }

    int root_len = 0;
    int root_conflict = 0;
    int rat_steps = 0;

    for (int cid = 0; cid < chk->num_input_clauses; ++cid) {
        forward_activate(chk, cid, &root_len, &root_conflict);
    }

    for (int e = 0; e < chk->events_len; ++e) {
        int op = chk->events[e].op;
        int cid = chk->events[e].cid;
        Clause *c = &chk->clauses[cid];
        if (op == 2) {
            if (c->size >= 2) chk->cflags[cid] &= (uint8_t)~FLAG_ACTIVE;
            continue;
        }

        if (!root_conflict) {
            chk->qhead = root_len;
            const int *lits = chk->arena + c->offset;
            int len = c->size;
            int rup_ok = 0;
            for (int i = 0; i < len; ++i) {
                if (enqueue_plain(chk, lits[i] ^ 1)) {
                    rup_ok = 1;
                    break;
                }
            }
            if (!rup_ok && propagate_plain(chk) >= 0) rup_ok = 1;

            if (!rup_ok) {
                if (len == 0) {
                    backtrack_plain(chk, root_len);
                    return 0;
                }
                int saved_rup = chk->trail_len;
                int neg_pivot = c->pivot ^ 1;
                int rat_ok = 1;
                for (int dcid = 0; dcid < cid; ++dcid) {
                    Clause *d = &chk->clauses[dcid];
                    if (!(chk->cflags[dcid] & FLAG_ACTIVE)) continue;
                    const int *dlits = chk->arena + d->offset;
                    int has_np = 0;
                    for (int k = 0; k < d->size; ++k) {
                        if (dlits[k] == neg_pivot) {
                            has_np = 1;
                            break;
                        }
                    }
                    if (!has_np) continue;

                    int trivial = 0;
                    for (int k = 0; k < d->size; ++k) {
                        if (dlits[k] != neg_pivot && chk->val[dlits[k]]) {
                            trivial = 1;
                            break;
                        }
                    }
                    if (trivial) continue;

                    int rconf = 0;
                    for (int k = 0; k < d->size; ++k) {
                        if (dlits[k] != neg_pivot && enqueue_plain(chk, dlits[k] ^ 1)) {
                            rconf = 1;
                            break;
                        }
                    }
                    if (!rconf && propagate_plain(chk) >= 0) rconf = 1;
                    backtrack_plain(chk, saved_rup);
                    if (!rconf) {
                        rat_ok = 0;
                        break;
                    }
                }
                backtrack_plain(chk, root_len);
                if (!rat_ok) return 0;
                rat_steps++;
            } else {
                backtrack_plain(chk, root_len);
            }
        }

        if (c->size == 0) {
            *out_rat_steps = rat_steps;
            return 1;
        }
        forward_activate(chk, cid, &root_len, &root_conflict);
    }
    return 0;
}

typedef struct {
    FILE *fp;
    unsigned char *buf;
    size_t pos;
    size_t end;
    int eof;
} Reader;

static void reader_init(Reader *r, FILE *fp) {
    r->fp = fp;
    r->buf = (unsigned char *)xmalloc(READER_BUF_SIZE + 1);
    r->buf[0] = 0;
    r->pos = 0;
    r->end = 0;
    r->eof = 0;
}

static void reader_free(Reader *r) {
    free(r->buf);
    r->buf = NULL;
}

static int reader_fill(Reader *r) {
    if (r->eof) return EOF;
    r->end = fread(r->buf, 1, READER_BUF_SIZE, r->fp);
    r->buf[r->end] = 0; /* NUL sentinel stops in-buffer digit scans at buf[end] */
    r->pos = 0;
    if (r->end == 0) {
        r->eof = 1;
        return EOF;
    }
    return r->buf[r->pos++];
}

static inline int next_char(Reader *r) {
    return (r->pos < r->end) ? r->buf[r->pos++] : reader_fill(r);
}

static void skip_line(Reader *r) {
    for (;;) {
        if (r->pos < r->end) {
            const unsigned char *nl = (const unsigned char *)memchr(
                r->buf + r->pos, '\n', r->end - r->pos
            );
            if (nl) {
                r->pos = (size_t)(nl - r->buf) + 1;
                return;
            }
            r->pos = r->end;
        }
        int c = reader_fill(r);
        if (c == EOF || c == '\n') return;
    }
}

static inline int is_space(int c) {
    return c == ' ' || c == '\n' || c == '\r' || c == '\t' || c == '\v' || c == '\f';
}

static void parse_cnf_header(Reader *r, Checker *chk) {
    int c;
    int nums[2] = {0, 0};
    int idx = 0;
    while ((c = next_char(r)) != EOF && c != '\n') {
        if ((unsigned)(c - '0') < 10u && idx < 2) {
            uint64_t val = (uint64_t)(c - '0');
            while ((c = next_char(r)) != EOF && (unsigned)(c - '0') < 10u) {
                if (val <= (uint64_t)MAX_HEADER_HINT) {
                    val = val * 10u + (uint64_t)(c - '0');
                }
            }
            nums[idx++] = (val > (uint64_t)MAX_HEADER_HINT) ? MAX_HEADER_HINT : (int)val;
            if (c == EOF || c == '\n') break;
        }
    }
    if (nums[0] > chk->max_var) ensure_var(chk, nums[0]);
    if (nums[1] > 0) reserve_clauses(chk, nums[1]);
}

static inline int next_token(Reader *r, int *out_int, int allow_del, Checker *hdr_chk) {
    for (;;) {
        while (r->pos < r->end && r->buf[r->pos] <= ' ') {
            if (!is_space(r->buf[r->pos])) break;
            r->pos++;
        }

        if (r->end - r->pos >= 16) {
            const unsigned char *end_ptr = r->buf + r->end;
            const unsigned char *p = r->buf + r->pos;
            if (allow_del && *p == 'd') {
                if (!is_space(p[1])) return -1;
                r->pos += 2;
                return 2;
            }
            int neg = (*p == '-');
            const unsigned char *q = p + neg;
            if ((unsigned)(*q - '0') < 10u) {
                uint64_t val = (uint64_t)(*q++ - '0');
                while ((unsigned)(*q - '0') < 10u) {
                    val = val * 10u + (uint64_t)(*q++ - '0');
                    if (val > (uint64_t)MAX_DIMACS_VAR) return -1;
                }
                if (q < end_ptr) {
                    if (!is_space(*q)) return -1;
                    r->pos = (size_t)(q - r->buf) + 1;
                    *out_int = neg ? -(int)val : (int)val;
                    return 1;
                }
            }
        }

        int c = next_char(r);
        if (c == EOF) return 0;
        if (is_space(c)) continue;
        if (c == 'c') {
            skip_line(r);
            continue;
        }
        if (c == 'p') {
            if (hdr_chk) parse_cnf_header(r, hdr_chk);
            else skip_line(r);
            continue;
        }
        if (allow_del && c == 'd') {
            int nxt = next_char(r);
            if (nxt != EOF && !is_space(nxt)) return -1;
            return 2;
        }

        int sign = 1;
        if (c == '-') {
            sign = -1;
            c = next_char(r);
        } else if (c == '+') {
            c = next_char(r);
        }
        if (c == EOF || (unsigned)(c - '0') >= 10u) return -1;
        uint64_t val = 0;
        while (c != EOF && (unsigned)(c - '0') < 10u) {
            val = val * 10u + (uint64_t)(c - '0');
            if (val > (uint64_t)MAX_DIMACS_VAR) return -1;
            c = next_char(r);
        }
        if (c != EOF && !is_space(c)) return -1;
        *out_int = (sign < 0) ? -(int)val : (int)val;
        return 1;
    }
}

static int load_cnf(Checker *chk, FILE *fp, IntVec *buf, int *out_clauses) {
    Reader r;
    reader_init(&r, fp);
    int tok, lit_val;
    int count = 0;
    buf->len = 0;

    while ((tok = next_token(&r, &lit_val, 0, chk)) != 0) {
        if (tok < 0) {
            fprintf(stderr, "parse error in CNF\n");
            reader_free(&r);
            return 0;
        }
        if (lit_val == 0) {
            uint32_t h = 0;
            int clen = canonicalize_clause(chk, buf->data, buf->len, &h);
            if (clen >= 0) alloc_clause(chk, buf->data, clen, h, 1);
            buf->len = 0;
            count++;
        } else {
            vec_push(buf, to_lit(lit_val));
        }
    }
    reader_free(&r);
    if (buf->len != 0) {
        fprintf(stderr, "unterminated clause at end of CNF\n");
        return 0;
    }
    chk->num_input_clauses = chk->clauses_len;
    *out_clauses = count;
    return 1;
}

static int load_drat(Checker *chk, FILE *fp, IntVec *buf, long *out_steps) {
    Reader r;
    reader_init(&r, fp);
    int tok, lit_val;
    int is_del = 0;
    int saw_empty = 0;
    long steps = 0;
    buf->len = 0;

    while ((tok = next_token(&r, &lit_val, 1, NULL)) != 0) {
        if (tok < 0) {
            fprintf(stderr, "parse error in DRAT proof at step %ld\n", steps + 1);
            reader_free(&r);
            return 0;
        }
        if (tok == 2) {
            if (buf->len != 0) {
                fprintf(stderr, "unexpected 'd' mid-clause at step %ld\n", steps + 1);
                reader_free(&r);
                return 0;
            }
            is_del = 1;
            continue;
        }
        if (lit_val == 0) {
            steps++;
            uint32_t h = 0;
            int clen = canonicalize_clause(chk, buf->data, buf->len, &h);
            if (is_del) {
                if (clen >= 2) {
                    int mcid = match_and_deactivate(chk, buf->data, clen, h);
                    if (mcid >= 0) push_event(chk, 2, mcid);
                }
            } else if (clen == 0) {
                int ecid = alloc_clause(chk, NULL, 0, 0, 0);
                push_event(chk, 1, ecid);
                saw_empty = 1;
                buf->len = 0;
                break;
            } else if (clen > 0) {
                int ncid = alloc_clause(chk, buf->data, clen, h, 1);
                push_event(chk, 1, ncid);
            }
            buf->len = 0;
            is_del = 0;
        } else {
            vec_push(buf, to_lit(lit_val));
        }
    }
    reader_free(&r);
    if (!saw_empty) {
        fprintf(stderr, "REJECTED: proof ended after %ld steps without empty clause\n", steps);
        return 0;
    }
    *out_steps = steps;
    return 1;
}

int main(int argc, char **argv) {
    if (argc != 3) {
        fprintf(stderr, "Usage: %s <cnf_file> <drat_file_or_->\n", argv[0]);
        return 2;
    }

    FILE *cf = fopen(argv[1], "rb");
    if (!cf) {
        fprintf(stderr, "cannot open CNF file: %s\n", argv[1]);
        return 2;
    }

    Checker chk;
    checker_init(&chk);
    IntVec buf = {NULL, 0, 0};
    int cnf_clauses = 0;
    int ok = load_cnf(&chk, cf, &buf, &cnf_clauses);
    fclose(cf);
    if (!ok) {
        vec_free(&buf);
        checker_free(&chk);
        return 1;
    }

    FILE *pf = (strcmp(argv[2], "-") == 0) ? stdin : fopen(argv[2], "rb");
    if (!pf) {
        fprintf(stderr, "cannot open DRAT file: %s\n", argv[2]);
        vec_free(&buf);
        checker_free(&chk);
        return 2;
    }

    long step_num = 0;
    ok = load_drat(&chk, pf, &buf, &step_num);
    if (pf != stdin) fclose(pf);
    vec_free(&buf);
    if (!ok) {
        checker_free(&chk);
        return 1;
    }

    long core_verified = 0;
    if (verify_backward_rup(&chk, &core_verified)) {
        checker_free(&chk);
        printf("s VERIFIED (cnf_clauses=%d, proof_steps=%ld, core_verified=%ld, rat_steps=0)\n",
               cnf_clauses, step_num, core_verified);
        return 0;
    }

    int rat_steps = 0;
    if (verify_forward_rat(&chk, &rat_steps)) {
        checker_free(&chk);
        printf("s VERIFIED (cnf_clauses=%d, proof_steps=%ld, rat_steps=%d)\n",
               cnf_clauses, step_num, rat_steps);
        return 0;
    }

    checker_free(&chk);
    fprintf(stderr, "REJECTED: proof failed verification\n");
    return 1;
}
