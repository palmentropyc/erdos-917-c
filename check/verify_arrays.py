"""Exact check of the finite inequalities (F1), (F2), (F3) of PROOF.md, second method.

numpy and networkx.  (F1): one graph of each isomorphism class (networkx atlas) and all its orders.
(F2), (F3): each group of terms is built as an array over all configurations (Python integers), and
the arrays are added over the group of symmetries by re-indexing.  No code is shared with verify_plain.py.

usage: verify_arrays.py cert.json [--target p/q]
"""
import itertools, json, sys, time
from fractions import Fraction
import networkx as nx
import numpy as np

T0 = time.time()


def fail(msg):
    print('FAILED:', msg); sys.exit(1)


def weights(C, name, dims, signed=False):
    """dense array of Python integers"""
    a = np.zeros(dims, dtype=object); seen = set()
    for *k, m in C[name]:
        k = tuple(k)
        if len(k) != len(dims) or k in seen or (m < 0 and not signed) or any(not 0 <= x < d for x, d in zip(k, dims)):
            fail('negative, repeated or misplaced weight in ' + name)
        seen.add(k); a[k] = m
    return a


def gram(R, d):
    R = np.array(R, dtype=object).reshape(-1, d)
    return R.T.dot(R)


# ---------------------------------------------------------------- labelled configurations
def labelled(C):
    D, DW = C['D'], C['DW']; names = C['types']; n = len(names)
    want = {''.join(x for x in '123' if x != i) + ':' + q for i in '123' for q in 'KJR'} | {'123:'} | {'b' + i for i in '123'}
    want |= {a + ':' + ''.join(p) for a in ('', '1', '2', '3') for r in range(4) for p in itertools.combinations([x for x in '123' if x != a], r)}
    if set(names) != want or n != len(want):
        fail('list of types')
    adj, lab = zip(*[(None, x) if x[0] == 'b' else tuple(x.split(':')) for x in names])
    vec = lambda f: np.array([int(f(a, q)) for a, q in zip(adj, lab)], dtype=object)
    real = vec(lambda a, q: a is not None); D_ = vec(lambda a, q: a == '123'); one = vec(lambda a, q: True)
    sh = {i: ''.join(x for x in '123' if x != i) for i in '123'}
    K, J, R = ({i: vec(lambda a, q: a == sh[i] and q == c) for i in '123'} for c in 'KJR'); A = {i: K[i] + J[i] + R[i] for i in '123'}
    P = {i: vec(lambda a, q: a is not None and len(a) < 2 and i in q) for i in '123'}; b = {i: vec(lambda a, q: q == 'b' + i) for i in '123'}; B = {i: K[i] + b[i] for i in '123'}
    non = {i: vec(lambda a, q: a is not None and i not in a) for i in '123'}; adj1 = vec(lambda a, q: a is not None and '1' in a)
    T = np.zeros((n, n, n, 2, 2, 2), dtype=object)                       # indices: types 1, 2, 3, then e12, e13, e23
    X = lambda u, v: np.multiply.outer(u, v)
    ne = np.array([1, 0], dtype=object); ed = np.array([0, 1], dtype=object); any_ = np.array([1, 1], dtype=object)
    wa, wb, wc, we = (weights(C, x, (n, n, 2), x in 'ab') for x in 'abce'); wd = weights(C, 'd', (n,)); wf = weights(C, 'f', (n, 2)); g2, g3 = weights(C, 'g2', (n,)), weights(C, 'g3', (n,))
    lin = lambda u, w: np.multiply.outer(u, w)[:, :, :, None, None, :]      # function of type 1 times weight(type 2, type 3, e23)
    T += lin(K['1'] - J['1'], wa) + lin(b['1'] - R['1'] + P['1'], wb)
    e12 = lambda v: v[None, None, None, :, None, None]
    Pw, Dw = P['1'][:, None, None] * wc, D_[:, None, None] * we
    T += 2 * lin(B['1'], Pw) - lin(A['1'], Pw) * e12(ed) + lin(A['1'], Dw) * e12(ne) - lin(B['1'], Dw)
    pair = lambda m, w: m[:, :, None, None, None, None] * w[None, None, :, None, None, None]
    T += pair(X(A['1'], A['2']), wd) * e12(ne) - pair(X(B['1'], B['2']), wd)
    for j, k, w in (('2', '3', g2), ('3', '2', g3)):
        T += pair(X(K['1'] + J['1'], real), w) * e12(ne) - pair(X(K['1'], 2 * real - 2 * non[j] - non[k] + K[j] + P[j] * adj1), w)
    F = X(D_, adj1[:, None] * wf)                                          # type 1, type 2, e12
    s3 = 2 * non['1'] + non['2'] + non['3'] - 2 * real - K['1'] - P['1']
    f3 = s3[:, None, None] + real[:, None, None] * ne[None, :, None] + non['1'][:, None, None] * ne[None, None, :]      # type 3, e13, e23
    T += F[:, :, None, :, None, None] * f3[None, None, :, None, :, :]
    code = np.array([sum(1 << (int(x) - 1) for x in a) if a is not None else 0 for a in adj]); r = np.flatnonzero(real); cr = code[r]; full = np.ix_(r, r, r)
    mu = weights(C, 'mu', (8, 8, 8, 2, 2, 2), True); T[full] += mu[np.ix_(cr, cr, cr)]
    for name, L in (('kK', K), ('kJ', J)):
        w = weights(C, name, (8, 2, 8, 2, 2), True); t = np.flatnonzero(L['1']); T[np.ix_(t, r, r)] += w[cr][:, :, cr].transpose(0, 2, 1, 3, 4)[None]
    T = T * (D * D); done = set()
    for t, Rw in C['lsq']:
        if t in done or not 0 <= t < n: fail('labelled square')
        done.add(t); Q = gram(Rw, 2 * n).reshape(n, 2, n, 2).transpose(0, 2, 1, 3) * DW; T[t] += Q[:, :, :, :, None]
    # forbidden configurations
    bad = np.zeros((n, n), bool)
    for i in range(n):
        for j in range(n):
            bad[i, j] = not (real[i] and real[j]) or (adj[i] == adj[j] and (adj[i] == '123' or (len(adj[i]) == 2 and lab[i] != 'K' and lab[j] != 'K')))
    ok = np.ones(T.shape, bool); edge = np.array([False, True])
    ok &= ~(bad[:, :, None, None, None, None] & edge[None, None, None, :, None, None]) & ~(bad[:, None, :, None, None, None] & edge[None, None, None, None, :, None]) & ~(bad[None, :, :, None, None, None] & edge[None, None, None, None, None, :])
    for c in itertools.product(range(8), repeat=3):
        for e in itertools.product((0, 1), repeat=3):
            H = nx.Graph([(0, 1), (0, 2), (1, 2)] + [(i, 3 + v) for v in range(3) for i in range(3) if c[v] >> i & 1] + [p for p, x in zip(((3, 4), (3, 5), (4, 5)), e) if x])
            if max(len(q) for q in nx.find_cliques(H)) >= 5:
                idx = [r[cr == x] for x in c]; ok[np.ix_(*idx) + e] = False
    # symmetries
    S = np.zeros(T.shape, dtype=object); axes = {(0, 1): 0, (0, 2): 1, (1, 2): 2}
    for g in itertools.permutations('123'):
        m = dict(zip('123', g)); f = lambda s: ''.join(sorted(m[x] for x in s))
        p = np.array([names.index('b' + m[x[1]] if x[0] == 'b' else f(x.split(':')[0]) + ':' + (x[-1] if x[-1] in 'KJR' else f(x.split(':')[1]))) for x in names]); U = T[np.ix_(p, p, p)]
        for s in itertools.permutations(range(3)):
            q = [axes[tuple(sorted((s[i], s[j])))] for i, j in ((0, 1), (0, 2), (1, 2))]
            inv = [s.index(i) for i in range(3)]; qi = [q.index(i) for i in range(3)]
            S += U.transpose(*inv, *[3 + i for i in qi])
    v = S[ok].max()
    print('(F2) allowed: %d of %d   largest value %.3e   %.0f s' % (ok.sum(), ok.size, v / (36 * D * D * DW), time.time() - T0), flush=True)
    if v > 0: fail('(F2) is violated')


# ---------------------------------------------------------------- matched pairs
def pairs(C):
    D, DW = C['D'], C['DW']; bits = np.array([[s >> i & 1 for i in range(5)] for s in range(32)], dtype=object); no = 1 - bits; T = np.zeros((32, 32, 2), dtype=object)
    nonadj = np.array([1, 0], dtype=object)[None, None, :]
    for a, b, h, r in ((1, 2, 'h2', 'r2'), (2, 1, 'h3', 'r3')):
        w, g = weights(C, h, (32,)), weights(C, r, (32,))
        if (g * no[:, a]).any(): fail('weight r at a type not adjacent to the centre')
        base = 2 * no[:, a] + no[:, b] + no[:, 3] + no[:, 4] - 2; Y = bits[:, b] * bits[:, 3] * bits[:, 4] * no[:, a]
        T += np.multiply.outer(w + g, base)[:, :, None] - np.multiply.outer(g, Y)[:, :, None] + np.multiply.outer(g, no[:, a])[:, :, None] * nonadj
    tri = np.array([s & 7 for s in range(32)])
    for name, bit in (('kK', 3), ('kJ', 4)):
        w = weights(C, name, (8, 2, 8, 2, 2), True); q = np.array([s >> bit & 1 for s in range(32)]); T -= w[tri[:, None], q[:, None], tri[None, :], q[None, :]]
    T = T * (D * D)
    if C['psq']: T += (gram(C['psq'], 32) * DW)[:, :, None]
    p = np.array([sum((s >> i & 1) << j for i, j in enumerate((0, 2, 1, 3, 4))) for s in range(32)]); S = T + T.transpose(1, 0, 2); S = S + S[np.ix_(p, p)]
    ok = np.array([not all(s >> i & 1 for i in (1, 2, 3, 4)) for s in range(32)]); v = S[np.ix_(ok, ok)].max()
    print('(F3) types: %d   largest value %.3e' % (ok.sum(), v / (4 * D * D * DW)), flush=True)
    if v > 0: fail('(F3) is violated')


# ---------------------------------------------------------------- graphs
def graphs(C, target, only_k5=False):
    N, D, DW = C['N'], C['D'], C['DW']; PERM = np.array(list(itertools.permutations(range(N)))); mu = weights(C, 'mu', (8, 8, 8, 2, 2, 2), True); vm = np.vectorize(int, otypes=[object])
    wG = {k: m for k, m in C['G']}
    if min(list(wG.values()) + [0]) < 0 or len(wG) != len(C['G']): fail('negative or repeated weight')
    sq = [(b['s'], b['E'], b['types'], gram(b['R'], len(b['types']))) for b in C['sq']]
    if len({(s, E) for s, E, _, _ in sq}) != len(sq): fail('repeated block')
    worst = None; count = 0; total = 0; others = []
    for H in nx.graph_atlas_g():
        if H.number_of_nodes() != N: continue
        total += 1; M = nx.to_numpy_array(H, nodelist=range(N), dtype=np.int64); bad = False
        for a, b in H.edges():                                                       # excluded: H with a new vertex joined to N(a) and N(b) has no 5-colouring
            G = H.copy(); G.add_edges_from(('new', v) for v in set(H[a]) | set(H[b])); V = sorted(G, key=lambda v: -G.degree(v)); col = {}

            def go(i):
                if i == len(V): return True
                used = {col[u] for u in G[V[i]] if u in col}
                for c in range(min(5, 1 + max(col.values(), default=-1) + 1)):
                    if c not in used:
                        col[V[i]] = c
                        if go(i + 1): return True
                        del col[V[i]]
                return False
            if not go(0): bad = True; break
        k5 = any(H.subgraph(S).number_of_edges() == 10 for S in itertools.combinations(H, 5))
        if k5 and not bad: fail('a graph with K5 was not left out')
        if bad and not k5: others.append(H)
        if k5 or (bad and not only_k5): continue
        count += 1; t = M[PERM[:, :, None], PERM[:, None, :]]

        def code(ps): return sum(t[:, i, j] << x for x, (i, j) in enumerate(ps))

        def typ(s, extra):
            best = None
            for e in itertools.permutations(extra):
                seen = list(range(s)); ps = []
                for v in e: ps += [(i, v) for i in seen]; seen.append(v)
                c = code(ps); best = c if best is None else np.minimum(best, c)
            return best

        def summed(table, codes, value):
            u, inv = np.unique(codes, return_inverse=True); s = np.bincount(inv, weights=value, minlength=len(u))
            return sum(table.get(int(c), 0) * int(x) for c, x in zip(u, s))
        v1 = 0; cache = {}
        for s, E, types, Q in sq:
            if s not in cache: cache[s] = (code([(i, j) for j in range(s) for i in range(j)]) if s > 1 else np.zeros(len(PERM), np.int64), typ(s, range(s, (N + s) // 2)), typ(s, range((N + s) // 2, N)))
            root, x, y = cache[s]; k = root == E
            if not k.any(): continue
            pos = {c: i for i, c in enumerate(types)}; u, m = np.unique(x[k] * (1 << 20) + y[k], return_counts=True)
            for c, z in zip(u.tolist(), m.tolist()):
                i, j = pos.get(c >> 20), pos.get(c & (1 << 20) - 1)
                if i is not None and j is not None: v1 += Q[i, j] * z
        K4 = np.prod([t[:, i, j] for i, j in itertools.combinations(range(4), 2)], axis=0); m = 4 - sum(t[:, i, 4] for i in range(4))
        v2 = summed(wG, typ(4, range(5, N)), K4 * (7 * m + 4 * (m == 4) - 12))
        k = (t[:, 0, 1] * t[:, 0, 2] * t[:, 1, 2]) == 1
        if k.any():
            a = [t[k, 0, v] + 2 * t[k, 1, v] + 4 * t[k, 2, v] for v in (3, 4, 5)]
            v2 -= mu[a[0], a[1], a[2], t[k, 3, 4], t[k, 3, 5], t[k, 4, 5]].sum()
        lhs = Fraction(H.number_of_edges(), N * (N - 1)) + Fraction(int(v1), len(PERM) * D * D) + Fraction(int(v2), len(PERM) * DW); worst = lhs if worst is None else max(worst, lhs)
    print('(F1) graphs: %d of %d   largest left side %.9f   target %s   %.0f s' % (count, total, float(worst), target, time.time() - T0), flush=True)
    k2c5 = nx.complement(nx.disjoint_union(nx.empty_graph(0), nx.disjoint_union(nx.complement(nx.complete_graph(2)), nx.complement(nx.cycle_graph(5)))))
    if len(others) != N - 6 or not all(nx.is_isomorphic(H, k2c5) for H in others): fail('graphs left out')
    if (total, count + (len(others) if not only_k5 else 0)) != {6: (156, 150), 7: (1044, 986)}[N]: fail('number of graphs')
    if worst > target: fail('(F1) is violated')


def main():
    a = sys.argv[1:]; target = Fraction(a[a.index('--target') + 1]) if '--target' in a else None
    C = json.load(open(a[0])); target = Fraction(C['target']) if target is None else target
    if C['D'] <= 0 or C['DW'] <= 0: fail('header')
    pairs(C); labelled(C); graphs(C, target, '--only-k5' in a); print('VERIFIED: (F1), (F2), (F3) hold with', target)


if __name__ == '__main__':
    main()
