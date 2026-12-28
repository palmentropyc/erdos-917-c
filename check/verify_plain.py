"""Exact check of the finite inequalities (F1), (F2), (F3) of PROOF.md, first method.

Python standard library only, integers only.  (F1): all labelled graphs on N vertices.
(F2), (F3): all configurations, one by one, every term from its definition, then sums over orbits.

usage: verify_plain.py cert.json [--target p/q] [--limit SECONDS] [--only-k5]
(F1) leaves out the graphs with a blocked edge (PROOF.md, Lemma 6).  With --only-k5 only the graphs that contain K5 are
left out; this is a control and must fail for N = 7, because of the join of K2 and C5.
"""
import json, sys, time
from fractions import Fraction
from itertools import combinations, permutations
from math import gcd

T0 = time.time(); LIMIT = [5400.0]


def fail(msg):
    print('FAILED:', msg)
    sys.exit(1)


def clock():
    if time.time() - T0 > LIMIT[0]:
        fail('time limit')


# ---------------------------------------------------------------- reading
def table(C, name, klen, signed):
    out = {}
    for row in C[name]:
        if len(row) != klen + 1 or any(type(v) is not int for v in row):
            fail('format of ' + name)
        key, m = tuple(row[:-1]), row[-1]
        if key in out or (m < 0 and not signed):
            fail('negative or repeated weight in ' + name)
        out[key] = m
    return out


def gram(R, d):
    Q = [[0] * d for _ in range(d)]
    for row in R:
        if len(row) != d or any(type(v) is not int for v in row):
            fail('bad row')
        nz = [(i, v) for i, v in enumerate(row) if v]
        for i, v in nz:
            Qi = Q[i]
            for j, u in nz:
                Qi[j] += v * u
    return Q


# ---------------------------------------------------------------- (F1)
def f1(C, target, only_k5=False):
    N = C['N']; D, DW = C['D'], C['DW']; WORDS = 1 << (N * (N - 1) // 2)
    BIT = {}
    for j in range(N):
        for i in range(j):
            BIT[i, j] = BIT[j, i] = 1 << (j * (j - 1) // 2 + i)
    low = lambda s: (1 << (s * (s - 1) // 2)) - 1
    # isomorphism classes
    gens = []
    for t in range(N - 1):
        p = list(range(N)); p[t], p[t + 1] = p[t + 1], p[t]
        image = {BIT[i, j]: BIT[p[i], p[j]] for j in range(N) for i in range(j)}; part = []
        for off in (0, 7, 14):
            tab = [0] * 128
            for x in range(128):
                tab[x] = sum(image.get(1 << (off + b), 0) for b in range(7) if x >> b & 1)
            part.append(tab)
        gens.append(part)
    cl = [-1] * WORDS; reps = []; sizes = []
    for w in range(WORDS):
        if cl[w] < 0:
            c = len(reps); cl[w] = c; reps.append(w); stack = [w]; size = 0
            while stack:
                u = stack.pop(); size += 1; a, b, d = u & 127, u >> 7 & 127, u >> 14
                for A, B, E in gens:
                    v = A[a] | B[b] | E[d]
                    if cl[v] < 0:
                        cl[v] = c; stack.append(v)
            sizes.append(size)
    if len(reps) != {6: 156, 7: 1044}[N] or sum(sizes) != WORDS:
        fail('classes')

    def has_k5(w):
        return any(all(w & BIT[i, j] for x, i in enumerate(S) for j in S[:x]) for S in combinations(range(N), 5))

    def blocked(w):
        """an edge ab such that no proper colouring with 0,...,4 avoids 0 on N(a) and N(b)"""
        nb = [[j for j in range(N) if j != i and w & BIT[i, j]] for i in range(N)]
        for a in range(N):
            for b in nb[a]:
                if b < a:
                    continue
                no0 = set(nb[a]) | set(nb[b]); col = [None] * N

                def go(v):
                    if v == N:
                        return True
                    for c in range(1 if v in no0 else 0, 5):
                        if all(col[u] != c for u in nb[v] if u < v):
                            col[v] = c
                            if go(v + 1):
                                return True
                    col[v] = None
                    return False
                if not go(0):
                    return True
        return False
    k5 = [has_k5(w) for w in reps]; bl = [blocked(w) for w in reps]
    if any(x and not y for x, y in zip(k5, bl)):
        fail('a graph with K5 has no blocked edge')
    print('(F1) left out: %d graphs with K5; other graphs with a blocked edge, as degree sequences: %s' % (
        sum(k5), [sorted(sum(1 for j in range(N) if j != i and w & BIT[i, j]) for i in range(N)) for w, x, y in zip(reps, k5, bl) if y and not x]))
    keep = [not x for x in (k5 if only_k5 else bl)]

    def pats(s, extra):
        out = []
        for e in permutations(extra):
            seen = list(range(s)); p = []
            for v in e:
                p += [BIT[i, v] for i in seen]; seen.append(v)
            out.append(p)
        return out

    def typ(w, P):
        return min(sum(1 << t for t, b in enumerate(p) if w & b) for p in P)
    WG = table(C, 'G', 1, False); MU = table(C, 'mu', 6, True)
    Gp = pats(4, range(5, N)); sq = {}
    for b in C['sq']:
        s = b['s']
        if s not in range(N % 2, N - 1, 2) or len(set(b['types'])) != len(b['types']) or (s, b['E']) in sq:
            fail('square block')
        sq[s, b['E']] = ({t: i for i, t in enumerate(b['types'])}, gram(b['R'], len(b['types'])))
    sizes_s = sorted({s for s, _ in sq}); sp = {s: (pats(s, range(s, (N + s) // 2)), pats(s, range((N + s) // 2, N))) for s in sizes_s}
    S1 = [0] * len(reps); S2 = [0] * len(reps); b = BIT
    for w in range(WORDS):
        c = cl[w]
        if not keep[c]:
            continue
        if w & 0xffff == 0:
            clock()
        v1 = v2 = 0
        for s in sizes_s:
            q = sq.get((s, w & low(s)))
            if q:
                i = q[0].get(typ(w, sp[s][0]))
                if i is not None:
                    j = q[0].get(typ(w, sp[s][1]))
                    if j is not None:
                        v1 += q[1][i][j]
        if w & 1:
            if w & 63 == 63:                                               # chain term at the K4 0, 1, 2, 3
                m = sum(1 for i in range(4) if not w & b[i, 4])
                v2 += WG.get((typ(w, Gp),), 0) * (7 * m + 4 * (m == 4) - 12)
            if w & 7 == 7:                                                 # triangle 0, 1, 2 and the vertices 3, 4, 5
                al = [sum(1 << i for i in range(3) if w & b[i, v]) for v in (3, 4, 5)]
                v2 -= MU.get((al[0], al[1], al[2], int(bool(w & b[3, 4])), int(bool(w & b[3, 5])), int(bool(w & b[4, 5]))), 0)
        S1[c] += v1; S2[c] += v2
    worst = max(Fraction(bin(w).count('1'), N * (N - 1)) + Fraction(S1[c], sizes[c] * D * D) + Fraction(S2[c], sizes[c] * DW) for c, w in enumerate(reps) if keep[c])
    print('(F1) graphs: %d of %d   largest left side %.9f   target %s   %.0f s' % (sum(keep), len(reps), float(worst), target, time.time() - T0), flush=True)
    if worst > target:
        fail('(F1) is violated')


# ---------------------------------------------------------------- (F2)
def f2(C):
    D, DW = C['D'], C['DW']; M = D * D * DW // gcd(D * D, DW); fs, fw = M // (D * D), M // DW
    ty = []
    for i in (1, 2, 3):
        ty += [('123'.replace(str(i), ''), x) for x in 'KJR']
    ty.append(('123', ''))
    sub = lambda s: [''.join(x for t, x in enumerate(s) if m >> t & 1) for m in range(1 << len(s))]
    for a in ('', '1', '2', '3'):
        ty += [(a, p) for p in sub(''.join(x for x in '123' if x not in a))]
    ty += [('b' + str(i), None) for i in (1, 2, 3)]; n = len(ty)
    names = [a if p is None else a + ':' + p for a, p in ty]
    if sorted(names) != sorted(C['types']) or n != 33:
        fail('list of types')
    ty = [ty[names.index(x)] for x in C['types']]; ix = {t: i for i, t in enumerate(ty)}
    real = [p is not None for a, p in ty]; al = [a if p is not None else '' for a, p in ty]
    shore = lambda i: '123'.replace(i, '')
    isA = {i: [r and a == shore(i) for (a, p), r in zip(ty, real)] for i in '123'}
    isK, isJ, isR = ({i: [r and a == shore(i) and p == x for (a, p), r in zip(ty, real)] for i in '123'} for x in 'KJR')
    isP = {i: [r and len(a) < 2 and i in p for (a, p), r in zip(ty, real)] for i in '123'}
    isb = {i: [a == 'b' + i for a, p in ty] for i in '123'}; isB = {i: [x or y for x, y in zip(isK[i], isb[i])] for i in '123'}
    isD = [a == '123' for a in al]; no = {i: [int(r and i not in a) for a, r in zip(al, real)] for i in '123'}
    mask = [sum(1 << (int(x) - 1) for x in a) for a in al]
    A, B, CC, E = (table(C, x, 3, x in 'ab') for x in 'abce'); DD, F = table(C, 'd', 1, False), table(C, 'f', 2, False)
    G = {'2': table(C, 'g2', 1, False), '3': table(C, 'g3', 1, False)}; MU = table(C, 'mu', 6, True); KK, KJ = table(C, 'kK', 5, True), table(C, 'kJ', 5, True)
    for t, u, e in list(CC) + list(E):
        if not (0 <= t < n and 0 <= u < n):
            fail('type index')
    Q = {}
    for t, R in C['lsq']:
        if t in Q or not 0 <= t < n:
            fail('labelled square')
        Q[t] = gram(R, 2 * n)

    def W(s1, s2, s3, e12, e13, e23):
        k = (s2, s3, e23); v = 0
        x = isK['1'][s1] - isJ['1'][s1]
        if x: v += A.get(k, 0) * x
        x = isb['1'][s1] - isR['1'][s1] + isP['1'][s1]
        if x: v += B.get(k, 0) * x
        if isP['1'][s2]: v += CC.get(k, 0) * (2 * isB['1'][s1] - (isA['1'][s1] and e12))
        if isD[s2]: v += E.get(k, 0) * ((isA['1'][s1] and not e12) - isB['1'][s1])
        v += DD.get((s3,), 0) * ((isA['1'][s1] and isA['2'][s2] and not e12) - (isB['1'][s1] and isB['2'][s2]))
        if isD[s1] and '1' in al[s2] and real[s3]:
            v += F.get((s2, e12), 0) * (2 * no['1'][s3] + no['2'][s3] + no['3'][s3] + 1 - e13 - 2 - isK['1'][s3] - isP['1'][s3] + no['1'][s3] * (1 - e23))
        if real[s2] and (isK['1'][s1] or isJ['1'][s1]):
            for j, k_ in (('2', '3'), ('3', '2')):
                g = G[j].get((s3,), 0)
                if g:
                    v += g * ((not e12) - isK['1'][s1] * (2 - 2 * no[j][s2] - no[k_][s2] + isK[j][s2] + (isP[j][s2] and '1' in al[s2])))
        if real[s1] and real[s2] and real[s3]:
            v += MU.get((mask[s1], mask[s2], mask[s3], e12, e13, e23), 0)
            if isK['1'][s1]: v += KK.get((mask[s2], e12, mask[s3], e13, e23), 0)
            if isJ['1'][s1]: v += KJ.get((mask[s2], e12, mask[s3], e13, e23), 0)
        v *= fw
        q = Q.get(s1)
        if q: v += fs * q[2 * s2 + e12][2 * s3 + e13]
        return v

    act = []
    for p in permutations('123'):
        m = dict(zip('123', p)); f = lambda s: ''.join(sorted(m[x] for x in s))
        act.append([ix[('b' + m[a[1]], None)] if q is None else ix[(f(a), q if q in ('K', 'J', 'R') else f(q))] for a, q in ty])
    apart = [[not (real[s] and real[t]) or (isD[s] and isD[t]) or any((isJ[i][s] or isR[i][s]) and (isJ[i][t] or isR[i][t]) for i in '123') for t in range(n)] for s in range(n)]

    def allowed(s, e):
        if any(e[x] and apart[s[i]][s[j]] for x, (i, j) in enumerate(((0, 1), (0, 2), (1, 2)))):
            return False
        if real[s[0]] and real[s[1]] and real[s[2]]:       # no K5 on the triangle and the three vertices
            adj = [[0] * 6 for _ in range(6)]
            for i, j in ((0, 1), (0, 2), (1, 2)): adj[i][j] = adj[j][i] = 1
            for v in range(3):
                for i in range(3): adj[3 + v][i] = adj[i][3 + v] = mask[s[v]] >> i & 1
            for x, (i, j) in enumerate(((3, 4), (3, 5), (4, 5))): adj[i][j] = adj[j][i] = e[x]
            for o in range(6):
                S = [x for x in range(6) if x != o]
                if all(adj[i][j] for i in S for j in S if i < j): return False
        return True
    worst = None; count = 0; perms = list(permutations(range(3))); pos = {(0, 1): 0, (1, 0): 0, (0, 2): 1, (2, 0): 1, (1, 2): 2, (2, 1): 2}
    for s1 in range(n):
        clock()
        for s2 in range(s1, n):
            for s3 in range(s2, n):
                s = (s1, s2, s3)
                if min(tuple(sorted((a[s1], a[s2], a[s3]))) for a in act) < s:
                    continue
                for w in range(8):
                    e = (w & 1, w >> 1 & 1, w >> 2)
                    if not allowed(s, e): continue
                    tot = 0
                    for p in perms:
                        x, y, z = e[pos[p[0], p[1]]], e[pos[p[0], p[2]]], e[pos[p[1], p[2]]]
                        for a in act: tot += W(a[s[p[0]]], a[s[p[1]]], a[s[p[2]]], x, y, z)
                    count += 1; worst = tot if worst is None or tot > worst else worst
    print('(F2) configurations: %d   largest value %.3e   %.0f s' % (count, worst / (36 * M), time.time() - T0), flush=True)
    if worst > 0:
        fail('(F2) is violated')


# ---------------------------------------------------------------- (F3)
def f3(C):
    D, DW = C['D'], C['DW']; M = D * D * DW // gcd(D * D, DW); fs, fw = M // (D * D), M // DW
    H = {2: table(C, 'h2', 1, False), 3: table(C, 'h3', 1, False)}; R = {2: table(C, 'r2', 1, False), 3: table(C, 'r3', 1, False)}
    KK, KJ = table(C, 'kK', 5, True), table(C, 'kJ', 5, True); Q = gram(C['psq'], 32) if C['psq'] else [[0] * 32 for _ in range(32)]
    has = lambda s, i: s >> (i - 1) & 1               # 1, 2, 3 the triangle, 4 = p, 5 = p'
    for a in (2, 3):
        if any(not has(s, a) for s, in R[a]): fail('weight r at a type not adjacent to the centre')

    def W(s, t, e):
        v = 0
        for a, b in ((2, 3), (3, 2)):
            base = 2 * (1 - has(t, a)) + (1 - has(t, b)) + (1 - has(t, 4)) + (1 - has(t, 5)) - 2
            v += H[a].get((s,), 0) * base
            g = R[a].get((s,), 0)
            if g: v += g * (base - (has(t, b) and has(t, 4) and has(t, 5) and not has(t, a)) + (1 - has(t, a)) * (1 - e))
        v -= KK.get((s & 7, has(s, 4), t & 7, has(t, 4), e), 0) + KJ.get((s & 7, has(s, 5), t & 7, has(t, 5), e), 0)
        return fw * v + fs * Q[s][t]
    sw = lambda s: s & 25 | (s >> 1 & 1) << 2 | (s >> 2 & 1) << 1
    worst = None; count = 0
    for s in range(32):
        for t in range(32):
            if s & 30 == 30 or t & 30 == 30: continue
            for e in (0, 1):
                tot = W(s, t, e) + W(t, s, e) + W(sw(s), sw(t), e) + W(sw(t), sw(s), e); count += 1
                worst = tot if worst is None or tot > worst else worst
    print('(F3) configurations: %d   largest value %.3e   %.0f s' % (count, worst / (4 * M), time.time() - T0), flush=True)
    if worst > 0:
        fail('(F3) is violated')


def main():
    args = sys.argv[1:]; target = None; only = '--only-k5' in args
    if only:
        args.remove('--only-k5')
    if '--target' in args:
        t = args.index('--target'); target = Fraction(args[t + 1]); del args[t:t + 2]
    if '--limit' in args:
        t = args.index('--limit'); LIMIT[0] = float(args[t + 1]); del args[t:t + 2]
    C = json.load(open(args[0])); target = Fraction(C['target']) if target is None else target
    if C['N'] not in (6, 7) or type(C['D']) is not int or type(C['DW']) is not int or C['D'] <= 0 or C['DW'] <= 0:
        fail('header')
    f3(C); f2(C); f1(C, target, only)
    print('VERIFIED: (F1), (F2), (F3) hold with', target, '' if C['G'] else ' (no chain terms are used)')


if __name__ == '__main__':
    main()
