"""Tests of the finite statements of PROOF.md (Theorems F, D, R, Corollaries R1, R2) on small 6-critical
graphs.  They support the hand proofs and replace none of them.  Every block has a control in which a
false variant must be refuted.

usage: test_lemmas.py [seed] [count]
"""
import itertools, random, sys, time
import networkx as nx

FAILED = []


def report(name, ok, text):
    print(('ok      ' if ok else 'FAILED  ') + name + ': ' + text, flush=True)
    if not ok:
        FAILED.append(name)


def colouring(adj, c, rng=None):
    """a proper colouring with c colours (DSATUR backtracking) or None"""
    n = len(adj); col = [-1] * n

    def go():
        best = None
        for v in range(n):
            if col[v] < 0:
                used = {col[u] for u in adj[v] if col[u] >= 0}; key = (len(used), len(adj[v]))
                if best is None or key > best[0]:
                    best = (key, v, used)
        if best is None:
            return True
        _, v, used = best; opts = [q for q in range(min(c, max(col) + 2)) if q not in used]
        if rng:
            rng.shuffle(opts)
        for q in opts:
            col[v] = q
            if go():
                return True
        col[v] = -1
        return False
    return col if go() else None


def changed(adj, minus=(), plus=()):
    new = [set(s) for s in adj]
    for a, b in minus:
        new[a].discard(b); new[b].discard(a)
    for a, b in plus:
        new[a].add(b); new[b].add(a)
    return new


def nbrs(G):
    return [set(G[v]) for v in range(G.number_of_nodes())]


def critical_subgraph(G, k, rng):
    adj = nbrs(nx.convert_node_labels_to_integers(G))
    if colouring(adj, k - 1) is not None or colouring(adj, k) is None:
        return None
    E = [(a, b) for a in range(len(adj)) for b in adj[a] if a < b]; rng.shuffle(E)
    for a, b in E:
        adj[a].discard(b); adj[b].discard(a)
        if colouring(adj, k - 1) is not None:
            adj[a].add(b); adj[b].add(a)
    return adj


def join(*Gs):
    H = nx.convert_node_labels_to_integers(Gs[0])
    for G in Gs[1:]:
        m = H.number_of_nodes(); H = nx.disjoint_union(H, nx.convert_node_labels_to_integers(G))
        H.add_edges_from((a, b) for a in range(m) for b in range(m, H.number_of_nodes()))
    return H


def toft(m):
    """Toft's 4-critical graph: a complete bipartite graph with sides of size m (odd) and two m-cycles matched to the sides"""
    G = nx.Graph([(('a', i), ('b', j)) for i in range(m) for j in range(m)])
    for x, y in (('a', 'c'), ('b', 'd')):
        G.add_edges_from(((x, i), (y, i)) for i in range(m)); G.add_edges_from(((y, i), (y, (i + 1) % m)) for i in range(m))
    return G


def critical(adj):
    return colouring(adj, 5) is None and all(colouring(changed(adj, [(a, b)]), 5) is not None for a in range(len(adj)) for b in adj[a] if a < b)


def matching(left, right, adj):
    """a maximum matching {right vertex: left vertex}"""
    right = set(right); M = {}

    def aug(v, seen):
        for u in adj[v] & right:
            if u not in seen:
                seen.add(u)
                if u not in M or aug(M[u], seen):
                    M[u] = v
                    return True
        return False
    for v in left:
        aug(v, set())
    return M


def cover(A, adj):
    """minimum vertex cover K of the bipartite graph on A, or None if it is not bipartite"""
    side = {}
    for s in A:
        if s in side:
            continue
        side[s] = 0; st = [s]
        while st:
            v = st.pop()
            for u in adj[v] & A:
                if u not in side:
                    side[u] = 1 - side[v]; st.append(u)
                elif side[u] == side[v]:
                    return None
    X = [v for v in A if side[v] == 0]; M = matching(X, [v for v in A if side[v]], adj); mate = {v: u for u, v in M.items()}
    Z = {v for v in X if v not in mate}; st = list(Z)
    while st:
        v = st.pop()
        for u in adj[v] & A:
            if u not in Z:
                Z.add(u)
                if u in M and M[u] not in Z:
                    Z.add(M[u]); st.append(M[u])
    K = {v for v in A if (side[v] == 0) != (v in Z)}
    if len(K) != len(M) or any(v not in K and u not in K for v in A for u in adj[v] & A):
        raise SystemExit('cover: internal error')
    return K


def budget(A, l, adj, low=True):
    """(b, |K|, |I|): the number b_A of section 3; low = False forgets the low vertices (control)"""
    K = cover(A, adj)
    if K is None:
        return None
    I = A - K; best = len(K)
    for b in range(len(I), len(K), -1):
        L = [w for w in range(len(adj)) if w not in A and w != l and w not in adj[l] and len(adj[w] & A) <= 2 * b - 1] if low else []
        if b <= len(K) + len(I) - len(matching(list(K) + L, I, adj)):
            best = b; break
    return best, len(K), len(I)


def triangles(adj):
    return [(a, b, c) for a in range(len(adj)) for b in adj[a] if a < b for c in adj[a] & adj[b] if b < c]


def test_D(fam, rng):
    cases = pos = 0; worst = None; ctrl = 0
    for name, adj in fam:
        T = triangles(adj); rng.shuffle(T)
        for t in T[:60]:
            for q in t:
                l1, l2 = [x for x in t if x != q]; Z0 = (adj[l1] & adj[l2]) - adj[q] - {q}; D0 = adj[q] & adj[l1] & adj[l2]
                for _ in range(3):
                    S = set(); el = list(Z0 | D0); rng.shuffle(el)
                    for v in el:                                          # a maximal bipartite subset
                        if cover(S | {v}, adj) is not None:
                            S.add(v)
                    Z, D = S & Z0, S & D0
                    if not Z or not D:
                        continue
                    for low in (True, False):
                        b, k, i = budget(Z, q, adj, low); s = sum(max(0, b - len(Z - adj[d])) for d in D)
                        if low:
                            cases += 1; pos += s > 0; worst = max(worst if worst is not None else -99, s - i)
                        else:
                            ctrl += s > i
    report('Theorem D', worst is not None and worst <= 0 and pos > 0, '%d cases, %d with a positive left side, largest value of left - right: %s' % (cases, pos, worst))
    report('Theorem D, control', ctrl > 0, 'without the low vertices in the definition of b the inequality fails in %d cases' % ctrl)


def omits(adj, q, l1, l2, S):
    """every 5-colouring of G - qy, y in S, omits a colour different from 0 on S + l1 + l2 - y"""
    for y in S:
        for s, t in itertools.combinations(sorted(S - {y}), 2):
            if colouring(changed(adj, [(q, y)], [(s, l1), (s, l2), (t, l1), (t, l2), (s, t)]), 5) is not None:
                return False
    return True


def test_F(fam, rng):
    cases = pos = strong = skipped = ctrl = 0; worst = 99
    for name, adj in fam:
        T = [(t, q) for t in triangles(adj) for q in t]; rng.shuffle(T); used = 0
        for t, q in T:
            l1, l2 = [x for x in t if x != q]; A = (adj[q] & adj[l2]) - adj[l1] - {l1}; B = (adj[q] & adj[l1]) - adj[l2] - {l2}
            while cover(A, adj) is None: A.discard(rng.choice(sorted(A)))
            while cover(B, adj) is None: B.discard(rng.choice(sorted(B)))
            if min(len(A), len(B)) < 2 or used >= 25:
                continue
            used += 1
            if len(A | B) <= 12 and not omits(adj, q, l1, l2, A | B):
                skipped += 1; continue
            M = sum(len(B - adj[x]) for x in A); a, b = budget(A, l1, adj)[0], budget(B, l2, adj)[0]; cases += 1; pos += a * b > 0
            worst = min(worst, M - a * b + 2 * (a + b)); strong += M < a * b; a, b = budget(A, l1, adj, False)[0], budget(B, l2, adj, False)[0]; ctrl += M < a * b - 2 * (a + b)
    report('Theorem F', worst >= 0 and pos > 0, '%d cases (%d more did not satisfy the hypothesis on colours), %d with b_A b_B > 0, smallest slack %d, M < b_A b_B in %d cases' % (cases, skipped, pos, worst, strong))
    report('Theorem F, control', ctrl > 0, 'without the low vertices in the definition of b the inequality fails in %d cases' % ctrl)


def test_R(fam, rng):
    cases = r1 = r2 = 0; worst = w1 = w2 = 99; ctrl = 0
    for name, adj in fam:
        n = len(adj); Q = [(a, b, x, y) for a, b, x in triangles(adj) for y in adj[a] & adj[b] & adj[x] if y > x]; rng.shuffle(Q)
        for quad in Q[:12]:
            quad = list(quad); rng.shuffle(quad); a, b, x, y = quad; rest = sorted(adj[a] - {b, x, y})
            if not rest:
                continue
            u = rng.choice(rest); f = colouring(changed(adj, [(a, u)]), 5, rng)
            if f is None or f[a] != f[u]:
                raise SystemExit('not critical')
            four = ({0, 1, 2, 3, 4} - {f[v] for v in quad}).pop(); N = {v for v in adj[a] if f[v] != four or v == u}
            ok = False
            while not ok:                                                  # F narrow at a: no colouring of G - aw with a fourth colour on N
                ok = True
                for w in sorted(N - {b, x, y}):
                    for p in sorted(N - {b, x, y, w}):
                        if colouring(changed(adj, [(a, w)], [(p, b), (p, x), (p, y)]), 5) is not None:
                            N.discard(p if p != u else w); ok = False; break
                    if not ok:
                        break
            three = {f[b], f[x], f[y]}; out = [z for z in range(n) if z not in N]; cnt = sum(f[z] in three for z in out)
            left = 2 * (n - len(N)) + sum(n - len(adj[v]) for v in (b, x, y)) - 2 * n; cases += 1; worst = min(worst, left - cnt); ctrl += left - (n - len(N)) - cnt < -7
            o = sum(1 for z in out if z not in adj[u]); Y = (adj[b] & adj[x] & adj[y]) - adj[a] - {a}
            # Corollary R1 needs the same property at b, for the set Y + a, x, y
            if all(colouring(changed(adj, [(b, z)], [(p, a), (p, x), (p, y)]), 5) is None for z in Y for p in Y - {z}):
                r1 += len(Y) > 0; w1 = min(w1, cnt - len(Y) + o)
            H = nx.Graph([(v, z) for v in out for z in adj[v] if z in out and a not in (v, z)]); m = len(nx.max_weight_matching(H, maxcardinality=True)); H = H.subgraph([v for v in H if v in adj[u]]); m2 = len(nx.max_weight_matching(H, maxcardinality=True))
            r2 += m2 > 0; w2 = min(w2, cnt - m + o, cnt - m2)
    report('Theorem R', worst >= -7, '%d cases, smallest value of left - right without the constant: %d' % (cases, worst))
    report('Theorem R, control', ctrl > 0, 'with the factor 1 in place of 2 for the centre the inequality fails in %d cases' % ctrl)
    report('Corollary R1', w1 >= -3 and r1 > 0, '%d cases with Y not empty, smallest slack without the constant: %d' % (r1, w1))
    report('Corollary R2', w2 >= 0 and r2 > 0, '%d cases with edges in N(u), smallest slack: %d' % (r2, w2))


def main():
    seed = int(sys.argv[1]) if len(sys.argv) > 1 else 1; count = int(sys.argv[2]) if len(sys.argv) > 2 else 25; rng = random.Random(seed); t0 = time.time(); C = nx.cycle_graph
    fam = [('C%d+C%d' % (a, b), nbrs(join(C(a), C(b)))) for a, b in ((5, 5), (5, 7), (3, 7), (7, 9), (9, 11))]
    fam += [('K2+Toft%d' % m, nbrs(join(nx.complete_graph(2), toft(m)))) for m in (3, 5, 7)]
    bad = [name for name, adj in fam if not critical(adj)]
    while count:
        n = rng.randrange(10, 16); G = nx.gnp_random_graph(n, rng.uniform(.55, .85), seed=rng.randrange(10 ** 9)); adj = critical_subgraph(G, 6, rng)
        if adj is not None:
            fam.append(('random', adj)); count -= 1
    report('family', not bad, '%d 6-critical graphs with 8 to %d vertices' % (len(fam), max(len(a) for _, a in fam)))
    test_D(fam, rng); test_F(fam, rng); test_R(fam, rng)
    print('LEMMA TESTS AS EXPECTED' if not FAILED else 'LEMMA TESTS FAILED: ' + ', '.join(FAILED), ' %.0f s' % (time.time() - t0)); sys.exit(1 if FAILED else 0)


if __name__ == '__main__':
    main()
