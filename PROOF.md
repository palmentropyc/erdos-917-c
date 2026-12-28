# An upper bound for 6-critical graphs (Erdős problem 917)

A graph G is *6-critical* here if χ(G) = 6 and χ(G − e) ≤ 5 for every edge e. Isolated vertices are allowed. f_6(n) is the largest number of
edges of a 6-critical graph with n vertices. The problem asks if f_6(n) ~ n²/4.

## 1. Result

**Theorem 1.** limsup f_6(n)/n² ≤ 0.2988.

**Theorem 2.** Without the theorems `chain_four_cost` and `coupledApproximation` of [Con], which are used for Theorem 1, the inequalities proved here give limsup f_6(n)/n² ≤ 0.3016.

The question of the problem is **not** settled: 1/4 = 0.25 is the lower bound (Dirac) and we prove only 0.2988.

| upper bound for limsup f_6(n)/n² | source |
|---|---|
| 0.306 | [83xm7j], J. Lopez, github.com/Javilop/erdos-917-six-critical |
| 0.30255 | [Con], github.com/Conrules/Erdos-917, commit 8df6ada, Lean |
| 0.2988 | here |

Kinds of proof. Sections 2 to 6 are proved by hand. Section 7 contains a finite inequality, checked with exact integers by two programs from a stored
certificate, and the passage to the limit, by hand. Cited theorems: Ruzsa–Szemerédi (triangle removal), Mendelsohn–Dulmage, König; and, for Theorem 1 only,
`chain_four_cost` and `coupledApproximation` of [Con], which are proved there in Lean. We read these statements and definitions and did not rebuild the Lean project. Theorem 2 does not use [Con].

*Notation.* N_G(x), N_F(x) are neighbourhoods. For an edge xy of a 6-critical G, φ_xy denotes a proper 5-colouring of G − xy with colours 0,…,4. Then x and y have the same colour, which we call 0,
and for every other colour c, x has a neighbour of colour c (a *c-witness* of x), because otherwise x could get the colour c. The same holds for y. The names of the colours 1,…,4 are chosen as convenient.

## 2. A spanning subgraph with narrow neighbourhoods

Let G be 6-critical. A spanning subgraph F of G is *narrow* if for every vertex x at least one of these holds:
(i) G[N_F(x)] is bipartite; (ii) for every F-edge xy and every φ_xy some colour different from 0 does not occur on N_F(x) \ {y}.

**Lemma 1** ([Con, `narrowApproximation`]). For every ε > 0 and n large, every 6-critical graph G with n vertices has a narrow spanning subgraph F with e(G) − e(F) ≤ εn².

*Proof* (a short version, independent of [Con]). Let δ > 0 be small and k = ⌈δn⌉. For L ∈ V³ let Z_L be the common neighbourhood of the three vertices. For x ∈ Z_L let H_{x,L} be the graph on N_G(x) in which u, v are joined if x is their only common neighbour in Z_L, and
M_{x,L} a maximal matching of it. Consider the graph on Z_L and two copies V', V'' of V with the triangles x u' v'' for x ∈ Z_L, uv ∈ M_{x,L} (one order for each pair). If s, u', v'' is any triangle of it and u'v'' comes from x, then s ∈ Z_L is a common neighbour of u and v, so s = x. So its triangles are edge-disjoint (M_{x,L} is a
matching) and there are at most 3n² of them. By the theorem of Ruzsa and Szemerédi their number is at most γn², where γ → 0 as n → ∞, uniformly in L. So Σ_{L,x} |V(M_{x,L})| ≤ 2γn⁵, and there are at most 2√γ n² pairs (x,u) such that u ∈ V(M_{x,L}) for at least √γ n³ triples L. Call these pairs bad.
Call x *thin* if for some neighbour y and some φ_xy at most two colours occur at least k times on N_G(x). For a thin x fix such y and φ_xy, and mark the pair (x,y) and the pairs (x,u) with u ∈ N_G(x) in one of the other colours, at most 5k + 1 pairs.
F is G without the edges xu for which (x,u) or (u,x) is bad or marked. Then e(G) − e(F) ≤ 2√γ n² + n(5k+1) ≤ εn² for small δ and large n. If x is thin, N_F(x) has at most two colours in the fixed φ_xy and avoids y, so (i) holds. Let x be not thin, xy ∈ F, and suppose that in some φ_xy all colours 1,…,4 occur
on N_F(x) \ {y}. Three of them, say 1, 2, 3, occur at least k times on N_G(x); let p ∈ N_F(x) have colour 4. For each of the at least k³ triples L of neighbours of x with colours 1, 2, 3, x is the only common neighbour of y and p in Z_L: another one, s, would be adjacent to vertices of colours 0, 1, 2, 3, 4 by edges
different from xy. So yp is an edge of H_{x,L}, and y or p is in V(M_{x,L}). One of them is so for at least k³/2 ≥ √γ n³ triples (n large), and (x,y) or (x,p) is bad, a contradiction. ∎

From now on F is a narrow spanning subgraph of the 6-critical graph G. "Adjacent" means adjacent in G unless F is mentioned.

**Lemma 2.** (a) If qr is an F-edge and N = N_F(q) ∩ N_F(r), then G[N \ {y}] is bipartite for every y ∈ N. (b) If q, r, s is a triangle of F and D = N_F(q) ∩ N_F(r) ∩ N_F(s) has at least 3 vertices, then D is independent in G.

*Proof.* If G[N_F(q)] is bipartite, then (a) is clear, and in (b) D is empty. Otherwise take φ_qy. The vertices of N \ {y} avoid 0, the colour of r, and a colour that does not occur on N_F(q) \ {y}, which is a third one as r ∈ N_F(q) \ {y}. So they have at most two colours. In (b) they also avoid the colour of s, so D \ {y} has
one colour and is independent, for every y ∈ D. ∎

## 3. Missing pairs between two shores

Let q, l1, l2 be a triangle of F. A *shore pair* is a pair of disjoint sets A ⊂ N_F(q) ∩ N_F(l2), B ⊂ N_F(q) ∩ N_F(l1) such that l1 ∉ A, l2 ∉ B, no vertex of A is adjacent to l1, no vertex of B is adjacent to l2, and G[A], G[B] are bipartite.

For the shore A let K be a minimum vertex cover of G[A], I = A \ K, and f: K → I an injective map with p f(p) ∈ E(G) (theorem of König). For an integer b ≥ 0 let L(b) be the set of vertices w ∉ A, not adjacent to l1 and different from l1, with |N(w) ∩ A| ≤ 2b − 1. For sets S, T let ν(S,T) be the largest number of disjoint edges of G between S and T.
Put r(b) = ν(K ∪ L(b), I) ≥ |K|, and let **b_A be the largest integer b with b ≤ |K| + |I| − r(b)**. As r is monotone and r(b) ≤ |I|, the admissible b form an interval that contains |K|. So |K| ≤ b_A ≤ |I|. For B define b_B in the same way, with l2 in place of l1. The vertices of L(b) are called *low*.

(P) There is a set P of vertices outside A, different from l1 and not adjacent to l1, with |P| = |I| − b_A, each with at most 2b_A + 1 neighbours in A, and an injective map g: P → I \ f'(K) along edges of G, for a suitable choice f' of the map f. *Proof:* b = b_A + 1 is not admissible, so r(b) ≥ |K| + |I| − b_A. Since K is matched into I, there is a
matching of K ∪ L(b) into I of this size that covers K. (If b_A = |I|, take P empty.) ∎

**Theorem F.** M(A,B) ≥ b_A b_B − 2(b_A + b_B), where M(A,B) is the number of non-adjacent pairs in A × B.

*Proof.* We work with subsets A' ⊂ A, B' ⊂ B and integers a, b ("budgets"), at the start A, B, b_A, b_B. For A' let K' = K ∩ A', I' = I ∩ A', and let f: K' → I' be an injective map along edges, which may be changed during the proof. Let L' be the set of vertices w ∉ A', not adjacent to l1, w ≠ l1, with |N(w) ∩ A'| ≤ 2a − 1. We keep

    (1)  a ≥ |K'|  and  ν(K' ∪ L', I') ≤ |K'| + |I'| − a ,

and the same for B', b, with l2. (So a ≤ |I'|.)

**Step 1 (Lemma P).** *If p, p' ∈ A' are adjacent and C = N(p) ∩ N(p') ∩ B', then |B' \ C| ≥ b − 2.* If |C| ≤ 2 this holds, as b ≤ |I_{B'}| ≤ |B'|. Let |C| ≥ 3 and y ∈ C. In φ_{l1y} the vertices l2, q, p, p' have colours different from 0, say l2 = 2, q = 3, and p, p' have the colours 1, 4, as they are adjacent to l2, q and y.
The vertices of C \ {y} are adjacent to l1, q, p, p' and have colour 2. So C is independent. Let z(y) be a 2-witness of y. It is not adjacent to l2 and different from l2 (y is not adjacent to l2). Its only neighbour in C is y, and z(y) ∉ C. So different y have different z(y). Suppose |B' \ C| ≤ b − 1. Then |N(z(y)) ∩ B'| ≤ b ≤ 2b − 1 and z(y) ∈ K_{B'} ∪ L_{B'}
if y ∈ I_{B'} (z(y) ∉ I_{B'}, as I_{B'} is independent). The edges y z(y), y ∈ C ∩ I_{B'}, together with the edges from K_{B'} ∩ C to their mates, which are in I_{B'} \ C, are disjoint. So ν(K_{B'} ∪ L_{B'}, I_{B'}) ≥ |C|, and (1) gives |C| ≤ |B'| − b, a contradiction. ∎

**Step 2 (trimming).** Suppose a > |K_{A'}|, b > |K_{B'}| and some x ∈ A' is *heavy*: not adjacent to at least b vertices of B'. (The same is done with the roles exchanged for a vertex of B' that is not adjacent to at least a vertices of A'.)
* x ∈ K': remove x from A' and replace a by a − 1. A vertex with at most 2(a−1) − 1 neighbours in the new set had at most 2a − 2 in the old one, and ν does not increase, so (1) holds again. We lose at least b missing pairs, and ab decreases by b.
* x ∈ I' \ f(K'): remove x, a → a − 1. Again (1) holds; x itself has no neighbour in I'.
* x = f(p): consider the paths p, i_1, p_1, i_2, p_2, … with p i_1, p_1 i_2, … edges between K' and I' and i_j = f(p_j). If a vertex of I' \ f(K') can be reached, change f along the path; then x ∉ f(K') and we are in the previous case. If not, let K* be the set of the reached vertices of K' (p included). Then N(K*) ∩ I' = f(K*). Remove K* ∪ f(K*), and replace a by a − s, s = |K*|.
  The new set has two vertices less for each unit of a, so new low vertices were low before. Vertices of K* ∪ f(K*) have no neighbours in the new I'. A matching for the new sets can be extended by the s edges p' f(p'), p' ∈ K*, so ν decreases by at least s and (1) holds again. By Step 1 each pair p', f(p') is not completely adjacent to at least b − 2 vertices of B'. So we lose at least s(b − 2)
  missing pairs, and ab decreases by sb.

Repeat this as long as possible. In all the lost missing pairs are at least b_A b_B − ab − 2(b_A − a) − 2(b_B − b), where A', B', a, b are now the final values. It is enough to show M(A',B') ≥ ab − 2(a + b). If a = |K_{A'}|, Step 1 for the pairs p, f(p) gives M(A',B') ≥ a(b − 2). The case b = |K_{B'}| is the same. So let α = a − |K_{A'}| > 0,
β = b − |K_{B'}| > 0, and suppose that every x ∈ A' is non-adjacent to at most b − 1 vertices of B' and every y ∈ B' to at most a − 1 vertices of A'. We write K_A, I_A, K_B, I_B for the parts of A', B', and L_A, L_B for the low sets.

**Step 3 (active vertices).** Call y ∈ B' *active* if N(y) ∩ A' contains an edge of G, otherwise *quiet*; the same for x ∈ A' and B'.
(a) *At least b − 2 vertices of B' are quiet.* If there are at most two active vertices this holds. Let T be the set of active vertices, |T| ≥ 3. G[N_F(q)] is not bipartite, since it contains a triangle. For y ∈ T take φ_qy with l1 = 1, l2 = 2. A colour different from 0, 1, 2, say 4, does not occur on N_F(q) \ {y}. So A' has colours 1, 3 and B' \ {y} has colours 2, 3. A vertex of
T \ {y} has two adjacent neighbours in A', of colours 1 and 3, so it has colour 2. So T is independent. Let w(y) be a 2-witness of y. It is not adjacent to l2, w(y) ≠ l2, and N(w(y)) ∩ T = {y}. There is a vertex of colour 3 in A' (one of two adjacent neighbours of y), and it is not adjacent to the vertices of colour 3 in B'; so there are at most b − 1 of these, and |N(w(y)) ∩ B'| ≤ 1 + (b − 1) ≤ 2b − 1. As in Step 1, the edges y w(y), y ∈ T ∩ I_B, and
the edges p f(p), p ∈ T ∩ K_B, are a matching between K_B ∪ L_B and I_B, so |T| ≤ |B'| − b. [Heavy vertices were removed on both sides; here only "every vertex of A' misses at most b − 1 vertices of B'" is used.]
(b) *For a suitable f: K_A → I_A at least α − 2 vertices of R = I_A \ f(K_A) are quiet.* If at most two vertices of A' are active, use |R| = |I_A| − |K_A| ≥ α. Otherwise let T be the set of active vertices of A'. As in (a) there is a matching between K_A ∪ L_A and I_A that covers T ∩ I_A. By the theorem of Mendelsohn and Dulmage there is one that covers T ∩ I_A and K_A. It has at most |K_A| + |I_A| − a edges, so at most |I_A| − a of them
meet L_A. Let f be its restriction to K_A. The active vertices of R are matched to vertices of L_A, so there are at most |I_A| − a = |R| − α of them.

**Step 4 (charged pairs).** Fix f as in (b), and any f: K_B → I_B. For p ∈ K_A and a quiet y ∈ B', y is not adjacent to both p and f(p); charge the pair (p,y) if it is non-adjacent, otherwise (f(p),y). For r ∈ K_B and a quiet x ∈ R charge (x,r) if it is non-adjacent, otherwise (x,f(r)). All charged pairs are non-adjacent and different: the first coordinates are in K_A ∪ f(K_A) for the first kind and in R for the second.
Their number is at least |K_A|(b − 2) + |K_B|(α − 2).

**Step 5 (rank).** *There are at least αβ non-adjacent pairs in I_A × I_B that are not charged.* This finishes the proof, as αβ + |K_A|(b − 2) + |K_B|(α − 2) = ab − 2|K_A| − 2|K_B|.
Give every edge w x, w ∈ K_A ∪ L_A, x ∈ I_A, and every edge z y, z ∈ K_B ∪ L_B, y ∈ I_B, a weight λ, algebraically independent real numbers. Let 𝓗 be the space of real matrices H on I_A × I_B with

    Σ_{x ∈ N(w) ∩ I_A} λ_{wx} H(x,y) = 0  (w ∈ K_A ∪ L_A, y ∈ I_B),    Σ_{y ∈ N(z) ∩ I_B} λ_{zy} H(x,y) = 0  (z ∈ K_B ∪ L_B, x ∈ I_A).

It is the tensor product of two spaces, of dimensions |I_A| − ν(K_A ∪ L_A, I_A) ≥ α and ≥ β. So dim 𝓗 ≥ αβ. We show: if H ∈ 𝓗 vanishes on the non-adjacent pairs that are not charged, then H = 0. Then the restriction of 𝓗 to these pairs is injective, and there are at least αβ of them.

*H vanishes on the charged pairs.* Let x ∈ R be quiet and K_x = K_B ∩ N(x). For r ∈ K_x no vertex of N(r) ∩ I_B is adjacent to x, because x is quiet. So in the relation of r in the row x only the entries (x,f(r')) with f(r') ∈ N(r) that are charged can be different from 0, that is, r' ∈ K_x. These relations for r ∈ K_x are a square linear system for the numbers H(x,f(r')), r' ∈ K_x. Its determinant is a polynomial in the λ that contains the monomial Π λ_{r f(r)}, so it is not 0, and
the numbers are 0. So H vanishes at all non-adjacent pairs in rows of R. Now let y ∈ I_B be quiet and K_y = K_A ∩ N(y). For p ∈ K_y no vertex of N(p) ∩ I_A is adjacent to y. In the relation of p in the column y only the entries (f(p'),y), p' ∈ K_y, can be different from 0, and the same argument shows that they are 0.

*H vanishes on the adjacent pairs.* Let x ∈ I_A, y ∈ I_B be adjacent, and take φ_xy with l1 = 1, l2 = 2, q = 3 (l1 is adjacent to y, l2 to x, q to both). A' \ {x} has colours in {0,1,4} and B' \ {y} in {0,2,4}. Let w be a 1-witness of x and z a 2-witness of y. Then w is not adjacent to l1 and w ≠ l1, N(w) ∩ A' has colours in {0,4}; z is not adjacent to l2, z ≠ l2, N(z) ∩ B' has colours in {0,4}. Write A_c, B_c for the vertices of colour c in A', B'. A_0 \ {x} is
not adjacent to y, so |A_0| ≤ a, and |B_0| ≤ b. If B_4 is not empty, then |A_4| ≤ a − 1; if A_4 is not empty, then |B_4| ≤ b − 1.
 * If A_4 is empty, then |N(w) ∩ A'| ≤ a ≤ 2a − 1, so w ∈ K_A ∪ L_A. The vertices x' ≠ x of N(w) ∩ I_A have colour 0 and are not adjacent to y. So the relation of w in the column y is λ_{wx} H(x,y) = 0.
 * If B_4 is empty, use z in the same way.
 * Otherwise |N(w) ∩ A'| ≤ 2a − 1 and |N(z) ∩ B'| ≤ 2b − 1, so both have relations. For x' ∈ N(w) ∩ I_A, y' ∈ N(z) ∩ I_B let E(x',y') = [φ(x') = 0] − [φ(y') = 4]. It is 0 if the colours are (0,4) or (4,0). If they are equal, x'y' is non-adjacent or it is xy. So Σ λ_{wx'} λ_{zy'} E(x',y') H(x',y') = λ_{wx} λ_{zy} H(x,y). The sum is 0, because each of the two terms of E depends on one variable only. So H(x,y) = 0. ∎

## 4. Vertices adjacent to the whole triangle

Let q, l1, l2 be a triangle of F and Z ⊂ N_F(l1) ∩ N_F(l2) \ {q} a set of vertices that are not adjacent to q, and D ⊂ N_F(q) ∩ N_F(l1) ∩ N_F(l2), such that G[Z ∪ D] is bipartite. Let K, I, f, L(b), r(b), b_Z be defined for Z as in section 3, with q in place of l1. For d ∈ D let m(d) be the number of vertices of Z that are not adjacent to d.

**Theorem D.** Σ_{d ∈ D} (b_Z − m(d))⁺ ≤ |I|.

*Proof.* Let b = b_Z, U = {d ∈ D : m(d) < b}, L = L(b), and give weights λ to the edges between K ∪ L and I as in Step 5. For u ∈ U let E_u be the space of the functions h on I that are 0 outside N(u) and satisfy Σ_{z ∈ N(w) ∩ I} λ_{wz} h(z) = 0 for all w ∈ K ∪ L.

*dim E_u ≥ b − m(u).* If p ∈ K is adjacent to u, no vertex of N(p) ∩ I is adjacent to u, because G[Z ∪ D] is bipartite, so the relation of p is empty on N(u) ∩ I. Let s be the size of a largest matching between L ∪ (K \ N(u)) and I ∩ N(u). Together with the edges p f(p), p ∈ K ∩ N(u), it is a matching between K ∪ L and I. So s ≤ r(b) − |K ∩ N(u)| ≤ |K| + |I| − b − |K ∩ N(u)|, and
dim E_u = |I ∩ N(u)| − s ≥ b − |I \ N(u)| − |K \ N(u)| = b − m(u).

*If h_u ∈ E_u and Σ_{u ∈ U} h_u = 0, then all h_u are 0.* Let u ∈ U and z ∈ I ∩ N(u). If u is the only neighbour of z in U, then h_u(z) is the value of the sum at z, so it is 0. Otherwise take φ_uz with l1 = 1, l2 = 2, q = 3 (l1, l2 are adjacent to u and z, q is adjacent to u). Vertices of Z \ {z} have colours in {0,3,4}, vertices of U \ {u} have colours in {0,4}. z has a neighbour u' ≠ u in U, which has colour 4. Let w be a
3-witness of z. It is not adjacent to q, w ≠ q, and N(w) ∩ Z has colours in {0,4}. The vertices of Z \ {z} with colour 0 are not adjacent to u, those with colour 4 not to u'. So |N(w) ∩ Z| ≤ 1 + (b − 1) + (b − 1) = 2b − 1, and w ∈ K ∪ L. Let S_c be the set of vertices of N(w) ∩ I with colour c. At a vertex z' ∈ S_0 only the functions h_v with v = u, z' = z, or with v of colour 4, can be different from 0. So
0 = Σ_{z' ∈ S_0} λ_{wz'} Σ_v h_v(z') = λ_{wz} h_u(z) + Σ_{v of colour 4} Σ_{z' ∈ S_0} λ_{wz'} h_v(z'). If v has colour 4, then h_v is 0 on S_4, and the inner sum is the relation of w, which is 0. So h_u(z) = 0.

So Σ_{u ∈ U} dim E_u ≤ |I|. ∎

## 5. An inequality at a K4 with one arbitrary edge

**Theorem R.** Let a, b, x, y be a K4 in G with ab, ax, ay ∈ F, N = N_F(a), and u ∈ N \ {b,x,y}. In φ_au let b, x, y have the colours 1, 2, 3. Then N \ {u} has colours in {1,2,3}, and

    2(n − |N|) + (n − d(b)) + (n − d(x)) + (n − d(y)) ≥ 2n + #{z ∉ N : φ_au(z) ∈ {1,2,3}} − 20 .

Without the term #{…} this is `marked_cost` of [Con].

*Proof.* Put φ = φ_au. G[N] contains a triangle, so some colour different from 0 does not occur on N \ {u}, and it is 4. For a vertex z let S(z) be the set of its neighbours in {b,x,y}, and Λ(z) the set of the colours in {1,2,3} that b, x, y do not use on S(z), so |Λ(z)| = 3 − |S(z)|. Let N' = N \ {u,b,x,y}.
Choose z_1, z_2, … ∈ N' one after the other: z_m is a vertex of N' not chosen before such that exactly one colour of Λ(z_m) is different from all φ(z_l), l < m, z_l ∈ N(z_m). This colour is φ(z_m). Stop when no such vertex exists, and let D be the set of the chosen vertices. For z ∈ D we say that a colour c ∈ Λ(z) is *blocked* at z = z_m if c = φ(z_l) for some l < m with z_l ∈ N(z); for z ∉ D, if c = φ(z_l) for some
z_l ∈ D ∩ N(z). For each z ∉ {a,b,x,y} and each c blocked at z choose one such z_l and call it π(z,c).

*Every w ∈ D is a value of π.* Take φ_aw =: ψ, again with b, x, y = 1, 2, 3. As before, N \ {w} has colours in {1,2,3}. Change the colour of every vertex of D to its colour in φ. As G is not 5-colourable, some edge of G now has two ends of the same colour. It is not inside D, not outside D (w ∈ D), and not an edge from D to a, b, x, y. So it is an edge z z_l with z ∉ D ∪ {a,b,x,y}, z_l ∈ D, and c = ψ(z) = φ(z_l) ∈ {1,2,3}. We have c ∈ Λ(z), and c is blocked
at z. All z_i ∈ D ∩ N(z) with φ(z_i) = c have ψ(z_i) ≠ c. So z' = π(z,c) satisfies ψ(z') ≠ φ(z'). If z' ≠ w, then c' = ψ(z') is in {1,2,3}, in Λ(z'), and different from φ(z'). So c' is blocked at z' and all neighbours z_i of z' chosen before z' with φ(z_i) = c' have ψ(z_i) ≠ c'. So z'' = π(z',c') satisfies ψ(z'') ≠ φ(z''), and it was chosen before z'. Continue with z''. This stops, and it can only stop at w.

*Counting.* So |D| is at most the number of pairs (z,c) with c blocked at z. A vertex z ∈ D has |Λ(z)| − 1 = 2 − |S(z)| blocked colours. A vertex of N' \ D has at least two colours of Λ(z) that are not blocked (φ(z) is never blocked, and there is not exactly one), so at most 1 − |S(z)| blocked ones. A vertex z ∉ N, z ≠ a, has at most 3 − |S(z)| blocked colours, and at most 2 − |S(z)| if φ(z) ∈ {1,2,3}, because then φ(z) ∈ Λ(z) is not blocked.
For u there are at most 3. So 0 ≤ Σ_{z ∈ V} (1 − |S(z)|) + 2(n − |N|) − #{z ∉ N : φ(z) ∈ {1,2,3}} + 20, and Σ|S(z)| = d(b) + d(x) + d(y). ∎

We need three lower bounds for #{…}. For a vertex u let o(u) be the number of vertices outside N that are not adjacent to u.

**Corollary R1.** Suppose also bx, by ∈ F, and let Y be a set of vertices of N_F(b) adjacent to x and y and not adjacent to a, Y ∌ a. Then #{z ∉ N : φ_au(z) ∈ {1,2,3}} ≥ |Y| − o(u) − 3.

*Proof.* We may assume |Y| ≥ 3. For z ∈ Y take φ_bz with x, y, a = 1, 2, 3. G[N_F(b)] contains the triangle a, x, y, so the colour 4 does not occur on N_F(b) \ {z}, and Y \ {z} has colour 3. So Y is independent, and a 3-witness p(z) of z has no other neighbour in Y; it is not in Y, not adjacent to a, and different from a. The vertices p(z), z ∈ Y, are different. Now consider φ_au. If z ∈ Y is adjacent to u, then z has colour 4,
so p(z), which is not in N, has a colour in {1,2,3} or the colour 0. In the last case p(z) is not adjacent to u. So the number in question is at least |Y ∩ N(u)| minus the number of vertices outside N ∪ Y that are not adjacent to u, which is |Y| − o(u). ∎

**Corollary R2.** If G has m disjoint edges with both ends outside N ∪ {a}, then #{…} ≥ m − o(u). If the ends of these edges are all adjacent to u, then #{…} ≥ m.

*Proof.* Two adjacent vertices do not both have colour 4. If none of them has a colour in {1,2,3}, one has colour 0, and then it is not adjacent to u. ∎

## 6. Random vertices over a triangle of F

Let r1, r2, r3 be a triangle of F, and let {i,j,k} = {1,2,3} always. Let ε > 0 and e(G) − e(F) ≤ εn², δ = √ε. Call a vertex *clean* if it is in at most δn edges of G that are not in F; all but 2δn vertices are clean. From now on r1, r2, r3 are clean.

*Shores.* Let A_i be the set of the vertices ≠ r_i that are F-adjacent to r_j and r_k and not to r_i, and D the set of the vertices F-adjacent to all three. Let Â_i be the set A_i without the vertices that are adjacent to r_i in G, and D̂, Â_i are taken without one more vertex, so that G[Â_i ∪ D̂] is bipartite (Lemma 2 for the edge r_j r_k). So |A_i \ Â_i| ≤ δn + 3.
Section 3 applies to the pair Â_i, Â_j with q = r_k, l1 = r_i, l2 = r_j, and section 4 to Z = Â_i, D̂ with q = r_i. The sets K_i, I_i, the number b_i := b_{Â_i} and the set P_i of (P) depend only on Â_i and r_i. We fix them, with the map f_i of (P) and J_i = f_i(K_i), for every triangle, not depending on the order of r1, r2, r3.

*Types.* The type of a vertex v consists of the set α ⊂ {1,2,3} of the i for which v is F-adjacent to r_i, and a label. If α = {j,k}, the label is K, J or R: v ∈ K_i, v ∈ J_i, or neither. If |α| ≤ 1, it is the set of the i ∉ α with v ∈ P_i. If α = {1,2,3} there is no label. These are 9 + 8 + 12 + 1 = 30 types. We write v ∈ P_i only for |α| ≤ 1; this forgets at most δn + 3 vertices of P_i.
There are three more types, the *virtual* ones β_1, β_2, β_3. Every vertex has the mass 1/n; there is one virtual vertex of type β_i, with the mass (b_i − |K_i|)/n ≥ 0. Virtual vertices are not adjacent to anything. For a function W of three types s_1, s_2, s_3 and of three bits e_12, e_13, e_23, let ⟨W⟩ be the sum of W over all triples (v_1,v_2,v_3) of vertices, virtual ones included, weighted
with the product of the masses, where e_xy = 1 if v_x v_y is an F-edge. The total mass is at most 4.

We write [K_1] for "s is the type of a vertex of K_1", and so on; the index of the vertex is put in front, as in [1: K_1]. B_i means K_i or β_i, so the mass of B_i is b_i/n. n_i(s) = 1 if s is a real type with i ∉ α, and 0 otherwise. ρ(s) = 1 for real types, 0 for virtual ones.

**Lemma 3.** Let h ≥ 0 be any function of the indicated arguments, and h' any real function. The following W satisfy ⟨W⟩ ≥ −c(δ + 1/n), and (a), (b) satisfy |⟨W⟩| ≤ c(δ + 1/n), where c depends only on max|h|.

* (a) ([1: K_1] − [1: J_1]) h'(s_2,s_3,e_23).
* (b) ([1: β_1] − [1: R_1] + [1: P_1]) h'(s_2,s_3,e_23).
* (c) [2: P_1] (2[1: B_1] − [1: A_1] e_12) h(s_2,s_3,e_23).
* (d) ([1: A_1][2: A_2](1 − e_12) − [1: B_1][2: B_2]) h(s_3).
* (e) [2: D] ([1: A_1](1 − e_12) − [1: B_1]) h(s_2,s_3,e_23).
* (f) [1: D][2: 1 ∈ α] ( 2n_1(s_3) + n_2(s_3) + n_3(s_3) + ρ(s_3)(1 − e_13) − 2ρ(s_3) − [3: K_1] − [3: P_1] + n_1(s_3)(1 − e_23) ) h(s_2,e_12).
* (g) for {j,k} = {2,3} in both orders: ( ([1: K_1] + [1: J_1])(1 − e_12)ρ(s_2) − [1: K_1](2ρ(s_2) − 2n_j(s_2) − n_k(s_2) + [2: K_j] + [2: P_j, 1 ∈ α]) ) h(s_3).
* (h) for every type t: a square [1: t] y_{s_2,e_12} y_{s_3,e_13}, where y is any real vector.

*Proof.* (a) |K_1| = |J_1|. (b) The mass of β_1 is (b_1 − |K_1|)/n, and |P_1| = |I_1| − b_1 by (P), |I_1| = |J_1| + (number of the other vertices of I_1), |J_1| = |K_1|. (c) By (P) a vertex of P_1 has at most 2b_1 + 1 neighbours in Â_1. (d) Theorem F. (e) For a vertex d of D̂ let G(d) be the sum over v_3 of the masses times h; 0 ≤ G(d) ≤ 4 max h. The sum over v_1 gives (m(d) − b_1)G(d)/n², and
Theorem D bounds the sum over d from below by −4 max h · |I_1|/n². (f) Let d = v_1 ∈ D and u = v_2 ∈ N_F(r1). Apply Theorem R with a = r1 and {b,x,y} = {r2,r3,d}, and Corollary R2 with the edges p f_1(p), p ∈ K_1, and w g(w), w ∈ P_1, which are disjoint and have their ends outside N_F(r1). Non-adjacency in F is weaker than in G, so the degrees and o(u) may be taken in F.
(g) Let p ∈ K_1 and p' = f_1(p). Then r2, r3, p, p' is a K4 in G in which all edges except possibly pp' are F-edges. Apply Theorem R with a = r_j, {b,x,y} = {r_k,p,p'} and u = r1 ∈ N_F(r_j), and the second part of Corollary R2 with the edges z f_j(z), z ∈ K_j, and w g(w), w ∈ P_j adjacent to r1: all ends are outside N_F(r_j) and adjacent to r1. Then sum over p.
(h) For a fixed v_1 the sum is a square. ∎

*Matched pairs.* For p ∈ K_1 put p' = f_1(p). For a vertex v let σ(v) ⊂ {1,2,3,p,p'} be the set of its F-neighbours among r1, r2, r3, p, p'. For a function W' of two such sets σ_1, σ_2 and a bit e let ⟨W'⟩' be n^{-3} times the sum of W'(σ(u_1),σ(u_2),[u_1u_2 ∈ F]) over p ∈ K_1 and all vertices u_1, u_2.

**Lemma 4.** With h ≥ 0, for {a,b} = {2,3} in both orders, the following W' satisfy ⟨W'⟩' ≥ −c(δ + 1/n). Here c_a(σ) = 2[a ∉ σ] + [b ∉ σ] + [p ∉ σ] + [p' ∉ σ] − 2.

* (i) c_a(σ_2) h(σ_1).
* (j) [a ∈ σ_1] ( c_a(σ_2) − [b, p, p' ∈ σ_2, a ∉ σ_2] + [a ∉ σ_2](1 − e) ) h(σ_1).
* (k) a square y_{σ_1} y_{σ_2}.

If σ ⊃ {2,3,p,p'}, the set of the vertices v with σ(v) = σ has at most δn + 3 elements.

*Proof.* Theorem R for r_a, r_b, p, p' (with any u) gives (i), and with u = u_1 and Corollary R1 for Y = {v : b, p, p' ∈ σ(v), a ∉ σ(v)}, without the vertices that are adjacent to r_a in G, it gives (j). A vertex of Â_1 ∪ D̂ is not adjacent to both ends of the edge pp', because G[Â_1 ∪ D̂] is bipartite. ∎

In the same way, F has only few configurations with an edge between two vertices of J_i ∪ R_i, or between two vertices of D: Â_i \ K_i and D̂ are independent (the second if |D| ≥ 3, by Lemma 2; if |D| ≤ 2 two vertices of D have a mass product of at most 4/n²).

## 7. The finite inequalities

Let N = 7 for Theorem 1 and N = 6 for Theorem 2. A *base function* T_0(u) of a sequence u = (u_0,…,u_{N−1}) of vertices is a sum of terms of the following kinds, with g ≥ 0.

* **Squares.** For s ∈ {1,3,5} (N = 7) or s ∈ {0,2,4} (N = 6), a graph on the roots u_0,…,u_{s−1} and a positive semidefinite matrix Z = RᵀR/D²: the entry of Z at the types of the next (N−s)/2 and of the last (N−s)/2 vertices over the roots.
* **Chain** (Theorem 1 only). If u_0,…,u_3 is a K4 and u_4 is not adjacent to m of these four vertices: g·(7m + 4[m = 4] − 12), where g depends on the graph on u_0,…,u_{N−1} without the pairs at u_4.

The certificate also contains real functions μ(α_1,α_2,α_3,e_12,e_13,e_23) and κ_K, κ_J of (α_2,e_12,α_3,e_13,e_23). Let W be a sum of terms (a) to (h), and W' a sum of terms (i) to (k). Put

    W*(s,e) = W(s,e) + μ(α(s_1),α(s_2),α(s_3),e) + [1: K_1] κ_K(α(s_2),e_12,α(s_3),e_13,e_23) + [1: J_1] κ_J(α(s_2),e_12,α(s_3),e_13,e_23)

(μ only if s_1, s_2, s_3 are real, κ only if s_2, s_3 are real), and

    W'*(σ_1,σ_2,e) = W'(σ_1,σ_2,e) − κ_K(σ_1 ∩ {1,2,3},[p ∈ σ_1],σ_2 ∩ {1,2,3},[p ∈ σ_2],e) − κ_J(σ_1 ∩ {1,2,3},[p' ∈ σ_1],σ_2 ∩ {1,2,3},[p' ∈ σ_2],e).

*Blocked edges.* Let H be a graph. Call an edge ab of H *blocked* if H has no proper colouring with the colours 0,…,4 in which no vertex of N_H(a) ∪ N_H(b) has the colour 0. Equivalently, H together with a new vertex joined to N_H(a) ∪ N_H(b) is not 5-colourable. (Note that a and b are in this set.)
Every edge of a K5 in H is blocked. For N = 6 the graphs with a blocked edge are the 6 graphs that contain K5. For N = 7 they are the 58 graphs that contain K5, and K2 ∨ C5, the join of an edge ab with a 5-cycle: there N(a) ∪ N(b) is the whole vertex set and the graph is not 4-colourable. This list is found by both programs. By hand: let ab be an edge of a graph H with at most 7 vertices and without K5. If some w is not in N(a) ∪ N(b), give w the colour 0; the other at most 6 vertices contain no K5, so they are 4-colourable, and ab is not blocked. If N(a) ∪ N(b) = V(H) and ab is blocked, then H is not 4-colourable. The only 5-critical graphs with at most 7 vertices are K5 and K2 ∨ C5, so H contains K2 ∨ C5 and has 7 vertices. It has no further edge, because a chord of the 5-cycle would give a K5.

**Theorem 5** (computation). Let λ = 0.2988 for `cert_chain.json` (N = 7) and λ = 0.3016 for `cert_plain.json` (N = 6), which has no chain terms.
* (F1) For each graph H with N vertices and no blocked edge (985 graphs for N = 7, 150 for N = 6): e(H)/(N(N−1)) plus the average over the N! orders u of H of T_0(u) − [u_0u_1u_2 is a triangle] μ(α(u_3),α(u_4),α(u_5),e) is at most λ. Here α(v) is the set of the i with v adjacent to u_{i−1}, and e are the three adjacencies between u_3, u_4, u_5.
* (F2) For each configuration (s_1,s_2,s_3;e) without an edge at a virtual vertex, between two vertices of J_i ∪ R_i, or between two vertices of D, and such that the triangle and the real vertices do not contain a K5: the sum of W* over the 36 configurations obtained by permuting {1,2,3} in the types and by permuting the three vertices is at most 0.
* (F3) For each (σ_1,σ_2,e) with σ_1, σ_2 not containing {2,3,p,p'}: the sum of W'* over the 4 configurations obtained by exchanging 2 and 3 and by exchanging the two vertices is at most 0.

*Proof.* The two programs in `check/` verify this with integers, together with the signs of the weights. The largest left side of (F1) is 0.298799 and 0.301557, rounded up. ∎

The restriction in (F1) is necessary: for H = K2 ∨ C5 the left side is 0.5497… for the certificate with N = 7. The next lemma shows that such graphs do not matter in the limit.

**Lemma 6.** Let H be a graph with N vertices and a blocked edge ab. For every γ > 0 there is n_1 such that a 6-critical graph G with n ≥ n_1 vertices has fewer than γn^N injective maps V(H) → V(G) that send edges of H to edges of G.

*Proof.* Let H⁺ be the graph obtained from H by replacing a by two vertices a, a' and b by two vertices b, b', where a, a' are both joined to N_H(a) \ {b}, b, b' are both joined to N_H(b) \ {a}, and all four pairs between {a,a'} and {b,b'} are edges. Suppose that G has at least γn^N such maps. For fixed images of the
other N − 1 vertices let d be the number of images of a. By Cauchy–Schwarz the sum of d² is at least γ²n^{N+1}, so there are at least γ²n^{N+1} maps of the graph in which only a is doubled, if a and a' may have the same image. The same step for b gives at least γ⁴n^{N+2} edge-preserving maps of H⁺ in which only a = a' or b = b' is allowed as a coincidence.
At most 2n^{N+1} of them have such a coincidence. So for large n there is an injective one, and we regard H⁺ as a subgraph of G.

The edge ab of H⁺ is an edge of G. In φ_ab the vertices a and b have the colour 0. Let H' be the copy of H in H⁺ that uses a', b' in place of a, b. It does not contain the edge ab, so φ_ab is a proper colouring of H'. The set N_{H'}(a') ∪ N_{H'}(b') consists of a', b' and of the vertices of (N_H(a) ∪ N_H(b)) \ {a,b}.
The vertex a' is adjacent to b, b' is adjacent to a, and each of the other vertices is adjacent to a or to b, always by an edge different from ab. So none of them has the colour 0. This contradicts that the edge a'b' of H' ≅ H is blocked. ∎

**Proof of Theorems 1 and 2.** Let G be 6-critical with n vertices, ε > 0, n large, F from Lemma 1. Let u = (u_0,…,u_{N−1}) be independent random vertices. We write o(1) for quantities with absolute value at most c√ε for n > n_0(ε), where c does not depend on ε. Two vertices are equal with probability O(1/n).
*The inequality (F1) in the limit.* Let H_u be the graph on {0,…,N−1} in which i, j are adjacent if u_iu_j ∈ F. The edges of F are edges of G. So by Lemma 6, used for the finitely many graphs with N vertices and a blocked edge, H_u has a blocked edge with probability at most O(1/n) + γ' for every γ' > 0 and n large, that is o(1). By Lemma 6 for H = K5 (N = 5), G has o(n⁵) copies of K5.
The distribution of u does not change if the u_i are permuted, so for a function T of u that depends only on H_u, E T(u) = E [average of T over the N! orders of H_u]. Also E e(H_u) = N(N−1)e(F)/n². All functions here have absolute values bounded by a constant that depends only on the certificate. So we may use (F1) for H_u if H_u has no blocked edge, and the other u contribute o(1). This gives

    e(F)/n² ≤ λ − E T_0(u) + E [u_0u_1u_2 is a triangle of F] ⟨μ⟩ + o(1) ,

where ⟨μ⟩ refers to the triangle r1, r2, r3 = u_0, u_1, u_2 and to the three independent real vertices u_3, u_4, u_5.

*E T_0 ≥ −o(1).* For the squares fix the roots. For the chain terms let F' be the spanning subgraph of [Con, `coupledApproximation`], again with e(G) − e(F') ≤ εn². By [Con, `chain_four_cost`],
12n ≤ 7 Σ_i (n − d_{F'}(v_i)) + 4 #{v not adjacent in F' to any v_i} + 48 for every K4 v_1,…,v_4 of F'. The expectations for F' and for F differ by O(ε).

*E [triangle] ⟨μ⟩ ≤ o(1).* The probability of a triangle with a vertex that is not clean is O(δ), so we may restrict to clean ones. All six orders of a triangle have the same probability and use the same sets K_i, J_i, P_i, and ⟨·⟩ does not change if the three vertices are permuted. So (F2) gives E [triangle] ⟨W*⟩ ≤ o(1); the configurations that are not admissible in (F2) have
together the mass o(1), by Lemma 2, the remark after Lemma 4, and the number of copies of K5. By Lemma 3, ⟨W⟩ ≥ −o(1). The two terms with κ in ⟨W*⟩ are, up to O(δ), the sums over p ∈ K_1 and over p' ∈ J_1, and f_1 is a bijection between these sets. So their sum is ⟨κ_K(…) + κ_J(…)⟩' with the arguments of W'*. By (F3) and Lemma 4 its expectation over the
triangles is at least E [triangle] ⟨W'⟩' − o(1) ≥ −o(1). So E [triangle] ⟨μ⟩ ≤ o(1).

Hence e(G)/n² ≤ e(F)/n² + ε ≤ λ + o(1), and ε is arbitrary. ∎

## 8. Checks, limits

* `check/verify_plain.py` (standard library only) and `check/verify_arrays.py` (numpy, networkx) check (F1), (F2), (F3) and the signs. They share no code. The first evaluates every configuration one by one and runs over all labelled graphs, the second works with arrays over all configurations and all orders of one graph of each class. They give the same maxima.
* In (F1) both programs leave out the graphs with a blocked edge. `verify_arrays.py` checks that these are the graphs with K5 and, for N = 7, K2 ∨ C5; `verify_plain.py` prints them (the number of graphs with K5 and the degree sequences of the others). With the option `--only-k5` only the graphs with K5 are left out; then (F1) fails, as it must.
* `check/controls.py`: the option just named, lower targets, missing inequalities, a negative weight, a repeated key, changed signs and exchanged types are refused, each for the expected reason.
* `check/test_lemmas.py` tests Theorems F, D, R and Corollaries R1, R2 on small 6-critical graphs (joins of odd cycles, joins of K2 with Toft's 4-critical graphs, random critical graphs), with controls in which a false variant is refuted. For Theorem F these graphs are small and the inequality is seldom close to equality, so this test is weak. It is not part of the proof.
* The certificates come from a numerical semidefinite programme and were rounded. Nothing in the proof depends on how they were found.
* The bound comes from the triangle removal theorem and a limit, so there is no useful n from which it holds.
* These inequalities cannot prove 1/4: the optimum of the programme is about the value stated. We have not proved that, it is numerical.

## 9. What is not ours

* [Con]: narrow approximation (Lemma 1, stated and proved there in Lean; our proof is shorter), the use of a minimum vertex cover of a shore and of its matched pairs, `pair_cost` (Theorem F with all non-neighbours of l1 counted instead of the low ones), `marked_cost` (Theorem R without the last term), `chain_four_cost`, `cover_product` and `additive_cover` (the product bound with all non-neighbours, and the charging of quiet vertices to matched pairs), and `touch_lower` (a bound for the missing pairs between Z and D).
* The triangle-removal argument with maximal matchings in an auxiliary graph (proof of Lemma 1): reader submission erdosproblemaday.com/submission/9b435q, before [Con].
* Witness rows of small degree are used by C. Davis (branch `research`, THRESHOLD.md, 11 December) when o(t²) pairs are missing between parts of size t.
* The rank method (matrices with zero sums that are determined by the missing pairs) goes back to C. Davis (github.com/1337isnot1337/solved-conjectures) and [83xm7j].
* Averaging sums of squares over small subgraphs for this problem: for k = 6 reader submission erdosproblemaday.com/submission/j5vwu9, then j5d2sa and [83xm7j], and [P917] = github.com/palmentropyc/erdos-917.
* New, as far as we know: the restriction to low witnesses with the trimming in Theorem F, Theorem D, the last term in Theorem R with Corollaries R1 and R2, and the programme with labels over a triangle.
