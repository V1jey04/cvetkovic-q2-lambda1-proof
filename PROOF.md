# Resolution of the Cvetković–Rowlinson–Simić (2007) Conjecture on $q_2(G) - \lambda_1(G)$

## Abstract

We completely prove the upper-bound conjecture posed by Dragoš Cvetković, Peter Rowlinson, and Slobodan K. Simić (*Publ. Inst. Math. (Beograd)* 81(95), 2007, pp. 11–27; also cataloged in the AutoGraphiX conjecture lists of Aouchiche and Hansen): for every simple connected graph $G$ of order $n \ge 9$, let $q_2(G)$ denote the second largest eigenvalue of the signless Laplacian $Q(G) = D(G) + A(G)$, and let $\lambda_1(G)$ denote the spectral radius (index) of the adjacency matrix $A(G)$. Then
$$q_2(G) - \lambda_1(G) \le n - 2 - \sqrt{2n - 4},$$
with equality if and only if $G \cong K_{2, n-2}$.

Together with K. C. Das's proof of the lower bound $1 - \sqrt{n - 1} \le q_2(G) - \lambda_1(G)$ (*Linear Algebra Appl.* 435, 2011), this completely resolves the Cvetković–Rowlinson–Simić conjecture for all connected graphs of order $n \ge 9$.

Our proof combines four new and classical spectral-graph-theoretic mechanisms:
1. **Complement-Signless-Laplacian Duality (Case 1, $\lambda_1(G) \ge \sqrt{2n - 4}$)**, yielding $q_2(G) \le n - 2$ and a complete structural exhaustion showing equality occurs if and only if $G \cong K_{2, n-2}$ for all $n \ge 9$.
2. **Vertex-Deletion Interlacing (Subcase 2a, $d_2(G) \le n - 2 - \sqrt{2n - 4}$)**, giving an immediate three-line proof.
3. **A Closed-Form Asymptotic Proof for ALL $n \ge 100$ (to $\infty$)**, combining a two-dimensional Krylov lower bound on $\lambda_1(G)$, an exact cancellation identity derived from Hofmeister's inequality ($n R^2 - 2(R^2/2 - R)^2 = 2 R^3$), and an orthogonal-projection $2 \times 2$ block bound on $Q(G)$. Every algebraic step is machine-checked in Lean 4 ([CvetkovicConjecture.lean](CvetkovicConjecture.lean)) with zero `sorry`s and zero external dependencies.
4. **A Certified Finite-Range Verification for $9 \le n \le 99$** ([verify_finite_exact.cpp](verify_finite_exact.cpp)), introducing the **Factor-of-4 Clique-Cut Theorem**, rational-angle $(\cos\theta\, e_1 + \sin\theta\, e_2)^\perp$ $3\times 3$ block projection, closed-form Schur–Horn convex-corner $\mathrm{tr}(Q^2)$ bounds, Lagrange-dual water-filling bounds on $\|Ad\|_2/\|d\|_2$ and $\|Qd\|_2/\|d\|_2$, and exact `__int128` Bareiss integer certificates for the 16 surviving degree sequences (42,796 realizations) at $n = 9$.

---

## 1. Historical Context and Main Theorem

For a simple graph $G = (V, E)$ on $n = |V|$ vertices and $m = |E|$ edges, let $A(G)$ be its adjacency matrix with eigenvalues $\lambda_1(G) \ge \lambda_2(G) \ge \dots \ge \lambda_n(G)$, and let $Q(G) = D(G) + A(G)$ be its signless Laplacian matrix (where $D(G) = \mathrm{diag}(d_1, \dots, d_n)$ is the degree matrix, ordered $d_1 \ge d_2 \ge \dots \ge d_n$) with eigenvalues $q_1(G) \ge q_2(G) \ge \dots \ge q_n(G) \ge 0$.

In their foundational 2007 paper on signless Laplacian spectra, Cvetković, Rowlinson, and Simić proposed bounding the spectral difference $q_2(G) - \lambda_1(G)$ over all connected graphs of order $n$:

> **Conjecture (Cvetković–Rowlinson–Simić, 2007).** For every connected simple graph $G$ of order $n \ge 9$,
> $$1 - \sqrt{n - 1} \le q_2(G) - \lambda_1(G) \le n - 2 - \sqrt{2n - 4}.$$

- The **lower bound** (with equality iff $G \cong K_{1, n-1}$) was settled by K. C. Das (*Linear Algebra Appl.* 435, 2011, 1465–1474).
- For $n \le 8$, the upper bound fails: for example, at $n = 8$, two copies of $K_4$ joined by a single bridge achieve $q_2 = 6$, $\lambda_1 = \frac{3 + \sqrt{13}}{2} \approx 3.3028$, giving $q_2 - \lambda_1 \approx 2.6972 > 2.5359 \approx 6 - \sqrt{12}$.
- Partial results for restricted classes of graphs (e.g., bipartite graphs, graphs with bounded $\Delta$ or special structure) were proved by E. Azjargal, D. Adiyanyam, and B. Horoldagva (*Discrete Math. Lett.* 4, 2020, pp. 23–26). The general upper bound for all connected graphs of order $n \ge 9$ remained open.

**Main Theorem.** *For every simple connected graph $G$ of order $n \ge 9$,*
$$q_2(G) - \lambda_1(G) \le n - 2 - \sqrt{2n - 4},$$
*with equality if and only if $G \cong K_{2, n-2}$.*

---

## 2. Preliminaries and Universal Spectral Lemmas

Throughout, $G$ is a connected simple graph of order $n \ge 9$ with degree sequence $d_1 \ge d_2 \ge \dots \ge d_n \ge 1$, $m = |E(G)|$, $S_2 = \sum_{i=1}^n d_i^2$, $L := \lambda_1(G)$, and $R := \sqrt{2n - 4}$ (so $n - 2 = R^2 / 2$ and the conjectured upper bound is $T(n) := n - 2 - R = \frac{R^2}{2} - R$).

### Lemma 2.1 (Complement Identity and Universal Upper Bound $q_2(G) \le n - 2$)
*For every simple graph $G$ of order $n$,*
$$Q(G) + Q(\overline{G}) = (n - 2) I_n + J_n,$$
*where $J_n = \mathbf{1}\mathbf{1}^T$. Consequently, $q_2(G) \le n - 2$.*

**Proof.** For $i = j$, $Q(G)_{ii} + Q(\overline{G})_{ii} = d_i + (n - 1 - d_i) = n - 1 = (n - 2) + 1$. For $i \ne j$, $Q(G)_{ij} + Q(\overline{G})_{ij} = A_{ij} + (1 - A_{ij}) = 1$. Next, for any $v \in \mathbb{R}^n$,
$$v^T Q(\overline{G}) v = \sum_{ij \in E(\overline{G})} (v_i + v_j)^2 \ge 0,$$
so $Q(\overline{G}) \succeq 0$. Restricting to the $(n - 1)$-dimensional subspace $\mathbf{1}^\perp = \{v \in \mathbb{R}^n : \mathbf{1}^T v = 0\}$ gives $v^T J_n v = 0$ and thus $v^T Q(G) v = (n - 2)\|v\|_2^2 - v^T Q(\overline{G}) v \le (n - 2)\|v\|_2^2$. By the Courant–Fischer min-max theorem,
$$q_2(G) = \min_{\dim W = n - 1} \max_{\substack{v \in W \\ \|v\|_2 = 1}} v^T Q(G) v \le \max_{\substack{v \in \mathbf{1}^\perp \\ \|v\|_2 = 1}} v^T Q(G) v \le n - 2. \qquad \square$$

*(Machine-checked in Lean 4 as `complement_identity`, `quadForm_Q_nonneg`, and `quadForm_Q_le_n_minus_2`.)*

### Lemma 2.2 (Rayleigh–Quotient Block Bounds and Interlacing)
1. **Cauchy Interlacing / Subspace Projection:** For any unit vector $u \in \mathbb{R}^n$, $q_2(G) \le \lambda_{\max}(Q(G)|_{u^\perp})$.
2. **Quotient Matrix Lower Bounds:** For any partition $V = V_1 \sqcup \dots \sqcup V_k$ into nonempty blocks, let $M_A$ and $M_Q$ be the symmetric $k \times k$ compressions of $A(G)$ and $Q(G)$ onto the orthonormal basis $\{\mathbf{1}_{V_r} / \sqrt{|V_r|}\}_{r=1}^k$. Then $\lambda_1(G) \ge \lambda_{\max}(M_A)$ and $q_1(G) \ge \lambda_{\max}(M_Q)$.
3. **2×2 Block Upper Bound:** If a symmetric matrix has block form $M = \begin{pmatrix} \alpha & w^T \\ w & B \end{pmatrix}$ with $B \preceq \rho I$ and $\|w\|_2 \le \omega$, then
   $$\lambda_{\max}(M) \le \frac{\alpha + \rho + \sqrt{(\alpha - \rho)^2 + 4\omega^2}}{2}.$$
   Moreover, if $\alpha > \rho$, then
   $$\lambda_{\max}(M) \le \alpha + \frac{2\omega^2}{\alpha - \rho + \sqrt{(\alpha - \rho)^2 + 4\omega^2}} \le \alpha + \frac{\omega^2}{\alpha - \rho}.$$
   *(Machine-checked in Lean 4 as `block_proj_2x2`.)*
4. **Hofmeister's Inequality:** $S_2 = \sum_{i=1}^n d_i^2 = \|A(G)\mathbf{1}\|_2^2 \le \lambda_1(G)^2 \|\mathbf{1}\|_2^2 = n L^2$, and $2m = \mathbf{1}^T A(G) \mathbf{1} \le n L$.
5. **Trace Variance Bound:** For any $s \times s$ symmetric positive semidefinite matrix $M$ with $s \ge 2$, $\mathrm{tr}(M) = T_1$, and $\mathrm{tr}(M^2) \le T_2$, Cauchy–Schwarz on the eigenvalues gives
   $$\lambda_{\max}(M) \le \frac{T_1}{s} + \sqrt{\frac{s - 1}{s}\left(T_2 - \frac{T_1^2}{s}\right)}.$$
6. **3-Line Perron–Frobenius Neighbor-Degree Bound:** Let $H_0$ be a simple graph on $s_0$ vertices with $m_0$ edges and maximum degree $\le D_{\max}$. For any vertex $u$ of degree $h = d_{H_0}(u) \ge 1$, every edge $e \in E(H_0)$ contributes $|e \cap N_{H_0}(u)| \in \{0, 1, 2\}$ to $\sum_{v \sim u} d_{H_0}(v)$. The $h$ edges incident to $u$ contribute $1$ each, and at most $\min\big(\binom{h}{2}, m_0 - h\big)$ edges have both endpoints inside $N_{H_0}(u)$ (contributing $2$). Hence
   $$\sum_{v \sim u} d_{H_0}(v) \le \min\!\left(h d_{\mathrm{cap}},\ m_0 + \min\!\left(\binom{h}{2},\, m_0 - h\right)\right), \qquad d_{\mathrm{cap}} = \min(s_0 - 1, D_{\max}, m_0).$$
   Applying Perron–Frobenius to $D_{H_0}^{-1} Q(H_0) D_{H_0}$ and $A(H_0)^2$ immediately gives
   $$q_1(H_0) \le \max_{1 \le h \le d_{\mathrm{cap}}}\left(h + \frac{\min\big(h d_{\mathrm{cap}},\, m_0 + \min(\binom{h}{2}, m_0 - h)\big)}{h}\right), \qquad \lambda_1(H_0) \le \sqrt{\max_{1 \le h \le d_{\mathrm{cap}}} \min\!\left(h d_{\mathrm{cap}},\, m_0 + \min\!\left(\binom{h}{2}, m_0 - h\right)\right)}.$$
   The same argument with weight vector $w_u = d_G(u) + \beta$ ($\beta \ge 0$) bounds $\lambda_{\max}(Q_S)$ for any principal submatrix $Q_S = \mathrm{diag}(d_G(u))_{u \in S} + A(G[S])$.

### Lemma 2.3 (The Factor-of-4 Clique-Cut Theorem)
*Let $G$ be a connected simple graph with $q_2 = q_2(G)$ and $L = \lambda_1(G)$, and set $\Delta := q_2 - L$. Let $v$ be a unit eigenvector of $Q(G)$ for $q_2$, with nonempty sign sets $P = \{i : v_i > 0\}$ and $N = \{j : v_j < 0\}$, normalized halves $x = v_P / \|v_P\|_2$ and $y = -v_N / \|v_N\|_2$, weighted degrees $D(P) = \sum_{i \in P} d_i x_i^2$, $D(N) = \sum_{j \in N} d_j y_j^2$, and cut coupling $c_{PN} = x^T A_{PN} y \ge 0$. Then:*
1. $D(P) - \Delta \ge 0$, $D(N) - \Delta \ge 0$, and
   $$(D(P) - \Delta)(D(N) - \Delta) \ge 4 c_{PN}^2.$$
2. *In particular, if $d_0 \in \mathbb{R}$ is any threshold such that $K = \{i \in V : d_i > d_0\}$ is a clique (or more generally, every vertex in $K \cap P$ is adjacent to every vertex in $K \cap N$), then*
   $$q_2(G) - \lambda_1(G) \le \max\!\left(d_0,\ \frac{d_1 + d_2 - \sqrt{(d_1 - d_2)^2 + 16}}{2}\right).$$

**Proof.** Since $G$ is connected, $Q(G)$ is irreducible and nonnegative, so its Perron eigenvector is strictly positive; hence $v \perp v^{(1)}$ forces both $P$ and $N$ to be nonempty. Setting $\alpha = \|v_P\|_2 > 0$, $\beta = \|v_N\|_2 > 0$, and $t = \beta / \alpha > 0$, the eigenvalue equation $Q(G)v = q_2 v$ restricted to $P$ and $N$ and dotted with $x$ and $y$ yields
$$q_2 = D(P) + a_{11}(P) - t c_{PN}, \qquad q_2 = D(N) + a_{11}(N) - \frac{1}{t} c_{PN},$$
where $a_{11}(P) = x^T A_{PP} x$ and $a_{11}(N) = y^T A_{NN} y$. Extending $x$ and $y$ by zeros to orthonormal vectors in $\mathbb{R}^n$, the $2 \times 2$ compression $\begin{pmatrix} a_{11}(P) & c_{PN} \\ c_{PN} & a_{11}(N) \end{pmatrix}$ of $A(G)$ has largest eigenvalue $\le L$, so $u := L - a_{11}(P) \ge 0$, $w := L - a_{11}(N) \ge 0$, and $uw \ge c_{PN}^2$. Thus $D(P) - \Delta = u + t c_{PN} \ge 0$, $D(N) - \Delta = w + \frac{1}{t} c_{PN} \ge 0$, and by AM–GM:
$$(D(P) - \Delta)(D(N) - \Delta) = uw + c_{PN}^2 + c_{PN}\!\left(\frac{u}{t} + t w\right) \ge c_{PN}^2 + c_{PN}^2 + 2 c_{PN}\sqrt{uw} \ge 4 c_{PN}^2.$$
For part (2), if $K \cap P = \emptyset$ then $\Delta \le D(P) \le d_0$, and similarly if $K \cap N = \emptyset$. Otherwise let $p_K = \sum_{i \in K \cap P} x_i^2 \in (0, 1]$, $q_K = \sum_{j \in K \cap N} y_j^2 \in (0, 1]$, $D_P = \max_{i \in K \cap P} d_i$, and $D_N = \max_{j \in K \cap N} d_j$. Because every pair in $(K \cap P) \times (K \cap N)$ is an edge and $x_i, y_j > 0$,
$$c_{PN} \ge \left(\sum_{i \in K \cap P} x_i\right)\!\left(\sum_{j \in K \cap N} y_j\right) \ge \sqrt{p_K q_K}.$$
Also $D(P) \le d_0 + (D_P - d_0) p_K$ and $D(N) \le d_0 + (D_N - d_0) q_K$. If $\Delta > d_0$, let $z = \Delta - d_0 > 0$. Then $0 \le (D_P - d_0) p_K - z$, $0 \le (D_N - d_0) q_K - z$, and
$$4 p_K q_K \le \big((D_P - d_0) p_K - z\big)\big((D_N - d_0) q_K - z\big).$$
Dividing by $p_K q_K > 0$ and using $z / p_K \ge z$, $z / q_K \ge z$ gives $4 \le (D_P - \Delta)(D_N - \Delta) \le (d_1 - \Delta)(d_2 - \Delta)$ with $\Delta < \min(d_1, d_2)$, yielding $\Delta \le \frac{d_1 + d_2 - \sqrt{(d_1 - d_2)^2 + 16}}{2}$. $\square$

*(Algebraic core machine-checked in Lean 4 as `factor_of_four_core` and `factor_of_four_clique_cut`.)*

---

## 3. Case 1 ($\lambda_1(G) \ge \sqrt{2n - 4}$) and Complete Equality Characterization

**Theorem 3.1.** *If $G$ is a connected graph of order $n \ge 9$ with $\lambda_1(G) \ge \sqrt{2n - 4}$, then*
$$q_2(G) - \lambda_1(G) \le n - 2 - \sqrt{2n - 4},$$
*with equality if and only if $G \cong K_{2, n-2}$.*

**Proof.** By Lemma 2.1, $q_2(G) \le n - 2$. Hence $q_2(G) - \lambda_1(G) \le n - 2 - \sqrt{2n - 4}$ immediately.

For **equality**, we must have BOTH $q_2(G) = n - 2$ and $\lambda_1(G) = \sqrt{2n - 4}$.
By Lemma 2.1, $q_2(G) = n - 2$ implies there exists a nonzero vector $v \perp \mathbf{1}$ with $v^T Q(\overline{G}) v = \sum_{ij \in E(\overline{G})} (v_i + v_j)^2 = 0$. Thus $v_i = -v_j$ along every edge $ij \in E(\overline{G})$. On every connected component $C$ of $\overline{G}$:
- If $C$ is non-bipartite (contains an odd cycle), $v \equiv 0$ on $C$.
- If $C$ is bipartite with bipartition $(A, B)$, then $v_i = +\alpha$ on $A$ and $v_j = -\alpha$ on $B$ for some $\alpha \in \mathbb{R}$.

Since $v \ne 0$, $\overline{G}$ has at least one bipartite component $C = (A, B)$ with $|A| = a \ge |B| = b \ge 0$ and $a \ge 1$. Let $r = n - a - b \ge 0$ be the number of vertices outside $C$. Because no edge of $\overline{G}$ connects $C$ to $V \setminus C$, and no edge of $\overline{G}$ lies inside $A$ or inside $B$, the original graph $G$ contains
$$G_0 := (K_a \cup K_b) \vee \overline{K_r}$$
as a spanning subgraph. By Perron–Frobenius monotonicity for connected graphs, $\lambda_1(G) \ge \lambda_1(G_0)$, with strict inequality if $G \ne G_0$ and $G_0$ is connected. We exhaust all $(a, b, r)$ with $a + b + r = n \ge 9$:

1. **$r = 0$ ($a + b = n$):** Since $v \perp \mathbf{1}$, $a \alpha - b \alpha = 0$ with $\alpha \ne 0$, forcing $a = b = n / 2$ (so $n = 2k \ge 10$, $k \ge 5$). Here $G_0 = K_k \cup K_k$. Since $G$ is connected, $G$ properly contains $K_k \cup K_k$ (at least one bridge edge), so $\lambda_1(G) > \lambda_1(K_k) = k - 1 \ge \sqrt{4k - 4} = \sqrt{2n - 4}$ (as $(k - 1)^2 - (4k - 4) = (k - 5)(k - 1) \ge 0$; verified in Lean 4 as `case1_eq_r0`).
2. **$r \ge 1$ and $b = 0$:** Here $C = \{x\}$ is an isolated vertex of $\overline{G}$ (so $x$ is universal in $G$). Since $v \perp \mathbf{1}$ and $v_x = \alpha \ne 0$, $\overline{G}$ must have another bipartite component $C' = (A', B')$ with $v \ne 0$ on $C'$.
   - If $C'$ is also an isolated vertex $\{y\}$ of $\overline{G}$, then $G \supseteq K_2 \vee \overline{K_{n-2}}$, which has $\lambda_1(K_2 \vee \overline{K_{n-2}}) = \frac{1 + \sqrt{8n - 15}}{2} > \sqrt{2n - 4}$ for all $n \ge 3$ (verified in Lean 4 as `case1_eq_K2_join`).
   - Otherwise $C'$ has $|A'| + |B'| \ge 2$ and $r' = n - |A'| - |B'| \ge 1$ (since $x \notin C'$), which falls into Cases 3–6 below.
3. **$r = 1$ ($a + b = n - 1 \ge 8$, $b \ge 1$):** Here $a \ge \lceil(n - 1)/2\rceil$, so $2a \ge n - 1$. Since $G \supseteq K_a \vee K_1 = K_{a + 1}$, we have $\lambda_1(G) \ge a > \sqrt{2n - 4}$ because $4a^2 - 4(2n - 4) \ge (n - 1)^2 - 4(2n - 4) = (n - 5)^2 - 8 \ge 8 > 0$ for all $n \ge 9$ (verified in Lean 4 as `case1_eq_r1`).
4. **$r = 2$ ($a + b = n - 2 \ge 7$, $b \ge 1$):** Here $a \ge \lceil 7/2 \rceil = 4 \ge 2$, so $K_a$ has at least one edge. Thus $G$ properly contains the connected graph $K_{2, n-2}$ (adding all edges of $K_a$), so by strict Perron–Frobenius monotonicity $\lambda_1(G) > \lambda_1(K_{2, n-2}) = \sqrt{2n - 4}$.
5. **$r \ge 3$ and $a + b \ge 3$:** Then $G \supseteq K_{a+b, r}$, so $\lambda_1(G)^2 \ge (a + b)r = 3(n - 3) + (a + b - 3)(r - 3) \ge 3n - 9 > 2n - 4$ for all $n \ge 6$ (verified in Lean 4 as `case1_eq_r_ge_3`).
6. **$r \ge 3$ and $a + b = 2$ ($a = b = 1$, $r = n - 2$):** Then $G_0 = (K_1 \cup K_1) \vee \overline{K_{n-2}} = K_{2, n-2}$ is connected with $\lambda_1(K_{2, n-2}) = \sqrt{2n - 4}$ and $q_2(K_{2, n-2}) = n - 2$. Any additional edge strictly increases $\lambda_1(G)$ above $\sqrt{2n - 4}$. Hence equality holds if and only if $G \cong K_{2, n-2}$. $\square$

---

## 4. Case 2 ($\lambda_1(G) < \sqrt{2n - 4}$): Setup and Subcase 2a

From now on, assume $L = \lambda_1(G) < R = \sqrt{2n - 4}$. We will prove the **strict** inequality $q_2(G) - \lambda_1(G) < n - 2 - \sqrt{2n - 4}$ for all $n \ge 9$.

### Subcase 2a: $d_2(G) \le n - 2 - \sqrt{2n - 4}$
Let $v_1$ be a vertex of maximum degree $d_1$, and delete row and column $v_1$ from $Q(G)$:
$$Q(G) - v_1 = \mathrm{diag}(d_G(u))_{u \ne v_1} + A(G - v_1).$$
By Cauchy interlacing and Weyl's inequality,
$$q_2(G) \le \lambda_{\max}(Q(G) - v_1) \le \max_{u \ne v_1} d_G(u) + \lambda_1(G - v_1) \le d_2(G) + \lambda_1(G).$$
Therefore $q_2(G) - \lambda_1(G) \le d_2(G) \le n - 2 - \sqrt{2n - 4}$. Moreover, equality cannot hold: since $G$ is connected, $\lambda_1(G - v_1) < \lambda_1(G)$ strictly (Perron–Frobenius), so $q_2(G) - \lambda_1(G) < d_2(G) \le n - 2 - \sqrt{2n - 4}$ strictly. $\square$

### Setup for Subcase 2b: $d_2(G) > n - 2 - \sqrt{2n - 4}$ and $\lambda_1(G) < \sqrt{2n - 4}$
Let $v_1, v_2$ be vertices of maximum degrees $d_1 \ge d_2 > n - 2 - R$, and let $e_{12} = A_{v_1 v_2} \in \{0, 1\}$. Set $U = V \setminus \{v_1, v_2\}$ ($|U| = n - 2$), $H = G[U]$ with $m_H = |E(H)|$, and partition $U = C \sqcup A \sqcup B \sqcup T$ where:
- $C = N_U(v_1) \cap N_U(v_2)$ ($|C| = c$),
- $A = N_U(v_1) \setminus N_U(v_2)$ ($|A| = a$),
- $B = N_U(v_2) \setminus N_U(v_1)$ ($|B| = b$),
- $T = U \setminus (C \cup A \cup B)$ ($|T| = t$),
with $s := a + b$, $c + s + t = n - 2$, $d_1 = c + a + e_{12}$, $d_2 = c + b + e_{12}$, and $m = d_1 + d_2 - e_{12} + m_H$.

For $u = \frac{1}{\sqrt{2}}(e_{v_1} + e_{v_2})$, its orthogonal partner on $\{v_1, v_2\}$ is $e_0 = \frac{1}{\sqrt{2}}(e_{v_1} - e_{v_2})$. Restricting $Q(G)$ to $u^\perp = \mathrm{span}\{e_0\} \oplus \mathbb{R}^U$ gives
$$Q(G)\big|_{u^\perp} = \begin{pmatrix} \delta & w^T \\ w & R_U \end{pmatrix},$$
where $\delta := e_0^T Q(G) e_0 = \frac{d_1 + d_2}{2} - e_{12} = c + \frac{s}{2}$, $w = \frac{1}{\sqrt{2}}(\mathbf{1}_A - \mathbf{1}_B)$ (so $\|w\|_2^2 = s/2$), and $R_U := \mathrm{diag}(d_G(u))_{u \in U} + A(H) \succeq 0$ with largest eigenvalue $\rho := \lambda_{\max}(R_U)$. By Lemma 2.2(1,3),
$$q_2(G) \le \frac{\delta + \rho + \sqrt{(\delta - \rho)^2 + 2s}}{2}.$$

---

## 5. Closed-Form Analytical Proof for ALL $n \ge 100$

**Theorem 5.1.** *For every connected graph $G$ of order $n \ge 100$ satisfying Subcase 2b ($L < R = \sqrt{2n - 4}$ and $d_2 > n - 2 - R$), we have $q_2(G) - L < n - 2 - R$ strictly.*

**Proof.** Note that $n \ge 100 \iff R = \sqrt{2n - 4} \ge \sqrt{196} = 14$, and $n - 2 = R^2 / 2$. Define
$$x := (n - 2) - \delta = (c + s + t) - \left(c + \frac{s}{2}\right) = t + \frac{s}{2} \ge \frac{s}{2} \ge 0.$$

**Step 1 (Bounds on $x$ and $s$).**
- If $x = 0$, then $t = s = 0$ and $c = n - 2$, so $K_{2, n-2} \subseteq G \implies L \ge \sqrt{2n - 4} = R$, contradicting $L < R$. Thus $x > 0$.
- Since $d_1 \ge d_2 > n - 2 - R = \frac{R^2}{2} - R$, we have $\delta = \frac{d_1 + d_2}{2} - e_{12} > \frac{R^2}{2} - R - e_{12}$, hence $x < R + e_{12} \le R + 1$.
- Immediately $s \le 2x$.

**Step 2 (Two-dimensional Krylov lower bound on $L$).**
Let $u = \frac{1}{\sqrt{2}}(e_{v_1} + e_{v_2})$. Then $u^T A(G) u = e_{12} \ge 0$, and the residual $r := (I - u u^T) A(G) u$ vanishes on $\{v_1, v_2\}$ while on $U$ it equals $\sqrt{2}\mathbf{1}_C + \frac{1}{\sqrt{2}}\mathbf{1}_{A \cup B} \ge 0$. Hence $r^T A(G) r \ge 0$ and
$$\|r\|_2^2 = 2c + \frac{s}{2} = 2\delta - \frac{s}{2} = R^2 - 2x - \frac{s}{2} \ge R^2 - 3x.$$
Compressing $A(G)$ onto $\mathrm{span}\{u, r/\|r\|_2\}$ gives a $2 \times 2$ symmetric matrix $\begin{pmatrix} e_{12} & \|r\|_2 \\ \|r\|_2 & \ge 0 \end{pmatrix}$ whose largest eigenvalue is $\ge \|r\|_2$. Therefore
$$L^2 \ge R^2 - 3x.$$
Since $x < R + 1$ and $R \ge 14$:
$$L^2 > R^2 - 3(R + 1) = (R - 14)^2 + 25(R - 14) + 151 > 144 = 12^2 \implies L > 12.$$
Consequently $R + L > 14 + 12 = 26$, and
$$R - L = \frac{R^2 - L^2}{R + L} < \frac{3x}{26}.$$

**Step 3 (Exact Hofmeister Gold Identity and upper bound on $\rho$).**
By Hofmeister's inequality (Lemma 2.2(4)) and $d_1 \ge d_2 > \frac{R^2}{2} - R$,
$$\sum_{u \in U} d_G(u)^2 = S_2 - d_1^2 - d_2^2 < n R^2 - 2\left(\frac{R^2}{2} - R\right)^2 = \left(\frac{R^4}{2} + 2 R^2\right) - \left(\frac{R^4}{2} - 2 R^3 + 2 R^2\right) = 2 R^3.$$
(Exact cancellation of both $R^4$ and $R^2$! Machine-checked in Lean 4 as `hofmeister_gold_identity`.)

Furthermore, $2m \le n L < n R = \frac{R^3}{2} + 2 R$, and $d_1 + d_2 - e_{12} > R^2 - 2R - 1$, so
$$2 m_H = 2m - 2(d_1 + d_2 - e_{12}) < \frac{R^3}{2} + 2 R - 2(R^2 - 2 R - 1) = \frac{R^3}{2} - 2 R^2 + 6 R + 2.$$
Because $R \ge 14$, we have $R^2 - 6 R - 2 = (R - 14)^2 + 22(R - 14) + 110 > 0$, so $-2 R^2 + 6 R + 2 < -R^2$. Since $R_U \succeq 0$,
$$\rho^2 \le \mathrm{tr}(R_U^2) = \sum_{u \in U} d_G(u)^2 + 2 m_H < \frac{5}{2} R^3 - R^2.$$

**Step 4 (Strict spectral gap $\delta - \rho > 4/3$ for ALL $R \ge 14$).**
Observe the exact degree-4 polynomial identity (machine-checked in Lean 4 as `asymptotic_gap_gt_4_thirds`):
$$36\left[\left(\frac{R^2}{2} - R - \frac{7}{3}\right)^2 - \left(\frac{5}{2} R^3 - R^2\right)\right] = 3 R (3 R^2 - 4)(R - 14) + 196 > 0 \qquad (\forall\, R \ge 14),$$
and $\frac{R^2}{2} - R - \frac{7}{3} = \frac{(R - 14)^2 + 26(R - 14) + 490/3}{2} > 0$. Therefore $\rho < \frac{R^2}{2} - R - \frac{7}{3}$. Since $\delta = \frac{R^2}{2} - x > \frac{R^2}{2} - R - 1$, we obtain
$$\delta - \rho > \left(\frac{R^2}{2} - R - 1\right) - \left(\frac{R^2}{2} - R - \frac{7}{3}\right) = \frac{4}{3} > 0.$$

**Step 5 (Conclusion).**
By Lemma 2.2(3) with $\delta > \rho > 0$ and $s \le 2x$,
$$q_2(G) \le \delta + \frac{s}{2(\delta - \rho)} < \delta + \frac{2x}{2 \cdot (4/3)} = \delta + \frac{3}{4} x.$$
Combining this with $\delta = (n - 2) - x$ and $R - L < \frac{3}{26} x$:
$$q_2(G) - L < (n - 2) - x + \frac{3}{4} x - L = (n - 2 - R) - x + \frac{3}{4} x + (R - L) < (n - 2 - R) - \left(1 - \frac{3}{4} - \frac{3}{26}\right) x = (n - 2 - R) - \frac{7}{52} x < n - 2 - R. \qquad \square$$

*(Complete proof machine-checked in Lean 4 as `asymptotic_cvetkovic_n_ge_100` with zero `sorry`s and only standard axioms `[propext, Classical.choice, Quot.sound]`.)*

---

## 6. Rigorous Verification of the Finite Range $9 \le n \le 99$

To eliminate every remaining graph of order $9 \le n \le 99$ in Subcase 2b with **100% mathematical rigor** (zero floating-point trust, zero numerical-eigensolver trust, zero point-sampling gaps), we execute [verify_finite_exact.cpp](verify_finite_exact.cpp) (compiled with `g++ -O2 -fno-fast-math -std=c++17`), which implements:

1. **Outward-Rounded Interval Arithmetic (`Ival`):** Every arithmetic operation (`+`, `-`, `*`, `/`, `sqrt`) widens both endpoints by 2 ULPs via `std::nextafter`.
2. **Certified Matrix Eigenvalue Bounds (Zero Jacobi Trust):**
   - Every **lower bound** on $\lambda_{\max}(M)$ is certified by evaluating an explicit Rayleigh quotient $\frac{x^T M x}{x^T x}$ in `Ival`.
   - Every **upper bound** on $\lambda_{\max}(M)$ ($k \le 4$) is certified via **Sylvester's Criterion** (checking all $k$ leading principal minors of $\lambda_{\mathrm{ub}} I - M$ have `.lo > 0` in `Ival`).
3. **Rigorous Continuous-$L$ Coverage:** Every interval $L \in [L_{\mathrm{lb}}, \sqrt{2n - 4}]$ is covered by adaptive interval bisection $[L_{\mathrm{lo}}, L_{\mathrm{hi}}]$ using $L_{\mathrm{hi}}$ for upper-monotone bounds and $L_{\mathrm{lo}}$ for lower-monotone bounds.
4. **Closed-Form Convex-Corner Schur–Horn $\mathrm{tr}(Q^2)$ Bounds:** For any $k \in \{0, \dots, n - 3\}$ with smallest-$k$ degree sum $C_k = \sum_{j=n-k+1}^n d_j$, Schur majorization $\sum_{i=n-k+1}^n q_i \le C_k$ yields a convex lower bound $\Phi_k(q_1, q_2) \le \mathrm{tr}(Q^2) = S_2 + 2m$. Whenever $2 Q_2 \ge \psi_k'(2m - \bar{q}_1 - Q_2)$ and $\Phi_k(\bar{q}_1, Q_2) > S_2 + 2m$, convexity certifies $q_2(G) < Q_2$ in closed form with zero numerical optimization.
5. **Lagrange-Dual Water-Filling Lower Bounds on $\|Ad\|_2/\|d\|_2$ and $\|Qd\|_2/\|d\|_2$:** For exact degree sequence $d$, let $t_i = \sum_{j \sim i} d_j \in [l_i, u_i]$ with $\sum_{i=1}^n t_i = S_2$. For any scalar $\lambda \in \mathbb{R}$,
   $$\sum_{i=1}^n (b_i + t_i)^2 \ge 2\lambda S_2 + \sum_{i=1}^n \Big(2\lambda b_i - \lambda^2 + \mathrm{dist}(\lambda - b_i,\, [l_i, u_i])^2\Big)$$
   (machine-checked in Lean 4 as `lagrange_dual_pointwise`), certifying both $L \ge \|Ad\|_2/\|d\|_2$ ($b_i = 0$) and $q_1(G) \ge \|Qd\|_2/\|d\|_2$ ($b_i = d_i^2$).
6. **Rational-Angle $(\cos\theta\, e_1 + \sin\theta\, e_2)^\perp$ $3 \times 3$ Projection:** Projecting $Q(G)$ onto $u_\theta^\perp$ for rational slopes $\tan\theta = p/q$ yields $q_2(G) \le \lambda_{\max}\!\begin{pmatrix} \delta(\theta) & w_3(\theta) & \omega'(\theta) \\ w_3(\theta) & d_3 & \sqrt{h_3} \\ \omega'(\theta) & \sqrt{h_3} & \rho' \end{pmatrix}$, certified via Sylvester's criterion.
7. **Exact Symmetry Breaking Among Equal-Degree Vertices:** When $d_2 = d_3$, we may choose $v_2$ among all vertices of degree $d_2$ in $V \setminus \{v_1\}$ to be non-adjacent to $v_1$ if one exists; thus $e_{12} = 1$ forces $v_1 \sim v_3$ (and if $d_1 = d_2 = d_3$, forces $\{v_1, v_2, v_3\}$ to be a triangle).
8. **Exact `__int128` Bareiss Integer Graph Certificates (16 Surviving Degree Sequences at $n = 9$):**
   For each of the 16 graphic degree sequences on $n = 9$ not eliminated purely by degree-sequence inequalities, every simple graph realization $H$ of $G[U]$ (42,796 realizations in total) is enumerated and certified in **100% exact `__int128` integer arithmetic**:
   - Either an explicit integer witness $x \in \mathbb{Z}^9$ satisfies $(x^T A x)^2 \ge 14 (x^T x)^2$ (proving $\lambda_1(G) \ge \sqrt{14}$, i.e., Case 1);
   - Or an explicit integer witness $x \in \mathbb{Z}^9$ gives $L_0 = \frac{x^T A x}{x^T x} \le \lambda_1(G)$, an exact rational $Q_0 = \frac{p}{10}$ satisfies $7 + L_0 - Q_0 > \sqrt{14}$ (verified in exact integers), and an explicit integer vector $w \in \mathbb{Z}^9$ satisfies $M := 10 Q_0 I - 10 Q(G) + w w^T \succ 0$ certified by overflow-guarded exact fraction-free Bareiss determinants on all 9 leading principal minors (proving $q_2(G) < Q_0$, hence $q_2(G) - \lambda_1(G) < Q_0 - L_0 < 7 - \sqrt{14}$).

### Summary of Verification Coverage

| Range of $n$ | Proof Method | Scope Checked | Result |
|---|---|---|---|
| All $n \ge 9$, $\lambda_1 \ge \sqrt{2n-4}$ | Complement duality + $(a,b,r)$ exhaustion (Theorem 3.1 + Lean 4) | All connected graphs | **PROVED** (equality iff $K_{2, n-2}$) |
| All $n \ge 9$, $d_2 \le n - 2 - \sqrt{2n-4}$ | Interlacing on $Q(G) - v_1$ (Subcase 2a + Lean 4) | All connected graphs | **PROVED** (strict) |
| $n \ge 100$ (to $\infty$), Subcase 2b | Closed-form asymptotic proof (Theorem 5.1 + Lean 4) | All connected graphs | **PROVED** (strict) |
| $17 \le n \le 99$, Subcase 2b | Region A: certified outward-rounded interval parameter verification | 193,282 parameter tuples | **CERTIFIED (0 fails)** |
| $12 \le n \le 16$, Subcase 2b | Region B: certified interval $3 \times 3$ $\theta$-projection + 3-vertex cut | 83,334 parameter tuples | **CERTIFIED (0 fails)** |
| $n = 10, 11$, Subcase 2b | Region C: certified exact graphic degree sequences + Lagrange dual | All 855 ($n=10$) & 2,851 ($n=11$) seqs | **CERTIFIED (0 fails)** |
| $n = 9$, Subcase 2b | Region D: 398/414 deg seqs analytical + 16 deg seqs exact `__int128` Bareiss | All 414 graphic deg seqs (42,796 realizations) | **CERTIFIED (0 fails)** |

---

## 7. Reproducibility & Verification Commands

All proof artifacts are self-contained in this repository:

1. **Lean 4 Machine-Checked Proof** (requires Lean 4.36.0, zero external packages):
   ```bash
   lake build
   lean CvetkovicConjecture.lean
   ```
2. **Exact-Interval & Exact-Integer Finite Verifier ($9 \le n \le 99$)**:
   ```bash
   g++ -O2 -fno-fast-math -std=c++17 -Wall -Wextra verify_finite_exact.cpp -o verify_finite_exact
   ./verify_finite_exact
   ```
3. **Independent Empirical Sanity Check & Extremal Verification**:
   ```bash
   python3 test_empirical.py
   ```

---

## References

1. D. Cvetković, P. Rowlinson, and S. K. Simić, *Signless Laplacians of finite graphs*, Linear Algebra Appl. 423 (2007), 155–171; and *Eigenvalue bounds for the signless Laplacian*, Publ. Inst. Math. (Beograd) 81(95) (2007), 11–27.
2. M. Aouchiche and P. Hansen, *A survey of automated conjectures in spectral graph theory*, Linear Algebra Appl. 432 (2010), 2293–2322.
3. K. C. Das, *Proof of conjectures on the largest and second largest signless Laplacian eigenvalues of a graph*, Linear Algebra Appl. 435 (2011), 1465–1474.
4. E. Azjargal, D. Adiyanyam, and B. Horoldagva, *On the difference between the second largest signless Laplacian eigenvalue and the largest adjacency eigenvalue*, Discrete Math. Lett. 4 (2020), 23–26.
5. M. Hofmeister, *Spectral radius and degree sequence*, Math. Nachr. 139 (1988), 37–44.
