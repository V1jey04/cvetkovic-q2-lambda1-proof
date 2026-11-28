# Resolution of the Cvetković–Rowlinson–Simić (2007) Conjecture on $q_2(G) - \lambda_1(G)$

[![Verify Lean 4 Proof, Exact Finite Verifier, and Empirical Suite](https://github.com/V1jey04/cvetkovic-q2-lambda1-proof/actions/workflows/verify.yml/badge.svg)](https://github.com/V1jey04/cvetkovic-q2-lambda1-proof/actions/workflows/verify.yml)

Complete proof, Lean 4 formalization (zero external dependencies, zero `sorry`s, standard axioms only), and certified finite-range verification of the upper-bound conjecture of **Dragoš Cvetković, Peter Rowlinson, and Slobodan K. Simić** (*Publ. Inst. Math. (Beograd)* 81(95), 2007, pp. 11–27; also cataloged in Aouchiche & Hansen's AutoGraphiX conjecture lists).

## Main Theorem

For every simple connected graph $G$ of order $n \ge 9$, let $q_2(G)$ denote the second largest eigenvalue of the signless Laplacian $Q(G) = D(G) + A(G)$, and let $\lambda_1(G)$ denote the spectral radius (index) of the adjacency matrix $A(G)$. Then

$$q_2(G) - \lambda_1(G) \le n - 2 - \sqrt{2n - 4},$$

with equality if and only if $G \cong K_{2, n-2}$.

Together with K. C. Das's proof of the lower bound $1 - \sqrt{n - 1} \le q_2(G) - \lambda_1(G)$ (*Linear Algebra Appl.* 435, 2011), this completely resolves the Cvetković–Rowlinson–Simić conjecture for all connected graphs of order $n \ge 9$.

---

## Proof Architecture & Verification Coverage

| Range of $n$ | Method | Scope Verified | Artifact |
|---|---|---|---|
| All $n \ge 9$, $\lambda_1 \ge \sqrt{2n - 4}$ | Complement duality $Q(G) + Q(\overline{G}) = (n-2)I + J$ + complete $(a,b,r)$ equality exhaustion | All connected graphs (equality iff $K_{2,n-2}$) | [PROOF.md](PROOF.md), [CvetkovicConjecture.lean](CvetkovicConjecture.lean) |
| All $n \ge 9$, $d_2 \le n - 2 - \sqrt{2n - 4}$ | Vertex-deletion interlacing on $Q(G) - v_1$ | All connected graphs (strict) | [PROOF.md](PROOF.md), [CvetkovicConjecture.lean](CvetkovicConjecture.lean) |
| **All $n \ge 100$ (to $\infty$)**, Subcase 2b | Closed-form asymptotic proof (2D Krylov bound + exact Hofmeister cancellation identity $n R^2 - 2(R^2/2 - R)^2 = 2R^3$ + degree-4 gap factorization $\delta - \rho > 4/3$) | All connected graphs (strict) | [PROOF.md](PROOF.md), [CvetkovicConjecture.lean](CvetkovicConjecture.lean) |
| $17 \le n \le 99$, Subcase 2b | Region A: 2-ULP outward-rounded interval arithmetic + certified Sylvester minors + adaptive $L$-bisection | 193,282 parameter tuples (0 failures) | [verify_finite_exact.cpp](verify_finite_exact.cpp) |
| $12 \le n \le 16$, Subcase 2b | Region B: certified rational-angle $3 \times 3$ $\theta$-projection + 3-vertex cut + Factor-of-4 Clique-Cut Theorem | 83,334 parameter tuples (0 failures) | [verify_finite_exact.cpp](verify_finite_exact.cpp) |
| $n = 10, 11$, Subcase 2b | Region C: exact graphic degree sequences + closed-form Schur–Horn $\mathrm{tr}(Q^2)$ + Lagrange-dual water-filling | All 855 ($n=10$) & 2,851 ($n=11$) sequences (0 failures) | [verify_finite_exact.cpp](verify_finite_exact.cpp) |
| $n = 9$, Subcase 2b | Region D: 398/414 analytical + 16 via overflow-guarded exact `__int128` Rayleigh & fraction-free Bareiss determinants | All 414 graphic degree sequences / 42,796 realizations (0 failures) | [verify_finite_exact.cpp](verify_finite_exact.cpp) |

---

## Repository Contents

- **[paper/paper.pdf](paper/paper.pdf)** & **[paper/paper.tex](paper/paper.tex)** — Publication-ready LaTeX manuscript (`amsart`) and compiled PDF.
- **[PROOF.md](PROOF.md)** — Complete self-contained Markdown write-up with all lemmas, proofs, and verification details.
- **[CvetkovicConjecture.lean](CvetkovicConjecture.lean)** — Pure Lean 4 (`v4.36.0`) formalization with zero external dependencies, zero `sorry`s, and standard axioms only (`propext`, `Classical.choice`, `Quot.sound`).
- **[mathlib_proof/](mathlib_proof/)** — Full end-to-end **Lean 4 + Mathlib (`v4.36.0`)** formalization directly on `SimpleGraph (Fin n)` and real eigenvalues `Matrix.IsHermitian`, proving `q2_le_n_minus_2`, `hofmeister_ineq`, `case1_cvetkovic`, `subcase2a_cvetkovic`, and the unconditional asymptotic theorem `cvetkovic_conjecture_n_ge_100` for **all simple graphs of order $n \ge 100$ to $\infty$** with zero `sorry`s and standard axioms only.
- **[verify_finite_exact.cpp](verify_finite_exact.cpp)** — Zero-dependency C++17 certified outward-rounded interval arithmetic and exact `__int128` integer verifier covering all $9 \le n \le 99$.
- **[test_empirical.py](test_empirical.py)** — Zero-dependency Python empirical sanity check verifying the $n = 8$ counterexample ($K_4\text{--}K_4$), exact equality on $K_{2, n-2}$ ($n = 9..25$), strict inequality on near-extremal families, and random connected graphs.
- **[CITATION.cff](CITATION.cff)** & **[formalization.yaml](formalization.yaml)** — Citation and structured formalization metadata.
- **[lakefile.toml](lakefile.toml)** & **[lean-toolchain](lean-toolchain)** — Reproducible Lean 4 / Lake build configuration.
- **[.github/workflows/verify.yml](.github/workflows/verify.yml)** — End-to-end GitHub Actions verification pipeline.

---

## Quick Reproduction

### 1. Lean 4 Formal Proof (`v4.36.0`, zero dependencies)
```bash
lake build
lean CvetkovicConjecture.lean
```

### 2. Certified Finite-Range Verifier ($9 \le n \le 99$)
```bash
g++ -O2 -fno-fast-math -std=c++17 -Wall -Wextra verify_finite_exact.cpp -o verify_finite_exact
./verify_finite_exact
```

### 3. Independent Empirical Sanity Suite
```bash
python3 test_empirical.py
```

## License

Apache License 2.0 — see [LICENSE](LICENSE).
