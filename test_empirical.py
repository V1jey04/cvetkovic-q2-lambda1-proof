#!/usr/bin/env python3
"""
Zero-dependency pure-Python empirical sanity-check & extremal verification suite
for the Cvetkovic-Rowlinson-Simic (2007) Conjecture:
    q_2(G) - lambda_1(G) <= n - 2 - sqrt(2n - 4)   for all connected graphs n >= 9,
    with equality iff G = K_{2, n-2}.
"""
import math
import random


def sym_eigvals(mat):
    n = len(mat)
    A = [row[:] for row in mat]
    for _ in range(18):
        changed = False
        for p in range(n):
            for q in range(p + 1, n):
                apq = A[p][q]
                if abs(apq) < 1e-13:
                    continue
                changed = True
                tau = (A[q][q] - A[p][p]) / (2.0 * apq)
                t = (1.0 if tau >= 0 else -1.0) / (abs(tau) + math.sqrt(1.0 + tau * tau))
                c = 1.0 / math.sqrt(1.0 + t * t)
                s = t * c
                A[p][p] -= t * apq
                A[q][q] += t * apq
                A[p][q] = A[q][p] = 0.0
                for r in range(n):
                    if r != p and r != q:
                        arp, arq = A[r][p], A[r][q]
                        A[r][p] = A[p][r] = c * arp - s * arq
                        A[r][q] = A[q][r] = s * arp + c * arq
        if not changed:
            break
    ev = [A[i][i] for i in range(n)]
    ev.sort(reverse=True)
    return ev


def spectrum_diff(adj):
    n = len(adj)
    deg = [sum(row) for row in adj]
    Q = [[(deg[i] if i == j else adj[i][j]) for j in range(n)] for i in range(n)]
    eA = sym_eigvals(adj)
    eQ = sym_eigvals(Q)
    return eQ[1] - eA[0], eQ[1], eA[0]


def complete_bipartite(a, b):
    n = a + b
    A = [[0.0] * n for _ in range(n)]
    for i in range(a):
        for j in range(a, n):
            A[i][j] = A[j][i] = 1.0
    return A


def barbell_path(k1, k2, path_edges):
    mid = max(0, path_edges - 1)
    n = k1 + k2 + mid
    A = [[0.0] * n for _ in range(n)]
    for i in range(k1):
        for j in range(i + 1, k1):
            A[i][j] = A[j][i] = 1.0
    off = k1 + mid
    for i in range(k2):
        for j in range(i + 1, k2):
            A[off + i][off + j] = A[off + j][off + i] = 1.0
    chain = [k1 - 1] + [k1 + i for i in range(mid)] + [off]
    for i in range(len(chain) - 1):
        u, v = chain[i], chain[i + 1]
        A[u][v] = A[v][u] = 1.0
    return A


def main():
    print("=== 1. Verify n = 8 counterexample (K_4 -- K_4) ===")
    A8 = barbell_path(4, 4, 1)
    diff8, q2_8, l1_8 = spectrum_diff(A8)
    bound8 = 6.0 - math.sqrt(12.0)
    print(f"  n=8 K4--K4: q2={q2_8:.5f}, l1={l1_8:.5f}, q2-l1={diff8:.5f} > bound={bound8:.5f} (margin={diff8-bound8:+.5f})")
    assert diff8 > bound8 + 0.16

    print("\n=== 2. Verify exact equality on K_{2, n-2} for n = 9..25 ===")
    max_eq_err = 0.0
    for n in range(9, 26):
        A = complete_bipartite(2, n - 2)
        diff, _, _ = spectrum_diff(A)
        bound = n - 2.0 - math.sqrt(2.0 * n - 4.0)
        err = abs(diff - bound)
        max_eq_err = max(max_eq_err, err)
        assert err < 1e-10, f"Equality mismatch at n={n}: {err}"
    print(f"  K_{{2, n-2}} equality verified for ALL n=9..25 (max error = {max_eq_err:.2e})")

    print("\n=== 3. Verify strict inequality on near-extremal families (n = 9..20) ===")
    worst_gap = 1e9
    worst_desc = ""
    for n in range(9, 21):
        bound = n - 2.0 - math.sqrt(2.0 * n - 4.0)
        A = complete_bipartite(2, n - 2); A[0][1] = A[1][0] = 1.0
        d, _, _ = spectrum_diff(A); assert d < bound - 1e-8
        A = complete_bipartite(2, n - 2); A[2][3] = A[3][2] = 1.0
        d, _, _ = spectrum_diff(A); assert d < bound - 1e-8
        A = complete_bipartite(3, n - 3)
        d, _, _ = spectrum_diff(A); assert d < bound - 1e-8
        for p_len in [1, 2]:
            for k1 in range(2, n - p_len):
                k2 = n - (p_len - 1) - k1
                if k2 < 2:
                    continue
                A = barbell_path(k1, k2, p_len)
                d, _, _ = spectrum_diff(A)
                gap = bound - d
                if gap < worst_gap:
                    worst_gap = gap
                    worst_desc = f"n={n} K_{k1}-P_{p_len+1}-K_{k2} (q2-l1={d:.5f}, bound={bound:.5f})"
                assert d < bound - 1e-8
    print(f"  All near-extremal families strictly below bound! Closest non-K_{{2,n-2}}: {worst_desc}, gap={worst_gap:.5f}")

    print("\n=== 4. Random connected graphs stress test (n = 9..16, 400 graphs) ===")
    rng = random.Random(20261127)
    checked = 0
    for n in range(9, 17):
        bound = n - 2.0 - math.sqrt(2.0 * n - 4.0)
        for _ in range(50):
            p = rng.uniform(0.15, 0.85)
            A = [[0.0] * n for _ in range(n)]
            for i in range(1, n):
                j = rng.randrange(0, i)
                A[i][j] = A[j][i] = 1.0
            for i in range(n):
                for j in range(i + 1, n):
                    if rng.random() < p:
                        A[i][j] = A[j][i] = 1.0
            d, _, _ = spectrum_diff(A)
            assert d <= bound + 1e-9, f"Violation on random graph n={n}: {d} > {bound}"
            checked += 1
    print(f"  ALL {checked} random connected graphs satisfy q2 - l1 <= n - 2 - sqrt(2n - 4)!")
    print("\nEMPIRICAL VERIFICATION PASSED 100%!")


if __name__ == "__main__":
    main()
