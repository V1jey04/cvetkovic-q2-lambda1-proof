import CvetkovicMathlib.SignlessLaplacian

open scoped Matrix BigOperators

namespace CvetkovicMathlib

variable {n : ℕ}

-- ============================================================================
-- 1. Case 1: λ₁(G) ≥ √(2n - 4)  (All simple graphs of order n ≥ 2)
-- ============================================================================

/-- Case 1 of the Cvetković–Rowlinson–Simić conjecture:
    if `λ₁(G) ≥ √(2n - 4)`, then `q₂(G) - λ₁(G) ≤ n - 2 - √(2n - 4)`. -/
theorem case1_cvetkovic (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (hn : 2 ≤ n)
    (hL : Real.sqrt (2 * (n : ℝ) - 4) ≤ lambda1 G (by omega)) :
    q2 G hn - lambda1 G (by omega) ≤ (n : ℝ) - 2 - Real.sqrt (2 * (n : ℝ) - 4) := by
  have hq2 := q2_le_n_minus_2 G hn
  linarith

-- ============================================================================
-- 2. Subcase 2a: d₂(G) ≤ n - 2 - √(2n - 4)  (All simple graphs of order n ≥ 2)
-- ============================================================================

/-- Vertex-deletion bound: for any vertex `v₁`, `q₂(G) ≤ max_{u ≠ v₁} d(u) + λ₁(G)`. -/
theorem q2_le_second_deg_add_lambda1 (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (hn : 2 ≤ n)
    (v₁ : Fin n) (D : ℝ) (hd : ∀ u : Fin n, u ≠ v₁ → (G.degree u : ℝ) ≤ D) :
    q2 G hn ≤ D + lambda1 G (by omega) := by
  unfold q2
  apply eigVal_one_le_of_orthog (isHermitian_signlessLapMatrix G) hn
    (Pi.single v₁ (1 : ℝ)) (D + lambda1 G (by omega))
  intro v hv0
  have hv1 : v v₁ = 0 := by
    simpa [dotProduct, Pi.single_apply] using hv0
  have hQ : v ⬝ᵥ (signlessLapMatrix G *ᵥ v) =
      (∑ i : Fin n, (G.degree i : ℝ) * (v i) ^ 2) + v ⬝ᵥ (G.adjMatrix ℝ *ᵥ v) := by
    simp only [signlessLapMatrix, Matrix.add_mulVec, dotProduct_add]
    congr 1
    simp only [dotProduct, SimpleGraph.degMatrix, Matrix.mulVec_diagonal]
    apply Finset.sum_congr rfl; intro i _; ring
  have hdeg : ∑ i : Fin n, (G.degree i : ℝ) * (v i) ^ 2 ≤ D * (v ⬝ᵥ v) := by
    simp only [dotProduct, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    by_cases hi : i = v₁
    · subst hi; simp [hv1]
    · have hle := hd i hi
      rw [← sq]
      exact mul_le_mul_of_nonneg_right hle (sq_nonneg (v i))
  have hadj : v ⬝ᵥ (G.adjMatrix ℝ *ᵥ v) ≤ lambda1 G (by omega) * (v ⬝ᵥ v) :=
    quadForm_le_eigVal_zero (G.isHermitian_adjMatrix ℝ) (by omega) v
  linarith

/-- Subcase 2a: if every vertex other than `v₁` has degree `≤ n - 2 - √(2n - 4)`,
    then `q₂(G) - λ₁(G) ≤ n - 2 - √(2n - 4)`. -/
theorem subcase2a_cvetkovic (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (hn : 2 ≤ n)
    (v₁ : Fin n)
    (hd : ∀ u : Fin n, u ≠ v₁ → (G.degree u : ℝ) ≤ (n : ℝ) - 2 - Real.sqrt (2 * (n : ℝ) - 4)) :
    q2 G hn - lambda1 G (by omega) ≤ (n : ℝ) - 2 - Real.sqrt (2 * (n : ℝ) - 4) := by
  have h := q2_le_second_deg_add_lambda1 G hn v₁ ((n : ℝ) - 2 - Real.sqrt (2 * (n : ℝ) - 4)) hd
  linarith

-- ============================================================================
-- 3. Auxiliary Lemmas for Subcase 2b (n ≥ 100 to ∞)
-- ============================================================================

/-- Exact spectral gap lemma: for all `R ≥ 14`, `(5/2) R³ - R² < (R²/2 - R - 7/3)²`. -/
lemma asymptotic_gap_gt_4_thirds_real (R : ℝ) (hR : 14 ≤ R) :
    (5 / 2 : ℝ) * R ^ 3 - R ^ 2 < (R ^ 2 / 2 - R - 7 / 3) ^ 2 ∧ 0 < R ^ 2 / 2 - R - 7 / 3 := by
  have hd : 0 ≤ R - 14 := by linarith
  have hpos : 0 < R ^ 2 / 2 - R - 7 / 3 := by
    have : R ^ 2 / 2 - R - 7 / 3 = ((R - 14) ^ 2 + 26 * (R - 14) + 490 / 3) / 2 := by ring
    nlinarith [sq_nonneg (R - 14)]
  refine ⟨?_, hpos⟩
  have hR2 : 196 ≤ R ^ 2 := by nlinarith
  have hpoly : 36 * ((R ^ 2 / 2 - R - 7 / 3) ^ 2 - ((5 / 2 : ℝ) * R ^ 3 - R ^ 2)) =
      3 * R * (3 * R ^ 2 - 4) * (R - 14) + 196 := by ring
  have hterm : 0 ≤ 3 * R * (3 * R ^ 2 - 4) * (R - 14) := by
    have h1 : 0 ≤ 3 * R := by linarith
    have h2 : 0 ≤ 3 * R ^ 2 - 4 := by linarith
    exact mul_nonneg (mul_nonneg h1 h2) hd
  linarith

/-- Two-vertex Krylov-norm lower bound on `λ₁(G)²`:
    for distinct `v₁ ≠ v₂`, `4 c + s ≤ 2 λ₁(G)²`, where `c` is the number of common neighbors
    and `s` is the number of exclusive neighbors of `{v₁, v₂}` in `V \ {v₁, v₂}`. -/
lemma two_vertex_lambda1_sq_lower (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (hn : 2 ≤ n)
    (v₁ v₂ : Fin n) (hne : v₁ ≠ v₂) :
    let U := Finset.univ.filter (fun u : Fin n => u ≠ v₁ ∧ u ≠ v₂)
    let C := U.filter (fun u => G.Adj v₁ u ∧ G.Adj v₂ u)
    let A := U.filter (fun u => G.Adj v₁ u ∧ ¬ G.Adj v₂ u)
    let B := U.filter (fun u => ¬ G.Adj v₁ u ∧ G.Adj v₂ u)
    2 * (C.card : ℝ) + ((A.card : ℝ) + (B.card : ℝ)) / 2 ≤ (lambda1 G (by omega)) ^ 2 := by
  intro U C A B
  set u : Fin n → ℝ := fun i => if i = v₁ ∨ i = v₂ then 1 else 0
  have hu_norm : u ⬝ᵥ u = 2 := by
    simp only [dotProduct, u]
    have hterm : ∀ i : Fin n,
        (if i = v₁ ∨ i = v₂ then (1 : ℝ) else 0) * (if i = v₁ ∨ i = v₂ then (1 : ℝ) else 0) =
        (if i = v₁ then 1 else 0) + (if i = v₂ then 1 else 0) := by
      intro i
      by_cases h1 : i = v₁
      · subst h1; simp [hne]
      · by_cases h2 : i = v₂
        · subst h2; simp [h1]
        · simp [h1, h2]
    simp_rw [hterm]
    rw [Finset.sum_add_distrib]
    simp; norm_num
  have hupper : (G.adjMatrix ℝ *ᵥ u) ⬝ᵥ (G.adjMatrix ℝ *ᵥ u) ≤ 2 * (lambda1 G (by omega)) ^ 2 := by
    rw [dotProduct_mulVec_self_eq_sum (G.isHermitian_adjMatrix ℝ) u]
    have hRHS : 2 * (lambda1 G (by omega)) ^ 2 =
        ∑ k : Fin n, (lambda1 G (by omega)) ^ 2 *
          ((eigBasis (G.isHermitian_adjMatrix ℝ)).repr (WithLp.toLp 2 u) k) ^ 2 := by
      rw [← Finset.mul_sum, ← dotProduct_self_eq_sum_sq_repr (G.isHermitian_adjMatrix ℝ) u,
        hu_norm, mul_comm]
    rw [hRHS]
    apply Finset.sum_le_sum
    intro k _
    have habs : |eigVal (G.isHermitian_adjMatrix ℝ) k| ≤ lambda1 G (by omega) :=
      abs_eigVal_le_eigVal_zero_of_nonneg (G.isHermitian_adjMatrix ℝ) (by omega)
        (adjMatrix_nonneg G) k
    have hsq : (eigVal (G.isHermitian_adjMatrix ℝ) k) ^ 2 ≤ (lambda1 G (by omega)) ^ 2 := by
      rw [← sq_abs]
      exact sq_le_sq' (by linarith [abs_nonneg (eigVal (G.isHermitian_adjMatrix ℝ) k)]) habs
    exact mul_le_mul_of_nonneg_right hsq (sq_nonneg _)
  have hAu : ∀ i : Fin n, (G.adjMatrix ℝ *ᵥ u) i =
      (if G.Adj v₁ i then (1 : ℝ) else 0) + (if G.Adj v₂ i then (1 : ℝ) else 0) := by
    intro i
    simp only [Matrix.mulVec, dotProduct, SimpleGraph.adjMatrix_apply, u]
    have hterm : ∀ j : Fin n,
        (if G.Adj i j then (1 : ℝ) else 0) * (if j = v₁ ∨ j = v₂ then 1 else 0) =
        (if j = v₁ then (if G.Adj v₁ i then 1 else 0) else 0) +
        (if j = v₂ then (if G.Adj v₂ i then 1 else 0) else 0) := by
      intro j
      by_cases h1 : j = v₁
      · rw [h1]
        simp only [true_or, ↓reduceIte, mul_one, hne, add_zero]
        by_cases ha : G.Adj v₁ i
        · simp [ha, ha.symm]
        · have ha' : ¬ G.Adj i v₁ := fun h => ha h.symm
          simp [ha, ha']
      · by_cases h2 : j = v₂
        · rw [h2]
          simp only [or_true, ↓reduceIte, mul_one, hne.symm, ↓reduceIte, zero_add]
          by_cases ha : G.Adj v₂ i
          · simp [ha, ha.symm]
          · have ha' : ¬ G.Adj i v₂ := fun h => ha h.symm
            simp [ha, ha']
        · simp [h1, h2]
    simp_rw [hterm]
    rw [Finset.sum_add_distrib]
    simp
  have hlower : 4 * (C.card : ℝ) + ((A.card : ℝ) + (B.card : ℝ)) ≤
      (G.adjMatrix ℝ *ᵥ u) ⬝ᵥ (G.adjMatrix ℝ *ᵥ u) := by
    have hsum_U : ∑ i ∈ U, ((G.adjMatrix ℝ *ᵥ u) i) ^ 2 ≤
        (G.adjMatrix ℝ *ᵥ u) ⬝ᵥ (G.adjMatrix ℝ *ᵥ u) := by
      simp only [dotProduct]
      have hsq : ∀ i : Fin n, ((G.adjMatrix ℝ *ᵥ u) i) ^ 2 =
          (G.adjMatrix ℝ *ᵥ u) i * (G.adjMatrix ℝ *ᵥ u) i := fun i => sq _
      simp_rw [hsq]
      exact Finset.sum_le_univ_sum_of_nonneg (fun i => mul_self_nonneg _)
    have hpart : ∑ i ∈ U, ((G.adjMatrix ℝ *ᵥ u) i) ^ 2 =
        4 * (C.card : ℝ) + (A.card : ℝ) + (B.card : ℝ) := by
      have hC : (4 * (C.card : ℝ)) = ∑ i ∈ U, if G.Adj v₁ i ∧ G.Adj v₂ i then (4 : ℝ) else 0 := by
        have h1 : (4 * (C.card : ℝ)) = ∑ _i ∈ C, (4 : ℝ) := by simp [mul_comm]
        rw [h1]; dsimp only [C]; rw [Finset.sum_filter]
      have hA : (A.card : ℝ) = ∑ i ∈ U, if G.Adj v₁ i ∧ ¬ G.Adj v₂ i then (1 : ℝ) else 0 := by simp [A]
      have hB : (B.card : ℝ) = ∑ i ∈ U, if ¬ G.Adj v₁ i ∧ G.Adj v₂ i then (1 : ℝ) else 0 := by simp [B]
      rw [hC, hA, hB, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro i _
      rw [hAu i]
      by_cases h1 : G.Adj v₁ i <;> by_cases h2 : G.Adj v₂ i <;> simp [h1, h2]
      norm_num
    linarith
  linarith

/-- Principal submatrix of `Q(G)` supported on `U = V \ {v₁, v₂}`, padded with zeros on `{v₁, v₂}`. -/
def subQ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (v₁ v₂ : Fin n) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j =>
    if (i ≠ v₁ ∧ i ≠ v₂) ∧ (j ≠ v₁ ∧ j ≠ v₂) then signlessLapMatrix G i j else 0

lemma isHermitian_subQ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (v₁ v₂ : Fin n) :
    (subQ G v₁ v₂).IsHermitian := by
  ext i j
  simp only [Matrix.conjTranspose_apply, star_trivial, subQ, Matrix.of_apply]
  have hQ := isHermitian_signlessLapMatrix G
  have hsym : signlessLapMatrix G j i = signlessLapMatrix G i j := by
    have := congrFun (congrFun hQ i) j
    simpa [Matrix.conjTranspose_apply] using this
  by_cases hi : i ≠ v₁ ∧ i ≠ v₂ <;> by_cases hj : j ≠ v₁ ∧ j ≠ v₂ <;> simp [hi, hj, hsym]

/-- 2×2 orthogonal-projection upper bound on `q₂(G)` using `u = e_{v₁} + e_{v₂}`:
    if `δ > ρ := λ_max(subQ G v₁ v₂)`, then `q₂(G) ≤ δ + s / (2 (δ - ρ))`. -/
theorem q2_le_block_proj_two_vertex (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (hn : 2 ≤ n)
    (v₁ v₂ : Fin n) (hne : v₁ ≠ v₂) :
    let U := Finset.univ.filter (fun u : Fin n => u ≠ v₁ ∧ u ≠ v₂)
    let C := U.filter (fun u => G.Adj v₁ u ∧ G.Adj v₂ u)
    let A := U.filter (fun u => G.Adj v₁ u ∧ ¬ G.Adj v₂ u)
    let B := U.filter (fun u => ¬ G.Adj v₁ u ∧ G.Adj v₂ u)
    let δ : ℝ := (C.card : ℝ) + ((A.card : ℝ) + (B.card : ℝ)) / 2
    let s : ℝ := (A.card : ℝ) + (B.card : ℝ)
    let ρ : ℝ := eigVal (isHermitian_subQ G v₁ v₂) ⟨0, by omega⟩
    ρ < δ → q2 G hn ≤ δ + s / (2 * (δ - ρ)) := by
  intro U C A B δ s ρ hgap
  set u : Fin n → ℝ := fun i => if i = v₁ ∨ i = v₂ then 1 else 0
  unfold q2
  apply eigVal_one_le_of_orthog (isHermitian_signlessLapMatrix G) hn u (δ + s / (2 * (δ - ρ)))
  intro v huv
  -- From `u ⬝ᵥ v = 0`, we get `v v₂ = -v v₁`
  have hv12 : v v₁ + v v₂ = 0 := by
    have : u ⬝ᵥ v = v v₁ + v v₂ := by
      simp only [dotProduct, u]
      have hterm : ∀ i : Fin n, (if i = v₁ ∨ i = v₂ then (1 : ℝ) else 0) * v i =
          (if i = v₁ then v i else 0) + (if i = v₂ then v i else 0) := by
        intro i
        by_cases h1 : i = v₁
        · subst h1; simp [hne]
        · by_cases h2 : i = v₂
          · subst h2; simp [h1]
          · simp [h1, h2]
      simp_rw [hterm]
      rw [Finset.sum_add_distrib]
      simp
    linarith
  set α := v v₁
  have hv2 : v v₂ = -α := by linarith
  set vU : Fin n → ℝ := fun i => if i ≠ v₁ ∧ i ≠ v₂ then v i else 0
  -- Degree identities for `v₁` and `v₂`
  set e12 : ℝ := if G.Adj v₁ v₂ then 1 else 0
  have hd1 : (G.degree v₁ : ℝ) = (C.card : ℝ) + (A.card : ℝ) + e12 := by
    rw [G.degree_eq_sum_if_adj (R := ℝ) v₁]
    have hsplit : ∑ j : Fin n, (if G.Adj v₁ j then (1 : ℝ) else 0) =
        (∑ j ∈ U, if G.Adj v₁ j then (1 : ℝ) else 0) + e12 := by
      have h1 : ∀ j : Fin n, (if G.Adj v₁ j then (1 : ℝ) else 0) =
          (if j ≠ v₁ ∧ j ≠ v₂ then (if G.Adj v₁ j then (1 : ℝ) else 0) else 0) +
          (if j = v₂ then (if G.Adj v₁ v₂ then (1 : ℝ) else 0) else 0) := by
        intro j
        by_cases hj1 : j = v₁
        · rw [hj1]; simp [hne]
        · by_cases hj2 : j = v₂
          · rw [hj2]; simp [hne.symm]
          · simp only [hj1, hj2, ne_eq, not_false_eq_true, and_self, ↓reduceIte, add_zero]
      conv_lhs => arg 2; ext j; rw [h1 j]
      rw [Finset.sum_add_distrib, ← Finset.sum_filter]
      simp [U, e12]
    rw [hsplit]
    have hCA : ∑ j ∈ U, (if G.Adj v₁ j then (1 : ℝ) else 0) = (C.card : ℝ) + (A.card : ℝ) := by
      have hC : (C.card : ℝ) = ∑ j ∈ U, if G.Adj v₁ j ∧ G.Adj v₂ j then (1 : ℝ) else 0 := by simp [C]
      have hA : (A.card : ℝ) = ∑ j ∈ U, if G.Adj v₁ j ∧ ¬ G.Adj v₂ j then (1 : ℝ) else 0 := by simp [A]
      rw [hC, hA, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro j _
      by_cases h1 : G.Adj v₁ j <;> by_cases h2 : G.Adj v₂ j <;> simp [h1, h2]
    linarith
  have hd2 : (G.degree v₂ : ℝ) = (C.card : ℝ) + (B.card : ℝ) + e12 := by
    rw [G.degree_eq_sum_if_adj (R := ℝ) v₂]
    have hsplit : ∑ j : Fin n, (if G.Adj v₂ j then (1 : ℝ) else 0) =
        (∑ j ∈ U, if G.Adj v₂ j then (1 : ℝ) else 0) + e12 := by
      have h1 : ∀ j : Fin n, (if G.Adj v₂ j then (1 : ℝ) else 0) =
          (if j ≠ v₁ ∧ j ≠ v₂ then (if G.Adj v₂ j then (1 : ℝ) else 0) else 0) +
          (if j = v₁ then (if G.Adj v₁ v₂ then (1 : ℝ) else 0) else 0) := by
        intro j
        by_cases hj2 : j = v₂
        · rw [hj2]; simp [hne.symm]
        · by_cases hj1 : j = v₁
          · rw [hj1]
            simp only [hne, ne_eq, not_true_eq_false, false_and, ↓reduceIte, zero_add]
            by_cases ha : G.Adj v₁ v₂
            · simp [ha, ha.symm]
            · have ha' : ¬ G.Adj v₂ v₁ := fun h => ha h.symm
              simp [ha, ha']
          · simp only [hj1, hj2, ne_eq, not_false_eq_true, and_self, ↓reduceIte, add_zero]
      conv_lhs => arg 2; ext j; rw [h1 j]
      rw [Finset.sum_add_distrib, ← Finset.sum_filter]
      simp [U, e12]
    rw [hsplit]
    have hCB : ∑ j ∈ U, (if G.Adj v₂ j then (1 : ℝ) else 0) = (C.card : ℝ) + (B.card : ℝ) := by
      have hC : (C.card : ℝ) = ∑ j ∈ U, if G.Adj v₁ j ∧ G.Adj v₂ j then (1 : ℝ) else 0 := by simp [C]
      have hB : (B.card : ℝ) = ∑ j ∈ U, if ¬ G.Adj v₁ j ∧ G.Adj v₂ j then (1 : ℝ) else 0 := by simp [B]
      rw [hC, hB, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro j _
      by_cases h1 : G.Adj v₁ j <;> by_cases h2 : G.Adj v₂ j <;> simp [h1, h2]
    linarith
  have h2delta : (G.degree v₁ : ℝ) + (G.degree v₂ : ℝ) - 2 * e12 = 2 * δ := by
    simp only [δ]; linarith
  -- Norm splitting: `v ⬝ᵥ v = 2 * α^2 + vU ⬝ᵥ vU`
  have hnorm : v ⬝ᵥ v = 2 * α ^ 2 + vU ⬝ᵥ vU := by
    simp only [dotProduct, vU]
    have hterm : ∀ i : Fin n, v i * v i =
        (if i = v₁ then α ^ 2 else 0) + (if i = v₂ then α ^ 2 else 0) +
        (if i ≠ v₁ ∧ i ≠ v₂ then v i else 0) * (if i ≠ v₁ ∧ i ≠ v₂ then v i else 0) := by
      intro i
      by_cases h1 : i = v₁
      · rw [h1]; simp [hne, α, sq]
      · by_cases h2 : i = v₂
        · rw [h2]; simp [hne.symm, hv2, sq]
        · simp only [h1, h2, ne_eq, not_false_eq_true, and_self, ↓reduceIte, zero_add]
    conv_lhs => arg 2; ext i; rw [hterm i]
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
    simp [two_mul]
  -- Cross sum `S = ∑_{i ∈ A} v i - ∑_{i ∈ B} v i`
  set S : ℝ := (∑ i ∈ A, v i) - (∑ i ∈ B, v i)
  -- Quadratic form splitting
  have hQsplit : v ⬝ᵥ (signlessLapMatrix G *ᵥ v) =
      2 * δ * α ^ 2 + 2 * α * S + vU ⬝ᵥ (subQ G v₁ v₂ *ᵥ vU) := by
    have hsubQ_eq : vU ⬝ᵥ (subQ G v₁ v₂ *ᵥ vU) =
        ∑ i ∈ U, ∑ j ∈ U, v i * signlessLapMatrix G i j * v j := by
      simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, subQ, Matrix.of_apply, vU, U,
        Finset.sum_filter]
      apply Finset.sum_congr rfl; intro i _
      by_cases hi : i ≠ v₁ ∧ i ≠ v₂
      · simp only [eq_true hi, true_and, ↓reduceIte]
        apply Finset.sum_congr rfl; intro j _
        by_cases hj : j ≠ v₁ ∧ j ≠ v₂
        · simp only [eq_true hj, ↓reduceIte]; ring
        · simp only [eq_false hj, ↓reduceIte, mul_zero]
      · simp only [eq_false hi, false_and, ↓reduceIte, zero_mul, Finset.sum_const_zero]
    have hfull : v ⬝ᵥ (signlessLapMatrix G *ᵥ v) =
        ∑ i : Fin n, ∑ j : Fin n, v i * signlessLapMatrix G i j * v j := by
      simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
      apply Finset.sum_congr rfl; intro i _
      apply Finset.sum_congr rfl; intro j _
      ring
    -- Split any sum over `Fin n` into `v₁`, `v₂`, and `U`
    have hsplit_sum : ∀ f : Fin n → ℝ, ∑ i : Fin n, f i = f v₁ + f v₂ + ∑ i ∈ U, f i := by
      intro f
      have hterm : ∀ i : Fin n, f i =
          (if i = v₁ then f i else 0) + (if i = v₂ then f i else 0) +
          (if i ≠ v₁ ∧ i ≠ v₂ then f i else 0) := by
        intro i
        by_cases h1 : i = v₁
        · rw [h1]; simp [hne]
        · by_cases h2 : i = v₂
          · rw [h2]; simp [hne.symm]
          · simp only [h1, h2, ne_eq, not_false_eq_true, and_self, ↓reduceIte, zero_add]
      conv_lhs => arg 2; ext i; rw [hterm i]
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, U, Finset.sum_filter]
    rw [hfull, hsubQ_eq]
    rw [hsplit_sum (fun i => ∑ j : Fin n, v i * signlessLapMatrix G i j * v j)]
    rw [hsplit_sum (fun j => v v₁ * signlessLapMatrix G v₁ j * v j)]
    rw [hsplit_sum (fun j => v v₂ * signlessLapMatrix G v₂ j * v j)]
    have hU_inner : ∑ i ∈ U, ∑ j : Fin n, v i * signlessLapMatrix G i j * v j =
        (∑ i ∈ U, v i * signlessLapMatrix G i v₁ * v v₁) +
        (∑ i ∈ U, v i * signlessLapMatrix G i v₂ * v v₂) +
        (∑ i ∈ U, ∑ j ∈ U, v i * signlessLapMatrix G i j * v j) := by
      simp_rw [hsplit_sum (fun j => v _ * signlessLapMatrix G _ j * v j)]
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
    rw [hU_inner]
    -- Evaluate `{v₁, v₂} × {v₁, v₂}` entries of `Q(G)`
    have hQ11 : signlessLapMatrix G v₁ v₁ = (G.degree v₁ : ℝ) := by
      simp [signlessLapMatrix, SimpleGraph.degMatrix, SimpleGraph.adjMatrix_apply]
    have hQ22 : signlessLapMatrix G v₂ v₂ = (G.degree v₂ : ℝ) := by
      simp [signlessLapMatrix, SimpleGraph.degMatrix, SimpleGraph.adjMatrix_apply]
    have hQ12 : signlessLapMatrix G v₁ v₂ = e12 := by
      simp [signlessLapMatrix, SimpleGraph.degMatrix, SimpleGraph.adjMatrix_apply, hne, e12]
    have hQ21 : signlessLapMatrix G v₂ v₁ = e12 := by
      have hsym : signlessLapMatrix G v₂ v₁ = signlessLapMatrix G v₁ v₂ := by
        have := congrFun (congrFun (isHermitian_signlessLapMatrix G) v₁) v₂
        simpa [Matrix.conjTranspose_apply] using this
      rw [hsym, hQ12]
    -- Evaluate `{v₁, v₂} × U` cross terms
    have hcross1 : (∑ j ∈ U, v v₁ * signlessLapMatrix G v₁ j * v j) +
        (∑ j ∈ U, v v₂ * signlessLapMatrix G v₂ j * v j) = α * S := by
      rw [← Finset.sum_add_distrib]
      have hA_sum : ∑ j ∈ A, v j = ∑ j ∈ U, if G.Adj v₁ j ∧ ¬ G.Adj v₂ j then v j else 0 := by
        simp [A, Finset.sum_filter]
      have hB_sum : ∑ j ∈ B, v j = ∑ j ∈ U, if ¬ G.Adj v₁ j ∧ G.Adj v₂ j then v j else 0 := by
        simp [B, Finset.sum_filter]
      rw [show α * S = ∑ j ∈ U, α * ((if G.Adj v₁ j ∧ ¬ G.Adj v₂ j then v j else 0) -
          (if ¬ G.Adj v₁ j ∧ G.Adj v₂ j then v j else 0)) by
        rw [← Finset.mul_sum, Finset.sum_sub_distrib, ← hA_sum, ← hB_sum]]
      apply Finset.sum_congr rfl; intro j hj
      have hj' : j ≠ v₁ ∧ j ≠ v₂ := (Finset.mem_filter.mp hj).2
      have hQ1j : signlessLapMatrix G v₁ j = if G.Adj v₁ j then 1 else 0 := by
        simp [signlessLapMatrix, SimpleGraph.degMatrix, SimpleGraph.adjMatrix_apply, hj'.1.symm]
      have hQ2j : signlessLapMatrix G v₂ j = if G.Adj v₂ j then 1 else 0 := by
        simp [signlessLapMatrix, SimpleGraph.degMatrix, SimpleGraph.adjMatrix_apply, hj'.2.symm]
      rw [hQ1j, hQ2j, hv2]
      by_cases ha1 : G.Adj v₁ j <;> by_cases ha2 : G.Adj v₂ j <;> simp [ha1, ha2, α]
    have hcross2 : (∑ i ∈ U, v i * signlessLapMatrix G i v₁ * v v₁) +
        (∑ i ∈ U, v i * signlessLapMatrix G i v₂ * v v₂) = α * S := by
      have hsym : ∀ i : Fin n, ∀ k : Fin n,
          v i * signlessLapMatrix G i k * v k = v k * signlessLapMatrix G k i * v i := by
        intro i k
        have h := congrFun (congrFun (isHermitian_signlessLapMatrix G) k) i
        simp only [Matrix.conjTranspose_apply, star_trivial] at h
        rw [h]; ring
      simp_rw [hsym _ v₁, hsym _ v₂]
      exact hcross1
    rw [hv2] at hcross1 hcross2
    rw [hQ11, hQ22, hQ12, hQ21, hv2]
    have hquad_part : v v₁ * (G.degree v₁ : ℝ) * v v₁ + v v₁ * e12 * -α +
        (-α * e12 * v v₁ + -α * (G.degree v₂ : ℝ) * -α) = 2 * δ * α ^ 2 := by
      have : v v₁ = α := rfl
      rw [this]
      have : α * (G.degree v₁ : ℝ) * α + α * e12 * -α + (-α * e12 * α + -α * (G.degree v₂ : ℝ) * -α) =
          ((G.degree v₁ : ℝ) + (G.degree v₂ : ℝ) - 2 * e12) * α ^ 2 := by ring
      rw [this, h2delta]
    linarith only [hcross1, hcross2, hquad_part]
  -- Bound `vU ⬝ᵥ (subQ *ᵥ vU) ≤ ρ * (vU ⬝ᵥ vU)`
  have hRU_le : vU ⬝ᵥ (subQ G v₁ v₂ *ᵥ vU) ≤ ρ * (vU ⬝ᵥ vU) :=
    quadForm_le_eigVal_zero (isHermitian_subQ G v₁ v₂) (by omega) vU
  -- Cauchy–Schwarz: `S^2 ≤ s * (vU ⬝ᵥ vU)`
  have hCS : S ^ 2 ≤ s * (vU ⬝ᵥ vU) := by
    have hdisj : Disjoint A B := by
      rw [Finset.disjoint_filter]
      intro i _ h1 h2; exact h2.1 h1.1
    have hsub : A ∪ B ⊆ U := by
      intro i hi
      rcases Finset.mem_union.mp hi with hA | hB
      · exact (Finset.mem_filter.mp hA).1
      · exact (Finset.mem_filter.mp hB).1
    have hcard : ((A ∪ B).card : ℝ) = s := by
      rw [Finset.card_union_of_disjoint hdisj, Nat.cast_add]
    set g : Fin n → ℝ := fun i => if i ∈ A then 1 else -1
    have hS_eq : S = ∑ i ∈ A ∪ B, g i * v i := by
      rw [Finset.sum_union hdisj]
      have h1 : ∑ i ∈ A, g i * v i = ∑ i ∈ A, v i := by
        apply Finset.sum_congr rfl; intro i hi; simp [g, hi]
      have h2 : ∑ i ∈ B, g i * v i = -(∑ i ∈ B, v i) := by
        rw [← Finset.sum_neg_distrib]
        apply Finset.sum_congr rfl; intro i hi
        have hnotA : i ∉ A := Finset.disjoint_right.mp hdisj hi
        simp [g, hnotA]
      rw [h1, h2]; ring
    have hcs_fin := Finset.sum_mul_sq_le_sq_mul_sq (A ∪ B) g v
    have hg_sq : ∑ i ∈ A ∪ B, (g i) ^ 2 = s := by
      have : ∀ i ∈ A ∪ B, (g i) ^ 2 = 1 := by
        intro i _; dsimp [g]; split_ifs <;> norm_num
      rw [Finset.sum_congr rfl this]
      simpa using hcard
    have hv_sq : ∑ i ∈ A ∪ B, (v i) ^ 2 ≤ vU ⬝ᵥ vU := by
      have hU_sq : ∑ i ∈ U, (v i) ^ 2 = vU ⬝ᵥ vU := by
        simp only [dotProduct, vU, U, Finset.sum_filter]
        apply Finset.sum_congr rfl; intro i _
        split_ifs <;> ring
      rw [← hU_sq]
      exact Finset.sum_le_sum_of_subset_of_nonneg hsub (fun i _ _ => sq_nonneg _)
    rw [hS_eq]
    calc
      (∑ i ∈ A ∪ B, g i * v i) ^ 2 ≤ (∑ i ∈ A ∪ B, (g i) ^ 2) * (∑ i ∈ A ∪ B, (v i) ^ 2) := hcs_fin
      _ = s * (∑ i ∈ A ∪ B, (v i) ^ 2) := by rw [hg_sq]
      _ ≤ s * (vU ⬝ᵥ vU) := mul_le_mul_of_nonneg_left hv_sq (by positivity)
  -- Now finish cleanly via `(s * α - (δ - ρ) * S)^2 ≥ 0`
  have hgap_pos : 0 < δ - ρ := by linarith
  have hs_nn : 0 ≤ s := by positivity
  have hvU_nn : 0 ≤ vU ⬝ᵥ vU := by
    simp only [dotProduct]
    exact Finset.sum_nonneg (fun i _ => mul_self_nonneg _)
  have hcross_bound : 2 * α * S ≤ s / (δ - ρ) * α ^ 2 + (δ - ρ) * (vU ⬝ᵥ vU) := by
    by_cases hs0 : s = 0
    · have hS0 : S = 0 := by
        have hS2 : S ^ 2 ≤ 0 := by rw [hs0, zero_mul] at hCS; exact hCS
        nlinarith only [hS2, sq_nonneg S]
      rw [hs0, hS0]
      simp only [mul_zero, zero_div, zero_mul, zero_add]
      exact mul_nonneg (le_of_lt hgap_pos) hvU_nn
    · have hs_pos : 0 < s := lt_of_le_of_ne hs_nn (Ne.symm hs0)
      have h1 : 0 ≤ (s * α - (δ - ρ) * S) ^ 2 := sq_nonneg _
      have h2 : 2 * s * (δ - ρ) * α * S ≤ s ^ 2 * α ^ 2 + (δ - ρ) ^ 2 * S ^ 2 := by
        nlinarith only [h1]
      have h3 : (δ - ρ) ^ 2 * S ^ 2 ≤ (δ - ρ) ^ 2 * (s * (vU ⬝ᵥ vU)) :=
        mul_le_mul_of_nonneg_left hCS (sq_nonneg _)
      have h4 : 2 * s * (δ - ρ) * (α * S) ≤
          s * (δ - ρ) * (s / (δ - ρ) * α ^ 2 + (δ - ρ) * (vU ⬝ᵥ vU)) := by
        have hcancel : s * (δ - ρ) * (s / (δ - ρ) * α ^ 2 + (δ - ρ) * (vU ⬝ᵥ vU)) =
            s ^ 2 * α ^ 2 + (δ - ρ) ^ 2 * (s * (vU ⬝ᵥ vU)) := by
          field_simp [ne_of_gt hgap_pos]
        rw [hcancel]; linarith only [h2, h3]
      have hprod_pos : 0 < s * (δ - ρ) := mul_pos hs_pos hgap_pos
      nlinarith only [h4, hprod_pos]
  have hRHS_expand : (δ + s / (2 * (δ - ρ))) * (2 * α ^ 2 + vU ⬝ᵥ vU) =
      2 * δ * α ^ 2 + s / (δ - ρ) * α ^ 2 + δ * (vU ⬝ᵥ vU) +
        s / (2 * (δ - ρ)) * (vU ⬝ᵥ vU) := by
    field_simp [ne_of_gt hgap_pos]; ring
  have hbonus : 0 ≤ s / (2 * (δ - ρ)) * (vU ⬝ᵥ vU) := by positivity
  rw [hQsplit, hnorm, hRHS_expand]
  linarith only [hRU_le, hcross_bound, hbonus]

-- ============================================================================
-- 4. MAIN END-TO-END THEOREM FOR ALL n ≥ 100 TO ∞ (UNCONDITIONAL!)
-- ============================================================================

/-- Pure real algebraic core of the `n ≥ 100` asymptotic theorem (keeps `nlinarith` context tiny). -/
lemma asymptotic_algebra_real (n R L delta rho x s q2 : ℝ)
    (hR_ge : 14 ≤ R)
    (hR_sq : R ^ 2 = 2 * n - 4)
    (hL_nn : 0 ≤ L) (hL_lt : L < R)
    (hx_lt : x < R + 1) (hs_le : s ≤ 2 * x)
    (hdelta : delta = (n - 2) - x)
    (hL_sq : R ^ 2 - 3 * x ≤ L ^ 2)
    (hrho_sq : rho ^ 2 < (5 / 2 : ℝ) * R ^ 3 - R ^ 2)
    (hq2_proj : rho < delta → q2 ≤ delta + s / (2 * (delta - rho))) :
    q2 - L < (n - 2) - R := by
  have hx_pos : 0 < x := by
    by_contra hx_le
    push Not at hx_le
    have hR2_le_L2 : R ^ 2 ≤ L ^ 2 := by linarith
    have : R ≤ L := by nlinarith
    linarith
  have hL_gt_12 : 12 < L := by
    have hsq14 : 0 ≤ (R - 14) ^ 2 := sq_nonneg _
    have h144 : (144 : ℝ) < L ^ 2 := by nlinarith
    nlinarith
  have hRL_bound : R - L < (3 / 26 : ℝ) * x := by
    have hsum_gt : 26 < R + L := by linarith
    have hdiff_pos : 0 < R - L := by linarith
    nlinarith
  obtain ⟨hgap_sq, hgap_pos⟩ := asymptotic_gap_gt_4_thirds_real R hR_ge
  have hrho_lt : rho < R ^ 2 / 2 - R - 7 / 3 := by
    by_contra h
    push Not at h
    nlinarith
  have hdelta_rho : (4 / 3 : ℝ) < delta - rho := by
    have hdelta_gt : R ^ 2 / 2 - R - 1 < delta := by linarith
    linarith
  have hq2 := hq2_proj (by linarith)
  have hproj_lt : s / (2 * (delta - rho)) < (3 / 4 : ℝ) * x := by
    have h2gap_pos : 0 < 2 * (delta - rho) := by linarith
    rw [div_lt_iff₀ h2gap_pos]
    nlinarith
  linarith

/-- **Main Asymptotic Theorem (End-to-End in Mathlib):**
    For EVERY simple graph `G` of order `n ≥ 100`,
        `q₂(G) - λ₁(G) ≤ n - 2 - √(2n - 4)`.
    Zero `sorry`s, zero paper glue, directly on `SimpleGraph (Fin n)` and
    Mathlib's real eigenvalues `Matrix.IsHermitian`. -/
theorem cvetkovic_conjecture_n_ge_100 {n : ℕ} (hn : 100 ≤ n)
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    q2 G (by omega) - lambda1 G (by omega) ≤ (n : ℝ) - 2 - Real.sqrt (2 * (n : ℝ) - 4) := by
  set R : ℝ := Real.sqrt (2 * (n : ℝ) - 4)
  set L : ℝ := lambda1 G (by omega)
  have h2n4_nn : (0 : ℝ) ≤ 2 * (n : ℝ) - 4 := by
    have : (100 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have hR_sq : R ^ 2 = 2 * (n : ℝ) - 4 := Real.sq_sqrt h2n4_nn
  have hR_ge : 14 ≤ R := by
    have h196 : (196 : ℝ) ≤ 2 * (n : ℝ) - 4 := by
      have : (100 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      linarith
    have h14 : (14 : ℝ) = Real.sqrt 196 := by
      rw [show (196 : ℝ) = 14 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [h14]
    exact Real.sqrt_le_sqrt h196
  -- Case 1: L ≥ R
  by_cases hCase1 : R ≤ L
  · exact case1_cvetkovic G (by omega) hCase1
  push Not at hCase1
  -- Pick a vertex `v₁` of maximum degree
  have hne_univ : (Finset.univ : Finset (Fin n)).Nonempty :=
    ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  obtain ⟨v₁, _, hv1_max⟩ := Finset.exists_max_image Finset.univ (fun u => G.degree u) hne_univ
  -- Subcase 2a: every `u ≠ v₁` has degree ≤ n - 2 - R
  by_cases hSub2a : ∀ u : Fin n, u ≠ v₁ → (G.degree u : ℝ) ≤ (n : ℝ) - 2 - R
  · exact subcase2a_cvetkovic G (by omega) v₁ hSub2a
  push Not at hSub2a
  obtain ⟨v₂, hne21, hd2_gt⟩ := hSub2a
  have hne : v₁ ≠ v₂ := hne21.symm
  have hd1_ge_d2 : (G.degree v₂ : ℝ) ≤ (G.degree v₁ : ℝ) := by
    exact_mod_cast hv1_max v₂ (Finset.mem_univ v₂)
  have hd1_gt : (n : ℝ) - 2 - R < (G.degree v₁ : ℝ) := lt_of_lt_of_le hd2_gt hd1_ge_d2
  -- Setup partition `U = C ⊔ A ⊔ B ⊔ T`
  set U := Finset.univ.filter (fun u : Fin n => u ≠ v₁ ∧ u ≠ v₂)
  set C := U.filter (fun u => G.Adj v₁ u ∧ G.Adj v₂ u)
  set A := U.filter (fun u => G.Adj v₁ u ∧ ¬ G.Adj v₂ u)
  set B := U.filter (fun u => ¬ G.Adj v₁ u ∧ G.Adj v₂ u)
  set T := U.filter (fun u => ¬ G.Adj v₁ u ∧ ¬ G.Adj v₂ u)
  set c : ℝ := (C.card : ℝ)
  set a : ℝ := (A.card : ℝ)
  set b : ℝ := (B.card : ℝ)
  set t : ℝ := (T.card : ℝ)
  set s : ℝ := a + b
  set δ : ℝ := c + s / 2
  set x : ℝ := ((n : ℝ) - 2) - δ
  set e12 : ℝ := if G.Adj v₁ v₂ then 1 else 0
  -- Partition cardinalities
  have hU_card : (U.card : ℝ) = (n : ℝ) - 2 := by
    have h1 : ∑ _i : Fin n, (1 : ℝ) = (1 : ℝ) + (1 : ℝ) + ∑ _i ∈ U, (1 : ℝ) := by
      have hterm : ∀ i : Fin n, (1 : ℝ) =
          (if i = v₁ then (1 : ℝ) else 0) + (if i = v₂ then (1 : ℝ) else 0) +
          (if i ≠ v₁ ∧ i ≠ v₂ then (1 : ℝ) else 0) := by
        intro i
        by_cases h1 : i = v₁
        · rw [h1]; simp [hne]
        · by_cases h2 : i = v₂
          · rw [h2]; simp [hne.symm]
          · simp [h1, h2]
      conv_lhs => arg 2; ext i; rw [hterm i]
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
      simp [U]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at h1
    linarith
  have hpart_card : c + a + b + t = (n : ℝ) - 2 := by
    rw [← hU_card]
    have hC : c = ∑ i ∈ U, if G.Adj v₁ i ∧ G.Adj v₂ i then (1 : ℝ) else 0 := by simp [c, C]
    have hA : a = ∑ i ∈ U, if G.Adj v₁ i ∧ ¬ G.Adj v₂ i then (1 : ℝ) else 0 := by simp [a, A]
    have hB : b = ∑ i ∈ U, if ¬ G.Adj v₁ i ∧ G.Adj v₂ i then (1 : ℝ) else 0 := by simp [b, B]
    have hT : t = ∑ i ∈ U, if ¬ G.Adj v₁ i ∧ ¬ G.Adj v₂ i then (1 : ℝ) else 0 := by simp [t, T]
    rw [hC, hA, hB, hT, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    have h1 : ∑ _i ∈ U, (1 : ℝ) = (U.card : ℝ) := by simp
    rw [← h1]
    apply Finset.sum_congr rfl; intro i _
    by_cases h1 : G.Adj v₁ i <;> by_cases h2 : G.Adj v₂ i <;> simp [h1, h2]
  -- Degree formulas for `v₁, v₂`
  have hd1_eq : (G.degree v₁ : ℝ) = c + a + e12 := by
    rw [G.degree_eq_sum_if_adj (R := ℝ) v₁]
    have h1 : ∀ j : Fin n, (if G.Adj v₁ j then (1 : ℝ) else 0) =
        (if j ≠ v₁ ∧ j ≠ v₂ then (if G.Adj v₁ j then (1 : ℝ) else 0) else 0) +
        (if j = v₂ then (if G.Adj v₁ v₂ then (1 : ℝ) else 0) else 0) := by
      intro j
      by_cases hj1 : j = v₁
      · rw [hj1]; simp [hne]
      · by_cases hj2 : j = v₂
        · rw [hj2]; simp [hne.symm]
        · simp only [hj1, hj2, ne_eq, not_false_eq_true, and_self, ↓reduceIte, add_zero]
    conv_lhs => arg 2; ext j; rw [h1 j]
    rw [Finset.sum_add_distrib, ← Finset.sum_filter]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    have hCA : ∑ j ∈ U, (if G.Adj v₁ j then (1 : ℝ) else 0) = c + a := by
      have hC : c = ∑ j ∈ U, if G.Adj v₁ j ∧ G.Adj v₂ j then (1 : ℝ) else 0 := by simp [c, C]
      have hA : a = ∑ j ∈ U, if G.Adj v₁ j ∧ ¬ G.Adj v₂ j then (1 : ℝ) else 0 := by simp [a, A]
      rw [hC, hA, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro j _
      by_cases h1 : G.Adj v₁ j <;> by_cases h2 : G.Adj v₂ j <;> simp [h1, h2]
    change (∑ j ∈ U, if G.Adj v₁ j then (1 : ℝ) else 0) + e12 = c + a + e12
    linarith
  have hd2_eq : (G.degree v₂ : ℝ) = c + b + e12 := by
    rw [G.degree_eq_sum_if_adj (R := ℝ) v₂]
    have h1 : ∀ j : Fin n, (if G.Adj v₂ j then (1 : ℝ) else 0) =
        (if j ≠ v₁ ∧ j ≠ v₂ then (if G.Adj v₂ j then (1 : ℝ) else 0) else 0) +
        (if j = v₁ then (if G.Adj v₁ v₂ then (1 : ℝ) else 0) else 0) := by
      intro j
      by_cases hj2 : j = v₂
      · rw [hj2]; simp [hne.symm]
      · by_cases hj1 : j = v₁
        · rw [hj1]
          simp only [hne, ne_eq, not_true_eq_false, false_and, ↓reduceIte, zero_add]
          by_cases ha : G.Adj v₁ v₂
          · simp [ha, ha.symm]
          · have ha' : ¬ G.Adj v₂ v₁ := fun h => ha h.symm
            simp [ha, ha']
        · simp only [hj1, hj2, ne_eq, not_false_eq_true, and_self, ↓reduceIte, add_zero]
    conv_lhs => arg 2; ext j; rw [h1 j]
    rw [Finset.sum_add_distrib, ← Finset.sum_filter]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    have hCB : ∑ j ∈ U, (if G.Adj v₂ j then (1 : ℝ) else 0) = c + b := by
      have hC : c = ∑ j ∈ U, if G.Adj v₁ j ∧ G.Adj v₂ j then (1 : ℝ) else 0 := by simp [c, C]
      have hB : b = ∑ j ∈ U, if ¬ G.Adj v₁ j ∧ G.Adj v₂ j then (1 : ℝ) else 0 := by simp [b, B]
      rw [hC, hB, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro j _
      by_cases h1 : G.Adj v₁ j <;> by_cases h2 : G.Adj v₂ j <;> simp [h1, h2]
    change (∑ j ∈ U, if G.Adj v₂ j then (1 : ℝ) else 0) + e12 = c + b + e12
    linarith
  have he12_le : e12 ≤ 1 := by dsimp [e12]; split_ifs <;> norm_num
  have hs_le : s ≤ 2 * x := by
    have ht_nn : 0 ≤ t := by positivity
    simp only [x, δ, s]; linarith
  have hx_lt : x < R + 1 := by
    simp only [x, δ, s]; linarith
  -- Step 1: Two-vertex Krylov lower bound `R^2 - 3x ≤ L^2`
  have hL_sq_raw := two_vertex_lambda1_sq_lower G (by omega) v₁ v₂ hne
  have hL_sq : R ^ 2 - 3 * x ≤ L ^ 2 := by
    have h1 : 2 * c + s / 2 ≤ L ^ 2 := hL_sq_raw
    have h2 : 2 * c + s / 2 = R ^ 2 - 2 * x - s / 2 := by
      simp only [x, δ, s]; linarith
    linarith
  -- Step 2: Upper bound on `ρ = λ_max(subQ G v₁ v₂)` via Hofmeister + Frobenius norm
  set ρ : ℝ := eigVal (isHermitian_subQ G v₁ v₂) ⟨0, by omega⟩
  have hFrob := sq_eigVal_zero_le_sum_sq_entries (isHermitian_subQ G v₁ v₂) (by omega)
  have hFrob_eq : ∑ i : Fin n, ∑ j : Fin n, (subQ G v₁ v₂ i j) ^ 2 =
      (∑ u ∈ U, (G.degree u : ℝ) ^ 2) +
      (∑ u ∈ U, ∑ w ∈ U, if G.Adj u w then (1 : ℝ) else 0) := by
    have h1 : ∑ i : Fin n, ∑ j : Fin n, (subQ G v₁ v₂ i j) ^ 2 =
        ∑ i ∈ U, ∑ j ∈ U, (signlessLapMatrix G i j) ^ 2 := by
      simp only [subQ, Matrix.of_apply, U, Finset.sum_filter]
      apply Finset.sum_congr rfl; intro i _
      by_cases hi : i ≠ v₁ ∧ i ≠ v₂
      · simp only [eq_true hi, true_and, ↓reduceIte]
        apply Finset.sum_congr rfl; intro j _
        by_cases hj : j ≠ v₁ ∧ j ≠ v₂
        · simp only [eq_true hj, ↓reduceIte]
        · simp only [eq_false hj, ↓reduceIte, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
      · simp only [eq_false hi, false_and, ↓reduceIte, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
          zero_pow, Finset.sum_const_zero]
    rw [h1, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro i hi
    have hterm : ∀ j ∈ U, (signlessLapMatrix G i j) ^ 2 =
        (if j = i then (G.degree i : ℝ) ^ 2 else 0) + (if G.Adj i j then (1 : ℝ) else 0) := by
      intro j _
      simp only [signlessLapMatrix, Matrix.add_apply, SimpleGraph.degMatrix,
        Matrix.diagonal_apply, SimpleGraph.adjMatrix_apply]
      by_cases hij : j = i
      · rw [hij]; simp
      · have hij' : i ≠ j := Ne.symm hij
        simp only [hij, hij', ↓reduceIte, zero_add]
        by_cases ha : G.Adj i j <;> simp [ha]
    rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib]
    simp [hi]
  have hS2_U : ∑ u ∈ U, (G.degree u : ℝ) ^ 2 < 2 * R ^ 3 := by
    have hHof := hofmeister_ineq G (by omega)
    have hsplit_S2 : ∑ i : Fin n, (G.degree i : ℝ) ^ 2 =
        (G.degree v₁ : ℝ) ^ 2 + (G.degree v₂ : ℝ) ^ 2 + ∑ u ∈ U, (G.degree u : ℝ) ^ 2 := by
      have hterm : ∀ i : Fin n, (G.degree i : ℝ) ^ 2 =
          (if i = v₁ then (G.degree i : ℝ) ^ 2 else 0) +
          (if i = v₂ then (G.degree i : ℝ) ^ 2 else 0) +
          (if i ≠ v₁ ∧ i ≠ v₂ then (G.degree i : ℝ) ^ 2 else 0) := by
        intro i
        by_cases h1 : i = v₁
        · rw [h1]; simp [hne]
        · by_cases h2 : i = v₂
          · rw [h2]; simp [hne.symm]
          · simp only [h1, h2, ne_eq, not_false_eq_true, and_self, ↓reduceIte, zero_add]
      conv_lhs => arg 2; ext i; rw [hterm i]
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, U, Finset.sum_filter]
    have hbase_pos : 0 < R ^ 2 / 2 - R := by nlinarith only [hR_ge]
    have hbase_eq : (n : ℝ) - 2 - R = R ^ 2 / 2 - R := by linarith only [hR_sq]
    have hd1_sq : (R ^ 2 / 2 - R) ^ 2 < (G.degree v₁ : ℝ) ^ 2 := by
      rw [hbase_eq] at hd1_gt; nlinarith only [hd1_gt, hbase_pos]
    have hd2_sq : (R ^ 2 / 2 - R) ^ 2 < (G.degree v₂ : ℝ) ^ 2 := by
      rw [hbase_eq] at hd2_gt; nlinarith only [hd2_gt, hbase_pos]
    have hL_nn : 0 ≤ L := lambda1_nonneg G (by omega)
    have hnL2 : (n : ℝ) * L ^ 2 < (n : ℝ) * R ^ 2 := by
      have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
      have hL2R2 : L ^ 2 < R ^ 2 := by nlinarith only [hCase1, hL_nn]
      exact mul_lt_mul_of_pos_left hL2R2 hn_pos
    have hgold : (n : ℝ) * R ^ 2 - 2 * (R ^ 2 / 2 - R) ^ 2 = 2 * R ^ 3 := by
      have hn_eq : (n : ℝ) = R ^ 2 / 2 + 2 := by linarith only [hR_sq]
      rw [hn_eq]; ring
    linarith only [hHof, hsplit_S2, hd1_sq, hd2_sq, hnL2, hgold]
  have h2mH : ∑ u ∈ U, ∑ w ∈ U, (if G.Adj u w then (1 : ℝ) else 0) < R ^ 3 / 2 - R ^ 2 := by
    have h2m_le := sum_degrees_le_n_lambda1 G (by omega)
    have h2m_eq : ∑ i : Fin n, (G.degree i : ℝ) =
        2 * ((G.degree v₁ : ℝ) + (G.degree v₂ : ℝ) - e12) +
        ∑ u ∈ U, ∑ w ∈ U, (if G.Adj u w then (1 : ℝ) else 0) := by
      have h1 : ∀ i : Fin n, (G.degree i : ℝ) =
          ∑ j : Fin n, if G.Adj i j then (1 : ℝ) else 0 := fun i => G.degree_eq_sum_if_adj i
      simp_rw [h1]
      have hsplit : ∀ f : Fin n → ℝ, ∑ i : Fin n, f i = f v₁ + f v₂ + ∑ i ∈ U, f i := by
        intro f
        have hterm : ∀ i : Fin n, f i =
            (if i = v₁ then f i else 0) + (if i = v₂ then f i else 0) +
            (if i ≠ v₁ ∧ i ≠ v₂ then f i else 0) := by
          intro i
          by_cases h1 : i = v₁
          · rw [h1]; simp [hne]
          · by_cases h2 : i = v₂
            · rw [h2]; simp [hne.symm]
            · simp only [h1, h2, ne_eq, not_false_eq_true, and_self, ↓reduceIte, zero_add]
        conv_lhs => arg 2; ext i; rw [hterm i]
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
        simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, U, Finset.sum_filter]
      rw [hsplit (fun i => ∑ j : Fin n, if G.Adj i j then (1 : ℝ) else 0)]
      have hU_split : ∑ i ∈ U, ∑ j : Fin n, (if G.Adj i j then (1 : ℝ) else 0) =
          (∑ i ∈ U, if G.Adj i v₁ then (1 : ℝ) else 0) +
          (∑ i ∈ U, if G.Adj i v₂ then (1 : ℝ) else 0) +
          (∑ i ∈ U, ∑ j ∈ U, if G.Adj i j then (1 : ℝ) else 0) := by
        simp_rw [hsplit (fun j => if G.Adj _ j then (1 : ℝ) else 0)]
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
      rw [hU_split]
      have hv1_sum : ∑ j : Fin n, (if G.Adj v₁ j then (1 : ℝ) else 0) = (G.degree v₁ : ℝ) :=
        (G.degree_eq_sum_if_adj v₁).symm
      have hv2_sum : ∑ j : Fin n, (if G.Adj v₂ j then (1 : ℝ) else 0) = (G.degree v₂ : ℝ) :=
        (G.degree_eq_sum_if_adj v₂).symm
      have hUv1 : ∑ i ∈ U, (if G.Adj i v₁ then (1 : ℝ) else 0) = (G.degree v₁ : ℝ) - e12 := by
        have hsym : ∑ i ∈ U, (if G.Adj i v₁ then (1 : ℝ) else 0) =
            ∑ i ∈ U, (if G.Adj v₁ i then (1 : ℝ) else 0) := by
          apply Finset.sum_congr rfl; intro i _
          by_cases ha : G.Adj v₁ i
          · simp [ha, ha.symm]
          · have ha' : ¬ G.Adj i v₁ := fun h => ha h.symm
            simp [ha, ha']
        rw [hsym, ← hv1_sum, hsplit (fun j => if G.Adj v₁ j then (1 : ℝ) else 0)]
        simp [e12]
      have hUv2 : ∑ i ∈ U, (if G.Adj i v₂ then (1 : ℝ) else 0) = (G.degree v₂ : ℝ) - e12 := by
        have hsym : ∑ i ∈ U, (if G.Adj i v₂ then (1 : ℝ) else 0) =
            ∑ i ∈ U, (if G.Adj v₂ i then (1 : ℝ) else 0) := by
          apply Finset.sum_congr rfl; intro i _
          by_cases ha : G.Adj v₂ i
          · simp [ha, ha.symm]
          · have ha' : ¬ G.Adj i v₂ := fun h => ha h.symm
            simp [ha, ha']
        rw [hsym, ← hv2_sum, hsplit (fun j => if G.Adj v₂ j then (1 : ℝ) else 0)]
        have he21 : (if G.Adj v₂ v₁ then (1 : ℝ) else 0) = e12 := by
          by_cases ha : G.Adj v₁ v₂
          · simp [ha, ha.symm, e12]
          · have ha' : ¬ G.Adj v₂ v₁ := fun h => ha h.symm
            simp [ha, ha', e12]
        simp [he21]
      rw [hv1_sum, hv2_sum, hUv1, hUv2]; ring
    have hnL_lt : (n : ℝ) * L < (n : ℝ) * R :=
      mul_lt_mul_of_pos_left hCase1 (by positivity)
    have hnR_eq : (n : ℝ) * R = R ^ 3 / 2 + 2 * R := by
      have hn_eq : (n : ℝ) = R ^ 2 / 2 + 2 := by linarith only [hR_sq]
      rw [hn_eq]; ring
    have hR2_quad : 0 < R ^ 2 - 6 * R - 2 := by nlinarith only [hR_ge]
    have hd_sum : R ^ 2 - 2 * R - 1 < (G.degree v₁ : ℝ) + (G.degree v₂ : ℝ) - e12 := by
      linarith only [hd1_gt, hd2_gt, he12_le, hR_sq]
    linarith only [h2m_le, h2m_eq, hnL_lt, hnR_eq, hR2_quad, hd_sum]
  have hrho_sq : ρ ^ 2 < (5 / 2 : ℝ) * R ^ 3 - R ^ 2 := by
    have : ρ ^ 2 ≤ ∑ i : Fin n, ∑ j : Fin n, (subQ G v₁ v₂ i j) ^ 2 := hFrob
    linarith only [this, hFrob_eq, hS2_U, h2mH]
  -- Step 3 & 4: Finish cleanly via `asymptotic_algebra_real`
  exact le_of_lt <| asymptotic_algebra_real (n : ℝ) R L δ ρ x s (q2 G (by omega))
    hR_ge hR_sq (lambda1_nonneg G (by omega)) hCase1 hx_lt hs_le
    (by simp only [x]; ring) hL_sq hrho_sq
    (fun hgap => q2_le_block_proj_two_vertex G (by omega) v₁ v₂ hne hgap)

end CvetkovicMathlib
