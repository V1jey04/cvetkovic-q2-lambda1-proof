import Mathlib.Combinatorics.SimpleGraph.LapMatrix
import CvetkovicMathlib.SpectralTools

open scoped Matrix BigOperators

namespace CvetkovicMathlib

variable {n : ℕ}

/-- The signless Laplacian matrix `Q(G) = D(G) + A(G)` of a simple graph `G` on `Fin n`. -/
def signlessLapMatrix (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] : Matrix (Fin n) (Fin n) ℝ :=
  G.degMatrix ℝ + G.adjMatrix ℝ

lemma isHermitian_signlessLapMatrix (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    (signlessLapMatrix G).IsHermitian := by
  unfold signlessLapMatrix
  exact (G.isHermitian_degMatrix (R := ℝ)).add (G.isHermitian_adjMatrix ℝ)

/-- Largest adjacency eigenvalue (spectral radius) `λ₁(G)`. -/
noncomputable def lambda1 (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (hn : 0 < n) : ℝ :=
  eigVal (G.isHermitian_adjMatrix ℝ) ⟨0, hn⟩

/-- Largest signless Laplacian eigenvalue `q₁(G)`. -/
noncomputable def q1 (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (hn : 0 < n) : ℝ :=
  eigVal (isHermitian_signlessLapMatrix G) ⟨0, hn⟩

/-- Second largest signless Laplacian eigenvalue `q₂(G)`. -/
noncomputable def q2 (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (hn : 2 ≤ n) : ℝ :=
  eigVal (isHermitian_signlessLapMatrix G) ⟨1, by omega⟩

lemma adjMatrix_nonneg (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (i j : Fin n) :
    0 ≤ G.adjMatrix ℝ i j := by
  simp [SimpleGraph.adjMatrix_apply]
  split_ifs <;> norm_num

lemma lambda1_nonneg (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (hn : 0 < n) :
    0 ≤ lambda1 G hn := by
  have h := abs_eigVal_le_eigVal_zero_of_nonneg (G.isHermitian_adjMatrix ℝ) hn
    (adjMatrix_nonneg G) ⟨0, hn⟩
  exact le_trans (abs_nonneg _) h

/-- `2 * vᵀ Q(G) v = ∑ i, ∑ j, if G.Adj i j then (v i + v j)^2 else 0`. -/
lemma signlessLapMatrix_quadForm (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (v : Fin n → ℝ) :
    2 * (v ⬝ᵥ (signlessLapMatrix G *ᵥ v)) =
      ∑ i : Fin n, ∑ j : Fin n, if G.Adj i j then (v i + v j) ^ 2 else 0 := by
  have hdeg : ∀ i : Fin n, (G.degree i : ℝ) = ∑ j : Fin n, if G.Adj i j then (1 : ℝ) else 0 := by
    intro i
    simpa using G.degree_eq_sum_if_adj (R := ℝ) i
  have hQ : v ⬝ᵥ (signlessLapMatrix G *ᵥ v) =
      ∑ i : Fin n, (G.degree i : ℝ) * (v i) ^ 2 +
      ∑ i : Fin n, ∑ j : Fin n, if G.Adj i j then v i * v j else 0 := by
    simp only [signlessLapMatrix, Matrix.add_mulVec, dotProduct_add]
    congr 1
    · simp only [dotProduct, SimpleGraph.degMatrix, Matrix.mulVec_diagonal]
      apply Finset.sum_congr rfl; intro i _; ring
    · simp only [dotProduct, Matrix.mulVec, SimpleGraph.adjMatrix_apply, Finset.mul_sum]
      apply Finset.sum_congr rfl; intro i _
      apply Finset.sum_congr rfl; intro j _
      split_ifs <;> ring
  rw [hQ]
  have hsq1 : ∑ i : Fin n, (G.degree i : ℝ) * (v i) ^ 2 =
      ∑ i : Fin n, ∑ j : Fin n, if G.Adj i j then (v i) ^ 2 else 0 := by
    apply Finset.sum_congr rfl; intro i _
    rw [hdeg i, Finset.sum_mul]
    apply Finset.sum_congr rfl; intro j _
    split_ifs <;> ring
  have hsq2 : ∑ i : Fin n, (G.degree i : ℝ) * (v i) ^ 2 =
      ∑ i : Fin n, ∑ j : Fin n, if G.Adj i j then (v j) ^ 2 else 0 := by
    rw [hsq1, Finset.sum_comm]
    apply Finset.sum_congr rfl; intro i _
    apply Finset.sum_congr rfl; intro j _
    by_cases h : G.Adj i j
    · simp [h, h.symm]
    · have h' : ¬ G.Adj j i := fun hji => h hji.symm
      simp [h, h']
  have hsum :
      2 * (∑ i : Fin n, (G.degree i : ℝ) * (v i) ^ 2 +
        ∑ i : Fin n, ∑ j : Fin n, if G.Adj i j then v i * v j else 0) =
      (∑ i : Fin n, ∑ j : Fin n, if G.Adj i j then (v i) ^ 2 else 0) +
      (∑ i : Fin n, ∑ j : Fin n, if G.Adj i j then (v j) ^ 2 else 0) +
      2 * (∑ i : Fin n, ∑ j : Fin n, if G.Adj i j then v i * v j else 0) := by
    rw [← hsq1, ← hsq2]; ring
  rw [hsum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl; intro i _
  rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl; intro j _
  split_ifs <;> ring

/-- Positive semidefiniteness of `Q(G)`: `0 ≤ vᵀ Q(G) v` for all `v`. -/
lemma signlessLapMatrix_posSemidef (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (v : Fin n → ℝ) :
    0 ≤ v ⬝ᵥ (signlessLapMatrix G *ᵥ v) := by
  have h := signlessLapMatrix_quadForm G v
  have hnn : 0 ≤ ∑ i : Fin n, ∑ j : Fin n, if G.Adj i j then (v i + v j) ^ 2 else 0 := by
    apply Finset.sum_nonneg; intro i _
    apply Finset.sum_nonneg; intro j _
    split_ifs
    · exact sq_nonneg _
    · exact le_rfl
  linarith

/-- Degree of complement: `G.degree i + Gᶜ.degree i = n - 1`. -/
lemma degree_add_compl_degree (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (i : Fin n) :
    (G.degree i : ℝ) + (Gᶜ.degree i : ℝ) = (n : ℝ) - 1 := by
  have h1 := G.degree_eq_sum_if_adj (R := ℝ) i
  have h2 := Gᶜ.degree_eq_sum_if_adj (R := ℝ) i
  rw [h1, h2, ← Finset.sum_add_distrib]
  have hterm : ∀ j : Fin n,
      (if G.Adj i j then (1 : ℝ) else 0) + (if Gᶜ.Adj i j then (1 : ℝ) else 0) =
      if i = j then 0 else 1 := by
    intro j
    by_cases hij : i = j
    · subst hij; simp
    · simp only [SimpleGraph.compl_adj, hij, ne_eq, not_false_eq_true, true_and, ↓reduceIte]
      by_cases hadj : G.Adj i j <;> simp [hadj]
  simp_rw [hterm]
  have hcard : (∑ j : Fin n, if i = j then (0 : ℝ) else 1) =
      (∑ j : Fin n, (1 : ℝ)) - (∑ j : Fin n, if i = j then (1 : ℝ) else 0) := by
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl; intro j _
    split_ifs <;> ring
  rw [hcard]
  simp

/-- Complement identity: `Q(G) + Q(Gᶜ) = (n - 2) I + J`. -/
theorem complement_identity (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    signlessLapMatrix G + signlessLapMatrix Gᶜ =
      ((n : ℝ) - 2) • (1 : Matrix (Fin n) (Fin n) ℝ) + Matrix.of (fun _ _ => (1 : ℝ)) := by
  ext i j
  simp only [signlessLapMatrix, Matrix.add_apply, SimpleGraph.degMatrix, Matrix.diagonal_apply,
    SimpleGraph.adjMatrix_apply, Matrix.smul_apply, Matrix.one_apply, Matrix.of_apply, smul_eq_mul]
  by_cases hij : i = j
  · subst hij
    simp only [↓reduceIte, G.loopless.irrefl i, SimpleGraph.compl_adj, ne_eq, not_true_eq_false,
      false_and, add_zero, mul_one]
    have hdeg := degree_add_compl_degree G i
    linarith
  · simp only [hij, ↓reduceIte, zero_add, mul_zero, SimpleGraph.compl_adj, ne_eq, not_false_eq_true,
      true_and]
    by_cases hadj : G.Adj i j <;> simp [hadj]

/-- Lemma 2.1 (Universal Upper Bound): For every simple graph `G` of order `n ≥ 2`,
    `q₂(G) ≤ n - 2`. -/
theorem q2_le_n_minus_2 (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (hn : 2 ≤ n) :
    q2 G hn ≤ (n : ℝ) - 2 := by
  unfold q2
  apply eigVal_one_le_of_orthog (isHermitian_signlessLapMatrix G) hn (fun _ => (1 : ℝ)) ((n : ℝ) - 2)
  intro v hv1
  have hcomp := complement_identity G
  have hQ : (signlessLapMatrix G + signlessLapMatrix Gᶜ) *ᵥ v =
      (((n : ℝ) - 2) • (1 : Matrix (Fin n) (Fin n) ℝ) + Matrix.of (fun _ _ => (1 : ℝ))) *ᵥ v := by
    rw [hcomp]
  have hJv : Matrix.of (fun _ _ : Fin n => (1 : ℝ)) *ᵥ v = 0 := by
    ext i
    simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, one_mul, Pi.zero_apply]
    simpa [dotProduct] using hv1
  have hsum : v ⬝ᵥ (signlessLapMatrix G *ᵥ v) + v ⬝ᵥ (signlessLapMatrix Gᶜ *ᵥ v) =
      ((n : ℝ) - 2) * (v ⬝ᵥ v) := by
    have h1 := congrArg (fun w => v ⬝ᵥ w) hQ
    simp only [Matrix.add_mulVec, dotProduct_add, hJv, add_zero, Matrix.smul_mulVec,
      Matrix.one_mulVec, dotProduct_smul, smul_eq_mul] at h1
    exact h1
  have hnn := signlessLapMatrix_posSemidef Gᶜ v
  linarith

/-- Hofmeister's Inequality: `∑ i, (d_i)^2 ≤ n * λ₁(G)^2`. -/
theorem hofmeister_ineq (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (hn : 0 < n) :
    ∑ i : Fin n, (G.degree i : ℝ) ^ 2 ≤ (n : ℝ) * (lambda1 G hn) ^ 2 := by
  set ones : Fin n → ℝ := fun _ => 1
  have hAones : G.adjMatrix ℝ *ᵥ ones = fun i => (G.degree i : ℝ) := by
    ext i
    simp only [Matrix.mulVec, dotProduct, SimpleGraph.adjMatrix_apply, ones, mul_one]
    exact (G.degree_eq_sum_if_adj (R := ℝ) i).symm
  have hLHS : ∑ i : Fin n, (G.degree i : ℝ) ^ 2 = (G.adjMatrix ℝ *ᵥ ones) ⬝ᵥ (G.adjMatrix ℝ *ᵥ ones) := by
    rw [hAones]
    simp [dotProduct, sq]
  rw [hLHS, dotProduct_mulVec_self_eq_sum (G.isHermitian_adjMatrix ℝ) ones]
  have hones_norm : ones ⬝ᵥ ones = (n : ℝ) := by simp [dotProduct, ones]
  have hRHS : (n : ℝ) * (lambda1 G hn) ^ 2 =
      ∑ k : Fin n, (lambda1 G hn) ^ 2 *
        ((eigBasis (G.isHermitian_adjMatrix ℝ)).repr (WithLp.toLp 2 ones) k) ^ 2 := by
    rw [← Finset.mul_sum, ← dotProduct_self_eq_sum_sq_repr (G.isHermitian_adjMatrix ℝ) ones,
      hones_norm, mul_comm]
  rw [hRHS]
  apply Finset.sum_le_sum
  intro k _
  have habs : |eigVal (G.isHermitian_adjMatrix ℝ) k| ≤ lambda1 G hn :=
    abs_eigVal_le_eigVal_zero_of_nonneg (G.isHermitian_adjMatrix ℝ) hn (adjMatrix_nonneg G) k
  have hsq : (eigVal (G.isHermitian_adjMatrix ℝ) k) ^ 2 ≤ (lambda1 G hn) ^ 2 := by
    rw [← sq_abs]
    exact sq_le_sq' (by linarith [abs_nonneg (eigVal (G.isHermitian_adjMatrix ℝ) k)]) habs
  exact mul_le_mul_of_nonneg_right hsq (sq_nonneg _)

/-- Degree sum bound: `∑ i, d_i ≤ n * λ₁(G)`. -/
theorem sum_degrees_le_n_lambda1 (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (hn : 0 < n) :
    ∑ i : Fin n, (G.degree i : ℝ) ≤ (n : ℝ) * lambda1 G hn := by
  set ones : Fin n → ℝ := fun _ => 1
  have hAones : G.adjMatrix ℝ *ᵥ ones = fun i => (G.degree i : ℝ) := by
    ext i
    simp only [Matrix.mulVec, dotProduct, SimpleGraph.adjMatrix_apply, ones, mul_one]
    exact (G.degree_eq_sum_if_adj (R := ℝ) i).symm
  have hup := quadForm_le_eigVal_zero (G.isHermitian_adjMatrix ℝ) hn ones
  have hones_norm : ones ⬝ᵥ ones = (n : ℝ) := by simp [dotProduct, ones]
  rw [hAones, hones_norm] at hup
  simpa [dotProduct, ones, lambda1, mul_comm] using hup

end CvetkovicMathlib
