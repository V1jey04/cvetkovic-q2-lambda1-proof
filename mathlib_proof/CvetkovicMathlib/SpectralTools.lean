import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic

open scoped Matrix BigOperators

namespace CvetkovicMathlib

variable {n : ℕ}

/-- The orthonormal eigenbasis of a real Hermitian `n × n` matrix indexed in descending
    order of eigenvalues. -/
noncomputable def eigBasis {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.IsHermitian) :
    OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n)) :=
  ((Matrix.isSymmetric_toEuclideanLin_iff.mpr hM).eigenvectorBasis
    (by simp [finrank_euclideanSpace]))

/-- Descending eigenvalues `Fin n → ℝ` matching `eigBasis hM`. -/
noncomputable def eigVal {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.IsHermitian) : Fin n → ℝ :=
  (Matrix.isSymmetric_toEuclideanLin_iff.mpr hM).eigenvalues (by simp [finrank_euclideanSpace])

lemma eigVal_antitone {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.IsHermitian) :
    Antitone (eigVal hM) :=
  LinearMap.IsSymmetric.eigenvalues_antitone ..

lemma mulVec_eigBasis {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.IsHermitian) (k : Fin n) :
    M *ᵥ (eigBasis hM k).ofLp = (eigVal hM k) • (eigBasis hM k).ofLp := by
  have h := (Matrix.isSymmetric_toEuclideanLin_iff.mpr hM).apply_eigenvectorBasis
    (by simp [finrank_euclideanSpace]) k
  exact congrArg WithLp.ofLp h

/-- Inner product in `EuclideanSpace ℝ (Fin n)` equals `dotProduct`. -/
lemma inner_eq_dotProduct (x y : EuclideanSpace ℝ (Fin n)) :
    @inner ℝ _ _ x y = x.ofLp ⬝ᵥ y.ofLp := by
  rw [PiLp.inner_apply]
  simp [dotProduct, mul_comm]

/-- Spectral expansion of the quadratic form `v ⬝ᵥ (M *ᵥ v)` in `eigBasis hM`. -/
lemma quadForm_eq_sum_eigVal {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.IsHermitian)
    (v : Fin n → ℝ) :
    v ⬝ᵥ (M *ᵥ v) = ∑ k : Fin n, eigVal hM k * ((eigBasis hM).repr (WithLp.toLp 2 v) k) ^ 2 := by
  set b := eigBasis hM
  set x : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 v
  have hx : x = ∑ k : Fin n, (b.repr x k) • b k := (b.sum_repr x).symm
  have hv : v = ∑ k : Fin n, (b.repr x k) • (b k).ofLp := by
    have := congrArg WithLp.ofLp hx
    simpa [x] using this
  have hMv : M *ᵥ v = ∑ k : Fin n, (b.repr x k * eigVal hM k) • (b k).ofLp := by
    conv_lhs => rw [hv]
    rw [Matrix.mulVec_sum]
    apply Finset.sum_congr rfl
    intro k _
    rw [Matrix.mulVec_smul, show M *ᵥ (b k).ofLp = eigVal hM k • (b k).ofLp from mulVec_eigBasis hM k,
      smul_smul]
  rw [hMv, hv, dotProduct_sum]
  apply Finset.sum_congr rfl
  intro k _
  rw [sum_dotProduct]
  have hterm : ∀ j : Fin n,
      ((b.repr x j) • (b j).ofLp) ⬝ᵥ ((b.repr x k * eigVal hM k) • (b k).ofLp) =
      if j = k then eigVal hM k * (b.repr x k) ^ 2 else 0 := by
    intro j
    rw [smul_dotProduct, dotProduct_smul, ← inner_eq_dotProduct]
    have horth := b.orthonormal
    rw [orthonormal_iff_ite] at horth
    rw [horth j k]
    split_ifs with hjk
    · subst hjk; simp [sq]; ring
    · simp
  simp [hterm]

/-- Parseval identity: `v ⬝ᵥ v = ∑ k, (repr v k)^2`. -/
lemma dotProduct_self_eq_sum_sq_repr {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.IsHermitian)
    (v : Fin n → ℝ) :
    v ⬝ᵥ v = ∑ k : Fin n, ((eigBasis hM).repr (WithLp.toLp 2 v) k) ^ 2 := by
  set b := eigBasis hM
  set x : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 v
  have h1 : v ⬝ᵥ v = @inner ℝ _ _ x x := (inner_eq_dotProduct x x).symm
  rw [h1, ← b.repr.inner_map_map x x, PiLp.inner_apply]
  simp [sq]

/-- Rayleigh quotient upper bound: `v ⬝ᵥ (M *ᵥ v) ≤ eigVal hM 0 * (v ⬝ᵥ v)`. -/
lemma quadForm_le_eigVal_zero {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.IsHermitian)
    (hn : 0 < n) (v : Fin n → ℝ) :
    v ⬝ᵥ (M *ᵥ v) ≤ eigVal hM ⟨0, hn⟩ * (v ⬝ᵥ v) := by
  rw [quadForm_eq_sum_eigVal hM v, dotProduct_self_eq_sum_sq_repr hM v, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro k _
  have hle : eigVal hM k ≤ eigVal hM ⟨0, hn⟩ :=
    eigVal_antitone hM (show (⟨0, hn⟩ : Fin n) ≤ k from Nat.zero_le k.val)
  exact mul_le_mul_of_nonneg_right hle (sq_nonneg _)

/-- Norm-squared of `M *ᵥ v` in `eigBasis hM`. -/
lemma dotProduct_mulVec_self_eq_sum {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.IsHermitian)
    (v : Fin n → ℝ) :
    (M *ᵥ v) ⬝ᵥ (M *ᵥ v) =
      ∑ k : Fin n, (eigVal hM k) ^ 2 * ((eigBasis hM).repr (WithLp.toLp 2 v) k) ^ 2 := by
  set b := eigBasis hM
  set x : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 v
  have hv : v = ∑ k : Fin n, (b.repr x k) • (b k).ofLp := by
    have := congrArg WithLp.ofLp (b.sum_repr x).symm
    simpa [x] using this
  have hMv : M *ᵥ v = ∑ k : Fin n, (b.repr x k * eigVal hM k) • (b k).ofLp := by
    conv_lhs => rw [hv]
    rw [Matrix.mulVec_sum]
    apply Finset.sum_congr rfl
    intro k _
    rw [Matrix.mulVec_smul, show M *ᵥ (b k).ofLp = eigVal hM k • (b k).ofLp from mulVec_eigBasis hM k,
      smul_smul]
  rw [hMv, dotProduct_sum]
  apply Finset.sum_congr rfl
  intro k _
  rw [sum_dotProduct]
  have hterm : ∀ j : Fin n,
      ((b.repr x j * eigVal hM j) • (b j).ofLp) ⬝ᵥ ((b.repr x k * eigVal hM k) • (b k).ofLp) =
      if j = k then (eigVal hM k) ^ 2 * (b.repr x k) ^ 2 else 0 := by
    intro j
    rw [smul_dotProduct, dotProduct_smul, ← inner_eq_dotProduct]
    have horth := b.orthonormal
    rw [orthonormal_iff_ite] at horth
    rw [horth j k]
    split_ifs with hjk
    · subst hjk; simp [sq]; ring
    · simp
  simp [hterm]

/-- Courant–Fischer upper bound for the 2nd largest eigenvalue:
    if `v ⬝ᵥ (M *ᵥ v) ≤ c * (v ⬝ᵥ v)` for all `v` orthogonal to `u`, then `eigVal hM 1 ≤ c`. -/
theorem eigVal_one_le_of_orthog {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.IsHermitian)
    (hn : 2 ≤ n) (u : Fin n → ℝ) (c : ℝ)
    (hbound : ∀ v : Fin n → ℝ, u ⬝ᵥ v = 0 → v ⬝ᵥ (M *ᵥ v) ≤ c * (v ⬝ᵥ v)) :
    eigVal hM ⟨1, by omega⟩ ≤ c := by
  set b := eigBasis hM
  set i0 : Fin n := ⟨0, by omega⟩
  set i1 : Fin n := ⟨1, by omega⟩
  have hne : i0 ≠ i1 := by simp [i0, i1, Fin.ext_iff]
  have horth := b.orthonormal
  rw [orthonormal_iff_ite] at horth
  have h00 : (b i0).ofLp ⬝ᵥ (b i0).ofLp = 1 := by
    rw [← inner_eq_dotProduct, horth i0 i0]; simp
  have h11 : (b i1).ofLp ⬝ᵥ (b i1).ofLp = 1 := by
    rw [← inner_eq_dotProduct, horth i1 i1]; simp
  have h01 : (b i0).ofLp ⬝ᵥ (b i1).ofLp = 0 := by
    rw [← inner_eq_dotProduct, horth i0 i1]; simp [hne]
  have h10 : (b i1).ofLp ⬝ᵥ (b i0).ofLp = 0 := by
    rw [dotProduct_comm]; exact h01
  have hMb0 : M *ᵥ (b i0).ofLp = eigVal hM i0 • (b i0).ofLp := mulVec_eigBasis hM i0
  have hMb1 : M *ᵥ (b i1).ofLp = eigVal hM i1 • (b i1).ofLp := mulVec_eigBasis hM i1
  set α := u ⬝ᵥ (b i0).ofLp
  set β := u ⬝ᵥ (b i1).ofLp
  by_cases hα : α = 0
  · have hle := hbound (b i0).ofLp hα
    rw [hMb0, dotProduct_smul, h00, smul_eq_mul, mul_one, mul_one] at hle
    exact le_trans (eigVal_antitone hM (by simp [i0, i1, Fin.le_def])) hle
  · set v : Fin n → ℝ := β • (b i0).ofLp - α • (b i1).ofLp
    have huv : u ⬝ᵥ v = 0 := by
      simp only [v, dotProduct_sub, dotProduct_smul, smul_eq_mul, α, β]
      ring
    have hvv : v ⬝ᵥ v = β ^ 2 + α ^ 2 := by
      simp only [v, sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul,
        h00, h11, h01, h10, smul_eq_mul]
      ring
    have hMv : M *ᵥ v = (β * eigVal hM i0) • (b i0).ofLp - (α * eigVal hM i1) • (b i1).ofLp := by
      simp only [v, Matrix.mulVec_sub, Matrix.mulVec_smul, hMb0, hMb1, smul_smul]
    have hvMv : v ⬝ᵥ (M *ᵥ v) = eigVal hM i0 * β ^ 2 + eigVal hM i1 * α ^ 2 := by
      rw [hMv]
      simp only [v, sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul,
        h00, h11, h01, h10, smul_eq_mul]
      ring
    have hle := hbound v huv
    rw [hvMv, hvv] at hle
    have h0ge1 : eigVal hM i1 ≤ eigVal hM i0 :=
      eigVal_antitone hM (by simp [i0, i1, Fin.le_def])
    have hlower : eigVal hM i1 * (β ^ 2 + α ^ 2) ≤ eigVal hM i0 * β ^ 2 + eigVal hM i1 * α ^ 2 := by
      nlinarith [sq_nonneg β]
    have hpos : 0 < β ^ 2 + α ^ 2 := by nlinarith [sq_nonneg β, sq_pos_of_ne_zero hα]
    nlinarith

/-- For a nonnegative symmetric matrix `M`, every eigenvalue satisfies `|eigVal hM k| ≤ eigVal hM 0`. -/
lemma abs_eigVal_le_eigVal_zero_of_nonneg {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.IsHermitian)
    (hn : 0 < n) (hnonneg : ∀ i j, 0 ≤ M i j) (k : Fin n) :
    |eigVal hM k| ≤ eigVal hM ⟨0, hn⟩ := by
  set v := (eigBasis hM k).ofLp
  set w : Fin n → ℝ := fun i => |v i|
  have hv_norm : v ⬝ᵥ v = 1 := by
    have horth := (eigBasis hM).orthonormal
    rw [orthonormal_iff_ite] at horth
    rw [← inner_eq_dotProduct, horth k k]; simp
  have hw_norm : w ⬝ᵥ w = 1 := by
    have : w ⬝ᵥ w = v ⬝ᵥ v := by
      simp only [dotProduct, w]
      apply Finset.sum_congr rfl
      intro i _; rw [← sq, sq_abs, sq]
    rw [this, hv_norm]
  have hvMv : v ⬝ᵥ (M *ᵥ v) = eigVal hM k := by
    rw [mulVec_eigBasis, dotProduct_smul, hv_norm, smul_eq_mul, mul_one]
  have habs : |v ⬝ᵥ (M *ᵥ v)| ≤ w ⬝ᵥ (M *ᵥ w) := by
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
    calc
      |∑ i, ∑ j, v i * (M i j * v j)|
          ≤ ∑ i, |∑ j, v i * (M i j * v j)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i, ∑ j, |v i * (M i j * v j)| :=
          Finset.sum_le_sum fun i _ => Finset.abs_sum_le_sum_abs _ _
      _ = ∑ i, ∑ j, w i * (M i j * w j) := by
          apply Finset.sum_congr rfl; intro i _
          apply Finset.sum_congr rfl; intro j _
          rw [abs_mul, abs_mul, abs_of_nonneg (hnonneg i j)]
  have hup := quadForm_le_eigVal_zero hM hn w
  rw [hw_norm, mul_one] at hup
  rw [← hvMv]
  exact le_trans habs hup

/-- Frobenius norm squared of a Hermitian matrix equals the sum of squared eigenvalues. -/
lemma sum_sq_entries_eq_sum_sq_eigVal {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.IsHermitian) :
    ∑ i : Fin n, ∑ j : Fin n, (M i j) ^ 2 = ∑ k : Fin n, (eigVal hM k) ^ 2 := by
  have h1 : ∀ i : Fin n, ∑ j : Fin n, (M i j) ^ 2 =
      (M *ᵥ Pi.single i (1 : ℝ)) ⬝ᵥ (M *ᵥ Pi.single i (1 : ℝ)) := by
    intro i
    simp only [dotProduct, Matrix.mulVec_single_one, Matrix.col_apply]
    apply Finset.sum_congr rfl
    intro j _
    have hsym : M i j = M j i := by
      have := congrFun (congrFun hM j) i
      simpa [Matrix.conjTranspose_apply] using this
    rw [hsym, sq]
  calc
    ∑ i : Fin n, ∑ j : Fin n, (M i j) ^ 2
        = ∑ i : Fin n, (M *ᵥ Pi.single i (1 : ℝ)) ⬝ᵥ (M *ᵥ Pi.single i (1 : ℝ)) := by
          apply Finset.sum_congr rfl; intro i _; exact h1 i
    _ = ∑ i : Fin n, ∑ k : Fin n,
          (eigVal hM k) ^ 2 * ((eigBasis hM).repr (WithLp.toLp 2 (Pi.single i (1 : ℝ))) k) ^ 2 := by
          apply Finset.sum_congr rfl; intro i _; exact dotProduct_mulVec_self_eq_sum hM _
    _ = ∑ k : Fin n, (eigVal hM k) ^ 2 *
          ∑ i : Fin n, ((eigBasis hM).repr (WithLp.toLp 2 (Pi.single i (1 : ℝ))) k) ^ 2 := by
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl; intro k _
          rw [← Finset.mul_sum]
    _ = ∑ k : Fin n, (eigVal hM k) ^ 2 := by
          apply Finset.sum_congr rfl; intro k _
          have hcoord : ∀ i : Fin n,
              (eigBasis hM).repr (WithLp.toLp 2 (Pi.single i (1 : ℝ))) k = (eigBasis hM k).ofLp i := by
            intro i
            rw [OrthonormalBasis.repr_apply_apply, inner_eq_dotProduct]
            simp [dotProduct, Pi.single_apply]
          have hsum1 : ∑ i : Fin n, ((eigBasis hM k).ofLp i) ^ 2 = 1 := by
            have horth := (eigBasis hM).orthonormal
            rw [orthonormal_iff_ite] at horth
            have hkk : (eigBasis hM k).ofLp ⬝ᵥ (eigBasis hM k).ofLp = 1 := by
              rw [← inner_eq_dotProduct, horth k k]; simp
            simpa [dotProduct, sq] using hkk
          simp_rw [hcoord]
          rw [hsum1, mul_one]

/-- For any Hermitian matrix `M`, `(eigVal hM 0)^2 ≤ ∑ i, ∑ j, (M i j)^2`. -/
lemma sq_eigVal_zero_le_sum_sq_entries {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.IsHermitian)
    (hn : 0 < n) :
    (eigVal hM ⟨0, hn⟩) ^ 2 ≤ ∑ i : Fin n, ∑ j : Fin n, (M i j) ^ 2 := by
  rw [sum_sq_entries_eq_sum_sq_eigVal hM]
  exact Finset.single_le_sum (fun k _ => sq_nonneg (eigVal hM k)) (Finset.mem_univ (⟨0, hn⟩ : Fin n))

end CvetkovicMathlib
