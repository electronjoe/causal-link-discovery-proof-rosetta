import Prelude

open Matrix
open scoped BigOperators

namespace Routine

section DAG

variable {d : ℕ}

lemma dag_pow_support {A : Matrix (Fin d) (Fin d) ℝ} {π : Equiv.Perm (Fin d)}
    (hπ : ∀ i j, A i j ≠ 0 → (π j).val < (π i).val) :
    ∀ m : ℕ, ∀ i j : Fin d, (A ^ m) i j ≠ 0 → (π j).val + m ≤ (π i).val := by
  intro m
  induction m with
  | zero =>
    intro i j h
    simp only [pow_zero, Matrix.one_apply] at h
    split_ifs at h with hij
    · subst hij; omega
    · exact absurd rfl h
  | succ m ih =>
    intro i j h
    rw [pow_succ, Matrix.mul_apply] at h
    obtain ⟨w, _, hw⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
    have h1 : (A ^ m) i w ≠ 0 := left_ne_zero_of_mul hw
    have h2 : A w j ≠ 0 := right_ne_zero_of_mul hw
    have hm := ih i w h1
    have hstep := hπ w j h2
    omega

lemma dag_pow_eq_zero {A : Matrix (Fin d) (Fin d) ℝ} {π : Equiv.Perm (Fin d)}
    (hπ : ∀ i j, A i j ≠ 0 → (π j).val < (π i).val) :
    A ^ d = 0 := by
  ext i j
  by_contra h
  have hle := dag_pow_support hπ d i j h
  have hlt := (π i).isLt
  omega

lemma dag_one_sub_mul_geom {A : Matrix (Fin d) (Fin d) ℝ} {π : Equiv.Perm (Fin d)}
    (hπ : ∀ i j, A i j ≠ 0 → (π j).val < (π i).val) :
    (1 - A) * (∑ k ∈ Finset.range d, A ^ k) = 1 := by
  rw [sub_mul, one_mul, Finset.mul_sum]
  have hpow : ∀ k, A * A ^ k = A ^ (k + 1) := fun k => by rw [pow_succ']
  simp_rw [hpow]
  have htel := Finset.sum_range_sub' (fun k => A ^ k) d
  have hzero : A ^ d = 0 := dag_pow_eq_zero hπ
  rw [hzero, pow_zero] at htel
  -- ∑ k < d, A^k - ∑ k < d, A^(k+1) = 1 - A^d = 1
  have hsub : (∑ k ∈ Finset.range d, A ^ k) - (∑ k ∈ Finset.range d, A ^ (k + 1)) =
      ∑ k ∈ Finset.range d, (A ^ k - A ^ (k + 1)) := by
    rw [Finset.sum_sub_distrib]
  rw [hsub, htel, sub_zero]

lemma dag_one_sub_isUnit_det {A : Matrix (Fin d) (Fin d) ℝ} {π : Equiv.Perm (Fin d)}
    (hπ : ∀ i j, A i j ≠ 0 → (π j).val < (π i).val) :
    IsUnit (1 - A).det := by
  have h := congrArg Matrix.det (dag_one_sub_mul_geom hπ)
  rw [Matrix.det_mul, Matrix.det_one] at h
  exact IsUnit.of_mul_eq_one _ h

lemma dag_one_sub_inv_eq_geom {A : Matrix (Fin d) (Fin d) ℝ} {π : Equiv.Perm (Fin d)}
    (hπ : ∀ i j, A i j ≠ 0 → (π j).val < (π i).val) :
    (1 - A)⁻¹ = ∑ k ∈ Finset.range d, A ^ k := by
  have hmul := dag_one_sub_mul_geom hπ
  have hdet := dag_one_sub_isUnit_det hπ
  calc (1 - A)⁻¹
      = (1 - A)⁻¹ * ((1 - A) * ∑ k ∈ Finset.range d, A ^ k) := by rw [hmul, Matrix.mul_one]
    _ = ((1 - A)⁻¹ * (1 - A)) * ∑ k ∈ Finset.range d, A ^ k := by rw [Matrix.mul_assoc]
    _ = ∑ k ∈ Finset.range d, A ^ k := by rw [Matrix.nonsing_inv_mul _ hdet, Matrix.one_mul]

lemma dag_one_sub_inv_apply_eq_zero_of_lt {A : Matrix (Fin d) (Fin d) ℝ} {π : Equiv.Perm (Fin d)}
    (hπ : ∀ i j, A i j ≠ 0 → (π j).val < (π i).val) {u v : Fin d}
    (hlt : (π u).val < (π v).val) :
    ((1 - A)⁻¹) u v = 0 := by
  rw [dag_one_sub_inv_eq_geom hπ, Matrix.sum_apply]
  apply Finset.sum_eq_zero
  intro k _
  by_contra hne
  have := dag_pow_support hπ k u v hne
  omega

lemma dag_one_sub_mul_inv {A : Matrix (Fin d) (Fin d) ℝ} {π : Equiv.Perm (Fin d)}
    (hπ : ∀ i j, A i j ≠ 0 → (π j).val < (π i).val) :
    (1 - A) * (1 - A)⁻¹ = 1 :=
  Matrix.mul_nonsing_inv _ (dag_one_sub_isUnit_det hπ)

lemma dag_diag_eq_zero {A : Matrix (Fin d) (Fin d) ℝ} {π : Equiv.Perm (Fin d)}
    (hπ : ∀ i j, A i j ≠ 0 → (π j).val < (π i).val) (i : Fin d) :
    A i i = 0 := by
  by_contra h
  have := hπ i i h
  omega

end DAG

section OLSProjection

variable {n p : ℕ}

/-- Projection matrix onto the orthogonal complement of the column space of `X`. -/
noncomputable def residualProj (X : Matrix (Fin n) (Fin p) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  1 - X * (Xᵀ * X)⁻¹ * Xᵀ

lemma residualProj_isHermitian (X : Matrix (Fin n) (Fin p) ℝ) :
    (residualProj X).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
  unfold residualProj
  rw [Matrix.transpose_sub, Matrix.transpose_one, Matrix.transpose_mul, Matrix.transpose_mul,
    Matrix.transpose_transpose, Matrix.transpose_nonsing_inv, Matrix.transpose_mul,
    Matrix.transpose_transpose, Matrix.mul_assoc]

lemma residualProj_mul_X (X : Matrix (Fin n) (Fin p) ℝ) (h : IsUnit (Xᵀ * X).det) :
    residualProj X * X = 0 := by
  unfold residualProj
  rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc, Matrix.mul_assoc, Matrix.nonsing_inv_mul _ h,
    Matrix.mul_one, sub_self]

lemma residualProj_idempotent (X : Matrix (Fin n) (Fin p) ℝ) (h : IsUnit (Xᵀ * X).det) :
    residualProj X * residualProj X = residualProj X := by
  unfold residualProj
  calc (1 - X * (Xᵀ * X)⁻¹ * Xᵀ) * (1 - X * (Xᵀ * X)⁻¹ * Xᵀ)
      = (1 - X * (Xᵀ * X)⁻¹ * Xᵀ) - (1 - X * (Xᵀ * X)⁻¹ * Xᵀ) * (X * (Xᵀ * X)⁻¹ * Xᵀ) := by
          rw [Matrix.mul_sub, Matrix.mul_one]
    _ = (1 - X * (Xᵀ * X)⁻¹ * Xᵀ) - ((1 - X * (Xᵀ * X)⁻¹ * Xᵀ) * X) * ((Xᵀ * X)⁻¹ * Xᵀ) := by
          simp only [Matrix.mul_assoc]
    _ = 1 - X * (Xᵀ * X)⁻¹ * Xᵀ := by
          have h0 : (1 - X * (Xᵀ * X)⁻¹ * Xᵀ) * X = 0 := residualProj_mul_X X h
          rw [h0, Matrix.zero_mul, sub_zero]

lemma residualProj_trace (X : Matrix (Fin n) (Fin p) ℝ) (h : IsUnit (Xᵀ * X).det) :
    Matrix.trace (residualProj X) = (n : ℝ) - (p : ℝ) := by
  unfold residualProj
  rw [Matrix.trace_sub, Matrix.trace_one, Fintype.card_fin]
  have hcyc : Matrix.trace (X * (Xᵀ * X)⁻¹ * Xᵀ) = Matrix.trace ((Xᵀ * X) * (Xᵀ * X)⁻¹) := by
    rw [Matrix.trace_mul_comm (X * (Xᵀ * X)⁻¹) Xᵀ, ← Matrix.mul_assoc]
  rw [hcyc, Matrix.mul_nonsing_inv _ h, Matrix.trace_one, Fintype.card_fin]

lemma residualProj_eigenvalue_zero_or_one (X : Matrix (Fin n) (Fin p) ℝ)
    (h : IsUnit (Xᵀ * X).det) (k : Fin n) :
    let hH := residualProj_isHermitian X
    hH.eigenvalues k = 0 ∨ hH.eigenvalues k = 1 := by
  intro hH
  set v : Fin n → ℝ := (hH.eigenvectorBasis k).ofLp
  have hv1 : (residualProj X).mulVec v = hH.eigenvalues k • v :=
    hH.mulVec_eigenvectorBasis k
  have hv2 : (residualProj X).mulVec ((residualProj X).mulVec v) =
      (hH.eigenvalues k * hH.eigenvalues k) • v := by
    rw [hv1, Matrix.mulVec_smul, hv1, smul_smul]
  have hidem : (residualProj X).mulVec ((residualProj X).mulVec v) = (residualProj X).mulVec v := by
    rw [Matrix.mulVec_mulVec, residualProj_idempotent X h]
  rw [hidem, hv1] at hv2
  have hvne : v ≠ 0 := by
    intro h0
    apply hH.eigenvectorBasis.orthonormal.ne_zero k
    ext i
    exact congrFun h0 i
  have hsq : hH.eigenvalues k * hH.eigenvalues k = hH.eigenvalues k :=
    smul_left_injective ℝ hvne hv2.symm
  have hfac : hH.eigenvalues k * (hH.eigenvalues k - 1) = 0 := by linarith
  rcases mul_eq_zero.mp hfac with h0 | h1
  · exact Or.inl h0
  · exact Or.inr (sub_eq_zero.mp h1)

lemma residualProj_card_one_eigenvalues (X : Matrix (Fin n) (Fin p) ℝ)
    (h : IsUnit (Xᵀ * X).det) :
    let hH := residualProj_isHermitian X
    letI := Classical.decPred (fun k : Fin n => hH.eigenvalues k = 1)
    (Finset.univ.filter (fun k : Fin n => hH.eigenvalues k = 1)).card = n - p := by
  intro hH
  classical
  have htr : ∑ k : Fin n, hH.eigenvalues k = (n : ℝ) - (p : ℝ) := by
    have htr' : Matrix.trace (residualProj X) = ∑ k : Fin n, hH.eigenvalues k := by
      simpa using hH.trace_eq_sum_eigenvalues
    rw [← htr', residualProj_trace X h]
  have hsum_card : ∑ k : Fin n, hH.eigenvalues k =
      ((Finset.univ.filter (fun k : Fin n => hH.eigenvalues k = 1)).card : ℝ) := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun k : Fin n => hH.eigenvalues k = 1)]
    have h0 : ∑ k ∈ Finset.univ.filter (fun k : Fin n => ¬hH.eigenvalues k = 1),
        hH.eigenvalues k = 0 := by
      apply Finset.sum_eq_zero
      intro k hk
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
      rcases residualProj_eigenvalue_zero_or_one X h k with hzero | hone
      · exact hzero
      · exact absurd hone hk
    rw [h0, add_zero]
    rw [Finset.sum_congr rfl (fun k hk => (Finset.mem_filter.mp hk).2)]
    simp
  have hle : p ≤ n := by
    have hnn : (0 : ℝ) ≤ ((Finset.univ.filter (fun k : Fin n => hH.eigenvalues k = 1)).card : ℝ) :=
      Nat.cast_nonneg _
    rw [← hsum_card, htr] at hnn
    have : (p : ℝ) ≤ (n : ℝ) := by linarith
    exact_mod_cast this
  have hcast : ((Finset.univ.filter (fun k : Fin n => hH.eigenvalues k = 1)).card : ℝ) =
      ((n - p : ℕ) : ℝ) := by
    rw [← hsum_card, htr, Nat.cast_sub hle]
  exact_mod_cast hcast

lemma residual_vec_eq_proj_mulVec (X : Matrix (Fin n) (Fin p) ℝ)
    (α : Fin p → ℝ) (w : Fin n → ℝ) (h : IsUnit (Xᵀ * X).det) :
    let y := X.mulVec α + w
    let αhat := ((Xᵀ * X)⁻¹ * Xᵀ).mulVec y
    y - X.mulVec αhat = (residualProj X).mulVec w := by
  intro y αhat
  have h1 : y - X.mulVec αhat = (residualProj X).mulVec y := by
    ext k
    simp only [residualProj, αhat, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.mulVec_mulVec,
      Matrix.mul_assoc, Pi.sub_apply]
  rw [h1]
  change (residualProj X).mulVec (X.mulVec α + w) = (residualProj X).mulVec w
  rw [Matrix.mulVec_add, Matrix.mulVec_mulVec, residualProj_mul_X X h, Matrix.zero_mulVec, zero_add]

end OLSProjection

end Routine
