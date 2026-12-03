import Statements
import Routine

open MeasureTheory ProbabilityTheory Matrix
open scoped BigOperators

namespace Proofs

/-- Helper: in a DAG LSEM, the observations of vertex `i`'s parents do not depend on vertex `i`'s
exogenous noise `W_i`. -/
lemma dag_parent_subMatrix_indep_noise {d n : ℕ} (A : Matrix (Fin d) (Fin d) ℝ)
    (hDAG : Statements.IsDAG A) (i : Fin d) (wi : Fin n → ℝ)
    (wOther : {v : Fin d // v ≠ i} → Fin n → ℝ) :
    Statements.subMatrix (Statements.lsemObs A (Statements.insertNoise i wi wOther))
      (Statements.parents A i) =
    Statements.subMatrix (Statements.lsemObs A (Statements.insertNoise i 0 wOther))
      (Statements.parents A i) := by
  obtain ⟨π, hπ⟩ := hDAG
  ext k m
  simp only [Statements.subMatrix, Statements.lsemObs]
  apply Finset.sum_congr rfl
  intro v _
  by_cases hvi : v = i
  · subst v
    have hmem : (Statements.parents A i).orderEmbOfFin rfl m ∈ Statements.parents A i :=
      (Statements.parents A i).orderEmbOfFin_mem rfl m
    have hne : A i ((Statements.parents A i).orderEmbOfFin rfl m) ≠ 0 := by
      unfold Statements.parents at hmem
      exact (Finset.mem_filter.mp hmem).2
    have hlt : (π ((Statements.parents A i).orderEmbOfFin rfl m)).val < (π i).val := hπ _ _ hne
    rw [Routine.dag_one_sub_inv_apply_eq_zero_of_lt hπ hlt, zero_mul, zero_mul]
  · simp [Statements.insertNoise, hvi]

/-- Helper: in a DAG LSEM, vertex `i`'s observations satisfy `X(i) = Z(i) α_i + W(i)`. -/
lemma dag_node_obs_eq_linear {d n : ℕ} (A : Matrix (Fin d) (Fin d) ℝ)
    (hDAG : Statements.IsDAG A) (i : Fin d) (W : Fin d → Fin n → ℝ) :
    Statements.lsemObs A W i =
      (Statements.subMatrix (Statements.lsemObs A W) (Statements.parents A i)).mulVec
        (fun m => A i ((Statements.parents A i).orderEmbOfFin rfl m)) + W i := by
  obtain ⟨π, hπ⟩ := hDAG
  ext k
  simp only [Pi.add_apply, Matrix.mulVec, dotProduct, Statements.subMatrix]
  -- From (1 - A) * (1 - A)⁻¹ = 1, we get lsemObs A W i k - ∑ j, A i j * lsemObs A W j k = W i k
  have hinv := Routine.dag_one_sub_mul_inv hπ
  have hlin : Statements.lsemObs A W i k - ∑ j : Fin d, A i j * Statements.lsemObs A W j k =
      W i k := by
    have hrow : ∑ v : Fin d, ((1 - A) * (1 - A)⁻¹) i v * W v k = W i k := by
      rw [hinv]
      simp [Matrix.one_apply]
    rw [← hrow]
    simp only [Statements.lsemObs, Matrix.mul_apply, Matrix.sub_apply, Matrix.one_apply,
      Finset.mul_sum, Finset.sum_mul, sub_mul, ite_mul, one_mul, zero_mul]
    rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)]
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro v _
    rw [Finset.sum_sub_distrib]
    congr 1
    · rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hji; rw [if_neg (Ne.symm hji)]
      · intro h; exact absurd (Finset.mem_univ i) h
    · apply Finset.sum_congr rfl; intro j _; ring
  have hsum_parents : ∑ j : Fin d, A i j * Statements.lsemObs A W j k =
      ∑ m : Fin (Statements.parents A i).card,
        Statements.lsemObs A W ((Statements.parents A i).orderEmbOfFin rfl m) k *
          A i ((Statements.parents A i).orderEmbOfFin rfl m) := by
    classical
    have hfilt : ∑ j : Fin d, A i j * Statements.lsemObs A W j k =
        ∑ j ∈ Statements.parents A i, A i j * Statements.lsemObs A W j k := by
      symm
      apply Finset.sum_subset (Finset.subset_univ _)
      intro j _ hj
      have h0 : A i j = 0 := by
        by_contra hne
        exact hj (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hne⟩)
      rw [h0, zero_mul]
    rw [hfilt]
    symm
    refine Finset.sum_bij (fun m _ => (Statements.parents A i).orderEmbOfFin rfl m) ?_ ?_ ?_ ?_
    · intro m _; exact (Statements.parents A i).orderEmbOfFin_mem rfl m
    · intro m1 _ m2 _ h; exact ((Statements.parents A i).orderEmbOfFin rfl).injective h
    · intro u hu
      let iso := (Statements.parents A i).orderIsoOfFin rfl
      refine ⟨iso.symm ⟨u, hu⟩, Finset.mem_univ _, ?_⟩
      exact congrArg Subtype.val (iso.apply_symm_apply ⟨u, hu⟩)
    · intro m _; ring
  linarith

theorem chiSquaredLemma (hRSS : Statements.RSSChi) : Statements.ChiSquaredLemma := by
  intro d n A i σ wOther hDAG hσ Z hRank
  let α : Fin (Statements.parents A i).card → ℝ :=
    fun m => A i ((Statements.parents A i).orderEmbOfFin rfl m)
  have hfun : (fun wi : Fin n → ℝ =>
      Statements.olsRSS (Statements.subMatrix (Statements.lsemObs A (Statements.insertNoise i wi wOther))
        (Statements.parents A i))
        (Statements.lsemObs A (Statements.insertNoise i wi wOther) i) / σ ^ 2) =
      (fun wi : Fin n → ℝ => Statements.olsRSS Z (Z.mulVec α + wi) / σ ^ 2) := by
    ext wi
    have hZ : Statements.subMatrix (Statements.lsemObs A (Statements.insertNoise i wi wOther))
        (Statements.parents A i) = Z :=
      dag_parent_subMatrix_indep_noise A hDAG i wi wOther
    have hobs : Statements.lsemObs A (Statements.insertNoise i wi wOther) i =
        Z.mulVec α + wi := by
      have h := dag_node_obs_eq_linear A hDAG i (Statements.insertNoise i wi wOther)
      rw [hZ] at h
      have hwi : Statements.insertNoise i wi wOther i = wi := by simp [Statements.insertNoise]
      rw [hwi] at h
      exact h
    rw [hZ, hobs]
  rw [hfun]
  exact hRSS Z α σ hσ hRank

end Proofs
