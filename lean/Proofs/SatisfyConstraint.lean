import Statements
import Routine

open MeasureTheory ProbabilityTheory Matrix
open scoped BigOperators ENNReal

namespace Proofs

private instance iidGaussian_isProb (n : ℕ) (σ : ℝ) :
    IsProbabilityMeasure (Statements.iidGaussian n σ) := by
  let v : NNReal := ⟨σ ^ 2, sq_nonneg σ⟩
  change IsProbabilityMeasure (Measure.pi fun _ : Fin n => gaussianReal 0 v)
  infer_instance

private instance lsemNoiseMeasure_isProb (d n : ℕ) (σ : ℝ) :
    IsProbabilityMeasure (Statements.lsemNoiseMeasure d n σ) := by
  unfold Statements.lsemNoiseMeasure
  infer_instance

private lemma gaussianReal_nullSingleton {σ : ℝ} (hσ : 0 < σ) :
    NullSingletonClass (gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩) := by
  let v : NNReal := ⟨σ ^ 2, sq_nonneg σ⟩
  have hv : v ≠ 0 := by
    intro h0
    have : σ ^ 2 = 0 := congrArg NNReal.toReal h0
    have : σ = 0 := sq_eq_zero_iff.mp this
    linarith
  constructor
  intro x
  change gaussianReal 0 v {x} = 0
  rw [gaussianReal_of_var_ne_zero 0 hv, withDensity_apply _ (measurableSet_singleton x)]
  rw [Measure.restrict_eq_zero.mpr (measure_singleton x), lintegral_zero_measure]

private lemma lsemNoise_split_measurePreserving {d n : ℕ} (σ : ℝ) (i : Fin d) :
    MeasurePreserving
      (fun w : Fin d → Fin n → ℝ => (w i, fun v : {v : Fin d // v ≠ i} => w v.val))
      (Statements.lsemNoiseMeasure d n σ)
      ((Statements.iidGaussian n σ).prod
        (Measure.pi fun _ : {v : Fin d // v ≠ i} => Statements.iidGaussian n σ)) := by
  let μ : Fin d → Measure (Fin n → ℝ) := fun _ => Statements.iidGaussian n σ
  let f : (Fin d → Fin n → ℝ) → (Fin n → ℝ) × ({v : Fin d // v ≠ i} → Fin n → ℝ) :=
    fun w => (w i, fun v => w v.val)
  have hf_meas : Measurable f :=
    (measurable_pi_apply i).prodMk (measurable_pi_lambda _ (fun v => measurable_pi_apply v.val))
  refine ⟨hf_meas, ?_⟩
  let e1 := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Fin d => Fin n → ℝ) (fun v => v = i)
  have hmp1 := measurePreserving_piEquivPiSubtypeProd μ (fun v => v = i)
  let e2 : ({v : Fin d // v = i} → Fin n → ℝ) ≃ᵐ (Fin n → ℝ) :=
    { toFun := fun g => g ⟨i, rfl⟩
      invFun := fun x _ => x
      left_inv := fun g => by ext ⟨v, hv⟩; subst hv; rfl
      right_inv := fun _ => rfl
      measurable_toFun := measurable_pi_apply (⟨i, rfl⟩ : {v : Fin d // v = i})
      measurable_invFun := measurable_pi_lambda _ (fun _ => measurable_id) }
  have hmp2 : MeasurePreserving e2
      (@Measure.pi {v : Fin d // v = i} (fun _ => Fin n → ℝ) (Subtype.fintype _) _
        (fun _ => Statements.iidGaussian n σ))
      (Statements.iidGaussian n σ) := by
    refine ⟨e2.measurable, ?_⟩
    ext A hA
    rw [Measure.map_apply e2.measurable hA]
    have hpre : e2 ⁻¹' A = Set.univ.pi (fun _ : {v : Fin d // v = i} => A) := by
      ext g
      simp only [Set.mem_preimage, Set.mem_univ_pi, e2, MeasurableEquiv.coe_mk, Equiv.coe_fn_mk]
      constructor
      · intro hg ⟨v, hv⟩; subst hv; exact hg
      · intro hg; exact hg ⟨i, rfl⟩
    rw [hpre, @Measure.pi_pi _ _ (Subtype.fintype _)]
    have hunique : (@Finset.univ {v : Fin d // v = i} (Subtype.fintype _)) = {⟨i, rfl⟩} := by
      ext ⟨v, hv⟩
      simp only [Finset.mem_univ, Finset.mem_singleton, Subtype.mk.injEq, true_iff]
      exact hv
    rw [hunique, Finset.prod_singleton]
  have hmp_prod : MeasurePreserving (Prod.map e2 id)
      ((@Measure.pi {v : Fin d // v = i} (fun _ => Fin n → ℝ) (Subtype.fintype _) _
        (fun _ => Statements.iidGaussian n σ)).prod
        (Measure.pi fun _ : {v : Fin d // v ≠ i} => Statements.iidGaussian n σ))
      ((Statements.iidGaussian n σ).prod
        (Measure.pi fun _ : {v : Fin d // v ≠ i} => Statements.iidGaussian n σ)) :=
    hmp2.prod (MeasurePreserving.id _)
  have hcomp : f = (Prod.map e2 id) ∘ e1 := by
    ext w
    · rfl
    · rfl
  have hmp_all : MeasurePreserving f (Statements.lsemNoiseMeasure d n σ)
      ((Statements.iidGaussian n σ).prod
        (Measure.pi fun _ : {v : Fin d // v ≠ i} => Statements.iidGaussian n σ)) := by
    rw [hcomp]
    exact hmp_prod.comp hmp1
  exact hmp_all.map_eq

private lemma flatten_iidGaussian_measurePreserving {d n : ℕ} (σ : ℝ) (i : Fin d) :
    let I := {v : Fin d // v ≠ i} × Fin n
    let eI : I ≃ Fin (Fintype.card I) := Fintype.equivFin I
    let v : NNReal := ⟨σ ^ 2, sq_nonneg σ⟩
    let g := gaussianReal 0 v
    MeasurePreserving
      (fun (wOther : {v : Fin d // v ≠ i} → Fin n → ℝ) (idx : Fin (Fintype.card I)) =>
        wOther (eI.symm idx).1 (eI.symm idx).2)
      (Measure.pi fun _ : {v : Fin d // v ≠ i} => Statements.iidGaussian n σ)
      (Measure.pi fun _ : Fin (Fintype.card I) => g) := by
  intro I eI v g
  let fl : ({v : Fin d // v ≠ i} → Fin n → ℝ) → (Fin (Fintype.card I) → ℝ) :=
    fun wOther idx => wOther (eI.symm idx).1 (eI.symm idx).2
  have hfl_meas : Measurable fl :=
    measurable_pi_lambda _ (fun idx =>
      (measurable_pi_apply (eI.symm idx).2).comp (measurable_pi_apply (eI.symm idx).1))
  refine ⟨hfl_meas, ?_⟩
  symm
  apply Measure.pi_eq
  intro s hs
  rw [Measure.map_apply hfl_meas (MeasurableSet.univ_pi hs)]
  let rect : {v : Fin d // v ≠ i} → Set (Fin n → ℝ) :=
    fun v => Set.univ.pi (fun k : Fin n => s (eI (v, k)))
  have hpre : fl ⁻¹' Set.univ.pi s = Set.univ.pi rect := by
    ext wOther
    simp only [Set.mem_preimage, Set.mem_univ_pi, fl, rect]
    constructor
    · intro h v k
      have := h (eI (v, k))
      simp at this
      exact this
    · intro h idx
      have := h (eI.symm idx).1 (eI.symm idx).2
      rwa [Prod.mk.eta, Equiv.apply_symm_apply] at this
  rw [hpre, Measure.pi_pi]
  have hinner : ∀ u : {v : Fin d // v ≠ i},
      Statements.iidGaussian n σ (rect u) = ∏ k : Fin n, g (s (eI (u, k))) := fun u => by
    change (Measure.pi (fun _ : Fin n => g)) (rect u) = _
    exact Measure.pi_pi _ _
  simp_rw [hinner]
  rw [← Fintype.prod_prod_type']
  exact Fintype.prod_equiv eI _ _ (fun _ => rfl)

/-- In a DAG LSEM with `σ > 0` and `|parents A i| ≤ n`, the parent design matrix `Z(i)` has
full column rank almost surely under the exogenous noise of the remaining vertices. -/
private lemma dag_parent_full_rank_ae {d n : ℕ} (A : Matrix (Fin d) (Fin d) ℝ)
    (hDAG : Statements.IsDAG A) (i : Fin d) {σ : ℝ} (hσ : 0 < σ)
    (hp : (Statements.parents A i).card ≤ n) :
    ∀ᵐ (wOther : {v : Fin d // v ≠ i} → Fin n → ℝ) ∂
      (Measure.pi fun _ : {v : Fin d // v ≠ i} => Statements.iidGaussian n σ),
      IsUnit ((Statements.subMatrix (Statements.lsemObs A (Statements.insertNoise i 0 wOther))
        (Statements.parents A i))ᵀ *
        Statements.subMatrix (Statements.lsemObs A (Statements.insertNoise i 0 wOther))
        (Statements.parents A i)).det := by
  obtain ⟨π, hπ⟩ := hDAG
  let p := (Statements.parents A i).card
  let emb : Fin p ↪o Fin d := (Statements.parents A i).orderEmbOfFin rfl
  let I := {v : Fin d // v ≠ i} × Fin n
  let eI : I ≃ Fin (Fintype.card I) := Fintype.equivFin I
  let fl : ({v : Fin d // v ≠ i} → Fin n → ℝ) → (Fin (Fintype.card I) → ℝ) :=
    fun wOther idx => wOther (eI.symm idx).1 (eI.symm idx).2
  let Zpoly : Matrix (Fin n) (Fin p) (MvPolynomial (Fin (Fintype.card I)) ℝ) :=
    fun k m => ∑ v : {v : Fin d // v ≠ i},
      MvPolynomial.C (((1 - A)⁻¹) (emb m) v.val) * MvPolynomial.X (eI (v, k))
  let P : MvPolynomial (Fin (Fintype.card I)) ℝ := (Zpolyᵀ * Zpoly).det
  have heval_Z : ∀ (wOther : {v : Fin d // v ≠ i} → Fin n → ℝ) (k : Fin n) (m : Fin p),
      MvPolynomial.eval (fl wOther) (Zpoly k m) =
        Statements.subMatrix (Statements.lsemObs A (Statements.insertNoise i 0 wOther))
          (Statements.parents A i) k m := by
    intro wOther k m
    simp only [Zpoly, map_sum, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X, fl,
      Equiv.symm_apply_apply, Statements.subMatrix, Statements.lsemObs]
    have hsplit : ∑ j : Fin d, ((1 - A)⁻¹) (emb m) j * Statements.insertNoise i 0 wOther j k =
        ∑ v : {v : Fin d // v ≠ i}, ((1 - A)⁻¹) (emb m) v.val * wOther v k := by
      have hterm_i : ((1 - A)⁻¹) (emb m) i * Statements.insertNoise i 0 wOther i k = 0 := by
        simp [Statements.insertNoise]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), hterm_i, zero_add]
      symm
      refine Finset.sum_bij (fun v _ => v.val) ?_ ?_ ?_ ?_
      · intro v _; exact Finset.mem_erase.mpr ⟨v.property, Finset.mem_univ _⟩
      · intro v1 _ v2 _ h; exact Subtype.ext h
      · intro j hj
        exact ⟨⟨j, (Finset.mem_erase.mp hj).1⟩, Finset.mem_univ _, rfl⟩
      · intro v _; simp [Statements.insertNoise, v.property]
    exact hsplit.symm
  have heval_P : ∀ wOther : {v : Fin d // v ≠ i} → Fin n → ℝ,
      MvPolynomial.eval (fl wOther) P =
        ((Statements.subMatrix (Statements.lsemObs A (Statements.insertNoise i 0 wOther))
          (Statements.parents A i))ᵀ *
          Statements.subMatrix (Statements.lsemObs A (Statements.insertNoise i 0 wOther))
          (Statements.parents A i)).det := by
    intro wOther
    dsimp [P]
    rw [RingHom.map_det]
    congr 1
    ext m1 m2
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.mul_apply,
      Matrix.transpose_apply, map_sum, map_mul]
    apply Finset.sum_congr rfl
    intro k _
    rw [heval_Z wOther k m1, heval_Z wOther k m2]
  -- Show P ≠ 0 via explicit realization wOther₀ where Z(wOther₀) = [I_p; 0]
  have hP_ne : P ≠ 0 := by
    let wOther₀ : {v : Fin d // v ≠ i} → Fin n → ℝ := fun v k =>
      if hk : k.val < p then (1 - A) v.val (emb ⟨k.val, hk⟩) else 0
    have hZ0 : ∀ (k : Fin n) (m : Fin p),
        Statements.subMatrix (Statements.lsemObs A (Statements.insertNoise i 0 wOther₀))
          (Statements.parents A i) k m = if k.val = m.val then 1 else 0 := by
      intro k m
      by_cases hk : k.val < p
      · let k' : Fin p := ⟨k.val, hk⟩
        have hmem : emb m ∈ Statements.parents A i := (Statements.parents A i).orderEmbOfFin_mem rfl m
        have hne : A i (emb m) ≠ 0 := by
          unfold Statements.parents at hmem; exact (Finset.mem_filter.mp hmem).2
        have hlt : (π (emb m)).val < (π i).val := hπ _ _ hne
        have hinv_i : ((1 - A)⁻¹) (emb m) i = 0 :=
          Routine.dag_one_sub_inv_apply_eq_zero_of_lt hπ hlt
        have hsum : Statements.subMatrix (Statements.lsemObs A (Statements.insertNoise i 0 wOther₀))
            (Statements.parents A i) k m =
            ∑ v : Fin d, ((1 - A)⁻¹) (emb m) v * (1 - A) v (emb k') := by
          simp only [Statements.subMatrix, Statements.lsemObs]
          apply Finset.sum_congr rfl
          intro v _
          by_cases hvi : v = i
          · subst v; rw [hinv_i, zero_mul, zero_mul]
          · simp only [Statements.insertNoise, dif_neg hvi, wOther₀, dif_pos hk]
            rfl
        rw [hsum]
        have hprod : ∑ v : Fin d, ((1 - A)⁻¹) (emb m) v * (1 - A) v (emb k') =
            ((1 - A)⁻¹ * (1 - A)) (emb m) (emb k') := rfl
        rw [hprod, Matrix.nonsing_inv_mul _ (Routine.dag_one_sub_isUnit_det hπ), Matrix.one_apply]
        by_cases hkm : k.val = m.val
        · have heq : m = k' := Fin.ext hkm.symm
          rw [if_pos (congrArg emb heq), if_pos hkm]
        · have hne' : emb m ≠ emb k' := fun h => hkm (congrArg Fin.val (emb.injective h)).symm
          rw [if_neg hne', if_neg hkm]
      · have hne : k.val ≠ m.val := fun h => hk (h ▸ m.isLt)
        simp only [hne, ↓reduceIte, Statements.subMatrix, Statements.lsemObs]
        apply Finset.sum_eq_zero
        intro v _
        by_cases hvi : v = i
        · subst v; simp [Statements.insertNoise]
        · simp [Statements.insertNoise, hvi, wOther₀, hk]
    have hgram : (Statements.subMatrix (Statements.lsemObs A (Statements.insertNoise i 0 wOther₀))
        (Statements.parents A i))ᵀ *
        Statements.subMatrix (Statements.lsemObs A (Statements.insertNoise i 0 wOther₀))
        (Statements.parents A i) = 1 := by
      ext m1 m2
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply, hZ0]
      let k1 : Fin n := ⟨m1.val, lt_of_lt_of_le m1.isLt hp⟩
      rw [Finset.sum_eq_single k1]
      · simp [k1, Fin.ext_iff]
      · intro k _ hk
        have hne : k.val ≠ m1.val := fun h => hk (Fin.ext h)
        simp [hne]
      · intro h; exact absurd (Finset.mem_univ k1) h
    intro hP0
    have h1 := heval_P wOther₀
    rw [hP0, map_zero, hgram, Matrix.det_one] at h1
    exact zero_ne_one h1
  -- Pull back the measure-zero polynomial vanishing set
  let vσ : NNReal := ⟨σ ^ 2, sq_nonneg σ⟩
  have : NullSingletonClass (gaussianReal 0 vσ) := gaussianReal_nullSingleton hσ
  have hzero := Routine.mvPolynomial_eval_eq_zero_measure_zero (Fintype.card I)
    (fun _ => gaussianReal 0 vσ) P hP_ne
  have hmp := flatten_iidGaussian_measurePreserving (d := d) (n := n) σ i
  have hmeas_zero : MeasurableSet {x : Fin (Fintype.card I) → ℝ | MvPolynomial.eval x P = 0} :=
    (isClosed_eq (Routine.mvPolynomial_eval_continuous P) continuous_const).measurableSet
  have hpre_zero : (Measure.pi fun _ : {v : Fin d // v ≠ i} => Statements.iidGaussian n σ)
      (fl ⁻¹' {x | MvPolynomial.eval x P = 0}) = 0 := by
    rw [hmp.measure_preimage hmeas_zero.nullMeasurableSet]
    exact hzero
  rw [ae_iff]
  convert hpre_zero using 2
  ext wOther
  simp only [Set.mem_ofPred_eq, Set.mem_preimage, isUnit_iff_ne_zero, not_not, heval_P]

/-- Unconditional single-vertex chi-squared law under `lsemNoiseMeasure`, derived from
`ChiSquaredLemma` by conditioning ONLY on vertex `i`'s non-`i` noises (hence parent matrix)
and integrating via Tonelli/Fubini. -/
private lemma unconditional_rss_chiSquared (hChi : Statements.ChiSquaredLemma)
    {d n : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) (hDAG : Statements.IsDAG A) (i : Fin d)
    {σ : ℝ} (hσ : 0 < σ) (hp : (Statements.parents A i).card ≤ n)
    {B : Set ℝ} (hB : MeasurableSet B) :
    Statements.lsemNoiseMeasure d n σ
      {w | Statements.olsRSS (Statements.subMatrix (Statements.lsemObs A w) (Statements.parents A i))
        (Statements.lsemObs A w i) / σ ^ 2 ∈ B} =
      Statements.chiSquared (n - (Statements.parents A i).card) B := by
  let g : (Fin d → Fin n → ℝ) → ℝ := fun w =>
    Statements.olsRSS (Statements.subMatrix (Statements.lsemObs A w) (Statements.parents A i))
      (Statements.lsemObs A w i) / σ ^ 2
  have hg_meas : Measurable g := by
    have hobs_meas : ∀ u k, Measurable (fun w : Fin d → Fin n → ℝ => Statements.lsemObs A w u k) := by
      intro u k
      unfold Statements.lsemObs
      refine Finset.measurable_sum _ (fun v _ => measurable_const.mul ?_)
      exact (measurable_pi_apply k).comp (measurable_pi_apply v)
    let gram : (Fin d → Fin n → ℝ) →
        Matrix (Fin (Statements.parents A i).card) (Fin (Statements.parents A i).card) ℝ :=
      fun w => (Statements.subMatrix (Statements.lsemObs A w) (Statements.parents A i))ᵀ *
        Statements.subMatrix (Statements.lsemObs A w) (Statements.parents A i)
    have hgram_entry : ∀ a b, Measurable (fun w : Fin d → Fin n → ℝ => gram w a b) := by
      intro a b
      simp only [gram, Matrix.mul_apply, Matrix.transpose_apply, Statements.subMatrix]
      exact Finset.measurable_sum _ (fun k _ => (hobs_meas _ k).mul (hobs_meas _ k))
    have hdet_meas : Measurable (fun w : Fin d → Fin n → ℝ => (gram w).det) := by
      simp only [Matrix.det_apply]
      refine Finset.measurable_sum _ (fun τ _ => ?_)
      exact (Finset.measurable_prod _ (fun r _ => hgram_entry (τ r) r)).const_smul _
    have hadj_meas : ∀ a b, Measurable (fun w : Fin d → Fin n → ℝ => (gram w).adjugate a b) := by
      intro a b
      simp only [Matrix.adjugate_apply, Matrix.det_apply]
      refine Finset.measurable_sum _ (fun τ _ => ?_)
      refine Measurable.const_smul ?_ _
      refine Finset.measurable_prod _ (fun r _ => ?_)
      simp only [Matrix.updateRow_apply]
      split_ifs
      · exact measurable_const
      · exact hgram_entry (τ r) r
    have hinv_entry : ∀ a b, Measurable (fun w : Fin d → Fin n → ℝ => (gram w)⁻¹ a b) := by
      intro a b
      simp only [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv']
      exact hdet_meas.inv.mul (hadj_meas a b)
    have hhat_meas : ∀ m, Measurable (fun w : Fin d → Fin n → ℝ =>
        Statements.olsHat (Statements.subMatrix (Statements.lsemObs A w) (Statements.parents A i))
          (Statements.lsemObs A w i) m) := by
      intro m
      simp only [Statements.olsHat, Matrix.mulVec, dotProduct, Matrix.mul_apply,
        Matrix.transpose_apply, Statements.subMatrix]
      refine Finset.measurable_sum _ (fun k _ => ?_)
      refine Measurable.mul ?_ (hobs_meas i k)
      refine Finset.measurable_sum _ (fun r _ => ?_)
      exact (hinv_entry m r).mul (hobs_meas _ k)
    refine Measurable.div_const ?_ (σ ^ 2)
    refine Finset.measurable_sum _ (fun k _ => ?_)
    refine Measurable.pow_const ?_ 2
    refine (hobs_meas i k).sub ?_
    simp only [Matrix.mulVec, dotProduct, Statements.subMatrix]
    exact Finset.measurable_sum _ (fun m _ => (hobs_meas _ k).mul (hhat_meas m))
  -- Split lsemNoiseMeasure into (wi, wOther)
  let split : (Fin d → Fin n → ℝ) → (Fin n → ℝ) × ({v : Fin d // v ≠ i} → Fin n → ℝ) :=
    fun w => (w i, fun v => w v.val)
  let Sprod : Set ((Fin n → ℝ) × ({v : Fin d // v ≠ i} → Fin n → ℝ)) :=
    {p | g (Statements.insertNoise i p.1 p.2) ∈ B}
  have hins_meas : Measurable (fun p : (Fin n → ℝ) × ({v : Fin d // v ≠ i} → Fin n → ℝ) =>
      Statements.insertNoise i p.1 p.2) := by
    apply measurable_pi_lambda; intro v
    by_cases hvi : v = i
    · subst v; simp [Statements.insertNoise, measurable_fst]
    · simp only [Statements.insertNoise, dif_neg hvi]
      exact (measurable_pi_apply (⟨v, hvi⟩ : {v : Fin d // v ≠ i})).comp measurable_snd
  have hSprod_meas : MeasurableSet Sprod := hB.preimage (hg_meas.comp hins_meas)
  have hpre : split ⁻¹' Sprod = {w | g w ∈ B} := by
    ext w
    have hrew : Statements.insertNoise i (w i) (fun v : {v : Fin d // v ≠ i} => w v.val) = w := by
      ext v k
      by_cases hvi : v = i
      · subst v; simp [Statements.insertNoise]
      · simp [Statements.insertNoise, hvi]
    simp [Sprod, split, hrew]
  have hmp := lsemNoise_split_measurePreserving (d := d) (n := n) σ i
  change Statements.lsemNoiseMeasure d n σ {w | g w ∈ B} = _
  rw [← hpre, hmp.measure_preimage hSprod_meas.nullMeasurableSet,
    Measure.prod_apply_symm hSprod_meas]
  have hae_rank := dag_parent_full_rank_ae A hDAG i hσ hp
  have hae_eq : ∀ᵐ (wOther : {v : Fin d // v ≠ i} → Fin n → ℝ) ∂
      (Measure.pi fun _ : {v : Fin d // v ≠ i} => Statements.iidGaussian n σ),
      Statements.iidGaussian n σ ((fun wi => (wi, wOther)) ⁻¹' Sprod) =
        Statements.chiSquared (n - (Statements.parents A i).card) B := by
    filter_upwards [hae_rank] with wOther hRank
    have hchi := hChi A i σ wOther hDAG hσ hRank
    have hslice : (fun wi => (wi, wOther)) ⁻¹' Sprod =
        (fun wi => g (Statements.insertNoise i wi wOther)) ⁻¹' B := rfl
    rw [hslice]
    have hwi_meas : Measurable (fun wi : Fin n → ℝ => g (Statements.insertNoise i wi wOther)) :=
      hg_meas.comp (hins_meas.comp (measurable_id.prodMk measurable_const))
    rw [← Measure.map_apply hwi_meas hB]
    exact congrArg (fun μ => μ B) hchi
  change (∫⁻ wOther, Statements.iidGaussian n σ ((fun wi => (wi, wOther)) ⁻¹' Sprod) ∂_) = _
  rw [lintegral_congr_ae hae_eq, lintegral_const]
  have hprob : (Measure.pi fun _ : {v : Fin d // v ≠ i} => Statements.iidGaussian n σ) Set.univ = 1 :=
    measure_univ
  rw [hprob, mul_one]

theorem satisfyConstraint (hChi : Statements.ChiSquaredLemma) : Statements.SatisfyConstraint := by
  intro d n σ ε τ hσ hε0 hε1 hτ
  -- Part 1: Fixed-DAG per-edge false positive bound via unconditional union bound + Lemma 1
  have hfixed : ∀ (A : Matrix (Fin d) (Fin d) ℝ) (i j : Fin d),
      Statements.IsDAG A → i ≠ j → A i j = 0 → A j i = 0 →
      (Statements.parents A i).card ≤ n → (Statements.parents A j).card ≤ n →
      (Statements.lsemNoiseMeasure d n σ
        {w | Statements.ecutDeclaresEdge τ (Statements.lsemObs A w) i j}).toReal ≤ ε := by
    intro A i j hDAG hij hAij hAji hpi hqj
    obtain ⟨π, hπ⟩ := hDAG
    let Si := Statements.parents A i
    let Sj := Statements.parents A j
    let p := Si.card
    let q := Sj.card
    have hiSi : i ∉ Si := by
      intro h; unfold Si Statements.parents at h
      exact (Finset.mem_filter.mp h).2 (Routine.dag_diag_eq_zero hπ i)
    have hjSi : j ∉ Si := by
      intro h; unfold Si Statements.parents at h
      exact (Finset.mem_filter.mp h).2 hAij
    have hiSj : i ∉ Sj := by
      intro h; unfold Sj Statements.parents at h
      exact (Finset.mem_filter.mp h).2 hAji
    have hjSj : j ∉ Sj := by
      intro h; unfold Sj Statements.parents at h
      exact (Finset.mem_filter.mp h).2 (Routine.dag_diag_eq_zero hπ j)
    let τ' : ℝ := (τ p q - |((q : ℝ) - (p : ℝ))| * σ ^ 2) / (2 * σ ^ 2)
    let RSSi : (Fin d → Fin n → ℝ) → ℝ := fun w =>
      Statements.olsRSS (Statements.subMatrix (Statements.lsemObs A w) Si) (Statements.lsemObs A w i)
    let RSSj : (Fin d → Fin n → ℝ) → ℝ := fun w =>
      Statements.olsRSS (Statements.subMatrix (Statements.lsemObs A w) Sj) (Statements.lsemObs A w j)
    let Ei : Set (Fin d → Fin n → ℝ) := {w | |RSSi w / σ ^ 2 - (n - p : ℕ)| > τ'}
    let Ej : Set (Fin d → Fin n → ℝ) := {w | |RSSj w / σ ^ 2 - (n - q : ℕ)| > τ'}
    -- Deterministic event inclusion: ecutDeclaresEdge ⊆ Ei ∪ Ej
    have hsub : {w | Statements.ecutDeclaresEdge τ (Statements.lsemObs A w) i j} ⊆ Ei ∪ Ej := by
      intro w hw
      have hpair : |RSSi w - RSSj w| > τ p q := hw Si Sj hiSi hjSi hiSj hjSj
      have hσ2_pos : 0 < σ ^ 2 := sq_pos_of_pos hσ
      have hcast_p : ((n - p : ℕ) : ℝ) = (n : ℝ) - (p : ℝ) := Nat.cast_sub hpi
      have hcast_q : ((n - q : ℕ) : ℝ) = (n : ℝ) - (q : ℝ) := Nat.cast_sub hqj
      have htri : |RSSi w - RSSj w| ≤
          |RSSi w - ((n - p : ℕ) : ℝ) * σ ^ 2| + |RSSj w - ((n - q : ℕ) : ℝ) * σ ^ 2| +
            |((q : ℝ) - (p : ℝ))| * σ ^ 2 := by
        have hdecomp : RSSi w - RSSj w =
            (RSSi w - ((n - p : ℕ) : ℝ) * σ ^ 2) - (RSSj w - ((n - q : ℕ) : ℝ) * σ ^ 2) +
              ((q : ℝ) - (p : ℝ)) * σ ^ 2 := by
          rw [hcast_p, hcast_q]; ring
        rw [hdecomp]
        have h1 := abs_add_le
          ((RSSi w - ((n - p : ℕ) : ℝ) * σ ^ 2) - (RSSj w - ((n - q : ℕ) : ℝ) * σ ^ 2))
          (((q : ℝ) - (p : ℝ)) * σ ^ 2)
        have h2 := abs_sub (RSSi w - ((n - p : ℕ) : ℝ) * σ ^ 2)
          (RSSj w - ((n - q : ℕ) : ℝ) * σ ^ 2)
        rw [abs_mul, abs_of_pos hσ2_pos] at h1
        linarith
      have hsum_gt : |RSSi w - ((n - p : ℕ) : ℝ) * σ ^ 2| + |RSSj w - ((n - q : ℕ) : ℝ) * σ ^ 2| >
          τ p q - |((q : ℝ) - (p : ℝ))| * σ ^ 2 := by linarith
      have hor : |RSSi w - ((n - p : ℕ) : ℝ) * σ ^ 2| > (τ p q - |((q : ℝ) - (p : ℝ))| * σ ^ 2) / 2 ∨
          |RSSj w - ((n - q : ℕ) : ℝ) * σ ^ 2| > (τ p q - |((q : ℝ) - (p : ℝ))| * σ ^ 2) / 2 := by
        by_contra hboth
        push Not at hboth
        linarith
      rcases hor with hi_gt | hj_gt
      · left
        change |RSSi w / σ ^ 2 - (n - p : ℕ)| > τ'
        have hrew : |RSSi w / σ ^ 2 - (n - p : ℕ)| =
            |RSSi w - ((n - p : ℕ) : ℝ) * σ ^ 2| / σ ^ 2 := by
          have hsub_eq : RSSi w / σ ^ 2 - (n - p : ℕ) =
              (RSSi w - ((n - p : ℕ) : ℝ) * σ ^ 2) / σ ^ 2 := by
            field_simp [ne_of_gt hσ2_pos]
          rw [hsub_eq, abs_div, abs_of_pos hσ2_pos]
        rw [hrew]
        dsimp [τ']
        rw [gt_iff_lt, div_lt_div_iff₀ (by positivity) hσ2_pos]
        nlinarith
      · right
        change |RSSj w / σ ^ 2 - (n - q : ℕ)| > τ'
        have hrew : |RSSj w / σ ^ 2 - (n - q : ℕ)| =
            |RSSj w - ((n - q : ℕ) : ℝ) * σ ^ 2| / σ ^ 2 := by
          have hsub_eq : RSSj w / σ ^ 2 - (n - q : ℕ) =
              (RSSj w - ((n - q : ℕ) : ℝ) * σ ^ 2) / σ ^ 2 := by
            field_simp [ne_of_gt hσ2_pos]
          rw [hsub_eq, abs_div, abs_of_pos hσ2_pos]
        rw [hrew]
        dsimp [τ']
        rw [gt_iff_lt, div_lt_div_iff₀ (by positivity) hσ2_pos]
        nlinarith
    -- Tail bound for a single vertex using unconditional_rss_chiSquared
    have htail : ∀ (u : Fin d) (hu : (Statements.parents A u).card ≤ n),
        (Statements.lsemNoiseMeasure d n σ
          {w | |Statements.olsRSS (Statements.subMatrix (Statements.lsemObs A w) (Statements.parents A u))
            (Statements.lsemObs A w u) / σ ^ 2 - (n - (Statements.parents A u).card : ℕ)| > τ'}).toReal ≤
        1 - Statements.chiSquaredCDF (n - (Statements.parents A u).card)
              (τ' + (n - (Statements.parents A u).card : ℕ)) +
            Statements.chiSquaredCDF (n - (Statements.parents A u).card)
              (-τ' + (n - (Statements.parents A u).card : ℕ)) := by
      intro u hu
      let k := n - (Statements.parents A u).card
      let B : Set ℝ := {y : ℝ | |y - (k : ℝ)| > τ'}
      let Bhi : Set ℝ := Set.Ioi (τ' + (k : ℝ))
      let Blo : Set ℝ := Set.Iic (-τ' + (k : ℝ))
      have hB_meas : MeasurableSet B := measurableSet_lt measurable_const (measurable_id.sub measurable_const).abs
      have hB_sub : B ⊆ Bhi ∪ Blo := by
        intro y hy
        have h1 : τ' < |y - (k : ℝ)| := hy
        rcases lt_abs.mp h1 with hpos | hneg
        · left; change τ' + (k : ℝ) < y; linarith
        · right; change y ≤ -τ' + (k : ℝ); linarith
      have hlaw := unconditional_rss_chiSquared hChi A ⟨π, hπ⟩ u hσ hu hB_meas
      change (Statements.lsemNoiseMeasure d n σ
        {w | Statements.olsRSS (Statements.subMatrix (Statements.lsemObs A w) (Statements.parents A u))
          (Statements.lsemObs A w u) / σ ^ 2 ∈ B}).toReal ≤ _
      rw [hlaw]
      have : IsProbabilityMeasure (Statements.chiSquared k) := by
        unfold Statements.chiSquared Statements.stdGaussianPi
        exact Measure.isProbabilityMeasure_map
          (Finset.measurable_sum _ (fun r _ => (measurable_pi_apply r).pow_const 2)).aemeasurable
      have hmono : Statements.chiSquared k B ≤ Statements.chiSquared k Bhi + Statements.chiSquared k Blo :=
        le_trans (measure_mono hB_sub) (measure_union_le Bhi Blo)
      have hto : (Statements.chiSquared k B).toReal ≤
          (Statements.chiSquared k Bhi).toReal + (Statements.chiSquared k Blo).toReal := by
        rw [← ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)]
        exact ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨measure_ne_top _ _, measure_ne_top _ _⟩) hmono
      have hhi : (Statements.chiSquared k Bhi).toReal =
          1 - Statements.chiSquaredCDF k (τ' + (k : ℝ)) := by
        have hcompl : Bhi = (Set.Iic (τ' + (k : ℝ)))ᶜ := by ext y; simp [Bhi]
        rw [hcompl, prob_compl_eq_one_sub measurableSet_Iic,
          ENNReal.toReal_sub_of_le (prob_le_one) ENNReal.one_ne_top, ENNReal.toReal_one]
        rfl
      rw [hhi] at hto
      exact hto
    have hunion_le : (Statements.lsemNoiseMeasure d n σ
        {w | Statements.ecutDeclaresEdge τ (Statements.lsemObs A w) i j}).toReal ≤
        (Statements.lsemNoiseMeasure d n σ Ei).toReal +
        (Statements.lsemNoiseMeasure d n σ Ej).toReal := by
      have hm : Statements.lsemNoiseMeasure d n σ
          {w | Statements.ecutDeclaresEdge τ (Statements.lsemObs A w) i j} ≤
          Statements.lsemNoiseMeasure d n σ Ei + Statements.lsemNoiseMeasure d n σ Ej :=
        le_trans (measure_mono (μ := Statements.lsemNoiseMeasure d n σ) hsub)
          (measure_union_le (μ := Statements.lsemNoiseMeasure d n σ) Ei Ej)
      rw [← ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)]
      exact ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨measure_ne_top _ _, measure_ne_top _ _⟩) hm
    have hti := htail i hpi
    have htj := htail j hqj
    have hspec := hτ p q hpi hqj
    dsimp only at hspec
    linarith
  -- Part 2: Bayesian aggregated false-positive rate
  refine ⟨hfixed, ?_⟩
  intro Θ _ π _ A hDAGs hcards hmeas_sets hint pairs num den hden_pos
  have hnum_le : num ≤ ε * den := by
    dsimp only [num, den]
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro e he
    have hij : e.1 ≠ e.2 := (Finset.mem_filter.mp he).2
    let S : Set Θ := {θ | A θ e.1 e.2 = 0 ∧ A θ e.2 e.1 = 0}
    have hle_on : ∫ θ in S,
        (Statements.lsemNoiseMeasure d n σ
          {w | Statements.ecutDeclaresEdge τ (Statements.lsemObs (A θ) w) e.1 e.2}).toReal ∂π ≤
        ∫ _θ in S, ε ∂π := by
      refine setIntegral_mono_on (hint e.1 e.2) (integrable_const ε).integrableOn (hmeas_sets e.1 e.2) ?_
      intro θ hθ
      exact hfixed (A θ) e.1 e.2 (hDAGs θ) hij hθ.1 hθ.2 (hcards θ e.1) (hcards θ e.2)
    rw [setIntegral_const, smul_eq_mul, Measure.real] at hle_on
    linarith
  exact (div_le_iff₀ hden_pos).mpr hnum_le

end Proofs
