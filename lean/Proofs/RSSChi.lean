import Statements
import Routine

open MeasureTheory ProbabilityTheory Matrix WithLp
open scoped BigOperators RealInnerProductSpace

namespace Proofs

private lemma iidGaussian_map_div_sigma (n : ℕ) {σ : ℝ} (hσ : 0 < σ) :
    (Statements.iidGaussian n σ).map (fun w : Fin n → ℝ => fun k => w k / σ) =
      Statements.stdGaussianPi n := by
  unfold Statements.iidGaussian Statements.stdGaussianPi
  let v : NNReal := ⟨σ ^ 2, sq_nonneg σ⟩
  have hcoord : ∀ _k : Fin n,
      (gaussianReal 0 v).map (fun t : ℝ => σ⁻¹ * t) = gaussianReal 0 1 := by
    intro _k
    rw [gaussianReal_map_const_mul σ⁻¹]
    congr 1
    · simp
    · ext
      have hne : σ ≠ 0 := ne_of_gt hσ
      change (σ⁻¹ ^ 2) * (σ ^ 2) = 1
      field_simp [hne]
  have hpi : (Measure.pi (fun _ : Fin n => gaussianReal 0 v)).map
      (fun w : Fin n → ℝ => fun k => σ⁻¹ * w k) =
      Measure.pi (fun _ : Fin n => (gaussianReal 0 v).map (fun t : ℝ => σ⁻¹ * t)) :=
    Measure.pi_map_pi (μ := fun _ : Fin n => gaussianReal 0 v)
      (f := fun _ : Fin n => fun t : ℝ => σ⁻¹ * t)
      (fun _ => (measurable_const_mul σ⁻¹).aemeasurable)
  have hfun : (fun w : Fin n → ℝ => fun k => w k / σ) =
      (fun w : Fin n → ℝ => fun k => σ⁻¹ * w k) := by
    ext w k; ring
  change (Measure.pi (fun _ : Fin n => gaussianReal 0 v)).map _ = _
  rw [hfun, hpi]
  exact congrArg Measure.pi (funext hcoord)

private lemma stdGaussianPi_map_subcoords {n k : ℕ} (S : Finset (Fin n)) (hcard : S.card = k) :
    (Statements.stdGaussianPi n).map
      (fun z : Fin n → ℝ => fun j : Fin k => z (S.orderEmbOfFin hcard j)) =
      Statements.stdGaussianPi k := by
  unfold Statements.stdGaussianPi
  let iso : Fin k ≃o S := S.orderIsoOfFin hcard
  have hemb : ∀ j : Fin k, S.orderEmbOfFin hcard j = (iso j).val := fun _ => rfl
  symm
  apply Measure.pi_eq
  intro s hs
  have hmeas_proj : Measurable (fun z : Fin n → ℝ => fun j : Fin k => z (S.orderEmbOfFin hcard j)) :=
    measurable_pi_lambda _ (fun j => measurable_pi_apply (S.orderEmbOfFin hcard j))
  rw [Measure.map_apply hmeas_proj (MeasurableSet.univ_pi hs)]
  let t : Fin n → Set ℝ := fun i =>
    if h : i ∈ S then s (iso.symm ⟨i, h⟩) else Set.univ
  have hpre : (fun z : Fin n → ℝ => fun j : Fin k => z (S.orderEmbOfFin hcard j)) ⁻¹'
      Set.univ.pi s = Set.univ.pi t := by
    ext z
    simp only [Set.mem_preimage, Set.mem_univ_pi, t]
    constructor
    · intro hz i
      split_ifs with hi
      · have heq : S.orderEmbOfFin hcard (iso.symm ⟨i, hi⟩) = i := by
          rw [hemb]
          exact congrArg Subtype.val (iso.apply_symm_apply ⟨i, hi⟩)
        simpa [heq] using hz (iso.symm ⟨i, hi⟩)
      · exact Set.mem_univ _
    · intro hz j
      have hj : S.orderEmbOfFin hcard j ∈ S := S.orderEmbOfFin_mem hcard j
      have hsym : iso.symm ⟨S.orderEmbOfFin hcard j, hj⟩ = j := iso.symm_apply_apply j
      have hzj := hz (S.orderEmbOfFin hcard j)
      rw [dif_pos hj, hsym] at hzj
      exact hzj
  rw [hpre, Measure.pi_pi]
  rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun i : Fin n => i ∈ S)]
  have hnotS : ∏ i ∈ Finset.univ.filter (fun i : Fin n => i ∉ S),
      gaussianReal 0 1 (t i) = 1 := by
    apply Finset.prod_eq_one
    intro i hi
    have hni : i ∉ S := (Finset.mem_filter.mp hi).2
    simp only [t, dif_neg hni, measure_univ]
  rw [hnotS, mul_one]
  symm
  refine Finset.prod_bij (fun j _ => (iso j).val) ?_ ?_ ?_ ?_
  · intro j _
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (iso j).property⟩
  · intro j1 _ j2 _ h
    exact iso.injective (Subtype.ext h)
  · intro i hi
    have hiS : i ∈ S := (Finset.mem_filter.mp hi).2
    refine ⟨iso.symm ⟨i, hiS⟩, Finset.mem_univ _, ?_⟩
    exact congrArg Subtype.val (iso.apply_symm_apply ⟨i, hiS⟩)
  · intro j _
    have hj : (iso j).val ∈ S := (iso j).property
    have hsym : iso.symm ⟨(iso j).val, hj⟩ = j := iso.symm_apply_apply j
    dsimp only [t]
    rw [dif_pos hj, hsym]

theorem rssChi : Statements.RSSChi := by
  intro n p X α σ hσ hRank
  let Q := Routine.residualProj X
  have hH : Q.IsHermitian := Routine.residualProj_isHermitian X
  classical
  let S : Finset (Fin n) := Finset.univ.filter (fun k : Fin n => hH.eigenvalues k = 1)
  have hcard : S.card = n - p := Routine.residualProj_card_one_eigenvalues X hRank
  -- Step 1: express scaled RSS in terms of standardized noise w / σ
  have hrss_eq : (fun w : Fin n → ℝ => Statements.olsRSS X (X.mulVec α + w) / σ ^ 2) =
      (fun z : Fin n → ℝ => ∑ k : Fin n, (Q.mulVec z k) ^ 2) ∘
        (fun w : Fin n → ℝ => fun k => w k / σ) := by
    ext w
    simp only [Function.comp_apply, Statements.olsRSS]
    have hres : (X.mulVec α + w) - X.mulVec (Statements.olsHat X (X.mulVec α + w)) = Q.mulVec w :=
      Routine.residual_vec_eq_proj_mulVec X α w hRank
    have hterm : ∀ k : Fin n,
        ((X.mulVec α + w) k - (X.mulVec (Statements.olsHat X (X.mulVec α + w))) k) ^ 2 / σ ^ 2 =
        (Q.mulVec (fun j => w j / σ) k) ^ 2 := by
      intro k
      have hk : (X.mulVec α + w) k - (X.mulVec (Statements.olsHat X (X.mulVec α + w))) k =
          Q.mulVec w k := congrFun hres k
      rw [hk]
      have hmul : Q.mulVec (fun j => w j / σ) k = Q.mulVec w k / σ := by
        simp only [Matrix.mulVec, dotProduct, Finset.sum_div]
        apply Finset.sum_congr rfl; intro j _; ring
      rw [hmul, div_pow]
    rw [Finset.sum_div]
    exact Finset.sum_congr rfl (fun k _ => hterm k)
  have hf_meas : Measurable (fun z : Fin n → ℝ => ∑ k : Fin n, (Q.mulVec z k) ^ 2) := by
    refine Finset.measurable_sum _ (fun k _ => ?_)
    have hlin : Measurable (fun z : Fin n → ℝ => Q.mulVec z k) := by
      simp only [Matrix.mulVec, dotProduct]
      exact Finset.measurable_sum _ (fun j _ => measurable_const.mul (measurable_pi_apply j))
    exact hlin.pow_const 2
  have hdiv_meas : Measurable (fun w : Fin n → ℝ => fun k => w k / σ) :=
    measurable_pi_lambda _ (fun k => Measurable.div_const (f := fun w : Fin n → ℝ => w k)
      (measurable_pi_apply k) σ)
  rw [hrss_eq, ← Measure.map_map hf_meas hdiv_meas, iidGaussian_map_div_sigma n hσ]
  -- Step 2: rewrite via stdGaussian and orthonormal eigenbasis of Q
  let b : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n)) := hH.eigenvectorBasis
  let g : EuclideanSpace ℝ (Fin n) → ℝ := fun v => ∑ k : Fin n, (Q.mulVec v.ofLp k) ^ 2
  have hg_meas : Measurable g := by
    refine Finset.measurable_sum _ (fun k _ => ?_)
    have hlin : Measurable (fun v : EuclideanSpace ℝ (Fin n) => Q.mulVec v.ofLp k) := by
      simp only [Matrix.mulVec, dotProduct]
      refine Finset.measurable_sum _ (fun j _ => measurable_const.mul ?_)
      exact (EuclideanSpace.proj j).continuous.measurable
    exact hlin.pow_const 2
  have hcomp1 : (fun z : Fin n → ℝ => ∑ k : Fin n, (Q.mulVec z k) ^ 2) = g ∘ (toLp 2) := rfl
  rw [hcomp1, ← Measure.map_map hg_meas (by fun_prop)]
  have hstd : (Statements.stdGaussianPi n).map (toLp 2) = stdGaussian (EuclideanSpace ℝ (Fin n)) :=
    ProbabilityTheory.map_pi_eq_stdGaussian
  rw [hstd, ProbabilityTheory.stdGaussian_eq_map_pi_orthonormalBasis b]
  have hbasis_meas : Measurable (fun c : Fin n → ℝ => ∑ k : Fin n, c k • b k) := by
    refine Finset.measurable_sum _ (fun k _ => (measurable_pi_apply k).smul_const (b k))
  rw [Measure.map_map hg_meas hbasis_meas]
  -- Step 3: compute g (∑ k, c k • b k) = ∑ j : Fin (n - p), (c (emb j)) ^ 2
  have hg_eval : (g ∘ fun c : Fin n → ℝ => ∑ k : Fin n, c k • b k) =
      (fun u : Fin (n - p) → ℝ => ∑ j : Fin (n - p), (u j) ^ 2) ∘
        (fun c : Fin n → ℝ => fun j : Fin (n - p) => c (S.orderEmbOfFin hcard j)) := by
    ext c
    simp only [Function.comp_apply, g]
    -- Compute Q.mulVec (∑ k, c k • (b k).ofLp) = (∑ k, (hH.eigenvalues k * c k) • b k).ofLp
    have hvec : Q.mulVec (∑ k : Fin n, c k • b k).ofLp =
        (∑ k : Fin n, (hH.eigenvalues k * c k) • b k).ofLp := by
      have hofLp : (∑ k : Fin n, c k • b k).ofLp = ∑ k : Fin n, c k • (b k).ofLp := by
        ext j; simp
      rw [hofLp, Matrix.mulVec_sum]
      have hterm : ∀ k : Fin n, Q.mulVec (c k • (b k).ofLp) =
          (hH.eigenvalues k * c k) • (b k).ofLp := fun k => by
        rw [Matrix.mulVec_smul, hH.mulVec_eigenvectorBasis k, smul_smul, mul_comm]
      simp_rw [hterm]
      ext j; simp
    rw [hvec]
    -- Squared Euclidean norm in orthonormal basis b
    set v : EuclideanSpace ℝ (Fin n) := ∑ k : Fin n, (hH.eigenvalues k * c k) • b k
    have hnorm1 : ∑ k : Fin n, (v.ofLp k) ^ 2 = ‖v‖ ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq]
    have hnorm2 : ‖v‖ ^ 2 = ∑ k : Fin n, (hH.eigenvalues k * c k) ^ 2 := by
      have hrepr : ‖b.repr v‖ ^ 2 = ‖v‖ ^ 2 := by rw [b.repr.norm_map]
      rw [← hrepr, EuclideanSpace.real_norm_sq_eq]
      apply Finset.sum_congr rfl
      intro k _
      have hcoord : (b.repr v).ofLp k = hH.eigenvalues k * c k := by
        simp [v, map_sum, map_smul, b.repr_self, Pi.single_apply]
      rw [hcoord]
    rw [hnorm1, hnorm2]
    -- Restrict sum to S = {k | eigenvalues k = 1}
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun k : Fin n => hH.eigenvalues k = 1)]
    have hzero : ∑ k ∈ Finset.univ.filter (fun k : Fin n => ¬hH.eigenvalues k = 1),
        (hH.eigenvalues k * c k) ^ 2 = 0 := by
      apply Finset.sum_eq_zero
      intro k hk
      have hne1 : hH.eigenvalues k ≠ 1 := (Finset.mem_filter.mp hk).2
      rcases Routine.residualProj_eigenvalue_zero_or_one X hRank k with h0 | h1
      · simp [h0]
      · exact absurd h1 hne1
    rw [hzero, add_zero]
    have hone : ∑ k ∈ S, (hH.eigenvalues k * c k) ^ 2 = ∑ k ∈ S, (c k) ^ 2 := by
      apply Finset.sum_congr rfl
      intro k hk
      have h1 : hH.eigenvalues k = 1 := (Finset.mem_filter.mp hk).2
      rw [h1, one_mul]
    rw [hone]
    symm
    refine Finset.sum_bij (fun j _ => S.orderEmbOfFin hcard j) ?_ ?_ ?_ ?_
    · intro j _; exact S.orderEmbOfFin_mem hcard j
    · intro j1 _ j2 _ h; exact (S.orderEmbOfFin hcard).injective h
    · intro k hk
      let iso := S.orderIsoOfFin hcard
      refine ⟨iso.symm ⟨k, hk⟩, Finset.mem_univ _, ?_⟩
      exact congrArg Subtype.val (iso.apply_symm_apply ⟨k, hk⟩)
    · intro j _; rfl
  rw [hg_eval]
  have hsum_meas : Measurable (fun u : Fin (n - p) → ℝ => ∑ j : Fin (n - p), (u j) ^ 2) :=
    Finset.measurable_sum _ (fun j _ => (measurable_pi_apply j).pow_const 2)
  have hsub_meas : Measurable (fun c : Fin n → ℝ => fun j : Fin (n - p) => c (S.orderEmbOfFin hcard j)) :=
    measurable_pi_lambda _ (fun j => measurable_pi_apply _)
  change (Statements.stdGaussianPi n).map _ = Statements.chiSquared (n - p)
  rw [← Measure.map_map hsum_meas hsub_meas, stdGaussianPi_map_subcoords S hcard]
  rfl

end Proofs
