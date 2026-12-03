import Statements
import Routine

open MeasureTheory ProbabilityTheory Filter Topology
open scoped BigOperators ENNReal

namespace Proofs

private lemma prob_r_le_zero {ι Ω : Type} [Fintype ι] [MeasurableSpace Ω]
    (prob : Statements.EdgeTestProblem ι Ω) (e : ι) :
    prob.P e {x | prob.r e x ≤ 0} = 0 := by
  have hmeas : MeasurableSet {x | prob.r e x ≤ 0} :=
    measurableSet_le (prob.hr_meas e) measurable_const
  rw [prob.hP_eq e, withDensity_apply _ hmeas]
  have h0 : ∀ x ∈ {x | prob.r e x ≤ 0}, ENNReal.ofReal (prob.r e x) = 0 := fun x hx =>
    ENNReal.ofReal_of_nonpos hx
  rw [setLIntegral_congr_fun hmeas h0, lintegral_zero]

private lemma integrable_r {ι Ω : Type} [Fintype ι] [MeasurableSpace Ω]
    (prob : Statements.EdgeTestProblem ι Ω) (e : ι) :
    Integrable (prob.r e) (prob.Q e) := by
  have := prob.hP_prob e
  have := prob.hQ_prob e
  refine ⟨(prob.hr_meas e).aestronglyMeasurable, ?_⟩
  rw [HasFiniteIntegral]
  have heq : (∫⁻ x, ‖prob.r e x‖ₑ ∂(prob.Q e)) = prob.P e Set.univ := by
    rw [prob.hP_eq e, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    congr 1; ext x
    rw [Real.enorm_eq_ofReal (prob.hr_nonneg e x)]
  rw [heq, measure_univ]
  exact ENNReal.one_lt_top

private lemma integral_P_eq_integral_mul_Q {ι Ω : Type} [Fintype ι] [MeasurableSpace Ω]
    (prob : Statements.EdgeTestProblem ι Ω) (e : ι) {f : Ω → ℝ}
    (_hf_meas : Measurable f) (_hf_bdd : ∀ x, |f x| ≤ 1) :
    ∫ x, f x ∂(prob.P e) = ∫ x, prob.r e x * f x ∂(prob.Q e) := by
  have := prob.hP_prob e
  have := prob.hQ_prob e
  rw [prob.hP_eq e, integral_withDensity_eq_integral_toReal_smul (prob.hr_meas e).ennreal_ofReal
    (Filter.Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top))]
  congr 1; ext x
  rw [ENNReal.toReal_ofReal (prob.hr_nonneg e x), smul_eq_mul]

private lemma optDetector_isDetector {ι Ω : Type} [Fintype ι] [MeasurableSpace Ω]
    (prob : Statements.EdgeTestProblem ι Ω) (γ η : ℝ) (hη0 : 0 ≤ η) (hη1 : η ≤ 1) :
    Statements.IsDetector (Statements.optDetector prob γ η) := by
  intro e
  refine ⟨?_, ?_⟩
  · unfold Statements.optDetector
    refine Measurable.ite (measurableSet_lt (prob.hr_meas e) measurable_const) measurable_const ?_
    exact Measurable.ite (measurableSet_eq_fun (prob.hr_meas e) measurable_const)
      measurable_const measurable_const
  · intro x
    unfold Statements.optDetector
    split_ifs <;> constructor <;> linarith

private lemma optDetector_fpr_eq {ι Ω : Type} [Fintype ι] [MeasurableSpace Ω]
    (prob : Statements.EdgeTestProblem ι Ω) (γ η : ℝ) :
    Statements.fpr prob (Statements.optDetector prob γ η) =
      ∑ e, prob.wPlus e *
        ((prob.P e {x | prob.r e x < (prob.wMinus e / prob.wPlus e) * γ}).toReal +
          (1 - η) * (prob.P e {x | prob.r e x = (prob.wMinus e / prob.wPlus e) * γ}).toReal) := by
  unfold Statements.fpr
  congr 1; ext e
  have := prob.hP_prob e
  let c := (prob.wMinus e / prob.wPlus e) * γ
  let Slt : Set Ω := {x | prob.r e x < c}
  let Seq : Set Ω := {x | prob.r e x = c}
  have hSlt : MeasurableSet Slt := measurableSet_lt (prob.hr_meas e) measurable_const
  have hSeq : MeasurableSet Seq := measurableSet_eq_fun (prob.hr_meas e) measurable_const
  have hfun : Statements.optDetector prob γ η e =
      fun x => Slt.indicator (fun _ => (1 : ℝ)) x + Seq.indicator (fun _ => (1 - η : ℝ)) x := by
    ext x
    simp only [Statements.optDetector, Set.indicator_apply, Slt, Seq, c, Set.mem_ofPred_eq]
    split_ifs with h1 h2
    · exact absurd h2 (ne_of_lt h1)
    · ring
    · ring
    · ring
  rw [hfun, integral_add ((integrable_const (1 : ℝ)).indicator hSlt)
    ((integrable_const (1 - η)).indicator hSeq),
    integral_indicator_const _ hSlt, integral_indicator_const _ hSeq]
  simp only [smul_eq_mul, mul_one, Measure.real]
  ring

theorem optimalRule : Statements.OptimalRule := by
  intro ι Ω _ _ _ prob ε hε0 hε1
  have : ∀ e, IsProbabilityMeasure (prob.P e) := prob.hP_prob
  have : ∀ e, IsProbabilityMeasure (prob.Q e) := prob.hQ_prob
  let c : ι → ℝ := fun e => prob.wMinus e / prob.wPlus e
  have hc_pos : ∀ e, 0 < c e := fun e => div_pos (prob.hwMinus_pos e) (prob.hwPlus_pos e)
  let F : ℝ → ℝ := fun t => ∑ e, prob.wPlus e * (prob.P e {x | prob.r e x < c e * t}).toReal
  let G : ℝ → ℝ := fun t => ∑ e, prob.wPlus e * (prob.P e {x | prob.r e x ≤ c e * t}).toReal
  have hF_mono : Monotone F := fun a b hab => by
    apply Finset.sum_le_sum; intro e _
    apply mul_le_mul_of_nonneg_left _ (le_of_lt (prob.hwPlus_pos e))
    refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono fun x hx => ?_)
    exact lt_of_lt_of_le hx (mul_le_mul_of_nonneg_left hab (le_of_lt (hc_pos e)))
  have hG_mono : Monotone G := fun a b hab => by
    apply Finset.sum_le_sum; intro e _
    apply mul_le_mul_of_nonneg_left _ (le_of_lt (prob.hwPlus_pos e))
    refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono fun x hx => ?_)
    exact le_trans hx (mul_le_mul_of_nonneg_left hab (le_of_lt (hc_pos e)))
  have hFG : ∀ t, F t ≤ G t := fun t => by
    apply Finset.sum_le_sum; intro e _
    apply mul_le_mul_of_nonneg_left _ (le_of_lt (prob.hwPlus_pos e))
    exact ENNReal.toReal_mono (measure_ne_top _ _)
      (measure_mono fun x (hx : prob.r e x < c e * t) => le_of_lt hx)
  have hG0 : G 0 = 0 := by
    simp only [G, mul_zero]
    apply Finset.sum_eq_zero; intro e _
    rw [prob_r_le_zero prob e]; simp
  have hF0 : F 0 = 0 := by
    have hnn : 0 ≤ F 0 := Finset.sum_nonneg fun e _ =>
      mul_nonneg (le_of_lt (prob.hwPlus_pos e)) ENNReal.toReal_nonneg
    linarith [hFG 0, hG0]
  -- F(n) → 1 as n → ∞
  have hF_tendsto_one : Tendsto (fun n : ℕ => F (n : ℝ)) atTop (nhds 1) := by
    have h1 : (1 : ℝ) = ∑ e : ι, prob.wPlus e * (1 : ℝ) := by simp [prob.hwPlus_sum]
    rw [h1]
    apply tendsto_finsetSum
    intro e _
    apply Tendsto.const_mul
    have hmono : Monotone (fun n : ℕ => {x | prob.r e x < c e * (n : ℝ)}) := fun a b hab x hx =>
      lt_of_lt_of_le hx (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hab) (le_of_lt (hc_pos e)))
    have hunion : (⋃ n : ℕ, {x | prob.r e x < c e * (n : ℝ)}) = Set.univ := by
      ext x; simp only [Set.mem_iUnion, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
      obtain ⟨n, hn⟩ := exists_nat_gt (prob.r e x / c e)
      exact ⟨n, (div_lt_iff₀ (hc_pos e)).mp hn |>.trans_eq (mul_comm _ _)⟩
    have ht := tendsto_measure_iUnion_atTop hmono (μ := prob.P e)
    rw [hunion, measure_univ] at ht
    have hto := (ENNReal.continuousAt_toReal ENNReal.one_ne_top).tendsto.comp ht
    rw [ENNReal.toReal_one] at hto
    exact hto
  let S : Set ℝ := {t : ℝ | 0 ≤ t ∧ F t ≤ ε}
  have hS_ne : S.Nonempty := ⟨0, le_refl 0, by linarith [hF0]⟩
  have hS_bdd : BddAbove S := by
    have hev : ∀ᶠ n : ℕ in atTop, ε < F (n : ℝ) :=
      hF_tendsto_one.eventually (Ioi_mem_nhds hε1)
    obtain ⟨N, hN⟩ := hev.exists
    refine ⟨(N : ℝ), fun t ht => ?_⟩
    by_contra hgt
    push Not at hgt
    have : F (N : ℝ) ≤ F t := hF_mono (le_of_lt hgt)
    linarith [ht.2, hN]
  let γ : ℝ := sSup S
  have hγ_nonneg : 0 ≤ γ := le_csSup hS_bdd hS_ne.some_mem |>.trans' hS_ne.some_mem.1
  -- Right limit: ε ≤ G γ
  have hε_le_Gγ : ε ≤ G γ := by
    have hG_tendsto : Tendsto (fun n : ℕ => G (γ + 1 / ((n : ℝ) + 1))) atTop (nhds (G γ)) := by
      apply tendsto_finsetSum
      intro e _
      apply Tendsto.const_mul
      have hanti : Antitone (fun n : ℕ => {x | prob.r e x ≤ c e * (γ + 1 / ((n : ℝ) + 1))}) := by
        intro a b hab x hx
        refine le_trans hx (mul_le_mul_of_nonneg_left ?_ (le_of_lt (hc_pos e)))
        gcongr
      have hinter : (⋂ n : ℕ, {x | prob.r e x ≤ c e * (γ + 1 / ((n : ℝ) + 1))}) =
          {x | prob.r e x ≤ c e * γ} := by
        ext x; simp only [Set.mem_iInter, Set.mem_ofPred_eq]
        constructor
        · intro h
          by_contra hgt; push Not at hgt
          obtain ⟨n, hn⟩ := exists_nat_gt (c e / (prob.r e x - c e * γ))
          have hpos : 0 < prob.r e x - c e * γ := sub_pos.mpr hgt
          have h1 : c e / ((n : ℝ) + 1) < prob.r e x - c e * γ := by
            rw [div_lt_iff₀ (by positivity)]
            have h2 : c e < (n : ℝ) * (prob.r e x - c e * γ) := (div_lt_iff₀ hpos).mp hn
            nlinarith
          have hle := h n
          have : c e * (γ + 1 / ((n : ℝ) + 1)) = c e * γ + c e / ((n : ℝ) + 1) := by ring
          linarith
        · intro h n
          refine le_trans h (mul_le_mul_of_nonneg_left ?_ (le_of_lt (hc_pos e)))
          linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity]
      have hmeas : ∀ n : ℕ, NullMeasurableSet {x | prob.r e x ≤ c e * (γ + 1 / ((n : ℝ) + 1))}
          (prob.P e) := fun n => (measurableSet_le (prob.hr_meas e) measurable_const).nullMeasurableSet
      have ht := tendsto_measure_iInter_atTop hmeas hanti ⟨0, measure_ne_top _ _⟩
      rw [hinter] at ht
      exact (ENNReal.continuousAt_toReal (measure_ne_top _ _)).tendsto.comp ht
    have hge : ∀ n : ℕ, ε ≤ G (γ + 1 / ((n : ℝ) + 1)) := by
      intro n
      have hgt : γ < γ + 1 / ((n : ℝ) + 1) := by linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity]
      have hnotmem : γ + 1 / ((n : ℝ) + 1) ∉ S := fun hm => not_le_of_gt hgt (le_csSup hS_bdd hm)
      have hnn : 0 ≤ γ + 1 / ((n : ℝ) + 1) := by linarith
      have hFgt : ε < F (γ + 1 / ((n : ℝ) + 1)) := by
        by_contra hle; push Not at hle
        exact hnotmem ⟨hnn, hle⟩
      exact le_trans (le_of_lt hFgt) (hFG _)
    exact ge_of_tendsto hG_tendsto (Filter.Eventually.of_forall hge)
  have hγ_pos : 0 < γ := by
    by_contra hle
    have hγ0 : γ = 0 := le_antisymm (not_lt.mp hle) hγ_nonneg
    rw [hγ0, hG0] at hε_le_Gγ
    linarith
  -- Left limit: F γ ≤ ε
  have hFγ_le_ε : F γ ≤ ε := by
    have hF_tendsto : Tendsto (fun n : ℕ => F (γ - 1 / ((n : ℝ) + 1))) atTop (nhds (F γ)) := by
      apply tendsto_finsetSum
      intro e _
      apply Tendsto.const_mul
      have hmono : Monotone (fun n : ℕ => {x | prob.r e x < c e * (γ - 1 / ((n : ℝ) + 1))}) := by
        intro a b hab x hx
        refine lt_of_lt_of_le hx (mul_le_mul_of_nonneg_left ?_ (le_of_lt (hc_pos e)))
        gcongr
      have hunion : (⋃ n : ℕ, {x | prob.r e x < c e * (γ - 1 / ((n : ℝ) + 1))}) =
          {x | prob.r e x < c e * γ} := by
        ext x; simp only [Set.mem_iUnion, Set.mem_ofPred_eq]
        constructor
        · rintro ⟨n, hn⟩
          refine lt_of_lt_of_le hn (mul_le_mul_of_nonneg_left ?_ (le_of_lt (hc_pos e)))
          linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity]
        · intro hlt
          have hpos : 0 < c e * γ - prob.r e x := sub_pos.mpr hlt
          obtain ⟨n, hn⟩ := exists_nat_gt (c e / (c e * γ - prob.r e x))
          refine ⟨n, ?_⟩
          have h1 : c e / ((n : ℝ) + 1) < c e * γ - prob.r e x := by
            rw [div_lt_iff₀ (by positivity)]
            have h2 : c e < (n : ℝ) * (c e * γ - prob.r e x) := (div_lt_iff₀ hpos).mp hn
            nlinarith
          have : c e * (γ - 1 / ((n : ℝ) + 1)) = c e * γ - c e / ((n : ℝ) + 1) := by ring
          linarith
      have ht := tendsto_measure_iUnion_atTop hmono (μ := prob.P e)
      rw [hunion] at ht
      exact (ENNReal.continuousAt_toReal (measure_ne_top _ _)).tendsto.comp ht
    have hle : ∀ n : ℕ, F (γ - 1 / ((n : ℝ) + 1)) ≤ ε := by
      intro n
      have hlt : γ - 1 / ((n : ℝ) + 1) < γ := by linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity]
      obtain ⟨t, htS, htl⟩ := exists_lt_of_lt_csSup hS_ne hlt
      exact le_trans (hF_mono (le_of_lt htl)) htS.2
    exact le_of_tendsto hF_tendsto (Filter.Eventually.of_forall hle)
  -- Boundary mass pEq = G γ - F γ
  let pEq : ℝ := ∑ e, prob.wPlus e * (prob.P e {x | prob.r e x = c e * γ}).toReal
  have hpEq_eq : pEq = G γ - F γ := by
    have hsub : G γ - F γ = ∑ e, prob.wPlus e *
        ((prob.P e {x | prob.r e x ≤ c e * γ}).toReal -
          (prob.P e {x | prob.r e x < c e * γ}).toReal) := by
      simp only [G, F, ← Finset.sum_sub_distrib, ← mul_sub]
    rw [hsub]
    apply Finset.sum_congr rfl
    intro e _
    congr 1
    have hdisj : Disjoint {x | prob.r e x < c e * γ} {x | prob.r e x = c e * γ} := by
      rw [Set.disjoint_left]; intro x hx1 hx2; exact ne_of_lt hx1 hx2
    have hunion : {x | prob.r e x ≤ c e * γ} =
        {x | prob.r e x < c e * γ} ∪ {x | prob.r e x = c e * γ} := by
      ext x; simp [le_iff_lt_or_eq]
    have hmEq : MeasurableSet {x | prob.r e x = c e * γ} :=
      measurableSet_eq_fun (prob.hr_meas e) measurable_const
    rw [hunion, measure_union hdisj hmEq,
      ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)]
    ring
  have hpEq_nn : 0 ≤ pEq := by linarith [hFG γ, hpEq_eq]
  let α : ℝ := if pEq = 0 then 0 else (ε - F γ) / pEq
  let η : ℝ := 1 - α
  have hα0 : 0 ≤ α := by
    dsimp [α]; split_ifs with h0
    · exact le_refl 0
    · exact div_nonneg (by linarith) hpEq_nn
  have hα1 : α ≤ 1 := by
    dsimp [α]; split_ifs with h0
    · norm_num
    · have hp_pos : 0 < pEq := lt_of_le_of_ne hpEq_nn (Ne.symm h0)
      rw [div_le_one hp_pos]; linarith
  have hη0 : 0 ≤ η := by linarith
  have hη1 : η ≤ 1 := by linarith
  have hfpr_eq : Statements.fpr prob (Statements.optDetector prob γ η) = ε := by
    rw [optDetector_fpr_eq]
    have hsplit : ∑ e, prob.wPlus e *
        ((prob.P e {x | prob.r e x < c e * γ}).toReal +
          (1 - η) * (prob.P e {x | prob.r e x = c e * γ}).toReal) =
        F γ + (1 - η) * pEq := by
      simp only [F, pEq, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
      congr 1; apply Finset.sum_congr rfl; intro e _; ring
    change (∑ e, prob.wPlus e *
        ((prob.P e {x | prob.r e x < c e * γ}).toReal +
          (1 - η) * (prob.P e {x | prob.r e x = c e * γ}).toReal)) = ε
    rw [hsplit]
    have h1η : 1 - η = α := by ring
    rw [h1η]
    dsimp [α]
    split_ifs with h0
    · linarith
    · rw [div_mul_cancel₀ _ h0]; ring
  refine ⟨γ, η, hγ_pos, hη0, hη1, optDetector_isDetector prob γ η hη0 hη1, hfpr_eq, ?_⟩
  -- Optimality via Neyman-Pearson fundamental inequality
  intro φ hφ hφ_fpr
  let φStar := Statements.optDetector prob γ η
  have hφStar := optDetector_isDetector prob γ η hη0 hη1
  have hpt : ∀ e x, 0 ≤ (φStar e x - φ e x) * (γ * prob.wMinus e - prob.wPlus e * prob.r e x) := by
    intro e x
    have hφx := (hφ e).2 x
    have hwp := prob.hwPlus_pos e
    dsimp [φStar, Statements.optDetector]
    split_ifs with hlt heq
    · have h1 : 0 ≤ 1 - φ e x := by linarith
      have h2 : 0 ≤ γ * prob.wMinus e - prob.wPlus e * prob.r e x := by
        have := (lt_div_iff₀' hwp).mp (by
          calc prob.r e x < (prob.wMinus e / prob.wPlus e) * γ := hlt
            _ = (γ * prob.wMinus e) / prob.wPlus e := by ring)
        linarith
      exact mul_nonneg h1 h2
    · have h2 : γ * prob.wMinus e - prob.wPlus e * prob.r e x = 0 := by
        rw [heq]; field_simp [ne_of_gt hwp]; ring
      rw [h2, mul_zero]
    · have hgt : (prob.wMinus e / prob.wPlus e) * γ < prob.r e x :=
        lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm heq)
      have h1 : 0 - φ e x ≤ 0 := by linarith
      have h2 : γ * prob.wMinus e - prob.wPlus e * prob.r e x ≤ 0 := by
        have := (div_lt_iff₀' hwp).mp (by
          calc (γ * prob.wMinus e) / prob.wPlus e = (prob.wMinus e / prob.wPlus e) * γ := by ring
            _ < prob.r e x := hgt)
        linarith
      exact mul_nonneg_of_nonpos_of_nonpos h1 h2
  have hsum_nn : 0 ≤ ∑ e, ∫ x, (φStar e x - φ e x) *
      (γ * prob.wMinus e - prob.wPlus e * prob.r e x) ∂(prob.Q e) := by
    apply Finset.sum_nonneg; intro e _
    exact integral_nonneg (hpt e)
  have hterm : ∀ e,
      ∫ x, (φStar e x - φ e x) * (γ * prob.wMinus e - prob.wPlus e * prob.r e x) ∂(prob.Q e) =
      γ * (prob.wMinus e * ∫ x, (1 - φ e x) ∂(prob.Q e) -
           prob.wMinus e * ∫ x, (1 - φStar e x) ∂(prob.Q e)) -
      (prob.wPlus e * ∫ x, φStar e x ∂(prob.P e) - prob.wPlus e * ∫ x, φ e x ∂(prob.P e)) := by
    intro e
    have hdiff_meas : Measurable (fun x => φStar e x - φ e x) := (hφStar e).1.sub (hφ e).1
    have hdiff_bdd : ∀ x, |φStar e x - φ e x| ≤ 1 := fun x => by
      have h1 := (hφStar e).2 x; have h2 := (hφ e).2 x
      rw [abs_le]; constructor <;> linarith
    have hint_φStarQ : Integrable (φStar e) (prob.Q e) :=
      Integrable.of_bound (hφStar e).1.aestronglyMeasurable 1 (Filter.Eventually.of_forall fun x => by
        rw [Real.norm_eq_abs, abs_of_nonneg ((hφStar e).2 x).1]; exact ((hφStar e).2 x).2)
    have hint_φQ : Integrable (φ e) (prob.Q e) :=
      Integrable.of_bound (hφ e).1.aestronglyMeasurable 1 (Filter.Eventually.of_forall fun x => by
        rw [Real.norm_eq_abs, abs_of_nonneg ((hφ e).2 x).1]; exact ((hφ e).2 x).2)
    have hint_φStarP : Integrable (φStar e) (prob.P e) :=
      Integrable.of_bound (hφStar e).1.aestronglyMeasurable 1 (Filter.Eventually.of_forall fun x => by
        rw [Real.norm_eq_abs, abs_of_nonneg ((hφStar e).2 x).1]; exact ((hφStar e).2 x).2)
    have hint_φP : Integrable (φ e) (prob.P e) :=
      Integrable.of_bound (hφ e).1.aestronglyMeasurable 1 (Filter.Eventually.of_forall fun x => by
        rw [Real.norm_eq_abs, abs_of_nonneg ((hφ e).2 x).1]; exact ((hφ e).2 x).2)
    have hint_r_diff : Integrable (fun x => (φStar e x - φ e x) * prob.r e x) (prob.Q e) := by
      refine Integrable.mono' (integrable_r prob e)
        (hdiff_meas.mul (prob.hr_meas e)).aestronglyMeasurable (Filter.Eventually.of_forall fun x => ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (prob.hr_nonneg e x)]
      calc |φStar e x - φ e x| * prob.r e x ≤ 1 * prob.r e x :=
            mul_le_mul_of_nonneg_right (hdiff_bdd x) (prob.hr_nonneg e x)
        _ = prob.r e x := one_mul _
    have hdiffQ : Integrable (fun x => φStar e x - φ e x) (prob.Q e) := hint_φStarQ.sub hint_φQ
    have hexpand : (fun x => (φStar e x - φ e x) * (γ * prob.wMinus e - prob.wPlus e * prob.r e x)) =
        fun x => (γ * prob.wMinus e) * (φStar e x - φ e x) -
          prob.wPlus e * ((φStar e x - φ e x) * prob.r e x) := by
      ext x; ring
    rw [hexpand, integral_sub (hdiffQ.const_mul _) (hint_r_diff.const_mul _),
      integral_const_mul, integral_const_mul]
    have hP_int : ∫ x, (φStar e x - φ e x) * prob.r e x ∂(prob.Q e) =
        ∫ x, φStar e x ∂(prob.P e) - ∫ x, φ e x ∂(prob.P e) := by
      have hcomm : (fun x => (φStar e x - φ e x) * prob.r e x) =
          fun x => prob.r e x * (φStar e x - φ e x) := by ext x; ring
      rw [hcomm, ← integral_P_eq_integral_mul_Q prob e hdiff_meas hdiff_bdd,
        integral_sub hint_φStarP hint_φP]
    have hQ_int : ∫ x, (φStar e x - φ e x) ∂(prob.Q e) =
        ∫ x, (1 - φ e x) ∂(prob.Q e) - ∫ x, (1 - φStar e x) ∂(prob.Q e) := by
      rw [integral_sub hint_φStarQ hint_φQ,
        integral_sub (integrable_const 1) hint_φQ,
        integral_sub (integrable_const 1) hint_φStarQ]
      ring
    rw [hP_int, hQ_int]; ring
  simp_rw [hterm] at hsum_nn
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib,
    Finset.sum_sub_distrib] at hsum_nn
  change 0 ≤ γ * (Statements.fnr prob φ - Statements.fnr prob φStar) -
      (Statements.fpr prob φStar - Statements.fpr prob φ) at hsum_nn
  have hdiff_fpr : 0 ≤ Statements.fpr prob φStar - Statements.fpr prob φ := by
    dsimp [φStar]; linarith
  have hmul : 0 ≤ γ * (Statements.fnr prob φ - Statements.fnr prob φStar) := by linarith
  have hsub : 0 ≤ Statements.fnr prob φ - Statements.fnr prob φStar :=
    nonneg_of_mul_nonneg_right hmul hγ_pos
  linarith

end Proofs
