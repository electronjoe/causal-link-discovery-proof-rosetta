import Statements
import Routine

open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal

namespace Proofs

private lemma renyiIntegral_pos {ι Ω : Type} [Fintype ι] [MeasurableSpace Ω]
    (prob : Statements.EdgeTestProblem ι Ω) (e : ι) {lam : ℝ} (hlam0 : 0 ≤ lam) (hlam1 : lam < 1) :
    0 < Statements.renyiIntegral (prob.Q e) (prob.r e) lam := by
  have := prob.hP_prob e
  have := prob.hQ_prob e
  unfold Statements.renyiIntegral
  have hr_int : Integrable (prob.r e) (prob.Q e) := by
    refine ⟨(prob.hr_meas e).aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral]
    have heq : (∫⁻ x, ‖prob.r e x‖ₑ ∂(prob.Q e)) = prob.P e Set.univ := by
      rw [prob.hP_eq e, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
      congr 1; ext x
      rw [Real.enorm_eq_ofReal (prob.hr_nonneg e x)]
    rw [heq, measure_univ]; exact ENNReal.one_lt_top
  have hpow_int : Integrable (fun x => (prob.r e x) ^ lam) (prob.Q e) := by
    refine Integrable.mono' (hr_int.add (integrable_const 1))
      ((prob.hr_meas e).pow_const lam).aestronglyMeasurable (Filter.Eventually.of_forall fun x => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (prob.hr_nonneg e x) lam)]
    change (prob.r e x) ^ lam ≤ prob.r e x + 1
    by_cases h1 : prob.r e x ≤ 1
    · have : (prob.r e x) ^ lam ≤ 1 := Real.rpow_le_one (prob.hr_nonneg e x) h1 hlam0
      linarith [prob.hr_nonneg e x]
    · push Not at h1
      have : (prob.r e x) ^ lam ≤ (prob.r e x) ^ (1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (le_of_lt h1) (le_of_lt hlam1)
      rw [Real.rpow_one] at this
      linarith
  -- If the integral were 0, then (r e x)^lam = 0 Q-a.e.
  have hnn : 0 ≤ ∫ x, (prob.r e x) ^ lam ∂(prob.Q e) :=
    integral_nonneg (fun x => Real.rpow_nonneg (prob.hr_nonneg e x) lam)
  by_contra hle
  have h0 : ∫ x, (prob.r e x) ^ lam ∂(prob.Q e) = 0 := le_antisymm (not_lt.mp hle) hnn
  have hae : ∀ᵐ x ∂(prob.Q e), (prob.r e x) ^ lam = 0 :=
    (integral_eq_zero_iff_of_nonneg (fun x => Real.rpow_nonneg (prob.hr_nonneg e x) lam)
      hpow_int).mp h0
  by_cases hl0 : lam = 0
  · subst hl0
    have h1 : ∀ᵐ x ∂(prob.Q e), (1 : ℝ) = 0 := by
      filter_upwards [hae] with x hx
      simp at hx
    have hne : (1 : ℝ) ≠ 0 := one_ne_zero
    have : prob.Q e Set.univ = 0 := by
      have := ae_iff.mp h1
      simp [hne] at this
    rw [measure_univ] at this
    exact one_ne_zero this
  · have hae_r : ∀ᵐ x ∂(prob.Q e), prob.r e x = 0 := by
      filter_upwards [hae] with x hx
      exact (Real.rpow_eq_zero (prob.hr_nonneg e x) hl0).mp hx
    have hP0 : prob.P e Set.univ = 0 := by
      rw [prob.hP_eq e, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
      have hae_ofReal : ∀ᵐ x ∂(prob.Q e), ENNReal.ofReal (prob.r e x) = 0 := by
        filter_upwards [hae_r] with x hx
        rw [hx, ENNReal.ofReal_zero]
      rw [lintegral_congr_ae hae_ofReal, lintegral_zero]
    rw [measure_univ] at hP0
    exact one_ne_zero hP0

theorem upperBound : Statements.UpperBound := by
  intro ι Ω _ _ _ prob γ η lam hγ hη0 hη1 hlam0 hlam1
  have : ∀ e, IsProbabilityMeasure (prob.P e) := prob.hP_prob
  have : ∀ e, IsProbabilityMeasure (prob.Q e) := prob.hQ_prob
  unfold Statements.fnr
  apply Finset.sum_le_sum
  intro e _
  have hwp := prob.hwPlus_pos e
  have hwm := prob.hwMinus_pos e
  have h1lam : 0 < 1 - lam := sub_pos.mpr hlam1
  let c := (prob.wMinus e / prob.wPlus e) * γ
  have hc_pos : 0 < c := mul_pos (div_pos hwm hwp) hγ
  have hpt : ∀ x, 1 - Statements.optDetector prob γ η e x ≤ (prob.r e x / c) ^ lam := by
    intro x
    unfold Statements.optDetector
    split_ifs with hlt heq
    · rw [sub_self]
      exact Real.rpow_nonneg (div_nonneg (prob.hr_nonneg e x) (le_of_lt hc_pos)) lam
    · have hrc : prob.r e x / c = 1 := by
        change prob.r e x / ((prob.wMinus e / prob.wPlus e) * γ) = 1
        rw [heq, div_self (ne_of_gt hc_pos)]
      rw [hrc, Real.one_rpow]
      linarith
    · have hge : c ≤ prob.r e x := not_lt.mp hlt
      have h1 : 1 ≤ prob.r e x / c := (one_le_div hc_pos).mpr hge
      rw [sub_zero]
      exact Real.one_le_rpow h1 hlam0
  have hr_int : Integrable (prob.r e) (prob.Q e) := by
    refine ⟨(prob.hr_meas e).aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral]
    have heq : (∫⁻ x, ‖prob.r e x‖ₑ ∂(prob.Q e)) = prob.P e Set.univ := by
      rw [prob.hP_eq e, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
      congr 1; ext x
      rw [Real.enorm_eq_ofReal (prob.hr_nonneg e x)]
    rw [heq, measure_univ]; exact ENNReal.one_lt_top
  have hpow_int : Integrable (fun x => (prob.r e x) ^ lam) (prob.Q e) := by
    refine Integrable.mono' (hr_int.add (integrable_const 1))
      ((prob.hr_meas e).pow_const lam).aestronglyMeasurable (Filter.Eventually.of_forall fun x => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (prob.hr_nonneg e x) lam)]
    change (prob.r e x) ^ lam ≤ prob.r e x + 1
    by_cases h1 : prob.r e x ≤ 1
    · have : (prob.r e x) ^ lam ≤ 1 := Real.rpow_le_one (prob.hr_nonneg e x) h1 hlam0
      linarith [prob.hr_nonneg e x]
    · push Not at h1
      have : (prob.r e x) ^ lam ≤ (prob.r e x) ^ (1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (le_of_lt h1) (le_of_lt hlam1)
      rw [Real.rpow_one] at this; linarith
  have hopt_meas : Measurable (Statements.optDetector prob γ η e) := by
    unfold Statements.optDetector
    refine Measurable.ite (measurableSet_lt (prob.hr_meas e) measurable_const) measurable_const ?_
    exact Measurable.ite (measurableSet_eq_fun (prob.hr_meas e) measurable_const)
      measurable_const measurable_const
  have hlhs_int : Integrable (fun x => 1 - Statements.optDetector prob γ η e x) (prob.Q e) := by
    refine Integrable.of_bound (measurable_const.sub hopt_meas).aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun x => ?_)
    unfold Statements.optDetector
    rw [Real.norm_eq_abs]
    split_ifs <;> rw [abs_le] <;> constructor <;> linarith
  have hrhs_eq : (fun x => (prob.r e x / c) ^ lam) = fun x => (1 / c ^ lam) * (prob.r e x) ^ lam := by
    ext x
    rw [Real.div_rpow (prob.hr_nonneg e x) (le_of_lt hc_pos), div_eq_mul_inv, mul_comm, one_div]
  have hrhs_int : Integrable (fun x => (prob.r e x / c) ^ lam) (prob.Q e) := by
    rw [hrhs_eq]; exact hpow_int.const_mul _
  have hint_le : ∫ x, (1 - Statements.optDetector prob γ η e x) ∂(prob.Q e) ≤
      (1 / c ^ lam) * Statements.renyiIntegral (prob.Q e) (prob.r e) lam := by
    calc ∫ x, (1 - Statements.optDetector prob γ η e x) ∂(prob.Q e)
        ≤ ∫ x, (prob.r e x / c) ^ lam ∂(prob.Q e) := integral_mono hlhs_int hrhs_int hpt
      _ = ∫ x, (1 / c ^ lam) * (prob.r e x) ^ lam ∂(prob.Q e) := by rw [hrhs_eq]
      _ = (1 / c ^ lam) * Statements.renyiIntegral (prob.Q e) (prob.r e) lam := by
          rw [integral_const_mul]; rfl
  have hexp : Real.exp (-(1 - lam) * Statements.renyiDiv (prob.Q e) (prob.r e) lam) =
      Statements.renyiIntegral (prob.Q e) (prob.r e) lam := by
    unfold Statements.renyiDiv
    have hne : lam - 1 ≠ 0 := by linarith
    have hcoeff : -(1 - lam) * (1 / (lam - 1) * Real.log (Statements.renyiIntegral (prob.Q e) (prob.r e) lam)) =
        Real.log (Statements.renyiIntegral (prob.Q e) (prob.r e) lam) := by
      field_simp [hne]; ring
    rw [hcoeff, Real.exp_log (renyiIntegral_pos prob e hlam0 hlam1)]
  rw [hexp]
  have hcoeff_eq : prob.wMinus e * (1 / c ^ lam) =
      (prob.wMinus e) ^ (1 - lam) * (prob.wPlus e) ^ lam * (1 / γ ^ lam) := by
    have hc_pow : c ^ lam = (prob.wMinus e) ^ lam / (prob.wPlus e) ^ lam * γ ^ lam := by
      dsimp [c]
      rw [Real.mul_rpow (le_of_lt (div_pos hwm hwp)) (le_of_lt hγ),
        Real.div_rpow (le_of_lt hwm) (le_of_lt hwp)]
    have hwm_sub : (prob.wMinus e) ^ (1 - lam) = prob.wMinus e / (prob.wMinus e) ^ lam := by
      rw [Real.rpow_sub hwm, Real.rpow_one]
    rw [hc_pow, hwm_sub]
    have h1 : (prob.wMinus e) ^ lam ≠ 0 := ne_of_gt (Real.rpow_pos_of_pos hwm lam)
    have h2 : (prob.wPlus e) ^ lam ≠ 0 := ne_of_gt (Real.rpow_pos_of_pos hwp lam)
    have h3 : γ ^ lam ≠ 0 := ne_of_gt (Real.rpow_pos_of_pos hγ lam)
    field_simp [h1, h2, h3]
  calc prob.wMinus e * ∫ x, (1 - Statements.optDetector prob γ η e x) ∂(prob.Q e)
      ≤ prob.wMinus e * ((1 / c ^ lam) * Statements.renyiIntegral (prob.Q e) (prob.r e) lam) :=
        mul_le_mul_of_nonneg_left hint_le (le_of_lt hwm)
    _ = (prob.wMinus e * (1 / c ^ lam)) * Statements.renyiIntegral (prob.Q e) (prob.r e) lam := by ring
    _ = (prob.wMinus e) ^ (1 - lam) * (prob.wPlus e) ^ lam * (1 / γ ^ lam) *
          Statements.renyiIntegral (prob.Q e) (prob.r e) lam := by rw [hcoeff_eq]

end Proofs
