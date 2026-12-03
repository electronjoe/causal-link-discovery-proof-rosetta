import Statements
import Routine

open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal

namespace Proofs

private lemma renyiIntegral_pos_of_pos {Ω : Type} [MeasurableSpace Ω]
    {P Q : Measure Ω} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {r : Ω → ℝ} (hr_meas : Measurable r) (hr_pos : ∀ x, 0 < r x)
    (hP_eq : P = Q.withDensity (fun x => ENNReal.ofReal (r x)))
    {lam : ℝ} (hlam0 : 0 ≤ lam) (hlam1 : lam < 1) :
    0 < Statements.renyiIntegral Q r lam := by
  unfold Statements.renyiIntegral
  have hr_nn : ∀ x, 0 ≤ r x := fun x => le_of_lt (hr_pos x)
  have hr_int : Integrable r Q := by
    refine ⟨hr_meas.aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral]
    have heq : (∫⁻ x, ‖r x‖ₑ ∂Q) = P Set.univ := by
      rw [hP_eq, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
      congr 1; ext x; rw [Real.enorm_eq_ofReal (hr_nn x)]
    rw [heq, measure_univ]; exact ENNReal.one_lt_top
  have hpow_int : Integrable (fun x => (r x) ^ lam) Q := by
    refine Integrable.mono' (hr_int.add (integrable_const 1))
      (hr_meas.pow_const lam).aestronglyMeasurable (Filter.Eventually.of_forall fun x => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (hr_nn x) lam)]
    change (r x) ^ lam ≤ r x + 1
    by_cases h1 : r x ≤ 1
    · have : (r x) ^ lam ≤ 1 := Real.rpow_le_one (hr_nn x) h1 hlam0
      linarith [hr_nn x]
    · push Not at h1
      have : (r x) ^ lam ≤ (r x) ^ (1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (le_of_lt h1) (le_of_lt hlam1)
      rw [Real.rpow_one] at this; linarith
  have hnn : 0 ≤ ∫ x, (r x) ^ lam ∂Q := integral_nonneg (fun x => Real.rpow_nonneg (hr_nn x) lam)
  by_contra hle
  have h0 : ∫ x, (r x) ^ lam ∂Q = 0 := le_antisymm (not_lt.mp hle) hnn
  have hae : ∀ᵐ x ∂Q, (r x) ^ lam = 0 :=
    (integral_eq_zero_iff_of_nonneg (fun x => Real.rpow_nonneg (hr_nn x) lam) hpow_int).mp h0
  have hpos_ae : ∀ᵐ x ∂Q, 0 < (r x) ^ lam :=
    Filter.Eventually.of_forall (fun x => Real.rpow_pos_of_pos (hr_pos x) lam)
  have hfalse : ∀ᵐ x ∂Q, False := by
    filter_upwards [hae, hpos_ae] with x hx1 hx2
    linarith
  have hQ0 : Q Set.univ = 0 := by
    have := ae_iff.mp hfalse
    simp at this
  rw [measure_univ] at hQ0
  exact one_ne_zero hQ0

private lemma tiltedMeasure_isProb {Ω : Type} [MeasurableSpace Ω]
    {P Q : Measure Ω} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {r : Ω → ℝ} (hr_meas : Measurable r) (hr_pos : ∀ x, 0 < r x)
    (hP_eq : P = Q.withDensity (fun x => ENNReal.ofReal (r x)))
    {lam : ℝ} (hlam0 : 0 ≤ lam) (hlam1 : lam < 1) :
    IsProbabilityMeasure (Statements.tiltedMeasure Q r lam) := by
  have hr_nn : ∀ x, 0 ≤ r x := fun x => le_of_lt (hr_pos x)
  have hZ_pos : 0 < Statements.renyiIntegral Q r lam :=
    renyiIntegral_pos_of_pos hr_meas hr_pos hP_eq hlam0 hlam1
  have hr_int : Integrable r Q := by
    refine ⟨hr_meas.aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral]
    have heq : (∫⁻ x, ‖r x‖ₑ ∂Q) = P Set.univ := by
      rw [hP_eq, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
      congr 1; ext x; rw [Real.enorm_eq_ofReal (hr_nn x)]
    rw [heq, measure_univ]; exact ENNReal.one_lt_top
  have hpow_int : Integrable (fun x => (r x) ^ lam) Q := by
    refine Integrable.mono' (hr_int.add (integrable_const 1))
      (hr_meas.pow_const lam).aestronglyMeasurable (Filter.Eventually.of_forall fun x => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (hr_nn x) lam)]
    change (r x) ^ lam ≤ r x + 1
    by_cases h1 : r x ≤ 1
    · have : (r x) ^ lam ≤ 1 := Real.rpow_le_one (hr_nn x) h1 hlam0
      linarith [hr_nn x]
    · push Not at h1
      have : (r x) ^ lam ≤ (r x) ^ (1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (le_of_lt h1) (le_of_lt hlam1)
      rw [Real.rpow_one] at this; linarith
  constructor
  rw [Statements.tiltedMeasure, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  have hdens_int : Integrable (fun x => (r x) ^ lam / Statements.renyiIntegral Q r lam) Q :=
    hpow_int.div_const _
  have hlint : (∫⁻ x, ENNReal.ofReal ((r x) ^ lam / Statements.renyiIntegral Q r lam) ∂Q) =
      ENNReal.ofReal (∫ x, (r x) ^ lam / Statements.renyiIntegral Q r lam ∂Q) := by
    rw [ofReal_integral_eq_lintegral_ofReal hdens_int
      (Filter.Eventually.of_forall fun x =>
        div_nonneg (Real.rpow_nonneg (hr_nn x) lam) (le_of_lt hZ_pos))]
  rw [hlint, integral_div]
  change ENNReal.ofReal (Statements.renyiIntegral Q r lam / Statements.renyiIntegral Q r lam) = 1
  rw [div_self (ne_of_gt hZ_pos), ENNReal.ofReal_one]

theorem converse : Statements.Converse := by
  intro ι Ω _ _ _ prob φ ε lam hφ hφ_fpr hlam0 hlam1 hr_pos hlog2
  have : ∀ e, IsProbabilityMeasure (prob.P e) := prob.hP_prob
  have : ∀ e, IsProbabilityMeasure (prob.Q e) := prob.hQ_prob
  -- Per-edge lower bound on Q⁻_e in terms of P⁺_e
  have hedge : ∀ e : ι,
      ∫ x, (1 - φ e x) ∂(prob.Q e) ≥
        (1 / 2) * Real.exp (-(1 - lam) * Statements.renyiDiv (prob.Q e) (prob.r e) lam
          - lam * Statements.renyiD1 (prob.Q e) (prob.r e) lam
          - lam * Real.sqrt (2 * Statements.renyiD2 (prob.Q e) (prob.r e) lam))
        - Real.exp (-Statements.renyiD1 (prob.Q e) (prob.r e) lam
          + (1 - 2 * lam) * Real.sqrt (2 * Statements.renyiD2 (prob.Q e) (prob.r e) lam)) *
          ∫ x, φ e x ∂(prob.P e) := by
    intro e
    let Q := prob.Q e
    let P := prob.P e
    let r := prob.r e
    let Z := Statements.renyiIntegral Q r lam
    let D := Statements.renyiDiv Q r lam
    let F := Statements.tiltedMeasure Q r lam
    let D1 := Statements.renyiD1 Q r lam
    let D2 := Statements.renyiD2 Q r lam
    have hZ_pos : 0 < Z :=
      renyiIntegral_pos_of_pos (prob.hr_meas e) (hr_pos e) (prob.hP_eq e) hlam0 hlam1
    have : IsProbabilityMeasure F :=
      tiltedMeasure_isProb (prob.hr_meas e) (hr_pos e) (prob.hP_eq e) hlam0 hlam1
    have hZ_exp : Real.exp (-(1 - lam) * D) = Z := by
      dsimp [D, Statements.renyiDiv]
      have hne : lam - 1 ≠ 0 := by linarith
      have hcoeff : -(1 - lam) * (1 / (lam - 1) * Real.log Z) = Real.log Z := by
        field_simp [hne]; ring
      rw [hcoeff, Real.exp_log hZ_pos]
    let A : Set Ω := {x | |Real.log (r x) - D1| ≤ Real.sqrt (2 * D2)}
    have hA_meas : MeasurableSet A :=
      measurableSet_le ((prob.hr_meas e).log.sub measurable_const).abs measurable_const
    have hcheb : (1 / 2 : ℝ) ≤ (F A).toReal :=
      Routine.chebyshev_sqrt_two_var ((prob.hr_meas e).log) (hlog2 e)
    -- Integrability of φ and 1 - φ under F, P, Q
    have hφ_int_F : Integrable (φ e) F :=
      Integrable.of_bound (hφ e).1.aestronglyMeasurable 1 (Filter.Eventually.of_forall fun x => by
        rw [Real.norm_eq_abs, abs_of_nonneg ((hφ e).2 x).1]; exact ((hφ e).2 x).2)
    have h1φ_int_F : Integrable (fun x => 1 - φ e x) F := (integrable_const 1).sub hφ_int_F
    have hφ_int_P : Integrable (φ e) P :=
      Integrable.of_bound (hφ e).1.aestronglyMeasurable 1 (Filter.Eventually.of_forall fun x => by
        rw [Real.norm_eq_abs, abs_of_nonneg ((hφ e).2 x).1]; exact ((hφ e).2 x).2)
    have h1φ_int_Q : Integrable (fun x => 1 - φ e x) Q :=
      (integrable_const 1).sub (Integrable.of_bound (hφ e).1.aestronglyMeasurable 1
        (Filter.Eventually.of_forall fun x => by
          rw [Real.norm_eq_abs, abs_of_nonneg ((hφ e).2 x).1]; exact ((hφ e).2 x).2))
    have hsum_F : (∫ x in A, (1 - φ e x) ∂F) + (∫ x in A, φ e x ∂F) = (F A).toReal := by
      rw [← integral_add h1φ_int_F.integrableOn hφ_int_F.integrableOn]
      have h1 : (fun x => (1 - φ e x) + φ e x) = fun _ => (1 : ℝ) := by ext x; ring
      rw [h1, setIntegral_const, smul_eq_mul, mul_one, Measure.real]
    -- Helper: rewrite ∫_A g ∂F as ∫_A (r^lam / Z) * g ∂Q
    have hF_setInt : ∀ g : Ω → ℝ,
        ∫ x in A, g x ∂F = ∫ x in A, ((r x) ^ lam / Z) * g x ∂Q := by
      intro g
      rw [show F.restrict A = (Q.restrict A).withDensity (fun x => ENNReal.ofReal ((r x) ^ lam / Z)) from by
        dsimp [F, Statements.tiltedMeasure]
        rw [restrict_withDensity hA_meas]]
      rw [integral_withDensity_eq_integral_toReal_smul
        (((prob.hr_meas e).pow_const lam).div_const Z).ennreal_ofReal
        (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
      congr 1; ext x
      rw [ENNReal.toReal_ofReal (div_nonneg (Real.rpow_nonneg (le_of_lt (hr_pos e x)) lam)
        (le_of_lt hZ_pos)), smul_eq_mul]
    -- Helper: rewrite ∫_A g ∂P as ∫_A r * g ∂Q
    have hP_setInt : ∀ g : Ω → ℝ,
        ∫ x in A, g x ∂P = ∫ x in A, r x * g x ∂Q := by
      intro g
      rw [show P.restrict A = (Q.restrict A).withDensity (fun x => ENNReal.ofReal (r x)) from by
        dsimp [P, Q, r]; rw [prob.hP_eq e, restrict_withDensity hA_meas]]
      rw [integral_withDensity_eq_integral_toReal_smul (prob.hr_meas e).ennreal_ofReal
        (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
      congr 1; ext x
      rw [ENNReal.toReal_ofReal (le_of_lt (hr_pos e x)), smul_eq_mul]
    -- Lower bound on Q⁻_e in terms of ∫_A (1 - φ) ∂F
    let cQ : ℝ := Real.exp (-(1 - lam) * D - lam * D1 - lam * Real.sqrt (2 * D2))
    let cP : ℝ := Real.exp (-(1 - lam) * D + (1 - lam) * D1 - (1 - lam) * Real.sqrt (2 * D2))
    have hcQ_pos : 0 < cQ := Real.exp_pos _
    have hcP_pos : 0 < cP := Real.exp_pos _
    have hr_int_Q : Integrable r Q := by
      refine ⟨(prob.hr_meas e).aestronglyMeasurable, ?_⟩
      rw [HasFiniteIntegral]
      have heq : (∫⁻ x, ‖r x‖ₑ ∂Q) = P Set.univ := by
        dsimp [P, Q, r]
        rw [prob.hP_eq e, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
        congr 1; ext x; rw [Real.enorm_eq_ofReal (le_of_lt (hr_pos e x))]
      rw [heq, measure_univ]; exact ENNReal.one_lt_top
    have hpow_int_Q : Integrable (fun x => (r x) ^ lam) Q := by
      refine Integrable.mono' (hr_int_Q.add (integrable_const 1))
        ((prob.hr_meas e).pow_const lam).aestronglyMeasurable (Filter.Eventually.of_forall fun x => ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (le_of_lt (hr_pos e x)) lam)]
      change (r x) ^ lam ≤ r x + 1
      by_cases h1 : r x ≤ 1
      · have : (r x) ^ lam ≤ 1 := Real.rpow_le_one (le_of_lt (hr_pos e x)) h1 hlam0
        linarith [hr_pos e x]
      · push Not at h1
        have : (r x) ^ lam ≤ (r x) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (le_of_lt h1) (le_of_lt hlam1)
        rw [Real.rpow_one] at this; linarith
    have hQ_lb : cQ * ∫ x in A, (1 - φ e x) ∂F ≤ ∫ x, (1 - φ e x) ∂Q := by
      have hstep1 : ∫ x in A, (1 - φ e x) ∂Q ≤ ∫ x, (1 - φ e x) ∂Q :=
        setIntegral_le_integral h1φ_int_Q
          (Filter.Eventually.of_forall fun x => sub_nonneg.mpr ((hφ e).2 x).2)
      refine le_trans ?_ hstep1
      rw [hF_setInt, ← integral_const_mul]
      have h1φ_dens_int : Integrable (fun x => ((r x) ^ lam / Z) * (1 - φ e x)) (Q.restrict A) := by
        refine Integrable.mono' (hpow_int_Q.div_const Z).integrableOn
          ((((prob.hr_meas e).pow_const lam).div_const Z).mul (measurable_const.sub (hφ e).1)).aestronglyMeasurable
          (Filter.Eventually.of_forall fun x => ?_)
        have hd_nn : 0 ≤ (r x) ^ lam / Z :=
          div_nonneg (Real.rpow_nonneg (le_of_lt (hr_pos e x)) lam) (le_of_lt hZ_pos)
        have h1φ_nn : 0 ≤ 1 - φ e x := sub_nonneg.mpr ((hφ e).2 x).2
        have h1φ_le : 1 - φ e x ≤ 1 := by linarith [((hφ e).2 x).1]
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hd_nn h1φ_nn)]
        calc ((r x) ^ lam / Z) * (1 - φ e x) ≤ ((r x) ^ lam / Z) * 1 :=
              mul_le_mul_of_nonneg_left h1φ_le hd_nn
          _ = (r x) ^ lam / Z := mul_one _
      refine setIntegral_mono_on (h1φ_dens_int.const_mul cQ) h1φ_int_Q.integrableOn hA_meas ?_
      intro x hx
      have hlog_ub : Real.log (r x) ≤ D1 + Real.sqrt (2 * D2) := by
        have hx' : |Real.log (r x) - D1| ≤ Real.sqrt (2 * D2) := hx
        have := (abs_le.mp hx').2; linarith
      have hrpow : (r x) ^ lam = Real.exp (lam * Real.log (r x)) := by
        rw [Real.rpow_def_of_pos (hr_pos e x), mul_comm]
      have hexp_le : cQ * ((r x) ^ lam / Z) ≤ 1 := by
        rw [← hZ_exp, hrpow]
        have hdiv : cQ * (Real.exp (lam * Real.log (r x)) / Real.exp (-(1 - lam) * D)) =
            Real.exp (lam * (Real.log (r x) - D1 - Real.sqrt (2 * D2))) := by
          dsimp [cQ]
          rw [mul_div_assoc', ← Real.exp_add, ← Real.exp_sub]
          congr 1; ring
        rw [hdiv]
        exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos hlam0 (by linarith))
      have h1φ_nn : 0 ≤ 1 - φ e x := sub_nonneg.mpr ((hφ e).2 x).2
      calc cQ * (((r x) ^ lam / Z) * (1 - φ e x))
          = (cQ * ((r x) ^ lam / Z)) * (1 - φ e x) := by ring
        _ ≤ 1 * (1 - φ e x) := mul_le_mul_of_nonneg_right hexp_le h1φ_nn
        _ = 1 - φ e x := one_mul _
    -- Lower bound on P⁺_e in terms of ∫_A φ ∂F
    have hP_lb : cP * ∫ x in A, φ e x ∂F ≤ ∫ x, φ e x ∂P := by
      have hstep1 : ∫ x in A, φ e x ∂P ≤ ∫ x, φ e x ∂P :=
        setIntegral_le_integral hφ_int_P
          (Filter.Eventually.of_forall fun x => ((hφ e).2 x).1)
      refine le_trans ?_ hstep1
      rw [hF_setInt, hP_setInt, ← integral_const_mul]
      have hφ_dens_int : Integrable (fun x => ((r x) ^ lam / Z) * φ e x) (Q.restrict A) := by
        refine Integrable.mono' (hpow_int_Q.div_const Z).integrableOn
          ((((prob.hr_meas e).pow_const lam).div_const Z).mul (hφ e).1).aestronglyMeasurable
          (Filter.Eventually.of_forall fun x => ?_)
        have hd_nn : 0 ≤ (r x) ^ lam / Z :=
          div_nonneg (Real.rpow_nonneg (le_of_lt (hr_pos e x)) lam) (le_of_lt hZ_pos)
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hd_nn ((hφ e).2 x).1)]
        calc ((r x) ^ lam / Z) * φ e x ≤ ((r x) ^ lam / Z) * 1 :=
              mul_le_mul_of_nonneg_left ((hφ e).2 x).2 hd_nn
          _ = (r x) ^ lam / Z := mul_one _
      have hrφ_int : Integrable (fun x => r x * φ e x) (Q.restrict A) := by
        refine Integrable.mono' hr_int_Q.integrableOn
          ((prob.hr_meas e).mul (hφ e).1).aestronglyMeasurable
          (Filter.Eventually.of_forall fun x => ?_)
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (le_of_lt (hr_pos e x)) ((hφ e).2 x).1)]
        calc r x * φ e x ≤ r x * 1 := mul_le_mul_of_nonneg_left ((hφ e).2 x).2 (le_of_lt (hr_pos e x))
          _ = r x := mul_one _
      refine setIntegral_mono_on (hφ_dens_int.const_mul cP) hrφ_int hA_meas ?_
      intro x hx
      have hlog_lb : D1 - Real.sqrt (2 * D2) ≤ Real.log (r x) := by
        have hx' : |Real.log (r x) - D1| ≤ Real.sqrt (2 * D2) := hx
        have := (abs_le.mp hx').1; linarith
      have hrpow : (r x) ^ lam = Real.exp (lam * Real.log (r x)) := by
        rw [Real.rpow_def_of_pos (hr_pos e x), mul_comm]
      have hexp_le : cP * ((r x) ^ lam / Z) ≤ r x := by
        have hdiv : cP * ((r x) ^ lam / Z) =
            Real.exp ((1 - lam) * D1 - (1 - lam) * Real.sqrt (2 * D2) + lam * Real.log (r x)) := by
          rw [← hZ_exp, hrpow]
          dsimp [cP]
          rw [mul_div_assoc', ← Real.exp_add, ← Real.exp_sub]
          congr 1; ring
        calc cP * ((r x) ^ lam / Z)
            = Real.exp ((1 - lam) * D1 - (1 - lam) * Real.sqrt (2 * D2) + lam * Real.log (r x)) := hdiv
          _ ≤ Real.exp (Real.log (r x)) := Real.exp_le_exp.mpr (by nlinarith)
          _ = r x := Real.exp_log (hr_pos e x)
      calc cP * (((r x) ^ lam / Z) * φ e x)
          = (cP * ((r x) ^ lam / Z)) * φ e x := by ring
        _ ≤ r x * φ e x := mul_le_mul_of_nonneg_right hexp_le ((hφ e).2 x).1
    -- Combine: cQ / 2 - (cQ / cP) * P⁺_e ≤ Q⁻_e
    have hratio : cQ / cP = Real.exp (-D1 + (1 - 2 * lam) * Real.sqrt (2 * D2)) := by
      dsimp [cQ, cP]
      rw [← Real.exp_sub]
      congr 1; ring
    have hF1_ub : ∫ x in A, φ e x ∂F ≤ (1 / cP) * ∫ x, φ e x ∂P := by
      rw [one_div, inv_mul_eq_div, le_div_iff₀' hcP_pos]
      exact hP_lb
    have hF0_lb : (1 / 2 : ℝ) - (1 / cP) * ∫ x, φ e x ∂P ≤ ∫ x in A, (1 - φ e x) ∂F := by
      linarith
    have hmul := mul_le_mul_of_nonneg_left hF0_lb (le_of_lt hcQ_pos)
    have hcomb : (1 / 2) * cQ - (cQ / cP) * ∫ x, φ e x ∂P ≤ ∫ x, (1 - φ e x) ∂Q := by
      have : cQ * (1 / 2 - 1 / cP * ∫ x, φ e x ∂P) = (1 / 2) * cQ - (cQ / cP) * ∫ x, φ e x ∂P := by
        field_simp [ne_of_gt hcP_pos]
      linarith
    rw [hratio] at hcomb
    exact hcomb
  -- Sum over edges and apply sup' bound
  let M : ℝ := Finset.univ.sup' Finset.univ_nonempty (fun e =>
    (prob.wMinus e / prob.wPlus e) *
    Real.exp (-Statements.renyiD1 (prob.Q e) (prob.r e) lam
      + (1 - 2 * lam) * Real.sqrt (2 * Statements.renyiD2 (prob.Q e) (prob.r e) lam)))
  have hM_nn : 0 ≤ M := by
    obtain ⟨e0⟩ := ‹Nonempty ι›
    have hle := Finset.le_sup' (f := fun e =>
      (prob.wMinus e / prob.wPlus e) *
      Real.exp (-Statements.renyiD1 (prob.Q e) (prob.r e) lam
        + (1 - 2 * lam) * Real.sqrt (2 * Statements.renyiD2 (prob.Q e) (prob.r e) lam)))
      (Finset.mem_univ e0)
    have hpos : 0 < (prob.wMinus e0 / prob.wPlus e0) *
        Real.exp (-Statements.renyiD1 (prob.Q e0) (prob.r e0) lam
          + (1 - 2 * lam) * Real.sqrt (2 * Statements.renyiD2 (prob.Q e0) (prob.r e0) lam)) :=
      mul_pos (div_pos (prob.hwMinus_pos e0) (prob.hwPlus_pos e0)) (Real.exp_pos _)
    linarith
  have hsum_ge : Statements.fnr prob φ ≥
      (1 / 2) * ∑ e, prob.wMinus e *
        Real.exp (-(1 - lam) * Statements.renyiDiv (prob.Q e) (prob.r e) lam
          - lam * Statements.renyiD1 (prob.Q e) (prob.r e) lam
          - lam * Real.sqrt (2 * Statements.renyiD2 (prob.Q e) (prob.r e) lam))
      - ∑ e, prob.wMinus e *
        Real.exp (-Statements.renyiD1 (prob.Q e) (prob.r e) lam
          + (1 - 2 * lam) * Real.sqrt (2 * Statements.renyiD2 (prob.Q e) (prob.r e) lam)) *
        ∫ x, φ e x ∂(prob.P e) := by
    unfold Statements.fnr
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_le_sum
    intro e _
    have h := mul_le_mul_of_nonneg_left (hedge e) (le_of_lt (prob.hwMinus_pos e))
    linarith
  have hpen_le : ∑ e, prob.wMinus e *
      Real.exp (-Statements.renyiD1 (prob.Q e) (prob.r e) lam
        + (1 - 2 * lam) * Real.sqrt (2 * Statements.renyiD2 (prob.Q e) (prob.r e) lam)) *
      ∫ x, φ e x ∂(prob.P e) ≤ ε * M := by
    have h1 : ∑ e, prob.wMinus e *
        Real.exp (-Statements.renyiD1 (prob.Q e) (prob.r e) lam
          + (1 - 2 * lam) * Real.sqrt (2 * Statements.renyiD2 (prob.Q e) (prob.r e) lam)) *
        ∫ x, φ e x ∂(prob.P e) ≤
        ∑ e, (prob.wPlus e * ∫ x, φ e x ∂(prob.P e)) * M := by
      apply Finset.sum_le_sum
      intro e _
      have hle_M := Finset.le_sup' (f := fun e =>
        (prob.wMinus e / prob.wPlus e) *
        Real.exp (-Statements.renyiD1 (prob.Q e) (prob.r e) lam
          + (1 - 2 * lam) * Real.sqrt (2 * Statements.renyiD2 (prob.Q e) (prob.r e) lam)))
        (Finset.mem_univ e)
      have hint_nn : 0 ≤ ∫ x, φ e x ∂(prob.P e) := integral_nonneg (fun x => ((hφ e).2 x).1)
      have hwp_nn : 0 ≤ prob.wPlus e * ∫ x, φ e x ∂(prob.P e) :=
        mul_nonneg (le_of_lt (prob.hwPlus_pos e)) hint_nn
      have hrew : prob.wMinus e *
          Real.exp (-Statements.renyiD1 (prob.Q e) (prob.r e) lam
            + (1 - 2 * lam) * Real.sqrt (2 * Statements.renyiD2 (prob.Q e) (prob.r e) lam)) *
          ∫ x, φ e x ∂(prob.P e) =
          (prob.wPlus e * ∫ x, φ e x ∂(prob.P e)) *
          ((prob.wMinus e / prob.wPlus e) *
          Real.exp (-Statements.renyiD1 (prob.Q e) (prob.r e) lam
            + (1 - 2 * lam) * Real.sqrt (2 * Statements.renyiD2 (prob.Q e) (prob.r e) lam))) := by
        field_simp [ne_of_gt (prob.hwPlus_pos e)]
      rw [hrew]
      exact mul_le_mul_of_nonneg_left hle_M hwp_nn
    rw [← Finset.sum_mul] at h1
    change _ ≤ Statements.fpr prob φ * M at h1
    calc _ ≤ Statements.fpr prob φ * M := h1
      _ ≤ ε * M := mul_le_mul_of_nonneg_right hφ_fpr hM_nn
  linarith

end Proofs
