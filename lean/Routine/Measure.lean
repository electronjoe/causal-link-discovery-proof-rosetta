import Prelude

open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal

namespace Routine

section PolynomialZeroSet

lemma mvPolynomial_eval_continuous {m : ℕ} (P : MvPolynomial (Fin m) ℝ) :
    Continuous (fun x : Fin m → ℝ => MvPolynomial.eval x P) := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    have : (fun x : Fin m → ℝ => MvPolynomial.eval x (MvPolynomial.C a)) = fun _ => a := by
      ext x; simp
    rw [this]; exact continuous_const
  | add p q hp hq =>
    have : (fun x : Fin m → ℝ => MvPolynomial.eval x (p + q)) =
        fun x => MvPolynomial.eval x p + MvPolynomial.eval x q := by
      ext x; simp
    rw [this]; exact hp.add hq
  | mul_X p i hp =>
    have : (fun x : Fin m → ℝ => MvPolynomial.eval x (p * MvPolynomial.X i)) =
        fun x => MvPolynomial.eval x p * x i := by
      ext x; simp
    rw [this]; exact hp.mul (continuous_apply i)

/-- A nonzero multivariate polynomial over `ℝ` vanishes on a set of measure zero under any
finite product of atomless probability measures. -/
lemma mvPolynomial_eval_eq_zero_measure_zero :
    ∀ (m : ℕ) (ν : Fin m → Measure ℝ) [∀ i, IsProbabilityMeasure (ν i)]
      [∀ i, NullSingletonClass (ν i)]
      (P : MvPolynomial (Fin m) ℝ), P ≠ 0 →
      Measure.pi ν {x : Fin m → ℝ | MvPolynomial.eval x P = 0} = 0
  | 0, ν, _, _, P, hP => by
    have hC : P = MvPolynomial.C (P.coeff 0) :=
      (MvPolynomial.isEmptyAlgEquiv ℝ (Fin 0)).symm_apply_apply P |>.symm
    have hc : P.coeff 0 ≠ 0 := by
      intro h0
      apply hP
      rw [hC, h0, map_zero]
    have hempty : {x : Fin 0 → ℝ | MvPolynomial.eval x P = 0} = ∅ := by
      ext x
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      rw [hC, MvPolynomial.eval_C]
      exact hc
    rw [hempty, measure_empty]
  | m + 1, ν, hProb, hNoAtoms, P, hP => by
    let e := MvPolynomial.finSuccEquiv ℝ m
    have heP : e P ≠ 0 := by
      intro h0
      exact hP (e.injective (by rw [h0, map_zero]))
    let c : MvPolynomial (Fin m) ℝ := (e P).leadingCoeff
    have hc : c ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr heP
    let ν' : Fin m → Measure ℝ := fun j => ν (Fin.succAbove 0 j)
    have hIH : Measure.pi ν' {y : Fin m → ℝ | MvPolynomial.eval y c = 0} = 0 :=
      mvPolynomial_eval_eq_zero_measure_zero m ν' c hc
    have hmp := measurePreserving_piFinSuccAbove ν 0
    let S : Set (ℝ × (Fin m → ℝ)) :=
      {p | MvPolynomial.eval (Fin.cons (α := fun _ => ℝ) p.1 p.2) P = 0}
    have hpre : (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) 0) ⁻¹' S =
        {x : Fin (m + 1) → ℝ | MvPolynomial.eval x P = 0} := by
      ext x
      simp [S, MeasurableEquiv.piFinSuccAbove_apply, Fin.cons_self_tail]
    rw [← hpre]
    have hmeas_prod : MeasurableSet S := by
      have hcons : Continuous (fun p : ℝ × (Fin m → ℝ) =>
          Fin.cons (α := fun _ => ℝ) p.1 p.2) := by
        apply continuous_pi
        intro i
        refine Fin.cases ?_ ?_ i
        · exact continuous_fst
        · intro j; exact (continuous_apply j).comp continuous_snd
      have hcont := (mvPolynomial_eval_continuous P).comp hcons
      exact isClosed_eq hcont continuous_const |>.measurableSet
    rw [hmp.measure_preimage hmeas_prod.nullMeasurableSet]
    rw [Measure.prod_apply_symm hmeas_prod]
    have hae : ∀ᵐ y ∂(Measure.pi ν'),
        ν 0 ((fun t : ℝ => (t, y)) ⁻¹' S) = 0 := by
      have hne_ae : ∀ᵐ y ∂(Measure.pi ν'), MvPolynomial.eval y c ≠ 0 := by
        rw [ae_iff]
        convert hIH using 2
        ext y
        simp
      filter_upwards [hne_ae] with y hy
      let q : Polynomial ℝ := Polynomial.map (MvPolynomial.eval y) (e P)
      have hq_ne : q ≠ 0 := by
        intro hq0
        apply hy
        have hcoeff := congrArg (fun f => Polynomial.coeff f (e P).natDegree) hq0
        rw [Polynomial.coeff_map, Polynomial.coeff_zero] at hcoeff
        exact hcoeff
      have hset : ((fun t : ℝ => (t, y)) ⁻¹' S) = {t : ℝ | q.IsRoot t} := by
        ext t
        simp only [Set.mem_preimage, Set.mem_ofPred_eq, Polynomial.IsRoot, q, S, e]
        rw [MvPolynomial.eval_eq_eval_mv_eval']
      rw [hset]
      exact (Polynomial.finite_setOfPred_isRoot hq_ne).measure_zero (ν 0)
    change (∫⁻ y : Fin m → ℝ, ν 0 ((fun t => (t, y)) ⁻¹' S) ∂(Measure.pi ν')) = 0
    rw [lintegral_congr_ae hae, lintegral_zero]

end PolynomialZeroSet

section Chebyshev

/-- Chebyshev's inequality at `√(2 · Var)` for a measurable real function under a probability
measure: `μ {x | |f x - E[f]| ≤ √(2 · Var(f))} ≥ 1 / 2`. -/
lemma chebyshev_sqrt_two_var {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {f : Ω → ℝ} (hf_meas : Measurable f)
    (hf2 : Integrable (fun x => (f x) ^ 2) μ) :
    let m := ∫ x, f x ∂μ
    let v := ∫ x, (f x) ^ 2 ∂μ - m ^ 2
    (1 / 2 : ℝ) ≤ (μ {x | |f x - m| ≤ Real.sqrt (2 * v)}).toReal := by
  intro m v
  have hf1 : Integrable f μ := by
    have hdom : ∀ x, ‖f x‖ ≤ (f x) ^ 2 + 1 := fun x => by
      rw [Real.norm_eq_abs]
      nlinarith [sq_abs (f x), sq_nonneg (|f x| - 1)]
    exact Integrable.mono' (hf2.add (integrable_const 1)) hf_meas.aestronglyMeasurable
      (Filter.Eventually.of_forall hdom)
  have hsq_int : Integrable (fun x => (f x - m) ^ 2) μ := by
    have heq : (fun x => (f x - m) ^ 2) = fun x => (f x) ^ 2 - (2 * m) * f x + m ^ 2 := by
      ext x; ring
    rw [heq]
    exact (hf2.sub (hf1.const_mul (2 * m))).add (integrable_const (m ^ 2))
  have hv_eq : v = ∫ x, (f x - m) ^ 2 ∂μ := by
    have heq : (fun x => (f x - m) ^ 2) = fun x => ((f x) ^ 2 - (2 * m) * f x) + m ^ 2 := by
      ext x; ring
    rw [heq]
    have h1 : ∫ x, (((f x) ^ 2 - (2 * m) * f x) + m ^ 2) ∂μ =
        (∫ x, ((f x) ^ 2 - (2 * m) * f x) ∂μ) + ∫ _x, m ^ 2 ∂μ :=
      integral_add (hf2.sub (hf1.const_mul (2 * m))) (integrable_const (m ^ 2))
    have h2 : ∫ x, ((f x) ^ 2 - (2 * m) * f x) ∂μ =
        (∫ x, (f x) ^ 2 ∂μ) - ∫ x, (2 * m) * f x ∂μ :=
      integral_sub hf2 (hf1.const_mul (2 * m))
    rw [h1, h2, integral_const_mul, integral_const]
    simp [m, v]
    ring
  have hv_nn : 0 ≤ v := by
    rw [hv_eq]
    exact integral_nonneg (fun x => sq_nonneg _)
  let A : Set Ω := {x | |f x - m| ≤ Real.sqrt (2 * v)}
  have hA_meas : MeasurableSet A :=
    measurableSet_le (hf_meas.sub measurable_const).abs measurable_const
  by_cases hv0 : v = 0
  · have hae : ∀ᵐ x ∂μ, (f x - m) ^ 2 = 0 := by
      have h0 : ∫ x, (f x - m) ^ 2 ∂μ = 0 := by rw [← hv_eq, hv0]
      exact (integral_eq_zero_iff_of_nonneg (fun x => sq_nonneg _) hsq_int).mp h0
    have hsub : Aᶜ ⊆ {x | (f x - m) ^ 2 ≠ 0} := by
      intro x hx
      simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, A, not_le, hv0, mul_zero,
        Real.sqrt_zero] at hx
      simp only [Set.mem_ofPred_eq]
      intro hsq0
      have hsub0 : f x - m = 0 := sq_eq_zero_iff.mp hsq0
      simp [hsub0] at hx
    have hAc : μ Aᶜ = 0 := measure_mono_null hsub (ae_iff.mp hae)
    have hA1 : μ A = 1 := by
      have hsum := measure_add_measure_compl hA_meas (μ := μ)
      rw [hAc, add_zero, measure_univ] at hsum
      exact hsum
    rw [hA1]; norm_num
  · have hv_pos : 0 < v := lt_of_le_of_ne hv_nn (Ne.symm hv0)
    have hmarkov : (2 * v) * (μ Aᶜ).toReal ≤ ∫ x, (f x - m) ^ 2 ∂μ := by
      have hle : ∫ x in Aᶜ, (2 * v : ℝ) ∂μ ≤ ∫ x in Aᶜ, (f x - m) ^ 2 ∂μ := by
        apply setIntegral_mono_on (integrable_const (2 * v)).integrableOn hsq_int.integrableOn
          hA_meas.compl
        intro x hx
        simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, A, not_le] at hx
        have hsq : Real.sqrt (2 * v) ^ 2 ≤ |f x - m| ^ 2 := by
          nlinarith [Real.sqrt_nonneg (2 * v), abs_nonneg (f x - m)]
        rwa [Real.sq_sqrt (by linarith), sq_abs] at hsq
      have hsub_le : ∫ x in Aᶜ, (f x - m) ^ 2 ∂μ ≤ ∫ x, (f x - m) ^ 2 ∂μ :=
        setIntegral_le_integral hsq_int (Filter.Eventually.of_forall (fun x => sq_nonneg _))
      have hconst : ∫ x in Aᶜ, (2 * v : ℝ) ∂μ = (μ Aᶜ).toReal * (2 * v) := by
        rw [setIntegral_const, smul_eq_mul, Measure.real]
      linarith
    rw [← hv_eq] at hmarkov
    have hAc_le : (μ Aᶜ).toReal ≤ 1 / 2 := by nlinarith
    have hsum : (μ A).toReal + (μ Aᶜ).toReal = 1 := by
      have h := measure_add_measure_compl hA_meas (μ := μ)
      rw [measure_univ] at h
      have hto := congrArg ENNReal.toReal h
      rw [ENNReal.toReal_add (measure_ne_top μ A) (measure_ne_top μ Aᶜ), ENNReal.toReal_one] at hto
      exact hto
    linarith

end Chebyshev

end Routine
