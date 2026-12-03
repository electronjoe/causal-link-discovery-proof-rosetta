import Statements.Basic

open MeasureTheory ProbabilityTheory Matrix
open scoped BigOperators

namespace Statements

/-- **Theorem 1 (`optimalrule`, Results.tex:4–16).**
For any aggregated edge hypothesis-testing problem and false-positive tolerance `ε ∈ (0, 1)`,
there exist a shared threshold `γ > 0` and randomization parameter `η ∈ [0, 1]` such that the
likelihood-ratio detector `optDetector prob γ η` is measurable, satisfies the false-positive
constraint with equality (`ε⁺ = ε`), and minimizes the aggregated false-negative rate `ε⁻`
among all measurable randomized detectors satisfying `ε⁺ ≤ ε`. -/
def OptimalRule : Prop :=
  ∀ {ι Ω : Type} [Fintype ι] [Nonempty ι] [MeasurableSpace Ω]
    (prob : EdgeTestProblem ι Ω) (ε : ℝ),
    0 < ε → ε < 1 →
    ∃ γ η : ℝ, 0 < γ ∧ 0 ≤ η ∧ η ≤ 1 ∧
      IsDetector (optDetector prob γ η) ∧
      fpr prob (optDetector prob γ η) = ε ∧
      ∀ φ : ι → Ω → ℝ, IsDetector φ → fpr prob φ ≤ ε →
        fnr prob (optDetector prob γ η) ≤ fnr prob φ

/-- **Proposition 1 (`upperbound`, Results.tex:32–38).**
For the likelihood-ratio threshold detector `optDetector prob γ η` of Theorem 1 (with `γ > 0`,
`η ∈ [0, 1]`) and any order `λ ∈ [0, 1)`, the aggregated false-negative rate satisfies the
Rényi-divergence upper bound
`ε⁻ ≤ ∑ e, (w⁻_e)^(1-λ) (w⁺_e)^λ γ^(-λ) exp(-(1-λ) D_λ(P_e || Q_e))`. -/
def UpperBound : Prop :=
  ∀ {ι Ω : Type} [Fintype ι] [Nonempty ι] [MeasurableSpace Ω]
    (prob : EdgeTestProblem ι Ω) (γ η lam : ℝ),
    0 < γ → 0 ≤ η → η ≤ 1 → 0 ≤ lam → lam < 1 →
    fnr prob (optDetector prob γ η) ≤
      ∑ e, (prob.wMinus e) ^ (1 - lam) * (prob.wPlus e) ^ lam *
        (1 / γ ^ lam) * Real.exp (-(1 - lam) * renyiDiv (prob.Q e) (prob.r e) lam)

/-- **Proposition 2 (`converse`, Results.tex:43–57).**
For any measurable randomized detector `φ` satisfying `ε⁺(φ) ≤ ε` and any `λ ∈ [0, 1)`
(assuming strictly positive likelihood ratios `dP_e/dQ_e > 0` and finite second moments of
`log(dP_e/dQ_e)` under the tilted measure `F_λ`), the aggregated false-negative rate satisfies
the finite-sample Rényi-divergence converse bound (Eq. (9)). -/
def Converse : Prop :=
  ∀ {ι Ω : Type} [Fintype ι] [Nonempty ι] [MeasurableSpace Ω]
    (prob : EdgeTestProblem ι Ω) (φ : ι → Ω → ℝ) (ε lam : ℝ),
    IsDetector φ →
    fpr prob φ ≤ ε →
    0 ≤ lam → lam < 1 →
    (∀ e x, 0 < prob.r e x) →
    (∀ e, Integrable (fun x => (Real.log (prob.r e x)) ^ 2)
      (tiltedMeasure (prob.Q e) (prob.r e) lam)) →
    fnr prob φ ≥
      (1 / 2) * ∑ e, prob.wMinus e *
        Real.exp (-(1 - lam) * renyiDiv (prob.Q e) (prob.r e) lam
          - lam * renyiD1 (prob.Q e) (prob.r e) lam
          - lam * Real.sqrt (2 * renyiD2 (prob.Q e) (prob.r e) lam))
      - ε * Finset.univ.sup' Finset.univ_nonempty (fun e =>
          (prob.wMinus e / prob.wPlus e) *
          Real.exp (-renyiD1 (prob.Q e) (prob.r e) lam
            + (1 - 2 * lam) * Real.sqrt (2 * renyiD2 (prob.Q e) (prob.r e) lam)))

/-- **Lemma 2 (`RSSChi`, Appendix.tex:373–383).**
For a fixed `n × p` full-column-rank design matrix `X` (`IsUnit (Xᵀ * X).det`), coefficient
vector `α ∈ ℝ^p`, and i.i.d. zero-mean Gaussian noise `W ~ N(0, σ² I_n)` with `σ > 0`, the
scaled OLS residual sum of squares `olsRSS X (X α + W) / σ²` follows a chi-squared distribution
with `n - p` degrees of freedom. -/
def RSSChi : Prop :=
  ∀ {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ) (α : Fin p → ℝ) (σ : ℝ),
    0 < σ →
    IsUnit (Xᵀ * X).det →
    (iidGaussian n σ).map (fun w => olsRSS X (X.mulVec α + w) / σ ^ 2) = chiSquared (n - p)

/-- **Lemma 1 (`chisquaredlemma`, CUT.tex:68–74).**
In a DAG linear Gaussian structural equation model `X_k = A X_k + W_k` (`σ > 0`), for any
vertex `i` and any fixed realization of the non-`i` noises `wOther` (which uniquely determines
the parent observations `Z(i)`) whose `n × |Z(i)|` parent design matrix has full column rank,
the scaled residual sum of squares `σ̂*²_i / σ²` conditioned on `wOther` (hence on `Z(i)`)
follows a chi-squared distribution with `n - |Z(i)|` degrees of freedom. -/
def ChiSquaredLemma : Prop :=
  ∀ {d n : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) (i : Fin d) (σ : ℝ)
    (wOther : {v : Fin d // v ≠ i} → Fin n → ℝ),
    IsDAG A →
    0 < σ →
    let Z := subMatrix (lsemObs A (insertNoise i 0 wOther)) (parents A i)
    IsUnit (Zᵀ * Z).det →
    (iidGaussian n σ).map
      (fun wi => olsRSS (subMatrix (lsemObs A (insertNoise i wi wOther)) (parents A i))
        (lsemObs A (insertNoise i wi wOther) i) / σ ^ 2)
      = chiSquared (n - (parents A i).card)

/-- **Theorem 2 (`satisfyconstraint`, CUT.tex:76–78).**
Under a DAG linear Gaussian structural equation model (`σ > 0`) with sample size `n` at least
every parent-set size (`∀ i, |Z(i)| ≤ n`) and `ε`-CUT thresholds `τ` satisfying Algorithm 1
Step 1(c) for tolerance `ε ∈ (0, 1]`:
(1) For every fixed DAG `A` and every non-adjacent vertex pair `i ≠ j` (`A i j = 0 ∧ A j i = 0`),
    the per-edge false-positive probability satisfies `P_A(χ̂_{i,j} = 1) ≤ ε`.
(2) Averaged over any prior distribution `π` on DAGs supported on graphs with `|Z(i)| ≤ n`
    (with nonzero expected absent-edge count), the aggregated false-positive rate satisfies
    `ε⁺₁ ≤ ε`. -/
def SatisfyConstraint : Prop :=
  ∀ {d n : ℕ} (σ ε : ℝ) (τ : ℕ → ℕ → ℝ),
    0 < σ →
    0 < ε → ε ≤ 1 →
    ecutThresholdSpec n σ ε τ →
    (∀ (A : Matrix (Fin d) (Fin d) ℝ) (i j : Fin d),
      IsDAG A →
      i ≠ j → A i j = 0 → A j i = 0 →
      (parents A i).card ≤ n → (parents A j).card ≤ n →
      (lsemNoiseMeasure d n σ {w | ecutDeclaresEdge τ (lsemObs A w) i j}).toReal ≤ ε) ∧
    (∀ {Θ : Type} [MeasurableSpace Θ] (π : Measure Θ) [IsProbabilityMeasure π]
      (A : Θ → Matrix (Fin d) (Fin d) ℝ),
      (∀ θ, IsDAG (A θ)) →
      (∀ θ v, (parents (A θ) v).card ≤ n) →
      (∀ i j : Fin d, MeasurableSet {θ | A θ i j = 0 ∧ A θ j i = 0}) →
      (∀ i j : Fin d, Integrable
        (fun θ => (lsemNoiseMeasure d n σ {w | ecutDeclaresEdge τ (lsemObs (A θ) w) i j}).toReal)
        (π.restrict {θ | A θ i j = 0 ∧ A θ j i = 0})) →
      let pairs := Finset.univ.filter (fun p : Fin d × Fin d => p.1 ≠ p.2)
      let num := ∑ p ∈ pairs,
        ∫ θ in {θ | A θ p.1 p.2 = 0 ∧ A θ p.2 p.1 = 0},
          (lsemNoiseMeasure d n σ {w | ecutDeclaresEdge τ (lsemObs (A θ) w) p.1 p.2}).toReal ∂π
      let den := ∑ p ∈ pairs,
        (π {θ | A θ p.1 p.2 = 0 ∧ A θ p.2 p.1 = 0}).toReal
      0 < den → num / den ≤ ε)

end Statements
