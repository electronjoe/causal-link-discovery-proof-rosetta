import Prelude

open MeasureTheory ProbabilityTheory Matrix
open scoped BigOperators

namespace Statements

/-- Aggregated Neyman–Pearson edge hypothesis-testing problem over a finite edge index set `ι`
and observation space `Ω` (Section II of the manuscript). -/
structure EdgeTestProblem (ι : Type) [Fintype ι] (Ω : Type) [MeasurableSpace Ω] where
  /-- Edge false-positive weights `w⁺_{i,j}` (Definition 1). -/
  wPlus : ι → ℝ
  /-- Edge false-negative weights `w⁻_{i,j}` (Definition 1). -/
  wMinus : ι → ℝ
  /-- Null conditional distribution `P_{i,j}` of observations given `χ_{i,j} = 0`. -/
  P : ι → Measure Ω
  /-- Alternative conditional distribution `Q_{i,j}` of observations given `χ_{i,j} = 1`. -/
  Q : ι → Measure Ω
  /-- Radon–Nikodym density `r_{i,j} = dP_{i,j}/dQ_{i,j}`. -/
  r : ι → Ω → ℝ
  hwPlus_pos : ∀ e, 0 < wPlus e
  hwPlus_sum : ∑ e, wPlus e = 1
  hwMinus_pos : ∀ e, 0 < wMinus e
  hwMinus_sum : ∑ e, wMinus e = 1
  hP_prob : ∀ e, IsProbabilityMeasure (P e)
  hQ_prob : ∀ e, IsProbabilityMeasure (Q e)
  hr_meas : ∀ e, Measurable (r e)
  hr_nonneg : ∀ e x, 0 ≤ r e x
  hP_eq : ∀ e, P e = (Q e).withDensity (fun x => ENNReal.ofReal (r e x))

/-- A measurable randomized per-edge detector `φ e x = P(χ̂_e = 1 | X = x) ∈ [0, 1]`. -/
def IsDetector {ι Ω : Type} [MeasurableSpace Ω] (φ : ι → Ω → ℝ) : Prop :=
  ∀ e, Measurable (φ e) ∧ ∀ x, 0 ≤ φ e x ∧ φ e x ≤ 1

/-- Aggregated false-positive rate `ε⁺ = ∑ e, w⁺_e P⁺_e` (Eq. (6)). -/
noncomputable def fpr {ι Ω : Type} [Fintype ι] [MeasurableSpace Ω]
    (prob : EdgeTestProblem ι Ω) (φ : ι → Ω → ℝ) : ℝ :=
  ∑ e, prob.wPlus e * ∫ x, φ e x ∂(prob.P e)

/-- Aggregated false-negative rate `ε⁻ = ∑ e, w⁻_e Q⁻_e` (Eq. (6)). -/
noncomputable def fnr {ι Ω : Type} [Fintype ι] [MeasurableSpace Ω]
    (prob : EdgeTestProblem ι Ω) (φ : ι → Ω → ℝ) : ℝ :=
  ∑ e, prob.wMinus e * ∫ x, (1 - φ e x) ∂(prob.Q e)

/-- The randomized threshold detector `χ̂*` of Theorem 1:
declares `1` if `dP/dQ < (w⁻/w⁺) γ`, declares `1` with probability `1 - η` (corresponding to
`U > η` for `U ~ Uniform[0,1]`) on the equality boundary `dP/dQ = (w⁻/w⁺) γ`, and `0` if `>`. -/
noncomputable def optDetector {ι Ω : Type} [Fintype ι] [MeasurableSpace Ω]
    (prob : EdgeTestProblem ι Ω) (γ η : ℝ) (e : ι) (x : Ω) : ℝ :=
  if prob.r e x < (prob.wMinus e / prob.wPlus e) * γ then 1
  else if prob.r e x = (prob.wMinus e / prob.wPlus e) * γ then 1 - η
  else 0

/-- Normalizing integral `∫ (dP/dQ)^λ dQ` entering the Rényi divergence (Appendix A). -/
noncomputable def renyiIntegral {Ω : Type} [MeasurableSpace Ω]
    (Q : Measure Ω) (r : Ω → ℝ) (lam : ℝ) : ℝ :=
  ∫ x, (r x) ^ lam ∂Q

/-- Rényi divergence of order `λ` between `P = r · Q` and `Q` (Appendix A, Eq. (17)). -/
noncomputable def renyiDiv {Ω : Type} [MeasurableSpace Ω]
    (Q : Measure Ω) (r : Ω → ℝ) (lam : ℝ) : ℝ :=
  (1 / (lam - 1)) * Real.log (renyiIntegral Q r lam)

/-- The `λ`-tilted probability measure `F_λ(·; P, Q)` of Appendix A (Eq. (20)). -/
noncomputable def tiltedMeasure {Ω : Type} [MeasurableSpace Ω]
    (Q : Measure Ω) (r : Ω → ℝ) (lam : ℝ) : Measure Ω :=
  Q.withDensity (fun x => ENNReal.ofReal ((r x) ^ lam / renyiIntegral Q r lam))

/-- Mean `D'_λ(P || Q)` of `log(dP/dQ)` under `F_λ` (Appendix A, Eq. (18)). -/
noncomputable def renyiD1 {Ω : Type} [MeasurableSpace Ω]
    (Q : Measure Ω) (r : Ω → ℝ) (lam : ℝ) : ℝ :=
  ∫ x, Real.log (r x) ∂(tiltedMeasure Q r lam)

/-- Variance `D''_λ(P || Q)` of `log(dP/dQ)` under `F_λ` (Appendix A, Eq. (19)). -/
noncomputable def renyiD2 {Ω : Type} [MeasurableSpace Ω]
    (Q : Measure Ω) (r : Ω → ℝ) (lam : ℝ) : ℝ :=
  ∫ x, (Real.log (r x)) ^ 2 ∂(tiltedMeasure Q r lam) - (renyiD1 Q r lam) ^ 2

/-! ### Gaussian OLS, Chi-Squared Distribution, DAG LSEM, and ε-CUT -/

/-- Standard i.i.d. Gaussian measure `N(0, I_n)` on `Fin n → ℝ`. -/
noncomputable def stdGaussianPi (n : ℕ) : Measure (Fin n → ℝ) :=
  Measure.pi (fun _ : Fin n => gaussianReal 0 1)

/-- Zero-mean i.i.d. Gaussian noise measure `N(0, σ² I_n)` on `Fin n → ℝ`. -/
noncomputable def iidGaussian (n : ℕ) (σ : ℝ) : Measure (Fin n → ℝ) :=
  Measure.pi (fun _ : Fin n => gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩)

/-- Chi-squared distribution with `k` degrees of freedom, defined as the law of the sum of
squares of `k` i.i.d. standard Gaussian random variables. -/
noncomputable def chiSquared (k : ℕ) : Measure ℝ :=
  (stdGaussianPi k).map (fun z : Fin k → ℝ => ∑ i : Fin k, (z i) ^ 2)

/-- Cumulative distribution function `F_k(x) = P(χ²_k ≤ x)` of the chi-squared distribution. -/
noncomputable def chiSquaredCDF (k : ℕ) (x : ℝ) : ℝ :=
  (chiSquared k (Set.Iic x)).toReal

/-- Ordinary least-squares coefficient vector `α̂ = (Xᵀ X)⁻¹ Xᵀ y`. -/
noncomputable def olsHat {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ) (y : Fin n → ℝ) : Fin p → ℝ :=
  ((Xᵀ * X)⁻¹ * Xᵀ).mulVec y

/-- Residual sum of squares `∑_{k=1}^n (y_k - (X α̂)_k)²` for OLS of `y` on `X`. -/
noncomputable def olsRSS {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ) (y : Fin n → ℝ) : ℝ :=
  ∑ k : Fin n, (y k - (X.mulVec (olsHat X y)) k) ^ 2

/-- A weighted adjacency matrix `A` represents a directed acyclic graph (DAG) if its vertices
admit a topological ordering in which every nonzero edge `A i j ≠ 0` goes from an earlier
vertex `j` to a later vertex `i` (Section II & Section VI-A). -/
def IsDAG {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) : Prop :=
  ∃ π : Equiv.Perm (Fin d), ∀ i j : Fin d, A i j ≠ 0 → (π j).val < (π i).val

/-- Parent set `Z(i) = {u ∈ V | A i u ≠ 0}` of vertex `i` in `A`. -/
noncomputable def parents {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) (i : Fin d) : Finset (Fin d) :=
  letI := Classical.decEq ℝ
  Finset.univ.filter (fun u => A i u ≠ 0)

/-- Joint exogenous noise measure `W ~ N(0, σ² I)` across `d` vertices and `n` i.i.d. samples,
indexed as `W i k = W_k(i)`. -/
noncomputable def lsemNoiseMeasure (d n : ℕ) (σ : ℝ) : Measure (Fin d → Fin n → ℝ) :=
  Measure.pi (fun _ : Fin d => iidGaussian n σ)

/-- Solution `X = (I - A)⁻¹ W` to the linear structural equation model `X_k = A X_k + W_k`
(Eq. (2)), indexed as `lsemObs A W i k = X_k(i)`. -/
noncomputable def lsemObs {d n : ℕ} (A : Matrix (Fin d) (Fin d) ℝ)
    (W : Fin d → Fin n → ℝ) : Fin d → Fin n → ℝ :=
  fun i k => ∑ j : Fin d, ((1 - A)⁻¹) i j * W j k

/-- Submatrix `Z_S ∈ ℝ^{n × |S|}` of observations for a candidate parent set `S ⊆ V`,
with rows `k ∈ Fin n` and columns ordered by `S.orderEmbOfFin rfl`. -/
def subMatrix {d n : ℕ} (X : Fin d → Fin n → ℝ) (S : Finset (Fin d)) :
    Matrix (Fin n) (Fin S.card) ℝ :=
  fun k m => X (S.orderEmbOfFin rfl m) k

/-- Insert vertex `i`'s noise vector `wi` into the noise vectors `wOther` of all other vertices
`v ≠ i`. -/
def insertNoise {d n : ℕ} (i : Fin d) (wi : Fin n → ℝ)
    (wOther : {v : Fin d // v ≠ i} → Fin n → ℝ) : Fin d → Fin n → ℝ :=
  fun v => if h : v = i then wi else wOther ⟨v, h⟩

/-- The `ε`-CUT threshold specification from Algorithm 1, Step 1(c):
for subset sizes `p, q ≤ n`, `τ' = (τ p q - |q - p| σ²) / (2 σ²)` satisfies
`2 - F_{n-p}(τ' + (n-p)) + F_{n-p}(-τ' + (n-p)) - F_{n-q}(τ' + (n-q)) + F_{n-q}(-τ' + (n-q)) = ε`. -/
def ecutThresholdSpec (n : ℕ) (σ ε : ℝ) (τ : ℕ → ℕ → ℝ) : Prop :=
  ∀ p q : ℕ, p ≤ n → q ≤ n →
    let τ' := (τ p q - |((q : ℝ) - (p : ℝ))| * σ ^ 2) / (2 * σ ^ 2)
    2 - chiSquaredCDF (n - p) (τ' + (n - p : ℕ)) + chiSquaredCDF (n - p) (-τ' + (n - p : ℕ))
      - chiSquaredCDF (n - q) (τ' + (n - q : ℕ)) + chiSquaredCDF (n - q) (-τ' + (n - q : ℕ)) = ε

/-- The `ε`-CUT edge declaration event `χ̂_{i,j} = 1` (Algorithm 1):
an edge between `i` and `j` is declared iff the residual-sum-of-squares difference exceeds
`τ |Si| |Sj|` for every pair of candidate parent sets `Si, Sj ⊆ V \ {i, j}`. -/
noncomputable def ecutDeclaresEdge {d n : ℕ} (τ : ℕ → ℕ → ℝ)
    (X : Fin d → Fin n → ℝ) (i j : Fin d) : Prop :=
  ∀ (Si Sj : Finset (Fin d)), i ∉ Si → j ∉ Si → i ∉ Sj → j ∉ Sj →
    |olsRSS (subMatrix X Si) (X i) - olsRSS (subMatrix X Sj) (X j)| > τ Si.card Sj.card

end Statements
