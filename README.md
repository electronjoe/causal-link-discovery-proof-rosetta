# Proof Rosetta: Causal Link Discovery with Unequal Edge Error Tolerance

[![Verify Lean claims (Paranoid CI)](https://github.com/electronjoe/causal-link-discovery-proof-rosetta/actions/workflows/verify-lean.yml/badge.svg)](https://github.com/electronjoe/causal-link-discovery-proof-rosetta/actions/workflows/verify-lean.yml)
[![Publish Proof Rosetta](https://github.com/electronjoe/causal-link-discovery-proof-rosetta/actions/workflows/pages.yml/badge.svg)](https://github.com/electronjoe/causal-link-discovery-proof-rosetta/actions/workflows/pages.yml)

Interactive Proof Rosetta & Lean 4 formalization for:

> **Causal Link Discovery with Unequal Edge Error Tolerance**
> Joni Shaska and Urbashi Mitra (July 2025; *IEEE Trans. Signal Processing*, [`arXiv:2507.21570v1`](https://arxiv.org/abs/2507.21570v1))

- **Live Proof Rosetta Explorer & Dashboard:** https://electronjoe.github.io/causal-link-discovery-proof-rosetta/
- **Lean CI Verification Tier:** `paranoid` (network-isolated offline `verify_ci.py --offline`, hash-locked `Challenge.lean` / `Solution.lean`, independent kernel replay via `leanchecker --fresh` / `Comparator`)
- **Resolution Profile:** `quick` (fast hands-off pass: all 6 claims unconditionally proved in Lean 4 with zero `sorry` and standard classical axioms; unattended readings, missing hypothesis witnesses, and manuscript discrepancies explicitly badged for author review)

## Verification Summary

| Claim | Tier | Lean Declaration | Status | Axioms | Statement SHA-256 |
| :--- | :--- | :--- | :--- | :--- | :--- |
| **Theorem 1** (`optimalrule`) | Headline | `Assembly.optimalrule` | Closed (with difference; needs author confirmation) | Standard classical | `71d6d7c925f1` |
| **Proposition 1** (`upperbound`) | Headline | `Assembly.upperbound` | Closed (with difference; needs author confirmation) | Standard classical | `7ef782e03b06` |
| **Proposition 2** (`converse`) | Headline | `Assembly.converse` | Closed (with difference; needs author confirmation) | Standard classical | `52e8ed1362f8` |
| **Lemma 1** (`chisquaredlemma`) | Supporting | `Assembly.chisquaredlemma` | Closed (with difference; needs author confirmation) | Standard classical | `d657721d7478` |
| **Theorem 2** (`satisfyconstraint`) | Headline | `Assembly.satisfyconstraint` | Closed (with difference; needs author confirmation) | Standard classical | `769b0fc865df` |
| **Lemma 2** (`RSSChi`) | Supporting | `Assembly.RSSChi` | Closed (with difference; needs author confirmation) | Standard classical | `7112516e8cff` |

- **Pinned Toolchain:** `leanprover/lean4:v4.33.1`
- **Pinned Mathlib:** [`0df444a360eaa60ab8c11dca51a86af692955474`](https://github.com/leanprover-community/mathlib4/tree/0df444a360eaa60ab8c11dca51a86af692955474)
- **Aggregate Statement Digest (SHA-256):** `71898559b46fed3a7dc8dbc0b938bd31967b60a5b7ba7ca7bb6e07fbe6ee5d64`
- **Full Verification Manifest:** see `dist/VERIFICATION.md` (published alongside the live site).

## Documented Manuscript Discrepancies & Proposed Edits

All 15 verified discrepancies against the bound `arXiv:2507.21570v1` TeX sources are recorded in [`manuscript-edits.json`](manuscript-edits.json) (visible under **Manuscript edits** in the live Proof Rosetta):

1. **Theorem 2 (`satisfyconstraint`) — Conditioning on $\boldsymbol{X}^{\setminus i,j}$ breaks Lemma `RSSChi` when $i$ or $j$ has descendants** (`Appendix.tex:336`, `CUT.tex:126`): Conditioning on all vertices outside $\{i,j\}$ conditions on descendants of $i$ or $j$, leaking information about the exogenous noise $W(i)$ or $W(j)$ and destroying the $\chi^2_{n-p}$ distribution. Lean proves Theorem 2 via the repaired argument: take the event inclusion and union bound unconditionally under $\mathbb{P}_{\boldsymbol{A}}$ first, then apply Lemma 1 separately to vertex $i$ (conditioned only on $\mathcal{Z}(i)$) and vertex $j$ (conditioned only on $\mathcal{Z}(j)$).
2. **Theorem 2 & Lemmas 1–2 — Missing sample-size ($n > p$ / $n \ge |\mathcal{Z}(i)|$), full-column-rank, independence, and $\sigma^2 > 0$ guards** (`CUT.tex:69,77`, `Appendix.tex:374-381`): Neither Theorem 2 (*"for any number of samples $n$"*) nor Lemmas 1–2 require $n \ge p$ or full column rank of $\boldsymbol{X}$ (needed for $(\boldsymbol{X}^\top \boldsymbol{X})^{-1}$ and $\chi^2_{n-p}$); Lemma 2 also omits independence of $\{w_k\}$ and $\sigma^2 > 0$, and drops a transpose in $X_k \hat{\alpha}$. Lean proves almost-sure full column rank of the parent design matrix under the Gaussian LSEM via multivariate polynomial zero sets whenever $|\mathcal{Z}(i)| \le n$.
3. **Algorithm 1 (`CUT.tex:7,11`) — OLS transpose & self-exclusion omissions**: Step 1(a) writes $(\hat{\boldsymbol{Z}}(i)\hat{\boldsymbol{Z}}(i)^\top)^{-1}$ instead of $(\hat{\boldsymbol{Z}}(i)^\top \hat{\boldsymbol{Z}}(i))^{-1}$, and Step 1 forgets to exclude $i \in \hat{\mathcal{Z}}(i)$ and $j \in \hat{\mathcal{Z}}(j)$ (unlike `CUT.tex:135`).
4. **Theorem 1 (`optimalrule`) — Flipped $\eta$ vs. $1 - \eta$, arbitrary $\eta$ at equality, and swapped $w^+/w^-$** (`Results.tex:10-12,26`, `Appendix.tex:166,171,194`): `Results.tex` declares $1$ on the boundary iff $U > \eta$ (probability $1 - \eta$), while `Appendix.tex:169-178` adds $+\eta P_{i,j}(\text{boundary})$; `Appendix.tex:166` chooses $\eta$ arbitrarily when strict inequality hits $\epsilon$ (breaking $\epsilon^+ = \epsilon$ whenever the boundary has positive mass); `Appendix.tex:194` swaps $w^+_{i,j}$ and $w^-_{i,j}$ in the Lagrangian decision rule; `Results.tex:26` says "false negative rate" instead of "false positive rate".
5. **Propositions 1 & 2 (`upperbound`, `converse`) + 2-node Gaussian example** (`Results.tex:33,118`, `Appendix.tex:26-28,147`): Appendix A defines $D_\lambda$ with $\frac{1}{\lambda-1}$, which has a $0/0$ singularity at $\lambda = 1$ (Lean restricts to $\lambda \in [0, 1)$); `Results.tex:33` cites `Proposition 1` instead of `Theorem 1`; `Appendix.tex:26-28` writes `w_{i,j}^1` and `w_{i,j}^+/w_{i,j}^+`; `Appendix.tex:147` writes `(1-2)\lambda` instead of `(1-2\lambda)`; and the 2-node Gaussian density in `Results.tex:118` omits the square root on the covariance determinant $|\Sigma|^{1/2}$.

## Local Reproduction

```bash
# 1. Fetch precompiled Mathlib v4.33.1 oleans and build all Lean libraries
cd lean
lake exe cache get
lake build Statements Routine Proofs Assembly Challenge Solution

# 2. Run built-in kernel replay checker on Solution
lake env leanchecker --fresh Solution

# 3. Verify hash-locked Challenge/Solution harness and rebuild static Proof Rosetta
cd ..
python3 tools/proof-atlas/scripts/atlas.py challenge . --check
python3 tools/proof-atlas/scripts/atlas.py build .
python3 tools/proof-atlas/scripts/atlas.py manifest .
```

## Repository Layout

- `lean/Prelude.lean` — Narrow external Mathlib imports (zero local imports).
- `lean/Statements/` — Isolated pure `Prop` definitions for all 6 paper claims (`Basic.lean`, `Claims.lean`).
- `lean/Routine/` — Reusable linear algebra (DAG nilpotency, OLS projection spectral decomposition) and measure theory (Chebyshev, multivariate polynomial zero sets).
- `lean/Proofs/` — Separable per-claim proofs (`OptimalRule.lean`, `UpperBound.lean`, `Converse.lean`, `RSSChi.lean`, `ChiSquaredLemma.lean`, `SatisfyConstraint.lean`).
- `lean/Assembly.lean`, `lean/Challenge.lean`, `lean/Solution.lean` — Generated topological assembly and hash-locked paranoid-CI verification harness.
- `manuscript/` — Bound arXiv `2507.21570v1` TeX sources, PDF, and Folio hero figure crop.
- `evidence/`, `comparisons.json`, `manuscript-edits.json` — Kernel audit receipts, blind correspondence records, and verbatim-verified manuscript edits.

## AI-Use & Model Provenance Disclosure

This Proof Rosetta, Lean 4 formalization, blind correspondence records, and manuscript audit were generated and verified using **Gemini 4 Neon (High)** operating with the Proof Rosetta agentic workflow (`build-proof-atlas` v0.12.0). All formal proofs are independently checked by the Lean 4 kernel (`v4.33.1`) and replayed in network-isolated GitHub Actions `paranoid` CI; plain-English summaries, proof sketches, and correspondence analyses are AI-authored explanations outside Lean's kernel and await human author review.

## License

Code, Lean formalization, and Proof Rosetta metadata are released under the [MIT License](LICENSE). The bundled manuscript (`manuscript/`) remains the copyright of its original authors (Joni Shaska and Urbashi Mitra) under the arXiv license.
