# Mathematical scope audit

Source: Ahmed M. Alaa and Mihaela van der Schaar, *Validating Causal Inference Models via Influence Functions*, ICML 2019 (PMLR 97:191-201), in the authors' revision of December 2026: Section 4, Theorem 2, and Appendices D and E. The published version states Theorem 2 with a different expression; only the revised statement is formalized.

## Statement inventory

| Paper | Declaration in namespace `PEHE` | Scope and qualifications |
|---|---|---|
| `Z = (X, W, Y)` | `Obs` | `𝒳 × Bool × ℝ`; `true` is `W = 1`. |
| `π(x)` | `prop Q true` | `E_Q[1{W = 1} | X]`, a function on observations measurable in the feature. `prop Q false` is `E_Q[1{W = 0} | X]`, equal to `1 - π` almost surely. |
| `μ_w(x)` | `reg Q w` | `E_Q[1{W = w} Y | X] / E_Q[1{W = w} | X]`; `reg_eq_conditionalMean` identifies it with `E[Y | X, W = w]` where the arm has positive conditional probability. |
| `T`, `ℓ_θ(T̂)` | `cate`, `pehe` | Functionals of the observed-data law. |
| Equation (10) | `phiOf`, `phi` | `phiOf` takes arbitrary plug-in functions; `phi Q` uses those of `Q`. |
| Equation (11), Theorem 2 | `influence`, `influenceC` | `ℓ̇⁽¹⁾` and `ℓ̇_c = ℓ̇⁽¹⁾ + c(X)(W - π(X))`. |
| Section 4, submodel | `tilt`, `IsScore` | Density `max(1 + t h, 0)`; scores are measurable, bounded everywhere, mean zero. |
| Section 4, influence function | `IsInfluenceFunction`, `IsInfluenceFunctionKnownPropensity`, `PreservesPropensity` | In `L₂(Q)`, mean zero, derivative identity for every admitted score. |
| Theorem 2 | `theorem2_meanZero`, `theorem2_gradient`, `theorem2_unknownPropensity`, `theorem2_knownPropensity`, `theorem2_variance`, `theorem2_efficient` | Assumptions: `Q` a probability measure, `|Y| ≤ C` a.s., `ε ≤ π ≤ 1 - ε` a.s. with `ε > 0`, `T̂` measurable and bounded; `c` measurable with `E[c(X)²] < ∞`. Uniqueness and the family are up to almost-sure equality. |
| Equation (33), Remark 1 | `preservesPropensity_iff` | For any probability measure and any score; no boundedness of `Y` or overlap is needed. |
| Equations (14)-(15) | `vonMises_expansion` | Plug-in functions of the feature, measurable, regressions bounded by `C`, propensity in `[δ, 1 - δ]`, everywhere. No overlap assumed for `Q`. |
| Inequality (18) | `vonMises_remainder_bound` | As above with `|T̂| ≤ C` and `δ = ε`. Norms are square roots of integrals under `Q`. |
| Not in the paper | `theorem2_efficient_unique`, `reg_eq_conditionalMean`, `regularLaw_exists` | Uniqueness of the minimum-variance member; the regression identity; a two-point law satisfying the assumptions on `Q`. |

## Not formalized

- Theorem 1: the estimator (9), (13) on a sample; the rates (19)-(21); consistency; asymptotic normality; the efficiency statement and the convolution theorem; positivity of the asymptotic variance.
- The explicit formula for `Var[ℓ̇⁽¹⁾]` in equation (31), and the tangent-space decomposition (28)-(30) as a statement about subspaces of `L₂⁰`.
- Remark 2 (derivation by the Gateaux derivative towards a point mass).
- Higher-order influence functions, the validation procedure of Section 3 beyond first order, and all experiments.
- Potential outcomes and the identification of `T` under unconfoundedness.
- That the tilted laws remain in the model (bounded outcome, overlap with a smaller constant) for small `t`. This is not needed for the statements as formulated, where every bounded mean-zero score is admitted.

## Reading of "efficient"

The paper calls `ℓ̇⁽¹⁾` the efficient influence function. The formal content is: with an unknown propensity score it is the only influence function; with a known propensity score the influence functions are exactly `{ℓ̇_c}` and `ℓ̇⁽¹⁾` is the unique member of smallest variance. No statement about estimators is formalized.

## Sanity checks before formalization

On 17 December 2026 the agent evaluated, on random laws with finite support (5 feature values, 2 arms, 4 outcome values), in floating point: the mean of `ℓ̇⁽¹⁾` (zero to about 1e-16); the derivative of the PEHE along random submodels against `E[ℓ̇⁽¹⁾ h]` (agreement to the printed digits, with a remainder of order `t²`); the exact expansion (difference about 1e-16); the variance identity; and, for scores that leave the propensity score unchanged, the derivative against `E[ℓ̇_c h]`. These are checks on examples, not proofs.

## Machine checks

On 18 December 2026, in a hosted Linux container, with Lean `v4.35.0-rc2` and Mathlib at the revision pinned in `lake-manifest.json` (built from source):

- `lake build` of `PEHE`, `Challenge` and `Solution`: succeeded. The only warnings are the twelve `sorry` declarations of `Challenge.lean`.
- `#print axioms` for the twelve advertised theorems of `Solution`: each depends on `propext`, `Classical.choice` and `Quot.sound` only.
- `lake comparator` with the repository's `comparator.json` selection, in its bubblewrap sandbox: the con-ron kernel, the nanoda kernel and Lean's kernel accepted the solution ("Your solution is okay!"). It was run through a local configuration that names the two external kernel binaries of the toolchain, because `scripts/verify-comparator.sh` first downloads the Mathlib cache, which the container's network does not allow.
- `python3 scripts/check-lean-sources.py` and `ruby scripts/validate-formalization.rb`: passed.
- No `sorry` outside `Challenge.lean`.

SHA256 of the checked files:

- `Challenge.lean`: `44873d23477e4b93de9afde6026036b68f47bccece22c4a836ee6b25e56038a2`
- `Solution.lean`: `e29b6ed1ab75f0c082b014017de908deec6167a064de5c2ededb3d3caae00e85`

Not run by the agent: the documentation build, GitHub CI, and Palomar's own verification. A local check is not Palomar acceptance.
