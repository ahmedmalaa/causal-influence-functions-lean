# Lean 4 formalization of the influence functions of the PEHE ("Validating Causal Inference Models via Influence Functions", Theorem 2)

This repository contains a machine-checked proof of Theorem 2, and of the non-asymptotic part of the proof of Theorem 1, of

> A. M. Alaa and M. van der Schaar, *Validating Causal Inference Models via Influence Functions*, Proceedings of the 36th International Conference on Machine Learning, PMLR 97:191-201, 2019, <https://proceedings.mlr.press/v97/alaa19a.html>.

Source: the statements formalized are those of the authors' revised manuscript of December 2026 (Section 4 and Appendices D and E), supplied by the first author. That revision may not yet be posted. The published version linked above is an earlier version: it states Theorem 2 with a different expression for the influence function, and this repository makes no formal claim about that expression.

The asymptotic statements of Theorem 1 (rates, consistency, asymptotic normality, the efficiency bound for regular estimators) are not formalized.

## Setting

An observation is `Z = (X, W, Y)`: features `X` in an arbitrary measurable space, a binary treatment `W`, a real outcome `Y`. The data distribution `P_θ` is a probability measure `Q` on such triples. From `Q`:

- `π(X) = E[W | X]` is the propensity score;
- `μ_w(X) = E[1{W = w} Y | X] / E[1{W = w} | X]` is the outcome regression, equal to `E[Y | X, W = w]` where the arm has positive probability;
- `T = μ_1 - μ_0`, and for a fixed model `T̂` the PEHE is `ℓ_θ(T̂) = E[(T̂(X) - T(X))²]`.

The PEHE is a functional of the observed-data law. Under unconfoundedness `T` is the conditional average treatment effect; that identification step is not formalized.

Assumptions of the influence-function statements: `|Y| ≤ C` almost surely; strong overlap `ε ≤ π(X) ≤ 1 - ε` almost surely for some `ε > 0`; `T̂` measurable and bounded. Nothing is assumed about the feature space or about the smoothness of the nuisance functions.

A score is a bounded measurable function `h` of `Z` with `E[h] = 0`; its submodel is `dP_t = (1 + t h) dP_θ`. A function `D ∈ L₂(P_θ)` with mean zero is an influence function of the PEHE if `∂/∂t ℓ_t(T̂) |_{t=0} = E[D h]` along every admitted submodel. With an unknown propensity score all submodels are admitted; with a known propensity score, those that leave it unchanged.

## Results

Write `φ_θ(Z) = W (Y - μ_1(X)) / π(X) - (1 - W) (Y - μ_0(X)) / (1 - π(X))`,

`ℓ̇⁽¹⁾_θ(Z; T̂) = (T̂(X) - T(X))² - 2 (T̂(X) - T(X)) φ_θ(Z) - ℓ_θ(T̂)`, and `ℓ̇_{c,θ} = ℓ̇⁽¹⁾_θ + c(X) (W - π(X))`.

Under the assumptions above:

1. **Pathwise derivative.** Along every submodel, `ℓ_t(T̂)` is differentiable at `t = 0` with derivative `E[ℓ̇⁽¹⁾_θ h]`.
2. **Unknown propensity score.** `D` is an influence function if and only if `D = ℓ̇⁽¹⁾_θ` almost surely.
3. **Known propensity score.** The submodel with score `h` leaves the propensity score unchanged for all small `t` if and only if `E[(W - π(X)) h | X] = 0`. `D` is an influence function along these submodels if and only if `D = ℓ̇_{c,θ}` almost surely for some measurable `c` with `E[c(X)²] < ∞`.
4. **Variance.** Every `ℓ̇_{c,θ}` is square integrable with mean zero, and `Var[ℓ̇_{c,θ}] = Var[ℓ̇⁽¹⁾_θ] + E[π(X) (1 - π(X)) c(X)²]`. Hence `ℓ̇⁽¹⁾_θ` has the smallest variance among the influence functions, and it is the only one with that variance up to almost-sure equality.
5. **Exact expansion (equations (14)-(15)).** For any measurable plug-in functions `π̃, μ̃_0, μ̃_1` of the feature with `|μ̃_w| ≤ C` and `δ ≤ π̃ ≤ 1 - δ`, and `T̃ = μ̃_1 - μ̃_0`,
   `ℓ_θ(T̂) = E_θ[(T̂ - T̃)² - 2 (T̂ - T̃) φ_θ̃] + E_θ[(T - T̃)²] - 2 E_θ[(T̂ - T̃) (π̃ - π) g̃]`, with `g̃ = (μ_1 - μ̃_1) / π̃ + (μ_0 - μ̃_0) / (1 - π̃)`. This needs a bounded outcome but no overlap for the data distribution.
6. **Remainder bound (inequality (18)).** If also `|T̂| ≤ C` and `δ = ε`, the last two terms are bounded in absolute value by `(‖μ_1 - μ̃_1‖ + ‖μ_0 - μ̃_0‖)² + (6 C / ε) ‖π̃ - π‖ (‖μ_1 - μ̃_1‖ + ‖μ_0 - μ̃_0‖)` in `L₂(P_θ)` norms.

Item 2 is the paper's "unique (and hence efficient) influence function"; items 3 and 4 are its "family `{ℓ̇_c}`" and "`ℓ̇⁽¹⁾` is again efficient", in the sense of minimal variance among influence functions. The semiparametric efficiency bound for regular estimators is not formalized.

## Advertised statements

All are in namespace `PEHE`, stated with `sorry` in `Challenge.lean` and proved in `Solution.lean`.

| Paper | Declaration | Content |
|---|---|---|
| Theorem 2, membership in `L₂⁰` | `theorem2_meanZero` | `ℓ̇_{c,θ}` is square integrable with mean zero |
| Equations (12), (34) | `theorem2_gradient` | item 1 |
| Theorem 2, unknown `π` | `theorem2_unknownPropensity` | item 2 |
| Equation (33), Remark 1 | `preservesPropensity_iff` | first sentence of item 3 |
| Theorem 2, known `π` | `theorem2_knownPropensity` | second sentence of item 3 |
| Theorem 2, variance | `theorem2_variance` | the identity of item 4 |
| Theorem 2, efficiency | `theorem2_efficient`, `theorem2_efficient_unique` | minimal variance; attained only at `c = 0` (the uniqueness is not in the paper) |
| Equations (14)-(15) | `vonMises_expansion` | item 5 |
| Inequality (18) | `vonMises_remainder_bound` | item 6 |
| not in the paper | `reg_eq_conditionalMean` | `μ_w` as defined here is `E[Y | X, W = w]` where the arm has positive probability |
| not in the paper | `regularLaw_exists` | the assumptions on `Q` are satisfiable |

## Differences from the paper

- The nuisance functions are conditional expectations given the feature, as functions on the observation space; `μ_w` is a ratio of two of them. Statements are integrals or almost-sure identities, so the choice of version does not matter.
- The feature space is arbitrary and no smoothness is assumed.
- A submodel is admitted for every bounded measurable mean-zero score. The paper asks for submodels contained in the model; that the tilted laws stay in the model for small `t` is not a formal statement here.
- "Known propensity score" means: the propensity score of `P_t` equals that of `P_θ` almost surely for all `t` near `0`.
- Uniqueness and the description of the family are up to almost-sure equality.
- The tangent-space decomposition (28)-(30) is used in the proofs in the form of conditional-expectation identities; it is not stated as a decomposition of subspaces. The explicit formula for `Var[ℓ̇⁽¹⁾]` in (31) is not formalized.
- Lean's division by zero and integral of a non-integrable function are zero. Under the hypotheses of each statement the integrands are integrable and the relevant denominators are positive almost surely; in the expansion, where no overlap is assumed for `Q`, `μ_w` is zero by convention on the null-probability part of an arm.

`SCOPE-AUDIT.md` and `formalization.yaml` list these in detail.

## How the proofs go

`PEHE/Expansion.lean` proves the exact expansion for an arbitrary finite measure by conditioning the plug-in residual on the feature. `PEHE/Tilt.lean` computes the nuisance functions of the tilted law by Bayes' formula and shows that they move by `O(t)` uniformly. `PEHE/Gradient.lean` applies the expansion with the tilted law as the truth and the nuisance functions of `Q` as plug-ins: the linear term gives `t E[ℓ̇⁽¹⁾ h]` and the remainder is `O(t²)`. `PEHE/Variance.lean` proves orthogonality of the propensity component and the variance identity. `PEHE/Unique.lean` proves the two characterizations with explicit bounded test scores. `PEHE/Extras.lean` has the remainder bound, the regression identity and the existence statement. `docs/appendix_proof_thm2.tex` is a paper-style proof along the same lines.

## Repository map

- `Challenge.lean`: definitions and the twelve statements, each ending in `sorry`.
- `Solution.lean`: the same statements, proved from the library.
- `PEHE/Defs.lean`: the definitions, identical to those in `Challenge.lean`.
- `PEHE/*.lean`: the proofs.
- `comparator.json`, `formalization.yaml`, `SCOPE-AUDIT.md`: registry metadata and audit.

## Known limitations

No human has reviewed the Lean statements. The asymptotic theory of the estimator is outside the formalization, as are higher-order influence functions and the experiments.

## Reproduction

The project pins Lean `v4.35.0-rc2` and Mathlib `v4.35.0-rc2` through `lean-toolchain`, `lakefile.toml` and `lake-manifest.json`.

```sh
python3 scripts/check-lean-sources.py
lake exe cache get
lake build
ruby scripts/validate-formalization.rb
./scripts/verify-comparator.sh
```

`verify-comparator.sh` needs Linux with `bwrap`. Local checks on 18 December 2026 are recorded in `SCOPE-AUDIT.md`, with the SHA256 of `Challenge.lean` and `Solution.lean`. A local check is not Palomar acceptance.

To submit, push the final commit and [open the submission form](https://submit.palomar-registry.org/) with its full 40-character SHA.

## Provenance and review

The Lean statements, definitions and proofs were written by an AI agent (Claude Fable 5.2, Anthropic) and checked by Lean. The proof of Theorem 2 in Appendix E of the revised manuscript was drafted by the same model at the first author's request, from a note the author supplied, and edited by the author. No human review of the Lean statements had been carried out when this snapshot was prepared; `review.status` in `formalization.yaml` is `unchecked` until the maintainer has read `Challenge.lean` against the manuscript.

## Licence

The Lean formalization and its documentation are licensed under the Apache License, Version 2.0, as stated in `LICENSE` and `formalization.yaml`. The paper is a separately licensed source.
