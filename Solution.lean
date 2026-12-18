module

public import PEHE

public section

/-!
# Proved solution

Each declaration below has the same name and statement as its counterpart in `Challenge.lean`
and is proved from the `PEHE` library. The definitions used in the statements live in
`PEHE/Defs.lean` and coincide with those of `Challenge.lean`; Comparator checks both facts.
-/

set_option linter.unusedSectionVars false

namespace PEHE

open MeasureTheory ProbabilityTheory Filter Topology

variable {𝒳 : Type u} [MeasurableSpace 𝒳]

/-! ## Statements -/

variable {Q : Measure (Obs 𝒳)} [IsProbabilityMeasure Q] {C ε B : ℝ} {That : 𝒳 → ℝ}

/-- The assumptions on the data distribution are satisfiable: on every nonempty feature space
there is a probability law with a bounded outcome whose propensity score is bounded away from
`0` and `1`. Not a statement of the paper. -/
theorem regularLaw_exists [Nonempty 𝒳] :
    ∃ Q : Measure (Obs 𝒳), IsProbabilityMeasure Q ∧ (∀ᵐ z ∂Q, |z.2.2| ≤ 1) ∧
      ∀ᵐ z ∂Q, (1 / 4 : ℝ) ≤ prop Q true z ∧ prop Q true z ≤ 1 - 1 / 4 := by
  exact exists_regular_law

/-- The outcome regression of the formalization is the regression of the paper: if
`E[Y | X, W] = μ_W(X)` for measurable functions `μ_0, μ_1` of the feature, then
`reg Q w = μ_w(X)` almost surely where the arm `w` has positive conditional probability. -/
theorem reg_eq_conditionalMean (hY : ∀ᵐ z ∂Q, |z.2.2| ≤ C) {μ : Bool → 𝒳 → ℝ}
    (hμ : ∀ w, Measurable (μ w))
    (h : Q[fun z => z.2.2 | mXW 𝒳] =ᵐ[Q] fun z => μ z.2.1 z.1) (w : Bool) :
    ∀ᵐ z ∂Q, prop Q w z ≠ 0 → reg Q w z = μ w z.1 := by
  exact reg_eq_of_condExp_outcome hY hμ h w

/-- **Exact first-order von Mises expansion, equations (14)–(15).** Let `π̃, μ̃_0, μ̃_1` be any
bounded measurable plug-in nuisance functions with `δ ≤ π̃ ≤ 1 - δ`, and `T̃ = μ̃_1 - μ̃_0`.
Then

`ℓ_θ(T̂) = E_θ[(T̂ - T̃)² - 2 (T̂ - T̃) φ_θ̃] + ‖T - T̃‖²_θ - 2 ⟨T̂ - T̃, (π̃ - π) g̃⟩_θ`,

with `g̃ = (μ_1 - μ̃_1) / π̃ + (μ_0 - μ̃_0) / (1 - π̃)`. The first term is
`ℓ_θ̃(T̂) + E_θ[ℓ̇⁽¹⁾_θ̃]`, the population version of the estimator (13); the other two are the
remainder `R₂(θ̃, θ)`. No overlap is assumed for the data distribution itself. -/
theorem vonMises_expansion {δ : ℝ} {πt : 𝒳 → ℝ} {μt : Bool → 𝒳 → ℝ}
    (hY : ∀ᵐ z ∂Q, |z.2.2| ≤ C) (hT : Measurable That) (hTb : ∀ x, |That x| ≤ B)
    (hπt : Measurable πt) (hμt : ∀ w, Measurable (μt w)) (hδ : 0 < δ)
    (hπtb : ∀ x, δ ≤ πt x ∧ πt x ≤ 1 - δ) (hμtb : ∀ w x, |μt w x| ≤ C) :
    pehe Q That
      = ∫ z, ((That z.1 - (μt true z.1 - μt false z.1)) ^ 2
            - 2 * (That z.1 - (μt true z.1 - μt false z.1))
              * phiOf (fun z => πt z.1) (fun w z => μt w z.1) z) ∂Q
        + ∫ z, (cate Q z - (μt true z.1 - μt false z.1)) ^ 2 ∂Q
        - 2 * ∫ z, (That z.1 - (μt true z.1 - μt false z.1)) * (πt z.1 - prop Q true z)
            * ((reg Q true z - μt true z.1) / πt z.1
              + (reg Q false z - μt false z.1) / (1 - πt z.1)) ∂Q := by
  exact expansion_feature hY hT hTb hπt hμt hδ hπtb hμtb

/-- **Remainder bound, inequality (18).** If `|Y|`, `|T̂|` and `|μ̃_w|` are bounded by `C` and
`ε ≤ π̃ ≤ 1 - ε`, the remainder of the expansion satisfies

`|R₂| ≤ (‖μ_1 - μ̃_1‖ + ‖μ_0 - μ̃_0‖)² + (6 C / ε) ‖π̃ - π‖ (‖μ_1 - μ̃_1‖ + ‖μ_0 - μ̃_0‖)`

in `L₂(P_θ)` norms, written here as square roots of integrals. -/
theorem vonMises_remainder_bound {πt : 𝒳 → ℝ} {μt : Bool → 𝒳 → ℝ}
    (hY : ∀ᵐ z ∂Q, |z.2.2| ≤ C) (hTb : ∀ x, |That x| ≤ C)
    (hπt : Measurable πt) (hμt : ∀ w, Measurable (μt w)) (hε : 0 < ε)
    (hπtb : ∀ x, ε ≤ πt x ∧ πt x ≤ 1 - ε) (hμtb : ∀ w x, |μt w x| ≤ C) :
    |∫ z, (cate Q z - (μt true z.1 - μt false z.1)) ^ 2 ∂Q
        - 2 * ∫ z, (That z.1 - (μt true z.1 - μt false z.1)) * (πt z.1 - prop Q true z)
            * ((reg Q true z - μt true z.1) / πt z.1
              + (reg Q false z - μt false z.1) / (1 - πt z.1)) ∂Q|
      ≤ (√(∫ z, (reg Q true z - μt true z.1) ^ 2 ∂Q)
          + √(∫ z, (reg Q false z - μt false z.1) ^ 2 ∂Q)) ^ 2
        + 6 * C / ε * √(∫ z, (πt z.1 - prop Q true z) ^ 2 ∂Q)
          * (√(∫ z, (reg Q true z - μt true z.1) ^ 2 ∂Q)
            + √(∫ z, (reg Q false z - μt false z.1) ^ 2 ∂Q)) := by
  exact remainder_bound_feature hY hTb hπt hμt hε hπtb hμtb

/-- **Theorem 2, `ℓ̇_c ∈ L₂⁰(P_θ)`.** Every member of the family is square integrable with mean
zero. -/
theorem theorem2_meanZero {c : 𝒳 → ℝ} (hc : Measurable c)
    (hc2 : Integrable (fun z : Obs 𝒳 => c z.1 ^ 2) Q)
    (hY : ∀ᵐ z ∂Q, |z.2.2| ≤ C) (hε : 0 < ε)
    (hπ : ∀ᵐ z ∂Q, ε ≤ prop Q true z ∧ prop Q true z ≤ 1 - ε)
    (hT : Measurable That) (hTb : ∀ x, |That x| ≤ B) :
    MemLp (influenceC Q That c) 2 Q ∧ ∫ z, influenceC Q That c z ∂Q = 0 := by
  exact ⟨memLp_influenceC hc hc2 hY hε hπ hT hTb, integral_influenceC hc hc2 hY hε hπ hT hTb⟩

/-- **Pathwise derivative, equations (12) and (34).** Along every submodel
`dP_t = (1 + t h) dP_θ` with a bounded mean-zero score `h`, the PEHE is differentiable at
`t = 0` and `∂/∂t ℓ_t(T̂) |_{t=0} = E_θ[ℓ̇⁽¹⁾_θ(Z; T̂) h(Z)]`. -/
theorem theorem2_gradient (hY : ∀ᵐ z ∂Q, |z.2.2| ≤ C) (hε : 0 < ε)
    (hπ : ∀ᵐ z ∂Q, ε ≤ prop Q true z ∧ prop Q true z ≤ 1 - ε)
    (hT : Measurable That) (hTb : ∀ x, |That x| ≤ B) {h : Obs 𝒳 → ℝ} (hh : IsScore Q h) :
    HasDerivAt (fun t => pehe (tilt Q h t) That) (∫ z, influence Q That z * h z ∂Q) 0 := by
  exact hasDerivAt_pehe hY hε hπ hT hTb hh

/-- **Equation (33) and Remark 1.** The submodel with score `h` leaves the propensity score
unchanged for all small `t` if and only if `E[(W - π(X)) h(Z) | X] = 0`, that is, if and only
if `h` has no propensity component. -/
theorem preservesPropensity_iff {h : Obs 𝒳 → ℝ} (hh : IsScore Q h) :
    PreservesPropensity Q h ↔
      Q[fun z => (ind true z - prop Q true z) * h z | mX 𝒳] =ᵐ[Q] 0 := by
  exact preservesPropensity_iff_condExp hh

/-- **Theorem 2, unknown propensity score.** In the nonparametric model, `ℓ̇⁽¹⁾_θ` is an
influence function of the PEHE and it is the only one, up to almost-sure equality. -/
theorem theorem2_unknownPropensity (hY : ∀ᵐ z ∂Q, |z.2.2| ≤ C) (hε : 0 < ε)
    (hπ : ∀ᵐ z ∂Q, ε ≤ prop Q true z ∧ prop Q true z ≤ 1 - ε)
    (hT : Measurable That) (hTb : ∀ x, |That x| ≤ B) {D : Obs 𝒳 → ℝ} :
    IsInfluenceFunction Q That D ↔ D =ᵐ[Q] influence Q That := by
  exact isInfluenceFunction_iff_ae_eq hY hε hπ hT hTb

/-- **Theorem 2, known propensity score.** When only submodels that leave the propensity score
unchanged are admitted, the influence functions of the PEHE are exactly the functions
`ℓ̇_{c,θ} = ℓ̇⁽¹⁾_θ + c(X) (W - π(X))` with `c` measurable and `E[c(X)²] < ∞`, up to almost-sure
equality. -/
theorem theorem2_knownPropensity (hY : ∀ᵐ z ∂Q, |z.2.2| ≤ C) (hε : 0 < ε)
    (hπ : ∀ᵐ z ∂Q, ε ≤ prop Q true z ∧ prop Q true z ≤ 1 - ε)
    (hT : Measurable That) (hTb : ∀ x, |That x| ≤ B) {D : Obs 𝒳 → ℝ} :
    IsInfluenceFunctionKnownPropensity Q That D ↔
      ∃ c : 𝒳 → ℝ, Measurable c ∧ Integrable (fun z : Obs 𝒳 => c z.1 ^ 2) Q ∧
        D =ᵐ[Q] influenceC Q That c := by
  exact isInfluenceFunctionKnownPropensity_iff hY hε hπ hT hTb

/-- **Theorem 2, variance identity.**
`Var_θ[ℓ̇_{c,θ}] = Var_θ[ℓ̇⁽¹⁾_θ] + E_θ[σ²_π(X) c²(X)]` with `σ²_π = π (1 - π)`. -/
theorem theorem2_variance {c : 𝒳 → ℝ} (hc : Measurable c)
    (hc2 : Integrable (fun z : Obs 𝒳 => c z.1 ^ 2) Q)
    (hY : ∀ᵐ z ∂Q, |z.2.2| ≤ C) (hε : 0 < ε)
    (hπ : ∀ᵐ z ∂Q, ε ≤ prop Q true z ∧ prop Q true z ≤ 1 - ε)
    (hT : Measurable That) (hTb : ∀ x, |That x| ≤ B) :
    Var[influenceC Q That c; Q] = Var[influence Q That; Q]
      + ∫ z, prop Q true z * (1 - prop Q true z) * c z.1 ^ 2 ∂Q := by
  exact variance_influenceC hc hc2 hY hε hπ hT hTb

/-- **Theorem 2, `ℓ̇⁽¹⁾_θ` has the smallest variance in the family.** -/
theorem theorem2_efficient {c : 𝒳 → ℝ} (hc : Measurable c)
    (hc2 : Integrable (fun z : Obs 𝒳 => c z.1 ^ 2) Q)
    (hY : ∀ᵐ z ∂Q, |z.2.2| ≤ C) (hε : 0 < ε)
    (hπ : ∀ᵐ z ∂Q, ε ≤ prop Q true z ∧ prop Q true z ≤ 1 - ε)
    (hT : Measurable That) (hTb : ∀ x, |That x| ≤ B) :
    Var[influence Q That; Q] ≤ Var[influenceC Q That c; Q] := by
  exact variance_influence_le hc hc2 hY hε hπ hT hTb

/-- The smallest variance is attained only at `c = 0`: a member of the family has the variance
of `ℓ̇⁽¹⁾_θ` if and only if `c(X) = 0` almost surely. The paper states the inequality; the
uniqueness is an addition. -/
theorem theorem2_efficient_unique {c : 𝒳 → ℝ} (hc : Measurable c)
    (hc2 : Integrable (fun z : Obs 𝒳 => c z.1 ^ 2) Q)
    (hY : ∀ᵐ z ∂Q, |z.2.2| ≤ C) (hε : 0 < ε)
    (hπ : ∀ᵐ z ∂Q, ε ≤ prop Q true z ∧ prop Q true z ≤ 1 - ε)
    (hT : Measurable That) (hTb : ∀ x, |That x| ≤ B) :
    Var[influenceC Q That c; Q] = Var[influence Q That; Q]
      ↔ (fun z : Obs 𝒳 => c z.1) =ᵐ[Q] 0 := by
  exact variance_influenceC_eq_iff hc hc2 hY hε hπ hT hTb

end PEHE
