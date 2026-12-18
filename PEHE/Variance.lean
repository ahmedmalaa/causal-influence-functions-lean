module

public import PEHE.Gradient

@[expose] public section

/-!
# Mean zero, orthogonality and the variance identity (31) for the family `ℓ̇_c`
-/

set_option linter.unusedSectionVars false

namespace PEHE

open MeasureTheory ProbabilityTheory Filter Topology

variable {𝒳 : Type u} [MeasurableSpace 𝒳] {Q : Measure (Obs 𝒳)} [IsProbabilityMeasure Q]
  {C ε B : ℝ} {That : 𝒳 → ℝ} {c : 𝒳 → ℝ}

lemma measurable_prop {w : Bool} : Measurable (prop Q w) :=
  (stronglyMeasurable_prop.mono mX_le).measurable

lemma measurable_reg {w : Bool} : Measurable (reg Q w) :=
  (stronglyMeasurable_reg.mono mX_le).measurable

lemma measurable_cate : Measurable (cate Q) := (stronglyMeasurable_cate.mono mX_le).measurable

lemma measurable_phi : Measurable (phi Q) := by
  unfold phi phiOf
  exact (((measurable_ind true).mul (measurable_outcome.sub measurable_reg)).div measurable_prop).sub
    (((measurable_ind false).mul (measurable_outcome.sub measurable_reg)).div
      (measurable_const.sub measurable_prop))

lemma measurable_influence (hT : Measurable That) : Measurable (influence Q That) := by
  unfold influence
  exact ((((hT.comp measurable_fst).sub measurable_cate).pow_const 2).sub
    ((measurable_const.mul ((hT.comp measurable_fst).sub measurable_cate)).mul
      measurable_phi)).sub measurable_const

/-- `E[W - π(X) | X] = 0`. -/
lemma condExp_ind_sub_prop :
    Q[fun z => ind true z - prop Q true z | mX 𝒳] =ᵐ[Q] 0 := by
  have h1 := condExp_sub (integrable_ind (P := Q) (w := true))
    (bddAE_prop (P := Q) (w := true)).integrable (mX 𝒳)
  have h2 : Q[prop Q true | mX 𝒳] = prop Q true :=
    condExp_of_stronglyMeasurable mX_le stronglyMeasurable_prop bddAE_prop.integrable
  have e : (fun z : Obs 𝒳 => ind true z - prop Q true z) = ind true - prop Q true := rfl
  rw [e]
  filter_upwards [h1] with z a
  rw [a, Pi.sub_apply, h2]
  simp [prop]

/-- `E[(W - π(X))² | X] = π(X) (1 - π(X))`. -/
lemma condExp_sq_ind_sub_prop :
    Q[fun z => (ind true z - prop Q true z) ^ 2 | mX 𝒳] =ᵐ[Q]
      fun z => prop Q true z * (1 - prop Q true z) := by
  have hb : BddAE Q (fun z => 1 - 2 * prop Q true z) :=
    (BddAE.const 1).sub ((BddAE.const 2).mul bddAE_prop)
  have hm : StronglyMeasurable[mX 𝒳] (fun z => 1 - 2 * prop Q true z) :=
    stronglyMeasurable_const.sub (stronglyMeasurable_const.mul stronglyMeasurable_prop)
  have hm2 : StronglyMeasurable[mX 𝒳] (fun z => prop Q true z ^ 2) :=
    (stronglyMeasurable_prop.measurable.pow_const 2).stronglyMeasurable
  have i1 : Integrable ((fun z => 1 - 2 * prop Q true z) * ind true) Q :=
    (hb.mul (bddAE_ind true)).integrable
  have i2 : Integrable (fun z => prop Q true z ^ 2) Q := (bddAE_prop (w := true)).sq.integrable
  have e : (fun z : Obs 𝒳 => (ind true z - prop Q true z) ^ 2)
      = (fun z => 1 - 2 * prop Q true z) * ind true + fun z => prop Q true z ^ 2 := by
    funext z
    have := ind_mul_self true z
    simp only [Pi.add_apply, Pi.mul_apply]
    nlinarith
  have h1 := condExp_add i1 i2 (mX 𝒳)
  have h2 := condExp_mul_of_stronglyMeasurable_left hm i1 (integrable_ind (P := Q) (w := true))
  have h3 : Q[fun z => prop Q true z ^ 2 | mX 𝒳] = fun z => prop Q true z ^ 2 :=
    condExp_of_stronglyMeasurable mX_le hm2 i2
  rw [e]
  filter_upwards [h1, h2] with z a b
  rw [a, Pi.add_apply, b, h3]
  simp only [Pi.mul_apply, prop]
  ring

/-- `E[1{W = w} (Y - μ_w(X)) | X] = 0`. -/
lemma condExp_resid_self (hY : ∀ᵐ z ∂Q, |z.2.2| ≤ C) (w : Bool) :
    Q[fun z => ind w z * (z.2.2 - reg Q w z) | mX 𝒳] =ᵐ[Q] 0 := by
  filter_upwards [condExp_ind_resid (w := w) hY stronglyMeasurable_reg (bddAE_reg hY),
    reg_mul_prop (w := w) hY] with z a b
  rw [a, b]
  simp

section

variable (hc : Measurable c) (hc2 : Integrable (fun z : Obs 𝒳 => c z.1 ^ 2) Q)
include hc hc2

lemma memLp_c : MemLp (fun z : Obs 𝒳 => c z.1) 2 Q :=
  (memLp_two_iff_integrable_sq (hc.comp measurable_fst).aestronglyMeasurable).mpr hc2

lemma integrable_c_mul {b : Obs 𝒳 → ℝ} (hb : BddAE Q b) :
    Integrable (fun z => c z.1 * b z) Q := by
  obtain ⟨hbm, K, hK⟩ := hb
  have := ((memLp_c hc hc2).integrable one_le_two).bdd_mul hbm
    (by simpa [Real.norm_eq_abs] using hK)
  simpa [mul_comm] using this

lemma memLp_c_mul {b : Obs 𝒳 → ℝ} (hb : BddAE Q b) :
    MemLp (fun z => c z.1 * b z) 2 Q := by
  obtain ⟨hbm, K, hK⟩ := hb
  refine (memLp_c hc hc2).of_le_mul (c := K)
    ((hc.comp measurable_fst).aestronglyMeasurable.mul hbm) ?_
  filter_upwards [hK] with z hz
  rw [norm_mul, mul_comm]
  exact mul_le_mul_of_nonneg_right (by simpa [Real.norm_eq_abs] using hz) (norm_nonneg _)

/-- A term `c(X) b(X) G(Z)` with `E[G | X] = 0` integrates to zero. -/
lemma integral_c_mul_eq_zero {b G : Obs 𝒳 → ℝ} (hbm : StronglyMeasurable[mX 𝒳] b)
    (hb : BddAE Q b) (hG : BddAE Q G) (hG0 : Q[G | mX 𝒳] =ᵐ[Q] 0) :
    ∫ z, c z.1 * b z * G z ∂Q = 0 := by
  have hA : StronglyMeasurable[mX 𝒳] (fun z : Obs 𝒳 => c z.1 * b z) :=
    (stronglyMeasurable_comp_fst hc).mul hbm
  have hAG : Integrable (fun z => c z.1 * b z * G z) Q := by
    have := integrable_c_mul hc hc2 (hb.mul hG)
    simpa [mul_assoc] using this
  rw [integral_mul_condExp hA hAG hG.integrable]
  have : (fun z => c z.1 * b z * (Q[G | mX 𝒳]) z) =ᵐ[Q] fun _ => 0 := by
    filter_upwards [hG0] with z hz
    rw [hz]; simp
  rw [integral_congr_ae this]
  simp

lemma bddAE_ind_sub_prop : BddAE Q (fun z => ind true z - prop Q true z) :=
  (bddAE_ind true).sub bddAE_prop

omit hc hc2 in
lemma bddAE_ind_sub_prop' : BddAE Q (fun z => ind true z - prop Q true z) :=
  (bddAE_ind true).sub bddAE_prop

/-- `E[c(X) (W - π(X))] = 0`. -/
lemma integral_cTerm : ∫ z, c z.1 * (ind true z - prop Q true z) ∂Q = 0 := by
  have := integral_c_mul_eq_zero hc hc2 (b := fun _ => 1) stronglyMeasurable_const
    (BddAE.const 1) bddAE_ind_sub_prop' condExp_ind_sub_prop
  simpa using this

/-- `E[(c(X) (W - π(X)))²] = E[π(X) (1 - π(X)) c(X)²]`. -/
lemma integral_cTerm_sq :
    ∫ z, (c z.1 * (ind true z - prop Q true z)) ^ 2 ∂Q
      = ∫ z, prop Q true z * (1 - prop Q true z) * c z.1 ^ 2 ∂Q := by
  have hA : StronglyMeasurable[mX 𝒳] (fun z : Obs 𝒳 => c z.1 ^ 2) :=
    stronglyMeasurable_comp_fst (hc.pow_const 2)
  have hG : BddAE Q (fun z => (ind true z - prop Q true z) ^ 2) := bddAE_ind_sub_prop'.sq
  have hAG : Integrable (fun z => c z.1 ^ 2 * (ind true z - prop Q true z) ^ 2) Q := by
    obtain ⟨hGm, K, hK⟩ := hG
    have := hc2.bdd_mul hGm (by simpa [Real.norm_eq_abs] using hK)
    simpa [mul_comm] using this
  have e : (fun z => (c z.1 * (ind true z - prop Q true z)) ^ 2)
      = fun z => c z.1 ^ 2 * (ind true z - prop Q true z) ^ 2 := by funext z; ring
  rw [e, integral_mul_condExp hA hAG hG.integrable]
  refine integral_congr_ae ?_
  filter_upwards [condExp_sq_ind_sub_prop (Q := Q)] with z hz
  rw [hz]; ring

variable (hY : ∀ᵐ z ∂Q, |z.2.2| ≤ C) (hε : 0 < ε)
  (hπ : ∀ᵐ z ∂Q, ε ≤ prop Q true z ∧ prop Q true z ≤ 1 - ε)
  (hT : Measurable That) (hTb : ∀ x, |That x| ≤ B)
include hY hε hπ hT hTb

omit hc hc2 in
/-- `E[ℓ̇⁽¹⁾] = 0`. -/
lemma integral_influence : ∫ z, influence Q That z ∂Q = 0 := by
  have hm : Integrable (fun z => dT That (reg Q) z ^ 2 - 2 * dT That (reg Q) z * phi Q z) Q :=
    ((bddAE_d hY hε hπ hT hTb).sq.sub (((BddAE.const 2).mul (bddAE_d hY hε hπ hT hTb)).mul
      (bddAE_phi hY hε hπ))).integrable
  have e : influence Q That = fun z =>
      (dT That (reg Q) z ^ 2 - 2 * dT That (reg Q) z * phi Q z) - pehe Q That := rfl
  rw [e, integral_sub hm (integrable_const _), ← pehe_eq_integral_m hY hε hπ hT hTb]
  simp

/-- The propensity component is orthogonal to `ℓ̇⁽¹⁾`. -/
lemma integral_influence_mul_cTerm :
    ∫ z, influence Q That z * (c z.1 * (ind true z - prop Q true z)) ∂Q = 0 := by
  have hdm := stronglyMeasurable_d hY hε hπ hT hTb
  have hdb := bddAE_d hY hε hπ hT hTb
  have hpm : StronglyMeasurable[mX 𝒳] (prop Q true) := stronglyMeasurable_prop
  have hpb : BddAE Q (prop Q true) := bddAE_prop
  have he1 : ∀ᵐ z ∂Q, ε ≤ prop Q true z := hπ.mono fun z h => h.1
  have he0 : ∀ᵐ z ∂Q, ε ≤ 1 - prop Q true z := hπ.mono fun z h => by linarith [h.2]
  have h1m : StronglyMeasurable[mX 𝒳] (fun z => 1 - prop Q true z) :=
    stronglyMeasurable_const.sub hpm
  have h1b : BddAE Q (fun z => 1 - prop Q true z) := (BddAE.const 1).sub hpb
  -- the three coefficient functions
  have b0m : StronglyMeasurable[mX 𝒳] (fun z => dT That (reg Q) z ^ 2 - pehe Q That) :=
    (hdm.measurable.pow_const 2).stronglyMeasurable.sub stronglyMeasurable_const
  have b0b : BddAE Q (fun z => dT That (reg Q) z ^ 2 - pehe Q That) :=
    hdb.sq.sub (BddAE.const _)
  have b1m : StronglyMeasurable[mX 𝒳]
      (fun z => dT That (reg Q) z * (1 - prop Q true z) / prop Q true z) :=
    ((hdm.mul h1m).measurable.div hpm.measurable).stronglyMeasurable
  have b1b : BddAE Q (fun z => dT That (reg Q) z * (1 - prop Q true z) / prop Q true z) :=
    (hdb.mul h1b).div_of_le hε hpb.1 he1
  have b2m : StronglyMeasurable[mX 𝒳]
      (fun z => dT That (reg Q) z * prop Q true z / (1 - prop Q true z)) :=
    ((hdm.mul hpm).measurable.div h1m.measurable).stronglyMeasurable
  have b2b : BddAE Q (fun z => dT That (reg Q) z * prop Q true z / (1 - prop Q true z)) :=
    (hdb.mul hpb).div_of_le hε h1b.1 he0
  have G1 : BddAE Q (fun z => ind true z * (z.2.2 - reg Q true z)) :=
    (bddAE_ind true).mul ((bddAE_outcome hY).sub (bddAE_reg hY))
  have G0 : BddAE Q (fun z => ind false z * (z.2.2 - reg Q false z)) :=
    (bddAE_ind false).mul ((bddAE_outcome hY).sub (bddAE_reg hY))
  have z0 := integral_c_mul_eq_zero hc hc2 b0m b0b bddAE_ind_sub_prop' condExp_ind_sub_prop
  have z1 := integral_c_mul_eq_zero hc hc2 b1m b1b G1 (condExp_resid_self hY true)
  have z2 := integral_c_mul_eq_zero hc hc2 b2m b2b G0 (condExp_resid_self hY false)
  have i0 : Integrable (fun z => c z.1 * (dT That (reg Q) z ^ 2 - pehe Q That)
      * (ind true z - prop Q true z)) Q := by
    simpa [mul_assoc] using integrable_c_mul hc hc2 (b0b.mul bddAE_ind_sub_prop')
  have i1 : Integrable (fun z => c z.1 * (dT That (reg Q) z * (1 - prop Q true z) / prop Q true z)
      * (ind true z * (z.2.2 - reg Q true z))) Q := by
    simpa [mul_assoc] using integrable_c_mul hc hc2 (b1b.mul G1)
  have i2 : Integrable (fun z => c z.1 * (dT That (reg Q) z * prop Q true z / (1 - prop Q true z))
      * (ind false z * (z.2.2 - reg Q false z))) Q := by
    simpa [mul_assoc] using integrable_c_mul hc hc2 (b2b.mul G0)
  have e : (fun z => influence Q That z * (c z.1 * (ind true z - prop Q true z)))
      = fun z => c z.1 * (dT That (reg Q) z ^ 2 - pehe Q That) * (ind true z - prop Q true z)
        - 2 * (c z.1 * (dT That (reg Q) z * (1 - prop Q true z) / prop Q true z)
            * (ind true z * (z.2.2 - reg Q true z)))
        - 2 * (c z.1 * (dT That (reg Q) z * prop Q true z / (1 - prop Q true z))
            * (ind false z * (z.2.2 - reg Q false z))) := by
    funext z
    simp only [influence, phi, phiOf, dT, cate, ind]
    cases z.2.1 <;> simp <;> ring
  rw [e, integral_sub (integrable_sub' i0 (i1.const_mul 2)) (i2.const_mul 2),
    integral_sub i0 (i1.const_mul 2),
    integral_const_mul, integral_const_mul, z0, z1, z2]
  simp

/-- Mean zero for the whole family. -/
lemma integral_influenceC : ∫ z, influenceC Q That c z ∂Q = 0 := by
  have e : influenceC Q That c = fun z =>
      influence Q That z + c z.1 * (ind true z - prop Q true z) := rfl
  rw [e, integral_add (bddAE_influence hY hε hπ hT hTb).integrable
    (integrable_c_mul hc hc2 bddAE_ind_sub_prop'), integral_influence hY hε hπ hT hTb,
    integral_cTerm hc hc2]
  simp

lemma memLp_influenceC : MemLp (influenceC Q That c) 2 Q :=
  ((bddAE_influence hY hε hπ hT hTb).memLp 2).add (memLp_c_mul hc hc2 bddAE_ind_sub_prop')

/-- The variance identity of Theorem 2. -/
lemma variance_influenceC :
    Var[influenceC Q That c; Q] = Var[influence Q That; Q]
      + ∫ z, prop Q true z * (1 - prop Q true z) * c z.1 ^ 2 ∂Q := by
  have hinf := bddAE_influence hY hε hπ hT hTb
  rw [variance_of_integral_eq_zero (memLp_influenceC hc hc2 hY hε hπ hT hTb).aemeasurable
      (integral_influenceC hc hc2 hY hε hπ hT hTb),
    variance_of_integral_eq_zero hinf.1.aemeasurable (integral_influence hY hε hπ hT hTb),
    ← integral_cTerm_sq hc hc2]
  have j1 : Integrable (fun z => influence Q That z ^ 2) Q := hinf.sq.integrable
  have j2 : Integrable (fun z => influence Q That z * (c z.1 * (ind true z - prop Q true z))) Q := by
    have := integrable_c_mul hc hc2 (hinf.mul bddAE_ind_sub_prop')
    refine this.congr (ae_of_all _ fun z => ?_)
    ring
  have j3 : Integrable (fun z => (c z.1 * (ind true z - prop Q true z)) ^ 2) Q :=
    (memLp_c_mul hc hc2 bddAE_ind_sub_prop').integrable_sq
  have e : (fun z => influenceC Q That c z ^ 2)
      = fun z => influence Q That z ^ 2
        + 2 * (influence Q That z * (c z.1 * (ind true z - prop Q true z)))
        + (c z.1 * (ind true z - prop Q true z)) ^ 2 := by
    funext z; simp only [influenceC]; ring
  rw [e, integral_add (integrable_add' j1 (j2.const_mul 2)) j3, integral_add j1 (j2.const_mul 2),
    integral_const_mul, integral_influence_mul_cTerm hc hc2 hY hε hπ hT hTb]
  simp

end

end PEHE
