module

public import PEHE.Basic

@[expose] public section

/-!
# The exact first-order von Mises expansion of the PEHE, equations (14)–(15)
-/

set_option linter.unusedSectionVars false

namespace PEHE

open MeasureTheory ProbabilityTheory Filter Topology

variable {𝒳 : Type u} [MeasurableSpace 𝒳]

/-- Plug-in nuisance functions: a propensity `e` and outcome regressions `m`, functions of the
feature, with `m` bounded and `e` bounded away from `0` and `1`, almost surely under `P`. -/
structure PlugIn (P : Measure (Obs 𝒳)) (e : Obs 𝒳 → ℝ) (m : Bool → Obs 𝒳 → ℝ) : Prop where
  e_meas : StronglyMeasurable[mX 𝒳] e
  m_meas : ∀ w, StronglyMeasurable[mX 𝒳] (m w)
  m_bdd : ∀ w, BddAE P (m w)
  overlap : ∃ δ : ℝ, 0 < δ ∧ ∀ᵐ z ∂P, δ ≤ e z ∧ e z ≤ 1 - δ

/-- `T̂(X) - T̃(X)` for the plug-in CATE `T̃ = m_1 - m_0`. -/
noncomputable def dT (That : 𝒳 → ℝ) (m : Bool → Obs 𝒳 → ℝ) (z : Obs 𝒳) : ℝ :=
  That z.1 - (m true z - m false z)

/-- `g̃ = (μ_1 - m_1) / e + (μ_0 - m_0) / (1 - e)` of equation (15). -/
noncomputable def gT (P : Measure (Obs 𝒳)) (e : Obs 𝒳 → ℝ) (m : Bool → Obs 𝒳 → ℝ)
    (z : Obs 𝒳) : ℝ :=
  (reg P true z - m true z) / e z + (reg P false z - m false z) / (1 - e z)

variable {P : Measure (Obs 𝒳)} [IsFiniteMeasure P] {C B : ℝ} {That : 𝒳 → ℝ}
  {e : Obs 𝒳 → ℝ} {m : Bool → Obs 𝒳 → ℝ}

lemma PlugIn.e_aesm (hp : PlugIn P e m) : AEStronglyMeasurable e P :=
  (hp.e_meas.mono mX_le).aestronglyMeasurable

lemma PlugIn.one_sub_e_aesm (hp : PlugIn P e m) : AEStronglyMeasurable (fun z => 1 - e z) P :=
  aestronglyMeasurable_const.sub hp.e_aesm

lemma bddAE_That (hT : Measurable That) (hTb : ∀ x, |That x| ≤ B) :
    BddAE P fun z : Obs 𝒳 => That z.1 :=
  BddAE.of_measurable (hT.comp measurable_fst) fun z => hTb z.1

lemma stronglyMeasurable_dT (hT : Measurable That) (hp : PlugIn P e m) :
    StronglyMeasurable[mX 𝒳] (dT That m) :=
  (stronglyMeasurable_comp_fst hT).sub ((hp.m_meas true).sub (hp.m_meas false))

lemma bddAE_dT (hT : Measurable That) (hTb : ∀ x, |That x| ≤ B) (hp : PlugIn P e m) :
    BddAE P (dT That m) :=
  (bddAE_That hT hTb).sub ((hp.m_bdd true).sub (hp.m_bdd false))

lemma bddAE_phiOf (hY : ∀ᵐ z ∂P, |z.2.2| ≤ C) (hp : PlugIn P e m) : BddAE P (phiOf e m) := by
  obtain ⟨δ, hδ, hov⟩ := hp.overlap
  exact (((bddAE_ind true).mul ((bddAE_outcome hY).sub (hp.m_bdd true))).div_of_le hδ hp.e_aesm
      (hov.mono fun z h => h.1)).sub
    (((bddAE_ind false).mul ((bddAE_outcome hY).sub (hp.m_bdd false))).div_of_le hδ
      hp.one_sub_e_aesm (hov.mono fun z h => by linarith [h.2]))

lemma bddAE_gT (hY : ∀ᵐ z ∂P, |z.2.2| ≤ C) (hp : PlugIn P e m) : BddAE P (gT P e m) := by
  obtain ⟨δ, hδ, hov⟩ := hp.overlap
  exact (((bddAE_reg hY).sub (hp.m_bdd true)).div_of_le hδ hp.e_aesm
      (hov.mono fun z h => h.1)).add
    (((bddAE_reg hY).sub (hp.m_bdd false)).div_of_le hδ
      hp.one_sub_e_aesm (hov.mono fun z h => by linarith [h.2]))

/-- Conditioning the plug-in residual on the feature. -/
lemma integral_mul_phiOf (hY : ∀ᵐ z ∂P, |z.2.2| ≤ C) (hp : PlugIn P e m) {A : Obs 𝒳 → ℝ}
    (hA : StronglyMeasurable[mX 𝒳] A) (hAb : BddAE P A) :
    ∫ z, A z * phiOf e m z ∂P
      = ∫ z, A z * (prop P true z * (reg P true z - m true z) / e z
          - prop P false z * (reg P false z - m false z) / (1 - e z)) ∂P := by
  obtain ⟨δ, hδ, hov⟩ := hp.overlap
  have he1 : ∀ᵐ z ∂P, δ ≤ e z := hov.mono fun z h => h.1
  have he0 : ∀ᵐ z ∂P, δ ≤ 1 - e z := hov.mono fun z h => by linarith [h.2]
  have hA1 : StronglyMeasurable[mX 𝒳] (fun z => A z / e z) :=
    (hA.measurable.div hp.e_meas.measurable).stronglyMeasurable
  have hA0 : StronglyMeasurable[mX 𝒳] (fun z => A z / (1 - e z)) :=
    (hA.measurable.div (measurable_const.sub hp.e_meas.measurable)).stronglyMeasurable
  have hA1b : BddAE P (fun z => A z / e z) := hAb.div_of_le hδ hp.e_aesm he1
  have hA0b : BddAE P (fun z => A z / (1 - e z)) := hAb.div_of_le hδ hp.one_sub_e_aesm he0
  have key : ∀ (w : Bool) (A' : Obs 𝒳 → ℝ), StronglyMeasurable[mX 𝒳] A' → BddAE P A' →
      ∫ z, A' z * (ind w z * (z.2.2 - m w z)) ∂P
        = ∫ z, A' z * (prop P w z * (reg P w z - m w z)) ∂P := by
    intro w A' h1 h2
    rw [integral_mul_ind_resid hY h1 h2 (hp.m_meas w) (hp.m_bdd w)]
    refine integral_congr_ae ?_
    filter_upwards [reg_mul_prop (w := w) hY] with z hz
    rw [← hz]; ring
  have i1 : Integrable (fun z => A z / e z * (ind true z * (z.2.2 - m true z))) P :=
    (hA1b.mul ((bddAE_ind true).mul ((bddAE_outcome hY).sub (hp.m_bdd true)))).integrable
  have i0 : Integrable (fun z => A z / (1 - e z) * (ind false z * (z.2.2 - m false z))) P :=
    (hA0b.mul ((bddAE_ind false).mul ((bddAE_outcome hY).sub (hp.m_bdd false)))).integrable
  have j1 : Integrable (fun z => A z / e z * (prop P true z * (reg P true z - m true z))) P :=
    (hA1b.mul (bddAE_prop.mul ((bddAE_reg hY).sub (hp.m_bdd true)))).integrable
  have j0 : Integrable
      (fun z => A z / (1 - e z) * (prop P false z * (reg P false z - m false z))) P :=
    (hA0b.mul (bddAE_prop.mul ((bddAE_reg hY).sub (hp.m_bdd false)))).integrable
  calc ∫ z, A z * phiOf e m z ∂P
      = ∫ z, (A z / e z * (ind true z * (z.2.2 - m true z))
          - A z / (1 - e z) * (ind false z * (z.2.2 - m false z))) ∂P := by
        refine integral_congr_ae (ae_of_all _ fun z => ?_)
        simp only [phiOf]; ring
    _ = ∫ z, A z / e z * (ind true z * (z.2.2 - m true z)) ∂P
          - ∫ z, A z / (1 - e z) * (ind false z * (z.2.2 - m false z)) ∂P := integral_sub i1 i0
    _ = ∫ z, A z / e z * (prop P true z * (reg P true z - m true z)) ∂P
          - ∫ z, A z / (1 - e z) * (prop P false z * (reg P false z - m false z)) ∂P := by
        rw [key true _ hA1 hA1b, key false _ hA0 hA0b]
    _ = ∫ z, (A z / e z * (prop P true z * (reg P true z - m true z))
          - A z / (1 - e z) * (prop P false z * (reg P false z - m false z))) ∂P :=
        (integral_sub j1 j0).symm
    _ = _ := by
        refine integral_congr_ae (ae_of_all _ fun z => ?_)
        ring

lemma integral_four {f1 f2 f3 f4 : Obs 𝒳 → ℝ} (h1 : Integrable f1 P) (h2 : Integrable f2 P)
    (h3 : Integrable f3 P) (h4 : Integrable f4 P) :
    ∫ z, (f1 z - 2 * f2 z + f3 z - 2 * f4 z) ∂P
      = ∫ z, f1 z ∂P - 2 * ∫ z, f2 z ∂P + ∫ z, f3 z ∂P - 2 * ∫ z, f4 z ∂P := by
  have a : Integrable (fun z => f1 z - 2 * f2 z) P := h1.sub (h2.const_mul 2)
  have b : Integrable (fun z => f1 z - 2 * f2 z + f3 z) P := a.add h3
  rw [integral_sub b (h4.const_mul 2), integral_add a h3, integral_sub h1 (h2.const_mul 2),
    integral_const_mul, integral_const_mul]

/-- The exact first-order expansion (14)–(15), for a finite measure `P` and plug-in nuisance
functions given as functions of the observation that depend on the feature only. -/
theorem expansion (hY : ∀ᵐ z ∂P, |z.2.2| ≤ C) (hT : Measurable That) (hTb : ∀ x, |That x| ≤ B)
    (hp : PlugIn P e m) :
    pehe P That
      = ∫ z, (dT That m z ^ 2 - 2 * dT That m z * phiOf e m z) ∂P
        + ∫ z, (cate P z - (m true z - m false z)) ^ 2 ∂P
        - 2 * ∫ z, dT That m z * (e z - prop P true z) * gT P e m z ∂P := by
  obtain ⟨δ, hδ, hov⟩ := hp.overlap
  have hdm := stronglyMeasurable_dT hT hp
  have hdb := bddAE_dT (P := P) hT hTb hp
  have hphi := bddAE_phiOf hY hp
  have he : BddAE P e := BddAE.of_bound hp.e_aesm (C := 1)
    (hov.mono fun z h => abs_le.mpr ⟨by linarith [h.1], by linarith [h.2]⟩)
  have I1 : Integrable (fun z => dT That m z ^ 2) P := hdb.sq.integrable
  have I2 : Integrable (fun z => dT That m z * phiOf e m z) P := (hdb.mul hphi).integrable
  have J2 : Integrable (fun z => dT That m z * (prop P true z * (reg P true z - m true z) / e z
      - prop P false z * (reg P false z - m false z) / (1 - e z))) P :=
    (hdb.mul (((bddAE_prop.mul ((bddAE_reg hY).sub (hp.m_bdd true))).div_of_le hδ hp.e_aesm
      (hov.mono fun z h => h.1)).sub
      ((bddAE_prop.mul ((bddAE_reg hY).sub (hp.m_bdd false))).div_of_le hδ hp.one_sub_e_aesm
        (hov.mono fun z h => by linarith [h.2])))).integrable
  have J3 : Integrable (fun z => (cate P z - (m true z - m false z)) ^ 2) P :=
    ((bddAE_cate hY).sub ((hp.m_bdd true).sub (hp.m_bdd false))).sq.integrable
  have J4 : Integrable (fun z => dT That m z * (e z - prop P true z) * gT P e m z) P :=
    ((hdb.mul (he.sub bddAE_prop)).mul (bddAE_gT hY hp)).integrable
  have s1 : ∫ z, (dT That m z ^ 2 - 2 * dT That m z * phiOf e m z) ∂P
      = ∫ z, dT That m z ^ 2 ∂P
        - 2 * ∫ z, dT That m z * (prop P true z * (reg P true z - m true z) / e z
          - prop P false z * (reg P false z - m false z) / (1 - e z)) ∂P := by
    have : (fun z => dT That m z ^ 2 - 2 * dT That m z * phiOf e m z)
        = fun z => dT That m z ^ 2 - 2 * (dT That m z * phiOf e m z) := by funext z; ring
    rw [this, integral_sub I1 (I2.const_mul 2), integral_const_mul,
      integral_mul_phiOf hY hp hdm hdb]
  rw [s1, ← integral_four I1 J2 J3 J4, pehe]
  refine integral_congr_ae ?_
  filter_upwards [prop_false_eq (P := P), hov] with z hz ho
  have h1 : e z ≠ 0 := by linarith [ho.1]
  have h2 : 1 - e z ≠ 0 := by linarith [ho.2]
  simp only [dT, gT, cate]
  rw [hz]
  field_simp
  ring

end PEHE
