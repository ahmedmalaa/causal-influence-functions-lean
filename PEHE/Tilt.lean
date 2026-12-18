module

public import PEHE.Expansion

@[expose] public section

/-!
# Parametric submodels `dP_t = (1 + t h) dP_θ` and their nuisance functions, equation (33)
-/

set_option linter.unusedSectionVars false

namespace PEHE

open MeasureTheory ProbabilityTheory Filter Topology

variable {𝒳 : Type u} [MeasurableSpace 𝒳]

/-- A score `h` bounded by `M` and a parameter `t` small enough that `1 + t h ≥ 1/2`. -/
structure SmallTilt (Q : Measure (Obs 𝒳)) (h : Obs 𝒳 → ℝ) (M t : ℝ) : Prop where
  meas : Measurable h
  bdd : ∀ z, |h z| ≤ M
  mean : ∫ z, h z ∂Q = 0
  small : |t| * M ≤ 1 / 2

/-- `E[h | X]`. -/
noncomputable def hX (Q : Measure (Obs 𝒳)) (h : Obs 𝒳 → ℝ) : Obs 𝒳 → ℝ := Q[h | mX 𝒳]

/-- `E[1{W = w} h | X]`. -/
noncomputable def aW (Q : Measure (Obs 𝒳)) (h : Obs 𝒳 → ℝ) (w : Bool) : Obs 𝒳 → ℝ :=
  Q[fun z => ind w z * h z | mX 𝒳]

/-- `E[1{W = w} Y h | X]`. -/
noncomputable def bW (Q : Measure (Obs 𝒳)) (h : Obs 𝒳 → ℝ) (w : Bool) : Obs 𝒳 → ℝ :=
  Q[fun z => ind w z * (z.2.2 * h z) | mX 𝒳]

lemma real_reg_bound {p q a b x t C M : ℝ} (hp : 0 < p) (hq : |q| ≤ C * p) (ha : |a| ≤ M * p)
    (hb : |b| ≤ C * M * p) (hx : |x| ≤ M) (ht : |t| * M ≤ 1 / 2) :
    |(q + t * b) / (1 + t * x) / ((p + t * a) / (1 + t * x)) - q / p| ≤ 4 * C * M * |t| := by
  have hM : 0 ≤ M := (abs_nonneg _).trans hx
  have hC : 0 ≤ C := by
    have : 0 ≤ C * p := (abs_nonneg _).trans hq
    by_contra hneg
    nlinarith [not_le.mp hneg]
  have h1 : 0 < 1 + t * x := by
    have : |t * x| ≤ 1 / 2 := by
      rw [abs_mul]; exact (mul_le_mul_of_nonneg_left hx (abs_nonneg t)).trans ht
    linarith [(abs_le.mp this).1]
  have hta : |t * a| ≤ p / 2 := by
    rw [abs_mul]
    calc |t| * |a| ≤ |t| * (M * p) := mul_le_mul_of_nonneg_left ha (abs_nonneg t)
      _ = (|t| * M) * p := by ring
      _ ≤ 1 / 2 * p := mul_le_mul_of_nonneg_right ht hp.le
      _ = p / 2 := by ring
  have h2 : p / 2 ≤ p + t * a := by linarith [(abs_le.mp hta).1]
  have h2' : 0 < p + t * a := by linarith
  rw [div_div_div_cancel_right₀ h1.ne']
  have e : (q + t * b) / (p + t * a) - q / p = t * (p * b - q * a) / (p * (p + t * a)) := by
    field_simp; ring
  rw [e, abs_div, abs_of_pos (mul_pos hp h2'), div_le_iff₀ (mul_pos hp h2')]
  have hnum : |t * (p * b - q * a)| ≤ |t| * (2 * C * M * p ^ 2) := by
    rw [abs_mul]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg t)
    calc |p * b - q * a| ≤ |p * b| + |q * a| := abs_sub _ _
      _ = p * |b| + |q| * |a| := by rw [abs_mul, abs_mul, abs_of_pos hp]
      _ ≤ p * (C * M * p) + (C * p) * (M * p) :=
          add_le_add (mul_le_mul_of_nonneg_left hb hp.le)
            (mul_le_mul hq ha (abs_nonneg _) (mul_nonneg hC hp.le))
      _ = 2 * C * M * p ^ 2 := by ring
  have h4 : 0 ≤ 4 * C * M * |t| :=
    mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hC) hM) (abs_nonneg t)
  calc |t * (p * b - q * a)| ≤ |t| * (2 * C * M * p ^ 2) := hnum
    _ = 4 * C * M * |t| * (p * (p / 2)) := by ring
    _ ≤ 4 * C * M * |t| * (p * (p + t * a)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h2 hp.le) h4

lemma real_prop_bound {p a x t M : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (ha : |a| ≤ M * p)
    (hx : |x| ≤ M) (ht : |t| * M ≤ 1 / 2) :
    |(p + t * a) / (1 + t * x) - p| ≤ 4 * M * |t| := by
  have hM : 0 ≤ M := (abs_nonneg _).trans hx
  have h1 : 1 / 2 ≤ 1 + t * x := by
    have : |t * x| ≤ 1 / 2 := by
      rw [abs_mul]; exact (mul_le_mul_of_nonneg_left hx (abs_nonneg t)).trans ht
    linarith [(abs_le.mp this).1]
  have h1' : 0 < 1 + t * x := by linarith
  have e : (p + t * a) / (1 + t * x) - p = t * (a - p * x) / (1 + t * x) := by
    field_simp; ring
  rw [e, abs_div, abs_of_pos h1', div_le_iff₀ h1']
  have hnum : |t * (a - p * x)| ≤ |t| * (2 * M) := by
    rw [abs_mul]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg t)
    calc |a - p * x| ≤ |a| + |p * x| := abs_sub _ _
      _ ≤ M * p + p * M :=
          add_le_add ha (by rw [abs_mul, abs_of_nonneg hp0]; exact mul_le_mul_of_nonneg_left hx hp0)
      _ ≤ 2 * M := by nlinarith
  have h4 : 0 ≤ 4 * M * |t| := mul_nonneg (mul_nonneg (by norm_num) hM) (abs_nonneg t)
  calc |t * (a - p * x)| ≤ |t| * (2 * M) := hnum
    _ = 4 * M * |t| * (1 / 2) := by ring
    _ ≤ 4 * M * |t| * (1 + t * x) := mul_le_mul_of_nonneg_left h1 h4

variable {Q : Measure (Obs 𝒳)} [IsProbabilityMeasure Q] {h : Obs 𝒳 → ℝ} {M t C ε : ℝ}

lemma condExp_add_const_mul {F G : Obs 𝒳 → ℝ} (hF : Integrable F Q) (hG : Integrable G Q)
    (t : ℝ) :
    Q[fun z => F z + t * G z | mX 𝒳] =ᵐ[Q] fun z => (Q[F | mX 𝒳]) z + t * (Q[G | mX 𝒳]) z := by
  have h1 := condExp_add hF (hG.smul t) (mX 𝒳)
  have h2 := condExp_smul (μ := Q) t G (mX 𝒳)
  have e : (fun z => F z + t * G z) = F + t • G := by funext z; simp [smul_eq_mul]
  rw [e]
  filter_upwards [h1, h2] with z a b
  rw [a, Pi.add_apply, b, Pi.smul_apply, smul_eq_mul]

lemma tilt_ac : tilt Q h t ≪ Q := withDensity_absolutelyContinuous _ _

lemma prop_ge (hπ : ∀ᵐ z ∂Q, ε ≤ prop Q true z ∧ prop Q true z ≤ 1 - ε)
    (w : Bool) : ∀ᵐ z ∂Q, ε ≤ prop Q w z := by
  filter_upwards [hπ, prop_false_eq (P := Q)] with z h1 h2
  cases w
  · rw [h2]; linarith [h1.2]
  · exact h1.1

namespace SmallTilt

variable (hs : SmallTilt Q h M t)
include hs

lemma abs_th_le (z : Obs 𝒳) : |t * h z| ≤ 1 / 2 := by
  rw [abs_mul]; exact (mul_le_mul_of_nonneg_left (hs.bdd z) (abs_nonneg t)).trans hs.small

lemma dens_ge (z : Obs 𝒳) : 1 / 2 ≤ 1 + t * h z := by linarith [(abs_le.mp (hs.abs_th_le z)).1]

lemma dens_pos (z : Obs 𝒳) : 0 < 1 + t * h z := by linarith [hs.dens_ge z]

lemma bddAE_h : BddAE Q h := BddAE.of_measurable hs.meas hs.bdd

lemma bddAE_dens : BddAE Q (fun z => 1 + t * h z) :=
  (BddAE.const 1).add ((BddAE.const t).mul hs.bddAE_h)

lemma measurable_dens : Measurable fun z => ENNReal.ofReal (1 + t * h z) :=
  (measurable_const.add (hs.meas.const_mul t)).ennreal_ofReal

lemma ac_tilt : Q ≪ tilt Q h t :=
  withDensity_absolutelyContinuous' hs.measurable_dens.aemeasurable
    (ae_of_all _ fun z => (ENNReal.ofReal_pos.mpr (hs.dens_pos z)).ne')

lemma integral_tilt (f : Obs 𝒳 → ℝ) :
    ∫ z, f z ∂(tilt Q h t) = ∫ z, (1 + t * h z) * f z ∂Q := by
  rw [tilt, integral_withDensity_eq_integral_toReal_smul hs.measurable_dens
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  simp only [smul_eq_mul]
  rw [ENNReal.toReal_ofReal (hs.dens_pos z).le]

lemma setIntegral_tilt {s : Set (Obs 𝒳)} (hsm : MeasurableSet s) (f : Obs 𝒳 → ℝ) :
    ∫ z in s, f z ∂(tilt Q h t) = ∫ z in s, (1 + t * h z) * f z ∂Q := by
  rw [tilt, setIntegral_withDensity_eq_setIntegral_toReal_smul hs.measurable_dens
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top) f hsm]
  refine setIntegral_congr_ae hsm (ae_of_all _ fun z _ => ?_)
  simp only [smul_eq_mul]
  rw [ENNReal.toReal_ofReal (hs.dens_pos z).le]

lemma isProbabilityMeasure_tilt : IsProbabilityMeasure (tilt Q h t) := by
  have hint : Integrable (fun z => 1 + t * h z) Q := hs.bddAE_dens.integrable
  have h1 : ∫ z, (1 + t * h z) ∂Q = 1 := by
    rw [integral_add (integrable_const 1) (hs.bddAE_h.integrable.const_mul t),
      integral_const_mul, hs.mean]
    simp
  constructor
  rw [tilt, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun z => (hs.dens_pos z).le), h1]
  simp

/-- Bayes' formula for conditional expectations under the tilted law. -/
lemma condExp_tilt {f : Obs 𝒳 → ℝ} (hf : BddAE Q f) :
    (tilt Q h t)[f | mX 𝒳] =ᵐ[Q] fun z =>
      (Q[fun z => (1 + t * h z) * f z | mX 𝒳]) z / (Q[fun z => 1 + t * h z | mX 𝒳]) z := by
  have := hs.isProbabilityMeasure_tilt
  have hρ := hs.bddAE_dens
  set N : Obs 𝒳 → ℝ := Q[fun z => (1 + t * h z) * f z | mX 𝒳] with hNdef
  set Dn : Obs 𝒳 → ℝ := Q[fun z => 1 + t * h z | mX 𝒳] with hDdef
  have hN : BddAE Q N := (hρ.mul hf).condExp
  have hD : ∀ᵐ z ∂Q, (1 / 2 : ℝ) ≤ Dn z := by
    have := condExp_mono (m := mX 𝒳) (integrable_const (1 / 2 : ℝ)) hρ.integrable
      (ae_of_all _ fun z => hs.dens_ge z)
    rw [condExp_const mX_le] at this
    exact this
  have hDm : AEStronglyMeasurable Dn Q :=
    (stronglyMeasurable_condExp.mono mX_le).aestronglyMeasurable
  have hg : BddAE Q (fun z => N z / Dn z) := hN.div_of_le (by norm_num) hDm hD
  have hgm : StronglyMeasurable[mX 𝒳] (fun z => N z / Dn z) :=
    (stronglyMeasurable_condExp.measurable.div stronglyMeasurable_condExp.measurable).stronglyMeasurable
  have hset : ∀ s : Set (Obs 𝒳), MeasurableSet[mX 𝒳] s →
      ∫ z in s, N z / Dn z ∂(tilt Q h t) = ∫ z in s, f z ∂(tilt Q h t) := by
    intro s hsm
    rw [hs.setIntegral_tilt (mX_le _ hsm), hs.setIntegral_tilt (mX_le _ hsm)]
    calc ∫ z in s, (1 + t * h z) * (N z / Dn z) ∂Q
        = ∫ z in s, N z / Dn z * (1 + t * h z) ∂Q := by simp only [mul_comm]
      _ = ∫ z in s, N z / Dn z * Dn z ∂Q :=
          setIntegral_mul_condExp hsm hgm (hg.mul hρ).integrable hρ.integrable
      _ = ∫ z in s, N z ∂Q :=
          setIntegral_congr_ae (mX_le _ hsm)
            (hD.mono fun z hz _ => div_mul_cancel₀ _ (by linarith))
      _ = ∫ z in s, (1 + t * h z) * f z ∂Q := setIntegral_condExp mX_le (hρ.mul hf).integrable hsm
  have key := ae_eq_condExp_of_forall_setIntegral_eq (μ := tilt Q h t) (m := mX 𝒳) mX_le
    (f := f) (g := fun z => N z / Dn z) (hf.mono_ac tilt_ac).integrable
    (fun s _ _ => (hg.mono_ac tilt_ac).integrable.integrableOn)
    (fun s hsm _ => hset s hsm) hgm.aestronglyMeasurable
  have key' : (fun z => N z / Dn z) =ᵐ[Q] (tilt Q h t)[f | mX 𝒳] := hs.ac_tilt.ae_le key
  exact key'.symm

lemma condExp_dens :
    Q[fun z => 1 + t * h z | mX 𝒳] =ᵐ[Q] fun z => 1 + t * hX Q h z := by
  have e := condExp_add_const_mul (Q := Q) (F := fun _ => (1 : ℝ)) (G := h)
    (integrable_const _) hs.bddAE_h.integrable t
  rw [condExp_const mX_le] at e
  exact e

lemma prop_tilt (w : Bool) :
    prop (tilt Q h t) w =ᵐ[Q] fun z =>
      (prop Q w z + t * aW Q h w z) / (1 + t * hX Q h z) := by
  have h1 := hs.condExp_tilt (bddAE_ind w)
  have h2 : Q[fun z => (1 + t * h z) * ind w z | mX 𝒳] =ᵐ[Q]
      fun z => prop Q w z + t * aW Q h w z := by
    have e : (fun z : Obs 𝒳 => (1 + t * h z) * ind w z)
        = fun z => ind w z + t * (ind w z * h z) := by funext z; ring
    rw [e]
    exact condExp_add_const_mul integrable_ind ((bddAE_ind w).mul hs.bddAE_h).integrable t
  filter_upwards [h1, h2, hs.condExp_dens] with z a b c
  refine a.trans ?_
  rw [b, c]

lemma jointReg_tilt (hY : ∀ᵐ z ∂Q, |z.2.2| ≤ C) (w : Bool) :
    jointReg (tilt Q h t) w =ᵐ[Q] fun z =>
      (jointReg Q w z + t * bW Q h w z) / (1 + t * hX Q h z) := by
  have h1 := hs.condExp_tilt (bddAE_indY (w := w) hY)
  have h2 : Q[fun z => (1 + t * h z) * (ind w z * z.2.2) | mX 𝒳] =ᵐ[Q]
      fun z => jointReg Q w z + t * bW Q h w z := by
    have e : (fun z : Obs 𝒳 => (1 + t * h z) * (ind w z * z.2.2))
        = fun z => ind w z * z.2.2 + t * (ind w z * (z.2.2 * h z)) := by funext z; ring
    rw [e]
    exact condExp_add_const_mul (bddAE_indY hY).integrable
      ((bddAE_ind w).mul ((bddAE_outcome hY).mul hs.bddAE_h)).integrable t
  filter_upwards [h1, h2, hs.condExp_dens] with z a b c
  refine a.trans ?_
  rw [b, c]

lemma abs_hX_le : ∀ᵐ z ∂Q, |hX Q h z| ≤ M :=
  ae_bdd_abs_condExp_of_ae_bdd_abs (ae_of_all _ hs.bdd)

lemma abs_aW_le (w : Bool) : ∀ᵐ z ∂Q, |aW Q h w z| ≤ M * prop Q w z :=
  abs_condExp_ind_mul_le hs.meas.aestronglyMeasurable (ae_of_all _ hs.bdd)

lemma abs_bW_le (hY : ∀ᵐ z ∂Q, |z.2.2| ≤ C) (w : Bool) :
    ∀ᵐ z ∂Q, |bW Q h w z| ≤ C * M * prop Q w z :=
  abs_condExp_ind_mul_le (G := fun z => z.2.2 * h z)
    (measurable_outcome.mul hs.meas).aestronglyMeasurable
    (by
      filter_upwards [hY] with z hz
      rw [abs_mul]
      exact mul_le_mul hz (hs.bdd z) (abs_nonneg _) ((abs_nonneg _).trans hz))

/-- The outcome regressions move by `O(t)` along the submodel, uniformly. -/
lemma abs_reg_tilt_sub_le (hY : ∀ᵐ z ∂Q, |z.2.2| ≤ C) (hε : 0 < ε)
    (hπ : ∀ᵐ z ∂Q, ε ≤ prop Q true z ∧ prop Q true z ≤ 1 - ε) (w : Bool) :
    ∀ᵐ z ∂Q, |reg (tilt Q h t) w z - reg Q w z| ≤ 4 * C * M * |t| := by
  filter_upwards [hs.prop_tilt w, hs.jointReg_tilt hY w, prop_ge hπ w,
    abs_jointReg_le (w := w) hY, hs.abs_aW_le w, hs.abs_bW_le hY w, hs.abs_hX_le]
    with z a b c d e f g
  simp only [reg]
  rw [a, b]
  exact real_reg_bound (hε.trans_le c) d e f g hs.small

/-- The propensity score moves by `O(t)` along the submodel, uniformly. -/
lemma abs_prop_tilt_sub_le :
    ∀ᵐ z ∂Q, |prop (tilt Q h t) true z - prop Q true z| ≤ 4 * M * |t| := by
  filter_upwards [hs.prop_tilt true, prop_nonneg (P := Q) (w := true),
    prop_le_one (P := Q) (w := true), hs.abs_aW_le true, hs.abs_hX_le] with z a b c d e
  rw [a]
  exact real_prop_bound b c d e hs.small

/-- Equation (33): `π_t - π = t E[(W - π) h | X] / (1 + t E[h | X])`. -/
lemma prop_tilt_sub :
    ∀ᵐ z ∂Q, prop (tilt Q h t) true z - prop Q true z
      = t * (Q[fun z => (ind true z - prop Q true z) * h z | mX 𝒳]) z / (1 + t * hX Q h z) := by
  have e : (fun z : Obs 𝒳 => (ind true z - prop Q true z) * h z)
      = (fun z => ind true z * h z) - (prop Q true * h) := by
    funext z; simp only [Pi.sub_apply, Pi.mul_apply]; ring
  have hπh : Integrable (prop Q true * h) Q := (bddAE_prop.mul hs.bddAE_h).integrable
  have h1 := condExp_sub ((bddAE_ind true).mul hs.bddAE_h).integrable hπh (mX 𝒳)
  have h2 := condExp_mul_of_stronglyMeasurable_left (stronglyMeasurable_prop (P := Q) (w := true))
    hπh hs.bddAE_h.integrable
  filter_upwards [hs.prop_tilt true, hs.abs_hX_le, h1, h2] with z a b c d
  have hpos : 0 < 1 + t * hX Q h z := by
    have : |t * hX Q h z| ≤ 1 / 2 := by
      rw [abs_mul]; exact (mul_le_mul_of_nonneg_left b (abs_nonneg t)).trans hs.small
    linarith [(abs_le.mp this).1]
  have hne : 1 + t * (Q[h | mX 𝒳]) z ≠ 0 := hpos.ne'
  rw [a, e, c, Pi.sub_apply, d]
  simp only [Pi.mul_apply, aW, hX]
  field_simp
  ring

end SmallTilt

end PEHE
