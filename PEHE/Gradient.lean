module

public import PEHE.Tilt

@[expose] public section

/-!
# The derivative of the PEHE along a parametric submodel, equation (34)
-/

set_option linter.unusedSectionVars false

namespace PEHE

open MeasureTheory ProbabilityTheory Filter Topology

variable {𝒳 : Type u} [MeasurableSpace 𝒳] {Q : Measure (Obs 𝒳)} [IsProbabilityMeasure Q]
  {h : Obs 𝒳 → ℝ} {M t C ε B : ℝ} {That : 𝒳 → ℝ}

/-- The nuisance functions of `Q` are admissible plug-ins under any measure dominated by `Q`. -/
lemma plugIn_self {P : Measure (Obs 𝒳)} (hPQ : P ≪ Q) (hY : ∀ᵐ z ∂Q, |z.2.2| ≤ C) (hε : 0 < ε)
    (hπ : ∀ᵐ z ∂Q, ε ≤ prop Q true z ∧ prop Q true z ≤ 1 - ε) :
    PlugIn P (prop Q true) (reg Q) where
  e_meas := stronglyMeasurable_prop
  m_meas := fun _ => stronglyMeasurable_reg
  m_bdd := fun _ => (bddAE_reg hY).mono_ac hPQ
  overlap := ⟨ε, hε, hPQ.ae_le hπ⟩

section

variable (hY : ∀ᵐ z ∂Q, |z.2.2| ≤ C) (hε : 0 < ε)
  (hπ : ∀ᵐ z ∂Q, ε ≤ prop Q true z ∧ prop Q true z ≤ 1 - ε)
include hY hε hπ

lemma bddAE_phi : BddAE Q (phi Q) :=
  bddAE_phiOf hY (plugIn_self (P := Q) Measure.AbsolutelyContinuous.rfl hY hε hπ)

/-- `E[A(X) φ_θ(Z)] = 0`: the residual has conditional mean zero given the feature. -/
lemma integral_mul_phi {A : Obs 𝒳 → ℝ} (hA : StronglyMeasurable[mX 𝒳] A) (hAb : BddAE Q A) :
    ∫ z, A z * phi Q z ∂Q = 0 := by
  have := integral_mul_phiOf hY
    (plugIn_self (P := Q) Measure.AbsolutelyContinuous.rfl hY hε hπ) hA hAb
  rw [phi, this]
  simp

variable (hT : Measurable That) (hTb : ∀ x, |That x| ≤ B)
include hT hTb

lemma bddAE_d : BddAE Q (dT That (reg Q)) :=
  bddAE_dT hT hTb (plugIn_self (P := Q) Measure.AbsolutelyContinuous.rfl hY hε hπ)

lemma stronglyMeasurable_d : StronglyMeasurable[mX 𝒳] (dT That (reg Q)) :=
  stronglyMeasurable_dT hT (plugIn_self (P := Q) Measure.AbsolutelyContinuous.rfl hY hε hπ)

lemma bddAE_influence : BddAE Q (influence Q That) :=
  ((bddAE_d hY hε hπ hT hTb).sq.sub
    (((BddAE.const 2).mul (bddAE_d hY hε hπ hT hTb)).mul (bddAE_phi hY hε hπ))).sub
    (BddAE.const (pehe Q That))

lemma pehe_eq_integral_m :
    pehe Q That = ∫ z, (dT That (reg Q) z ^ 2 - 2 * dT That (reg Q) z * phi Q z) ∂Q := by
  have hdb := bddAE_d hY hε hπ hT hTb
  have e : (fun z => dT That (reg Q) z ^ 2 - 2 * dT That (reg Q) z * phi Q z)
      = fun z => dT That (reg Q) z ^ 2 - 2 * (dT That (reg Q) z * phi Q z) := by
    funext z; ring
  rw [e, integral_sub hdb.sq.integrable ((hdb.mul (bddAE_phi hY hε hπ)).integrable.const_mul 2),
    integral_const_mul, integral_mul_phi hY hε hπ (stronglyMeasurable_d hY hε hπ hT hTb) hdb]
  simp [pehe, dT, cate]

/-- The exact expansion of the PEHE along the submodel: a linear term plus a remainder that is
a product of nuisance differences. -/
lemma pehe_tilt_eq (hs : SmallTilt Q h M t) :
    pehe (tilt Q h t) That = pehe Q That + t * ∫ z, influence Q That z * h z ∂Q
      + (∫ z, (cate (tilt Q h t) z - cate Q z) ^ 2 ∂(tilt Q h t)
        - 2 * ∫ z, dT That (reg Q) z * (prop Q true z - prop (tilt Q h t) true z)
            * gT (tilt Q h t) (prop Q true) (reg Q) z ∂(tilt Q h t)) := by
  have := hs.isProbabilityMeasure_tilt
  have hYt : ∀ᵐ z ∂(tilt Q h t), |z.2.2| ≤ C := tilt_ac.ae_le hY
  have E : pehe (tilt Q h t) That
      = ∫ z, (dT That (reg Q) z ^ 2
          - 2 * dT That (reg Q) z * phiOf (prop Q true) (reg Q) z) ∂(tilt Q h t)
        + ∫ z, (cate (tilt Q h t) z - cate Q z) ^ 2 ∂(tilt Q h t)
        - 2 * ∫ z, dT That (reg Q) z * (prop Q true z - prop (tilt Q h t) true z)
            * gT (tilt Q h t) (prop Q true) (reg Q) z ∂(tilt Q h t) :=
    expansion (P := tilt Q h t) hYt hT hTb (plugIn_self tilt_ac hY hε hπ)
  have hdb := bddAE_d hY hε hπ hT hTb
  have hphi := bddAE_phi hY hε hπ
  have hinf := bddAE_influence hY hε hπ hT hTb
  have hm : BddAE Q (fun z => dT That (reg Q) z ^ 2 - 2 * dT That (reg Q) z * phi Q z) :=
    hdb.sq.sub (((BddAE.const 2).mul hdb).mul hphi)
  have i1 : Integrable (fun z => influence Q That z * h z) Q := (hinf.mul hs.bddAE_h).integrable
  have i2 : Integrable (fun z => pehe Q That * h z) Q :=
    ((BddAE.const (pehe Q That)).mul hs.bddAE_h).integrable
  have F : ∫ z, (dT That (reg Q) z ^ 2
        - 2 * dT That (reg Q) z * phiOf (prop Q true) (reg Q) z) ∂(tilt Q h t)
      = pehe Q That + t * ∫ z, influence Q That z * h z ∂Q := by
    rw [hs.integral_tilt]
    have e : (fun z => (1 + t * h z) * (dT That (reg Q) z ^ 2
          - 2 * dT That (reg Q) z * phiOf (prop Q true) (reg Q) z))
        = fun z => (dT That (reg Q) z ^ 2 - 2 * dT That (reg Q) z * phi Q z)
          + t * (influence Q That z * h z + pehe Q That * h z) := by
      funext z; simp only [influence, phi, dT, cate]; ring
    have i12 : Integrable (fun z => influence Q That z * h z + pehe Q That * h z) Q := i1.add i2
    rw [e, integral_add hm.integrable (i12.const_mul t), integral_const_mul,
      integral_add i1 i2, integral_const_mul, hs.mean,
      ← pehe_eq_integral_m hY hε hπ hT hTb]
    ring
  rw [E, F]
  ring

lemma abs_remainder_le (hs : SmallTilt Q h M t) :
    |∫ z, (cate (tilt Q h t) z - cate Q z) ^ 2 ∂(tilt Q h t)
        - 2 * ∫ z, dT That (reg Q) z * (prop Q true z - prop (tilt Q h t) true z)
            * gT (tilt Q h t) (prop Q true) (reg Q) z ∂(tilt Q h t)|
      ≤ ((8 * C * M) ^ 2 + 2 * ((B + 2 * C) * (4 * M) * (8 * C * M / ε))) * |t| ^ 2 := by
  have := hs.isProbabilityMeasure_tilt
  have r1 := hs.abs_reg_tilt_sub_le hY hε hπ true
  have r0 := hs.abs_reg_tilt_sub_le hY hε hπ false
  have hc : ∀ᵐ z ∂Q, ‖(cate (tilt Q h t) z - cate Q z) ^ 2‖ ≤ (8 * C * M * |t|) ^ 2 := by
    filter_upwards [r1, r0] with z a b
    rw [Real.norm_eq_abs, abs_pow]
    refine pow_le_pow_left₀ (abs_nonneg _) ?_ 2
    have e : cate (tilt Q h t) z - cate Q z
        = (reg (tilt Q h t) true z - reg Q true z) - (reg (tilt Q h t) false z - reg Q false z) := by
      simp only [cate]; ring
    rw [e]
    calc _ ≤ |reg (tilt Q h t) true z - reg Q true z| + |reg (tilt Q h t) false z - reg Q false z| :=
          abs_sub _ _
      _ ≤ 8 * C * M * |t| := by linarith
  have hd : ∀ᵐ z ∂Q, |dT That (reg Q) z| ≤ B + 2 * C := by
    filter_upwards [abs_reg_le (P := Q) (w := true) hY, abs_reg_le (P := Q) (w := false) hY]
      with z a b
    have hT' := hTb z.1
    simp only [dT]
    calc |That z.1 - (reg Q true z - reg Q false z)|
        ≤ |That z.1| + |reg Q true z - reg Q false z| := abs_sub _ _
      _ ≤ B + (|reg Q true z| + |reg Q false z|) := add_le_add hT' (abs_sub _ _)
      _ ≤ B + 2 * C := by linarith
  have hg : ∀ᵐ z ∂Q, |gT (tilt Q h t) (prop Q true) (reg Q) z| ≤ 8 * C * M * |t| / ε := by
    filter_upwards [r1, r0, hπ] with z a b c
    simp only [gT]
    have k : 0 ≤ 4 * C * M * |t| := (abs_nonneg _).trans a
    have e1 : |(reg (tilt Q h t) true z - reg Q true z) / prop Q true z|
        ≤ 4 * C * M * |t| / ε := by
      rw [abs_div, abs_of_pos (hε.trans_le c.1)]
      exact div_le_div₀ k a hε c.1
    have e0 : |(reg (tilt Q h t) false z - reg Q false z) / (1 - prop Q true z)|
        ≤ 4 * C * M * |t| / ε := by
      have hc0 : ε ≤ 1 - prop Q true z := by linarith [c.2]
      rw [abs_div, abs_of_pos (hε.trans_le hc0)]
      exact div_le_div₀ k b hε hc0
    calc _ ≤ |(reg (tilt Q h t) true z - reg Q true z) / prop Q true z|
          + |(reg (tilt Q h t) false z - reg Q false z) / (1 - prop Q true z)| := abs_add_le _ _
      _ ≤ 4 * C * M * |t| / ε + 4 * C * M * |t| / ε := add_le_add e1 e0
      _ = 8 * C * M * |t| / ε := by ring
  have hf2 : ∀ᵐ z ∂Q, ‖dT That (reg Q) z * (prop Q true z - prop (tilt Q h t) true z)
      * gT (tilt Q h t) (prop Q true) (reg Q) z‖
      ≤ (B + 2 * C) * (4 * M * |t|) * (8 * C * M * |t| / ε) := by
    filter_upwards [hd, hs.abs_prop_tilt_sub_le, hg] with z a b c
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_sub_comm]
    have hB : 0 ≤ B + 2 * C := (abs_nonneg _).trans a
    have hM' : 0 ≤ 4 * M * |t| := (abs_nonneg _).trans b
    exact mul_le_mul (mul_le_mul a b (abs_nonneg _) hB) c (abs_nonneg _) (mul_nonneg hB hM')
  have b1 : |∫ z, (cate (tilt Q h t) z - cate Q z) ^ 2 ∂(tilt Q h t)| ≤ (8 * C * M * |t|) ^ 2 := by
    have := norm_integral_le_of_norm_le_const (μ := tilt Q h t) (tilt_ac.ae_le hc)
    simpa using this
  have b2 : |∫ z, dT That (reg Q) z * (prop Q true z - prop (tilt Q h t) true z)
      * gT (tilt Q h t) (prop Q true) (reg Q) z ∂(tilt Q h t)|
      ≤ (B + 2 * C) * (4 * M * |t|) * (8 * C * M * |t| / ε) := by
    have := norm_integral_le_of_norm_le_const (μ := tilt Q h t) (tilt_ac.ae_le hf2)
    simpa using this
  calc _ ≤ |∫ z, (cate (tilt Q h t) z - cate Q z) ^ 2 ∂(tilt Q h t)|
        + |2 * ∫ z, dT That (reg Q) z * (prop Q true z - prop (tilt Q h t) true z)
            * gT (tilt Q h t) (prop Q true) (reg Q) z ∂(tilt Q h t)| := abs_sub _ _
    _ ≤ (8 * C * M * |t|) ^ 2 + 2 * ((B + 2 * C) * (4 * M * |t|) * (8 * C * M * |t| / ε)) := by
        rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        linarith
    _ = _ := by ring

end

/-- Equation (34): along every submodel `dP_t = (1 + t h) dP_θ` with a bounded mean-zero
score `h`, the PEHE is differentiable at `t = 0` with derivative `E[ℓ̇⁽¹⁾ h]`. -/
theorem hasDerivAt_pehe (hY : ∀ᵐ z ∂Q, |z.2.2| ≤ C) (hε : 0 < ε)
    (hπ : ∀ᵐ z ∂Q, ε ≤ prop Q true z ∧ prop Q true z ≤ 1 - ε)
    (hT : Measurable That) (hTb : ∀ x, |That x| ≤ B) (hh : IsScore Q h) :
    HasDerivAt (fun t => pehe (tilt Q h t) That) (∫ z, influence Q That z * h z ∂Q) 0 := by
  obtain ⟨hm, ⟨M0, hM0⟩, h0⟩ := hh
  obtain ⟨M, hMdef⟩ : ∃ M : ℝ, M = |M0| + 1 := ⟨_, rfl⟩
  have hMpos : 0 < M := by rw [hMdef]; positivity
  have hb : ∀ z, |h z| ≤ M := fun z => (hM0 z).trans (by rw [hMdef]; linarith [le_abs_self M0])
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = (8 * C * M) ^ 2 + 2 * ((B + 2 * C) * (4 * M) * (8 * C * M / ε)) :=
    ⟨_, rfl⟩
  have key : ∀ t : ℝ, |t| * M ≤ 1 / 2 →
      |pehe (tilt Q h t) That - pehe Q That - t * ∫ z, influence Q That z * h z ∂Q|
        ≤ K * |t| ^ 2 := by
    intro t ht
    have hs : SmallTilt Q h M t := ⟨hm, hb, h0, ht⟩
    rw [pehe_tilt_eq hY hε hπ hT hTb hs, hK]
    have e : ∀ a b c : ℝ, a + b + c - a - b = c := fun a b c => by ring
    rw [e]
    exact abs_remainder_le hY hε hπ hT hTb hs
  have h00 : pehe (tilt Q h 0) That = pehe Q That := by
    have k0 := key 0 (by simp)
    have k1 : |pehe (tilt Q h 0) That - pehe Q That| ≤ 0 := by simpa using k0
    exact sub_eq_zero.mp (abs_nonpos_iff.mp k1)
  rw [hasDerivAt_iff_isLittleO_nhds_zero]
  refine Asymptotics.IsBigO.trans_isLittleO (g := fun t : ℝ => t ^ 2) ?_
    (Asymptotics.isLittleO_pow_id (by norm_num))
  refine Asymptotics.IsBigO.of_bound K ?_
  have hev : ∀ᶠ t : ℝ in 𝓝 0, |t| * M ≤ 1 / 2 := by
    refine Metric.eventually_nhds_iff.mpr ⟨1 / (2 * M), by positivity, fun t ht => ?_⟩
    rw [Real.dist_eq, sub_zero] at ht
    calc |t| * M ≤ 1 / (2 * M) * M := mul_le_mul_of_nonneg_right ht.le hMpos.le
      _ = 1 / 2 := by field_simp
  filter_upwards [hev] with t ht
  simp only [zero_add, smul_eq_mul, Real.norm_eq_abs, abs_pow]
  rw [h00]
  exact key t ht

end PEHE
