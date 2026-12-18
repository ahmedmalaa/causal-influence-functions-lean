module

public import PEHE.Unique

@[expose] public section

/-!
# Efficiency within the family, the remainder bound (18), and the regression identity
-/

set_option linter.unusedSectionVars false

namespace PEHE

open MeasureTheory ProbabilityTheory Filter Topology

variable {𝒳 : Type u} [MeasurableSpace 𝒳]

section efficiency

variable {Q : Measure (Obs 𝒳)} [IsProbabilityMeasure Q] {C ε B : ℝ} {That : 𝒳 → ℝ} {c : 𝒳 → ℝ}
  (hc : Measurable c) (hc2 : Integrable (fun z : Obs 𝒳 => c z.1 ^ 2) Q)
  (hY : ∀ᵐ z ∂Q, |z.2.2| ≤ C) (hε : 0 < ε)
  (hπ : ∀ᵐ z ∂Q, ε ≤ prop Q true z ∧ prop Q true z ≤ 1 - ε)
  (hT : Measurable That) (hTb : ∀ x, |That x| ≤ B)
include hc hc2 hY hε hπ hT hTb

lemma integrable_sigma_c : Integrable (fun z => prop Q true z * (1 - prop Q true z) * c z.1 ^ 2) Q := by
  have hb : BddAE Q (fun z => prop Q true z * (1 - prop Q true z)) :=
    bddAE_prop.mul ((BddAE.const 1).sub bddAE_prop)
  obtain ⟨hbm, K, hK⟩ := hb
  exact hc2.bdd_mul hbm (by simpa [Real.norm_eq_abs] using hK)

/-- `ℓ̇⁽¹⁾` has the smallest variance in the family. -/
theorem variance_influence_le : Var[influence Q That; Q] ≤ Var[influenceC Q That c; Q] := by
  rw [variance_influenceC hc hc2 hY hε hπ hT hTb]
  have : 0 ≤ ∫ z, prop Q true z * (1 - prop Q true z) * c z.1 ^ 2 ∂Q :=
    integral_nonneg_of_ae (by
      filter_upwards [hπ] with z hz
      exact mul_nonneg (mul_nonneg (by linarith [hz.1]) (by linarith [hz.2])) (sq_nonneg _))
  linarith

/-- The variance is attained only at `c = 0`. -/
theorem variance_influenceC_eq_iff :
    Var[influenceC Q That c; Q] = Var[influence Q That; Q] ↔ (fun z : Obs 𝒳 => c z.1) =ᵐ[Q] 0 := by
  rw [variance_influenceC hc hc2 hY hε hπ hT hTb]
  have hnn : 0 ≤ᵐ[Q] fun z => prop Q true z * (1 - prop Q true z) * c z.1 ^ 2 := by
    filter_upwards [hπ] with z hz
    exact mul_nonneg (mul_nonneg (by linarith [hz.1]) (by linarith [hz.2])) (sq_nonneg _)
  have key := integral_eq_zero_iff_of_nonneg_ae hnn
    (integrable_sigma_c hc hc2 hY hε hπ hT hTb)
  constructor
  · intro h
    have h0 : ∫ z, prop Q true z * (1 - prop Q true z) * c z.1 ^ 2 ∂Q = 0 := by linarith
    filter_upwards [key.mp h0, hπ] with z hz hp
    simp only [Pi.zero_apply] at hz ⊢
    have hpos : 0 < prop Q true z * (1 - prop Q true z) :=
      mul_pos (by linarith [hp.1]) (by linarith [hp.2])
    rcases mul_eq_zero.mp hz with h1 | h1
    · exact absurd h1 hpos.ne'
    · exact pow_eq_zero_iff (by norm_num) |>.mp h1
  · intro h
    have h0 : ∫ z, prop Q true z * (1 - prop Q true z) * c z.1 ^ 2 ∂Q = 0 :=
      key.mpr (by
        filter_upwards [h] with z hz
        simp only [Pi.zero_apply] at hz ⊢
        rw [hz]; simp)
    linarith

end efficiency

section cauchy

variable {P : Measure (Obs 𝒳)} [IsFiniteMeasure P] {f g : Obs 𝒳 → ℝ}

lemma integral_sq_nonneg (f : Obs 𝒳 → ℝ) : 0 ≤ ∫ z, f z ^ 2 ∂P :=
  integral_nonneg fun z => sq_nonneg (f z)

/-- Cauchy–Schwarz for bounded functions. -/
lemma abs_integral_mul_le_sqrt (hf : BddAE P f) (hg : BddAE P g) :
    |∫ z, f z * g z ∂P| ≤ √(∫ z, f z ^ 2 ∂P) * √(∫ z, g z ^ 2 ∂P) := by
  have hA := integral_sq_nonneg (P := P) f
  have key : ∀ s : ℝ, 0 ≤ (∫ z, f z ^ 2 ∂P) * (s * s) + (2 * ∫ z, f z * g z ∂P) * s
      + ∫ z, g z ^ 2 ∂P := by
    intro s
    have h1 : 0 ≤ ∫ z, (s * f z + g z) ^ 2 ∂P := integral_nonneg fun z => sq_nonneg _
    have e : (fun z => (s * f z + g z) ^ 2)
        = fun z => s * s * f z ^ 2 + 2 * s * (f z * g z) + g z ^ 2 := by funext z; ring
    rw [e, integral_add (integrable_add' (hf.sq.integrable.const_mul _)
        ((hf.mul hg).integrable.const_mul _)) hg.sq.integrable,
      integral_add (hf.sq.integrable.const_mul _) ((hf.mul hg).integrable.const_mul _),
      integral_const_mul, integral_const_mul] at h1
    linarith
  have hd := discrim_le_zero key
  rw [discrim] at hd
  rw [← Real.sqrt_mul hA]
  refine Real.abs_le_sqrt ?_
  nlinarith

lemma integral_add_sq_le (hf : BddAE P f) (hg : BddAE P g) :
    ∫ z, (f z + g z) ^ 2 ∂P ≤ (√(∫ z, f z ^ 2 ∂P) + √(∫ z, g z ^ 2 ∂P)) ^ 2 := by
  have hA := integral_sq_nonneg (P := P) f
  have hB := integral_sq_nonneg (P := P) g
  have e : (fun z => (f z + g z) ^ 2)
      = fun z => f z ^ 2 + 2 * (f z * g z) + g z ^ 2 := by funext z; ring
  rw [e, integral_add (integrable_add' hf.sq.integrable ((hf.mul hg).integrable.const_mul _))
      hg.sq.integrable,
    integral_add hf.sq.integrable ((hf.mul hg).integrable.const_mul _), integral_const_mul]
  have cs := abs_integral_mul_le_sqrt hf hg
  have h1 := (abs_le.mp cs).2
  nlinarith [Real.sq_sqrt hA, Real.sq_sqrt hB]

end cauchy

section remainder

variable {P : Measure (Obs 𝒳)} [IsFiniteMeasure P] {C ε : ℝ} {That : 𝒳 → ℝ}
  {e : Obs 𝒳 → ℝ} {m : Bool → Obs 𝒳 → ℝ}

/-- Inequality (18): the remainder of the expansion is bounded by products of `L₂` errors of
the plug-in nuisance functions. -/
theorem abs_remainder_le_of_plugIn (hY : ∀ᵐ z ∂P, |z.2.2| ≤ C)
    (hTb : ∀ x, |That x| ≤ C) (hp : PlugIn P e m) (hmC : ∀ w, ∀ᵐ z ∂P, |m w z| ≤ C)
    (hε : 0 < ε) (he : ∀ᵐ z ∂P, ε ≤ e z ∧ e z ≤ 1 - ε) :
    |∫ z, (cate P z - (m true z - m false z)) ^ 2 ∂P
        - 2 * ∫ z, dT That m z * (e z - prop P true z) * gT P e m z ∂P|
      ≤ (√(∫ z, (reg P true z - m true z) ^ 2 ∂P) + √(∫ z, (reg P false z - m false z) ^ 2 ∂P)) ^ 2
        + 6 * C / ε * √(∫ z, (e z - prop P true z) ^ 2 ∂P)
          * (√(∫ z, (reg P true z - m true z) ^ 2 ∂P)
            + √(∫ z, (reg P false z - m false z) ^ 2 ∂P)) := by
  have ha : BddAE P (fun z => reg P true z - m true z) := (bddAE_reg hY).sub (hp.m_bdd true)
  have hb : BddAE P (fun z => reg P false z - m false z) := (bddAE_reg hY).sub (hp.m_bdd false)
  have heb : BddAE P e := BddAE.of_bound hp.e_aesm (C := 1)
    (he.mono fun z h => abs_le.mpr ⟨by linarith [h.1], by linarith [h.2]⟩)
  have hF : BddAE P (fun z => e z - prop P true z) := heb.sub bddAE_prop
  have habs : ∀ {f : Obs 𝒳 → ℝ}, BddAE P f → BddAE P (fun z => |f z|) := fun {f} hf => by
    obtain ⟨hfm, K, hK⟩ := hf
    exact ⟨(continuous_abs.measurable.comp_aemeasurable hfm.aemeasurable).aestronglyMeasurable, K,
      by simpa using hK⟩
  obtain ⟨N1, hN1⟩ : ∃ N1 : ℝ, N1 = √(∫ z, (reg P true z - m true z) ^ 2 ∂P) := ⟨_, rfl⟩
  obtain ⟨N0, hN0⟩ : ∃ N0 : ℝ, N0 = √(∫ z, (reg P false z - m false z) ^ 2 ∂P) := ⟨_, rfl⟩
  obtain ⟨Nπ, hNπ⟩ : ∃ Nπ : ℝ, Nπ = √(∫ z, (e z - prop P true z) ^ 2 ∂P) := ⟨_, rfl⟩
  have hN1' : 0 ≤ N1 := by rw [hN1]; exact Real.sqrt_nonneg _
  have hN0' : 0 ≤ N0 := by rw [hN0]; exact Real.sqrt_nonneg _
  have hNπ' : 0 ≤ Nπ := by rw [hNπ]; exact Real.sqrt_nonneg _
  rw [← hN1, ← hN0, ← hNπ]
  have hC : 0 ≤ᵐ[P] fun _ : Obs 𝒳 => C := hY.mono fun z hz => (abs_nonneg _).trans hz
  -- (i) the squared CATE error
  have h_i : ∫ z, (cate P z - (m true z - m false z)) ^ 2 ∂P ≤ (N1 + N0) ^ 2 := by
    have := integral_add_sq_le ha hb.neg
    have e1 : (fun z => (cate P z - (m true z - m false z)) ^ 2)
        = fun z => (reg P true z - m true z + -(reg P false z - m false z)) ^ 2 := by
      funext z; simp only [cate]; ring
    have e2 : (fun z => (-(reg P false z - m false z)) ^ 2)
        = fun z => (reg P false z - m false z) ^ 2 := by funext z; ring
    rw [e1]
    rw [e2, ← hN1, ← hN0] at this
    exact this
  have h_i0 : 0 ≤ ∫ z, (cate P z - (m true z - m false z)) ^ 2 ∂P :=
    integral_nonneg fun z => sq_nonneg _
  -- (ii) the cross term
  have hG : BddAE P (fun z => |reg P true z - m true z| + |reg P false z - m false z|) :=
    (habs ha).add (habs hb)
  have hFa := habs hF
  have hG2 : √(∫ z, (|reg P true z - m true z| + |reg P false z - m false z|) ^ 2 ∂P)
      ≤ N1 + N0 := by
    have := integral_add_sq_le (habs ha) (habs hb)
    simp only [sq_abs] at this
    rw [← hN1, ← hN0] at this
    calc _ ≤ √((N1 + N0) ^ 2) := Real.sqrt_le_sqrt this
      _ = N1 + N0 := Real.sqrt_sq (add_nonneg hN1' hN0')
  have hFG : ∫ z, |e z - prop P true z|
      * (|reg P true z - m true z| + |reg P false z - m false z|) ∂P ≤ Nπ * (N1 + N0) := by
    have cs := abs_integral_mul_le_sqrt hFa hG
    simp only [sq_abs] at cs
    rw [← hNπ] at cs
    calc _ ≤ |∫ z, |e z - prop P true z|
          * (|reg P true z - m true z| + |reg P false z - m false z|) ∂P| := le_abs_self _
      _ ≤ Nπ * √(∫ z, (|reg P true z - m true z| + |reg P false z - m false z|) ^ 2 ∂P) := cs
      _ ≤ Nπ * (N1 + N0) := mul_le_mul_of_nonneg_left hG2 hNπ'
  have hpt : ∀ᵐ z ∂P, ‖dT That m z * (e z - prop P true z) * gT P e m z‖
      ≤ 3 * C / ε * (|e z - prop P true z|
        * (|reg P true z - m true z| + |reg P false z - m false z|)) := by
    filter_upwards [hmC true, hmC false, he, hC] with z m1 m0 hez hCz
    have hd : |dT That m z| ≤ 3 * C := by
      simp only [dT]
      calc |That z.1 - (m true z - m false z)| ≤ |That z.1| + |m true z - m false z| := abs_sub _ _
        _ ≤ C + (|m true z| + |m false z|) := add_le_add (hTb z.1) (abs_sub _ _)
        _ ≤ 3 * C := by linarith
    have he1 : 0 < e z := hε.trans_le hez.1
    have he0 : 0 < 1 - e z := by linarith [hez.2]
    have hg : |gT P e m z| ≤ (|reg P true z - m true z| + |reg P false z - m false z|) / ε := by
      simp only [gT]
      calc _ ≤ |(reg P true z - m true z) / e z| + |(reg P false z - m false z) / (1 - e z)| :=
            abs_add_le _ _
        _ ≤ |reg P true z - m true z| / ε + |reg P false z - m false z| / ε := by
            rw [abs_div, abs_div, abs_of_pos he1, abs_of_pos he0]
            exact add_le_add (div_le_div_of_nonneg_left (abs_nonneg _) hε hez.1)
              (div_le_div_of_nonneg_left (abs_nonneg _) hε (by linarith [hez.2]))
        _ = _ := by ring
    rw [Real.norm_eq_abs, abs_mul, abs_mul]
    have h3 : (0 : ℝ) ≤ 3 * C := by simp only [Pi.zero_apply] at hCz; linarith
    calc |dT That m z| * |e z - prop P true z| * |gT P e m z|
        ≤ 3 * C * |e z - prop P true z|
          * ((|reg P true z - m true z| + |reg P false z - m false z|) / ε) :=
          mul_le_mul (mul_le_mul_of_nonneg_right hd (abs_nonneg _)) hg (abs_nonneg _)
            (mul_nonneg h3 (abs_nonneg _))
      _ = _ := by ring
  have h_ii : |∫ z, dT That m z * (e z - prop P true z) * gT P e m z ∂P|
      ≤ 3 * C / ε * (Nπ * (N1 + N0)) := by
    by_cases hC0 : 0 ≤ C
    · have hint := ((hFa.mul hG).integrable.const_mul (3 * C / ε))
      have := norm_integral_le_of_norm_le hint hpt
      rw [Real.norm_eq_abs, integral_const_mul] at this
      exact this.trans (mul_le_mul_of_nonneg_left hFG (by positivity))
    · have hP : P = 0 := by
        have hF : ∀ᵐ z ∂P, False := hY.mono fun z hz => hC0 ((abs_nonneg _).trans hz)
        simpa using hF
      have hNπ0 : Nπ = 0 := by rw [hNπ, hP]; simp
      rw [hP, hNπ0]
      simp
  calc _ ≤ |∫ z, (cate P z - (m true z - m false z)) ^ 2 ∂P|
        + |2 * ∫ z, dT That m z * (e z - prop P true z) * gT P e m z ∂P| := abs_sub _ _
    _ ≤ (N1 + N0) ^ 2 + 2 * (3 * C / ε * (Nπ * (N1 + N0))) := by
        rw [abs_of_nonneg h_i0, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        linarith
    _ = _ := by ring

end remainder

section regression

variable {Q : Measure (Obs 𝒳)} [IsFiniteMeasure Q] {C : ℝ}

lemma mXW_le : mXW 𝒳 ≤ (inferInstance : MeasurableSpace (Obs 𝒳)) :=
  (measurable_fst.prodMk (measurable_fst.comp measurable_snd)).comap_le

lemma mX_le_mXW : mX 𝒳 ≤ mXW 𝒳 :=
  (measurable_fst.comp (comap_measurable fun z : Obs 𝒳 => (z.1, z.2.1))).comap_le

/-- The outcome regression `reg Q w` is the conditional mean of the outcome given the feature
and the treatment, `μ_w(x) = E[Y | X = x, W = w]`, wherever the arm has positive probability. -/
theorem reg_eq_of_condExp_outcome (hY : ∀ᵐ z ∂Q, |z.2.2| ≤ C) {μ : Bool → 𝒳 → ℝ}
    (hμ : ∀ w, Measurable (μ w))
    (h : Q[fun z => z.2.2 | mXW 𝒳] =ᵐ[Q] fun z => μ z.2.1 z.1) (w : Bool) :
    ∀ᵐ z ∂Q, prop Q w z ≠ 0 → reg Q w z = μ w z.1 := by
  have hYi : Integrable (fun z : Obs 𝒳 => z.2.2) Q := (bddAE_outcome hY).integrable
  have hindm : StronglyMeasurable[mXW 𝒳] (ind (𝒳 := 𝒳) w) :=
    ((measurable_of_finite fun b : Bool => if b = w then (1 : ℝ) else 0).comp
      (measurable_snd.comp (comap_measurable fun z : Obs 𝒳 => (z.1, z.2.1)))).stronglyMeasurable
  have hiY : Integrable (ind w * fun z : Obs 𝒳 => z.2.2) Q := (bddAE_indY (w := w) hY).integrable
  have s1 := condExp_mul_of_stronglyMeasurable_left hindm hiY hYi
  have s2 : Q[Q[ind w * fun z : Obs 𝒳 => z.2.2 | mXW 𝒳] | mX 𝒳] =ᵐ[Q]
      Q[ind w * fun z : Obs 𝒳 => z.2.2 | mX 𝒳] := condExp_condExp_of_le mX_le_mXW mXW_le
  have e1 : Q[ind w * fun z : Obs 𝒳 => z.2.2 | mXW 𝒳] =ᵐ[Q] fun z => μ w z.1 * ind w z := by
    filter_upwards [s1, h] with z a b
    rw [a, Pi.mul_apply, b]
    by_cases hw : z.2.1 = w
    · rw [hw]; ring
    · simp [ind, hw]
  have hμi : Integrable ((fun z : Obs 𝒳 => μ w z.1) * ind w) Q :=
    (integrable_condExp (μ := Q) (m := mXW 𝒳) (f := ind w * fun z : Obs 𝒳 => z.2.2)).congr e1
  have s3 := condExp_mul_of_stronglyMeasurable_left (stronglyMeasurable_comp_fst (hμ w)) hμi
    (integrable_ind (P := Q) (w := w))
  have s4 : Q[Q[ind w * fun z : Obs 𝒳 => z.2.2 | mXW 𝒳] | mX 𝒳] =ᵐ[Q]
      Q[(fun z : Obs 𝒳 => μ w z.1) * ind w | mX 𝒳] := condExp_congr_ae e1
  filter_upwards [s2, s3, s4] with z a b c hne
  have hj : jointReg Q w z = μ w z.1 * prop Q w z := by
    have : jointReg Q w z = (Q[ind w * fun z : Obs 𝒳 => z.2.2 | mX 𝒳]) z := rfl
    rw [this, ← a, c, b]
    rfl
  rw [reg, hj, mul_div_assoc, div_self hne, mul_one]

end regression

section feature

variable {P : Measure (Obs 𝒳)} {δ C B ε : ℝ} {πt : 𝒳 → ℝ} {μt : Bool → 𝒳 → ℝ} {That : 𝒳 → ℝ}

/-- Plug-in nuisance functions given as functions of the feature. -/
lemma plugIn_of_feature (hπt : Measurable πt) (hμt : ∀ w, Measurable (μt w)) (hδ : 0 < δ)
    (hπtb : ∀ x, δ ≤ πt x ∧ πt x ≤ 1 - δ) (hμtb : ∀ w x, |μt w x| ≤ C) :
    PlugIn P (fun z => πt z.1) (fun w z => μt w z.1) where
  e_meas := stronglyMeasurable_comp_fst hπt
  m_meas := fun w => stronglyMeasurable_comp_fst (hμt w)
  m_bdd := fun w => BddAE.of_measurable ((hμt w).comp measurable_fst) fun z => hμtb w z.1
  overlap := ⟨δ, hδ, ae_of_all _ fun z => hπtb z.1⟩

theorem expansion_feature [IsFiniteMeasure P]
    (hY : ∀ᵐ z ∂P, |z.2.2| ≤ C) (hT : Measurable That) (hTb : ∀ x, |That x| ≤ B)
    (hπt : Measurable πt) (hμt : ∀ w, Measurable (μt w)) (hδ : 0 < δ)
    (hπtb : ∀ x, δ ≤ πt x ∧ πt x ≤ 1 - δ) (hμtb : ∀ w x, |μt w x| ≤ C) :
    pehe P That
      = ∫ z, ((That z.1 - (μt true z.1 - μt false z.1)) ^ 2
            - 2 * (That z.1 - (μt true z.1 - μt false z.1))
              * phiOf (fun z => πt z.1) (fun w z => μt w z.1) z) ∂P
        + ∫ z, (cate P z - (μt true z.1 - μt false z.1)) ^ 2 ∂P
        - 2 * ∫ z, (That z.1 - (μt true z.1 - μt false z.1)) * (πt z.1 - prop P true z)
            * ((reg P true z - μt true z.1) / πt z.1
              + (reg P false z - μt false z.1) / (1 - πt z.1)) ∂P := by
  have h := expansion hY hT hTb (plugIn_of_feature (P := P) hπt hμt hδ hπtb hμtb)
  simp only [dT, gT] at h
  exact h

theorem remainder_bound_feature [IsFiniteMeasure P]
    (hY : ∀ᵐ z ∂P, |z.2.2| ≤ C) (hTb : ∀ x, |That x| ≤ C)
    (hπt : Measurable πt) (hμt : ∀ w, Measurable (μt w)) (hε : 0 < ε)
    (hπtb : ∀ x, ε ≤ πt x ∧ πt x ≤ 1 - ε) (hμtb : ∀ w x, |μt w x| ≤ C) :
    |∫ z, (cate P z - (μt true z.1 - μt false z.1)) ^ 2 ∂P
        - 2 * ∫ z, (That z.1 - (μt true z.1 - μt false z.1)) * (πt z.1 - prop P true z)
            * ((reg P true z - μt true z.1) / πt z.1
              + (reg P false z - μt false z.1) / (1 - πt z.1)) ∂P|
      ≤ (√(∫ z, (reg P true z - μt true z.1) ^ 2 ∂P)
          + √(∫ z, (reg P false z - μt false z.1) ^ 2 ∂P)) ^ 2
        + 6 * C / ε * √(∫ z, (πt z.1 - prop P true z) ^ 2 ∂P)
          * (√(∫ z, (reg P true z - μt true z.1) ^ 2 ∂P)
            + √(∫ z, (reg P false z - μt false z.1) ^ 2 ∂P)) := by
  have h := abs_remainder_le_of_plugIn (That := That) hY hTb
    (plugIn_of_feature (P := P) hπt hμt hε hπtb hμtb)
    (fun w => ae_of_all _ fun z => hμtb w z.1) hε (ae_of_all _ fun z => hπtb z.1)
  simp only [dT, gT] at h
  exact h

end feature

section existence

/-- The assumptions are satisfiable: on any nonempty feature space there is a probability law
with a bounded outcome and a propensity score bounded away from `0` and `1`. -/
theorem exists_regular_law [Nonempty 𝒳] :
    ∃ Q : Measure (Obs 𝒳), IsProbabilityMeasure Q ∧ (∀ᵐ z ∂Q, |z.2.2| ≤ 1) ∧
      ∀ᵐ z ∂Q, (1 / 4 : ℝ) ≤ prop Q true z ∧ prop Q true z ≤ 1 - 1 / 4 := by
  obtain ⟨x0⟩ := ‹Nonempty 𝒳›
  obtain ⟨Q, hQ⟩ : ∃ Q : Measure (Obs 𝒳), Q = (2⁻¹ : ENNReal) •
      (Measure.dirac (x0, true, (0 : ℝ)) + Measure.dirac (x0, false, (0 : ℝ))) := ⟨_, rfl⟩
  have hprob : IsProbabilityMeasure Q := by
    constructor
    rw [hQ]
    simp only [Measure.smul_apply, Measure.add_apply, Measure.dirac_apply' _ MeasurableSet.univ,
      Set.indicator_univ, Pi.one_apply, smul_eq_mul]
    rw [one_add_one_eq_two]
    exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)
  refine ⟨Q, hprob, ?_, ?_⟩
  · rw [hQ]
    have hms : MeasurableSet {z : Obs 𝒳 | |z.2.2| ≤ 1} :=
      measurableSet_le (continuous_abs.measurable.comp measurable_outcome) measurable_const
    refine Measure.ae_smul_measure (ae_add_measure_iff.mpr ⟨?_, ?_⟩) _
    · rw [ae_dirac_iff hms]; simp
    · rw [ae_dirac_iff hms]; simp
  · have key : (fun _ : Obs 𝒳 => (1 / 2 : ℝ)) =ᵐ[Q] Q[ind true | mX 𝒳] := by
      refine ae_eq_condExp_of_forall_setIntegral_eq mX_le integrable_ind
        (fun s _ _ => (integrable_const _).integrableOn) (fun s hs _ => ?_)
        aestronglyMeasurable_const
      obtain ⟨A, hA, rfl⟩ := hs
      have hsm : MeasurableSet (Prod.fst ⁻¹' A : Set (Obs 𝒳)) := measurable_fst hA
      classical
      have i1 : ∀ p : Obs 𝒳, Integrable (ind (𝒳 := 𝒳) true)
          ((Measure.dirac p).restrict (Prod.fst ⁻¹' A)) := fun p => (bddAE_ind true).integrable
      rw [hQ, Measure.restrict_smul, Measure.restrict_add, integral_smul_measure,
        integral_smul_measure, integral_add_measure (integrable_const _) (integrable_const _),
        integral_add_measure (i1 _) (i1 _),
        setIntegral_dirac' stronglyMeasurable_const _ hsm,
        setIntegral_dirac' stronglyMeasurable_const _ hsm,
        setIntegral_dirac' (measurable_ind true).stronglyMeasurable _ hsm,
        setIntegral_dirac' (measurable_ind true).stronglyMeasurable _ hsm]
      by_cases hx : x0 ∈ A
      · simp [ind, hx]; norm_num
      · simp [hx]
    filter_upwards [key] with z hz
    have : prop Q true z = 1 / 2 := hz.symm
    rw [this]
    norm_num

end existence

end PEHE
