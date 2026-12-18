module

public import PEHE.Variance

@[expose] public section

/-!
# Characterization of the influence functions of the PEHE (Theorem 2)
-/

set_option linter.unusedSectionVars false

namespace PEHE

open MeasureTheory ProbabilityTheory Filter Topology

variable {𝒳 : Type u} [MeasurableSpace 𝒳] {Q : Measure (Obs 𝒳)} [IsProbabilityMeasure Q]
  {C ε B : ℝ} {That : 𝒳 → ℝ}

lemma integrable_mul_bddAE {P : Measure (Obs 𝒳)} {f b : Obs 𝒳 → ℝ} (hf : Integrable f P)
    (hb : BddAE P b) : Integrable (fun z => f z * b z) P := by
  obtain ⟨hbm, K, hK⟩ := hb
  exact (hf.bdd_mul hbm (by simpa [Real.norm_eq_abs] using hK)).congr
    (ae_of_all _ fun z => mul_comm _ _)

lemma eventually_small {M : ℝ} (hM : 0 < M) : ∀ᶠ t : ℝ in 𝓝 0, |t| * M ≤ 1 / 2 := by
  refine Metric.eventually_nhds_iff.mpr ⟨1 / (2 * M), by positivity, fun t ht => ?_⟩
  rw [Real.dist_eq, sub_zero] at ht
  calc |t| * M ≤ 1 / (2 * M) * M := mul_le_mul_of_nonneg_right ht.le hM.le
    _ = 1 / 2 := by field_simp

lemma IsScore.exists_bound {h : Obs 𝒳 → ℝ} (hh : IsScore Q h) :
    ∃ M : ℝ, 0 < M ∧ ∀ z, |h z| ≤ M := by
  obtain ⟨_, ⟨M0, hM0⟩, _⟩ := hh
  exact ⟨|M0| + 1, by positivity, fun z => (hM0 z).trans (by linarith [le_abs_self M0])⟩

/-- Equation (33) and Remark 1: the submodel with score `h` leaves the propensity score
unchanged if and only if `E[(W - π(X)) h | X] = 0`. -/
theorem preservesPropensity_iff_condExp {h : Obs 𝒳 → ℝ} (hh : IsScore Q h) :
    PreservesPropensity Q h ↔
      Q[fun z => (ind true z - prop Q true z) * h z | mX 𝒳] =ᵐ[Q] 0 := by
  obtain ⟨M, hMpos, hb⟩ := hh.exists_bound
  obtain ⟨hm, -, h0⟩ := hh
  constructor
  · intro hP
    have h1 : ∀ᶠ t in 𝓝[≠] (0 : ℝ),
        |t| * M ≤ 1 / 2 ∧ prop (tilt Q h t) true =ᵐ[Q] prop Q true :=
      ((eventually_small hMpos).and hP).filter_mono nhdsWithin_le_nhds
    obtain ⟨t, ⟨ht1, ht2⟩, ht0⟩ := (h1.and eventually_mem_nhdsWithin).exists
    have hs : SmallTilt Q h M t := ⟨hm, hb, h0, ht1⟩
    filter_upwards [hs.prop_tilt_sub, ht2, hs.abs_hX_le] with z a b c
    have hpos : 0 < 1 + t * hX Q h z := by
      have : |t * hX Q h z| ≤ 1 / 2 := by
        rw [abs_mul]; exact (mul_le_mul_of_nonneg_left c (abs_nonneg t)).trans hs.small
      linarith [(abs_le.mp this).1]
    rw [b, sub_self] at a
    rcases div_eq_zero_iff.mp a.symm with h1 | h1
    · rcases mul_eq_zero.mp h1 with h2 | h2
      · exact absurd h2 ht0
      · simpa using h2
    · exact absurd h1 hpos.ne'
  · intro hE
    filter_upwards [eventually_small hMpos] with t ht
    have hs : SmallTilt Q h M t := ⟨hm, hb, h0, ht⟩
    filter_upwards [hs.prop_tilt_sub, hE] with z a b
    rw [b] at a
    simp only [Pi.zero_apply, mul_zero, zero_div] at a
    exact sub_eq_zero.mp a

lemma measurable_div_one_add_abs {f : Obs 𝒳 → ℝ} (hf : Measurable f) :
    Measurable fun z => f z / (1 + |f z|) :=
  hf.div (measurable_const.add (continuous_abs.measurable.comp hf))

lemma abs_div_one_add_abs_le (x : ℝ) : |x / (1 + |x|)| ≤ 1 := by
  have hpos : (0 : ℝ) < 1 + |x| := by positivity
  rw [abs_div, abs_of_pos hpos]
  exact (div_le_one hpos).mpr (by linarith)

lemma ae_eq_zero_of_integral_self_div {Δ : Obs 𝒳 → ℝ} (hm : Measurable Δ) (hΔ : Integrable Δ Q)
    (h0 : ∫ z, Δ z * (Δ z / (1 + |Δ z|)) ∂Q = 0) : Δ =ᵐ[Q] 0 := by
  have hint : Integrable (fun z => Δ z * (Δ z / (1 + |Δ z|))) Q :=
    integrable_mul_bddAE hΔ (BddAE.of_measurable (measurable_div_one_add_abs hm)
      fun z => abs_div_one_add_abs_le (Δ z))
  have hnn : 0 ≤ fun z => Δ z * (Δ z / (1 + |Δ z|)) := fun z => by
    have e : Δ z * (Δ z / (1 + |Δ z|)) = Δ z ^ 2 / (1 + |Δ z|) := by ring
    simp only [Pi.zero_apply]
    rw [e]
    positivity
  have := (integral_eq_zero_iff_of_nonneg hnn hint).mp h0
  filter_upwards [this] with z hz
  simp only [Pi.zero_apply] at hz ⊢
  have hpos : (0 : ℝ) < 1 + |Δ z| := by positivity
  rcases mul_eq_zero.mp hz with h | h
  · exact h
  · exact (div_eq_zero_iff.mp h).resolve_right hpos.ne'

lemma isScore_sub_integral {u : Obs 𝒳 → ℝ} (hu : Measurable u) (hub : ∀ z, |u z| ≤ 1) :
    IsScore Q (fun z => u z - ∫ z, u z ∂Q) := by
  have hint : Integrable u Q := (BddAE.of_measurable hu hub).integrable
  refine ⟨hu.sub measurable_const, ⟨2, fun z => ?_⟩, ?_⟩
  · have h1 : |∫ z, u z ∂Q| ≤ 1 := by
      have := norm_integral_le_of_norm_le_const (μ := Q) (f := u) (C := 1)
        (ae_of_all _ fun z => by simpa [Real.norm_eq_abs] using hub z)
      simpa using this
    calc |u z - ∫ z, u z ∂Q| ≤ |u z| + |∫ z, u z ∂Q| := abs_sub _ _
      _ ≤ 2 := by linarith [hub z]
  · rw [integral_sub hint (integrable_const _)]
    simp

/-- A mean-zero integrable function orthogonal to every score vanishes. -/
lemma ae_eq_zero_of_orthogonal_scores {Δ : Obs 𝒳 → ℝ} (hΔ : Integrable Δ Q)
    (hΔ0 : ∫ z, Δ z ∂Q = 0) (H : ∀ h, IsScore Q h → ∫ z, Δ z * h z ∂Q = 0) : Δ =ᵐ[Q] 0 := by
  obtain ⟨Δ₀, hm0, hae⟩ : ∃ Δ₀, Measurable Δ₀ ∧ Δ =ᵐ[Q] Δ₀ :=
    ⟨hΔ.1.mk Δ, hΔ.1.stronglyMeasurable_mk.measurable, hΔ.1.ae_eq_mk⟩
  have hΔ₀ : Integrable Δ₀ Q := hΔ.congr hae
  have hum : Measurable fun z => Δ₀ z / (1 + |Δ₀ z|) := measurable_div_one_add_abs hm0
  have hub : ∀ z, |Δ₀ z / (1 + |Δ₀ z|)| ≤ 1 := fun z => abs_div_one_add_abs_le _
  have hs := H _ (isScore_sub_integral (Q := Q) hum hub)
  have i1 : Integrable (fun z => Δ z * (Δ₀ z / (1 + |Δ₀ z|))) Q :=
    integrable_mul_bddAE hΔ (BddAE.of_measurable hum hub)
  have e : (fun z => Δ z * (Δ₀ z / (1 + |Δ₀ z|) - ∫ z, Δ₀ z / (1 + |Δ₀ z|) ∂Q))
      = fun z => Δ z * (Δ₀ z / (1 + |Δ₀ z|)) - (∫ z, Δ₀ z / (1 + |Δ₀ z|) ∂Q) * Δ z := by
    funext z; ring
  rw [e, integral_sub i1 (hΔ.const_mul _), integral_const_mul, hΔ0, mul_zero, sub_zero] at hs
  have h2 : ∫ z, Δ₀ z * (Δ₀ z / (1 + |Δ₀ z|)) ∂Q = 0 := by
    rw [← hs]
    refine integral_congr_ae ?_
    filter_upwards [hae] with z hz
    rw [hz]
  exact hae.trans (ae_eq_zero_of_integral_self_div hm0 hΔ₀ h2)

section

variable (hY : ∀ᵐ z ∂Q, |z.2.2| ≤ C) (hε : 0 < ε)
  (hπ : ∀ᵐ z ∂Q, ε ≤ prop Q true z ∧ prop Q true z ≤ 1 - ε)
  (hT : Measurable That) (hTb : ∀ x, |That x| ≤ B)
include hY hε hπ hT hTb

/-- Theorem 2, unknown propensity score: `ℓ̇⁽¹⁾` is an influence function of the PEHE and it
is the only one. -/
theorem isInfluenceFunction_iff_ae_eq {D : Obs 𝒳 → ℝ} :
    IsInfluenceFunction Q That D ↔ D =ᵐ[Q] influence Q That := by
  have hinf := bddAE_influence hY hε hπ hT hTb
  constructor
  · rintro ⟨hD2, hD0, hDd⟩
    have hDi : Integrable D Q := hD2.integrable one_le_two
    have hΔ : Integrable (fun z => D z - influence Q That z) Q := hDi.sub hinf.integrable
    have key := ae_eq_zero_of_orthogonal_scores hΔ
      (by rw [integral_sub hDi hinf.integrable, hD0, integral_influence hY hε hπ hT hTb]; simp)
      (fun h hh => by
        have e := (hDd h hh).unique (hasDerivAt_pehe hY hε hπ hT hTb hh)
        obtain ⟨hm, ⟨M, hM⟩, _⟩ := hh
        have hb : BddAE Q h := BddAE.of_measurable hm hM
        have e2 : (fun z => (D z - influence Q That z) * h z)
            = fun z => D z * h z - influence Q That z * h z := by funext z; ring
        rw [e2, integral_sub (integrable_mul_bddAE hDi hb) (hinf.mul hb).integrable, e, sub_self])
    filter_upwards [key] with z hz
    exact sub_eq_zero.mp hz
  · intro hae
    refine ⟨(hinf.memLp 2).ae_eq hae.symm, ?_, fun h hh => ?_⟩
    · rw [integral_congr_ae hae, integral_influence hY hε hπ hT hTb]
    · have : ∫ z, D z * h z ∂Q = ∫ z, influence Q That z * h z ∂Q :=
        integral_congr_ae (by filter_upwards [hae] with z hz; rw [hz])
      rw [this]
      exact hasDerivAt_pehe hY hε hπ hT hTb hh

end

/-- The coefficient of the projection of `f` on the propensity tangent space:
`E[(W - π) f | X] / (π (1 - π))`. -/
noncomputable def projW (Q : Measure (Obs 𝒳)) (f : Obs 𝒳 → ℝ) (z : Obs 𝒳) : ℝ :=
  (Q[fun z => (ind true z - prop Q true z) * f z | mX 𝒳]) z
    / (prop Q true z * (1 - prop Q true z))

section proj

variable (hε : 0 < ε) (hπ : ∀ᵐ z ∂Q, ε ≤ prop Q true z ∧ prop Q true z ≤ 1 - ε)

lemma measurable_wRes : Measurable (fun z : Obs 𝒳 => ind true z - prop Q true z) :=
  (measurable_ind true).sub measurable_prop

lemma abs_wRes_le : ∀ᵐ z ∂Q, |ind true z - prop Q true z| ≤ 1 := by
  filter_upwards [prop_nonneg (P := Q) (w := true), prop_le_one (P := Q) (w := true)] with z a b
  rw [abs_le]
  constructor <;> linarith [ind_nonneg true z, ind_le_one true z]

lemma stronglyMeasurable_sigma :
    StronglyMeasurable[mX 𝒳] (fun z => prop Q true z * (1 - prop Q true z)) :=
  stronglyMeasurable_prop.mul (stronglyMeasurable_const.sub stronglyMeasurable_prop)

lemma stronglyMeasurable_projW {f : Obs 𝒳 → ℝ} : StronglyMeasurable[mX 𝒳] (projW Q f) :=
  (stronglyMeasurable_condExp.measurable.div stronglyMeasurable_sigma.measurable).stronglyMeasurable

include hε hπ

lemma sigma_ge : ∀ᵐ z ∂Q, ε ^ 2 ≤ prop Q true z * (1 - prop Q true z) := by
  filter_upwards [hπ] with z hz
  nlinarith [hz.1, hz.2]

lemma projW_mul_sigma {f : Obs 𝒳 → ℝ} :
    ∀ᵐ z ∂Q, projW Q f z * (prop Q true z * (1 - prop Q true z))
      = (Q[fun z => (ind true z - prop Q true z) * f z | mX 𝒳]) z := by
  filter_upwards [sigma_ge hε hπ] with z hz
  have hpos : 0 < prop Q true z * (1 - prop Q true z) := lt_of_lt_of_le (by positivity) hz
  exact div_mul_cancel₀ _ hpos.ne'

lemma abs_projW_le {f : Obs 𝒳 → ℝ} :
    ∀ᵐ z ∂Q, |projW Q f z|
      ≤ 1 / ε ^ 2 * |(Q[fun z => (ind true z - prop Q true z) * f z | mX 𝒳]) z| := by
  filter_upwards [sigma_ge hε hπ] with z hz
  have hpos : 0 < prop Q true z * (1 - prop Q true z) := lt_of_lt_of_le (by positivity) hz
  rw [projW, abs_div, abs_of_pos hpos, div_eq_mul_inv, mul_comm]
  refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
  rw [one_div]
  exact inv_anti₀ (by positivity) hz

lemma memLp_projW {f : Obs 𝒳 → ℝ} (hfm : Measurable f) (hf : MemLp f 2 Q) :
    MemLp (projW Q f) 2 Q := by
  have hG : MemLp (fun z => (ind true z - prop Q true z) * f z) 2 Q := by
    refine hf.of_le_mul (c := 1) (measurable_wRes.mul hfm).aestronglyMeasurable ?_
    filter_upwards [abs_wRes_le (Q := Q)] with z hz
    rw [norm_mul, one_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (by simpa [Real.norm_eq_abs] using hz)
  refine (hG.condExp (m := mX 𝒳) one_le_two).of_le_mul (c := 1 / ε ^ 2)
    (stronglyMeasurable_projW.mono mX_le).aestronglyMeasurable ?_
  filter_upwards [abs_projW_le hε hπ (f := f)] with z hz
  simpa [Real.norm_eq_abs] using hz

lemma bddAE_projW {f : Obs 𝒳 → ℝ} (hf : ∀ z, |f z| ≤ 1) :
    ∀ᵐ z ∂Q, |projW Q f z| ≤ 1 / ε ^ 2 := by
  have h1 : ∀ᵐ z ∂Q, |(Q[fun z => (ind true z - prop Q true z) * f z | mX 𝒳]) z| ≤ 1 :=
    ae_bdd_abs_condExp_of_ae_bdd_abs (by
      filter_upwards [abs_wRes_le (Q := Q)] with z hz
      rw [abs_mul]
      calc |ind true z - prop Q true z| * |f z| ≤ 1 * 1 :=
            mul_le_mul hz (hf z) (abs_nonneg _) zero_le_one
        _ = 1 := one_mul 1)
  filter_upwards [abs_projW_le hε hπ (f := f), h1] with z a b
  calc |projW Q f z| ≤ 1 / ε ^ 2 * |(Q[fun z => (ind true z - prop Q true z) * f z | mX 𝒳]) z| := a
    _ ≤ 1 / ε ^ 2 * 1 := mul_le_mul_of_nonneg_left b (by positivity)
    _ = 1 / ε ^ 2 := mul_one _

/-- A mean-zero square-integrable function orthogonal to every score that leaves the propensity
score unchanged is of the form `c(X) (W - π(X))`. -/
lemma exists_c_of_orthogonal_scores {Δ : Obs 𝒳 → ℝ} (hΔ2 : MemLp Δ 2 Q)
    (hΔ0 : ∫ z, Δ z ∂Q = 0)
    (H : ∀ h, IsScore Q h →
      Q[fun z => (ind true z - prop Q true z) * h z | mX 𝒳] =ᵐ[Q] 0 → ∫ z, Δ z * h z ∂Q = 0) :
    ∃ c : 𝒳 → ℝ, Measurable c ∧ Integrable (fun z : Obs 𝒳 => c z.1 ^ 2) Q ∧
      Δ =ᵐ[Q] fun z => c z.1 * (ind true z - prop Q true z) := by
  have hΔi : Integrable Δ Q := hΔ2.integrable one_le_two
  obtain ⟨Δ₀, hm0, hae⟩ : ∃ Δ₀, Measurable Δ₀ ∧ Δ =ᵐ[Q] Δ₀ :=
    ⟨hΔ2.aestronglyMeasurable.mk Δ, hΔ2.aestronglyMeasurable.stronglyMeasurable_mk.measurable,
      hΔ2.aestronglyMeasurable.ae_eq_mk⟩
  have hΔ₀2 : MemLp Δ₀ 2 Q := hΔ2.ae_eq hae
  have hΔ₀i : Integrable Δ₀ Q := hΔi.congr hae
  have hΔ₀0 : ∫ z, Δ₀ z ∂Q = 0 := by rw [← hΔ0]; exact integral_congr_ae hae.symm
  have hwb : BddAE Q (fun z => ind true z - prop Q true z) := bddAE_ind_sub_prop'
  have hwm := measurable_wRes (Q := Q)
  -- γ, the coefficient of the propensity component of Δ₀
  have hγm : StronglyMeasurable[mX 𝒳] (projW Q Δ₀) := stronglyMeasurable_projW
  have hγ2 : MemLp (projW Q Δ₀) 2 Q := memLp_projW hε hπ hm0 hΔ₀2
  have hγi : Integrable (projW Q Δ₀) Q := hγ2.integrable one_le_two
  have hγσ := projW_mul_sigma hε hπ (f := Δ₀)
  have hGi : Integrable (fun z => (ind true z - prop Q true z) * Δ₀ z) Q :=
    (integrable_mul_bddAE hΔ₀i hwb).congr (ae_of_all _ fun z => mul_comm _ _)
  -- Δ' = Δ₀ minus its propensity component, and the bounded test function u
  obtain ⟨Δ', hΔ'⟩ : ∃ Δ' : Obs 𝒳 → ℝ,
      Δ' = fun z => Δ₀ z - projW Q Δ₀ z * (ind true z - prop Q true z) := ⟨_, rfl⟩
  have hΔ'z : ∀ z, Δ' z = Δ₀ z - projW Q Δ₀ z * (ind true z - prop Q true z) :=
    fun z => congrFun hΔ' z
  have hΔ'm : Measurable Δ' := by
    rw [hΔ']; exact hm0.sub ((hγm.mono mX_le).measurable.mul hwm)
  have hΔ'i : Integrable Δ' Q := by
    rw [hΔ']; exact hΔ₀i.sub (integrable_mul_bddAE hγi hwb)
  obtain ⟨u, hu⟩ : ∃ u : Obs 𝒳 → ℝ, u = fun z => Δ' z / (1 + |Δ' z|) := ⟨_, rfl⟩
  have huz : ∀ z, u z = Δ' z / (1 + |Δ' z|) := fun z => congrFun hu z
  have hum : Measurable u := by
    rw [hu]; exact measurable_div_one_add_abs hΔ'm
  have hub : ∀ z, |u z| ≤ 1 := fun z => by rw [huz]; exact abs_div_one_add_abs_le _
  have huB : BddAE Q u := BddAE.of_measurable hum hub
  have hF1 : BddAE Q (fun z => (ind true z - prop Q true z) * u z) := hwb.mul huB
  -- a, the coefficient of the propensity component of u
  have ham : StronglyMeasurable[mX 𝒳] (projW Q u) := stronglyMeasurable_projW
  have hab := bddAE_projW hε hπ hub
  have haB : BddAE Q (projW Q u) := BddAE.of_bound (ham.mono mX_le).aestronglyMeasurable hab
  have haσ := projW_mul_sigma hε hπ (f := u)
  -- the test score h₀ = u - E[u] - a (W - π) and a bounded version of it
  obtain ⟨cu, hcu⟩ : ∃ cu : ℝ, cu = ∫ z, u z ∂Q := ⟨_, rfl⟩
  have hcu1 : |cu| ≤ 1 := by
    have := norm_integral_le_of_norm_le_const (μ := Q) (f := u) (C := 1)
      (ae_of_all _ fun z => by simpa [Real.norm_eq_abs] using hub z)
    rw [hcu]; simpa using this
  obtain ⟨h₀, hh₀⟩ : ∃ h₀ : Obs 𝒳 → ℝ,
      h₀ = fun z => u z - cu - projW Q u z * (ind true z - prop Q true z) := ⟨_, rfl⟩
  have hh₀z : ∀ z, h₀ z = u z - cu - projW Q u z * (ind true z - prop Q true z) :=
    fun z => congrFun hh₀ z
  have hh₀m : Measurable h₀ := by
    rw [hh₀]; exact (hum.sub measurable_const).sub ((ham.mono mX_le).measurable.mul hwm)
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = 2 + 1 / ε ^ 2 := ⟨_, rfl⟩
  have hKpos : 0 ≤ K := by rw [hK]; positivity
  have hh₀b : ∀ᵐ z ∂Q, |h₀ z| ≤ K := by
    filter_upwards [hab, abs_wRes_le (Q := Q)] with z h1 h2
    rw [hh₀z, hK]
    calc |u z - cu - projW Q u z * (ind true z - prop Q true z)|
        ≤ |u z - cu| + |projW Q u z * (ind true z - prop Q true z)| := abs_sub _ _
      _ ≤ (|u z| + |cu|) + |projW Q u z| * |ind true z - prop Q true z| :=
          add_le_add (abs_sub _ _) (abs_mul _ _).le
      _ ≤ (1 + 1) + 1 / ε ^ 2 * 1 :=
          add_le_add (add_le_add (hub z) hcu1) (mul_le_mul h1 h2 (abs_nonneg _) (by positivity))
      _ = 2 + 1 / ε ^ 2 := by ring
  obtain ⟨hc, hhc⟩ : ∃ hc : Obs 𝒳 → ℝ, hc = fun z => max (-K) (min K (h₀ z)) := ⟨_, rfl⟩
  have hhcz : ∀ z, hc z = max (-K) (min K (h₀ z)) := fun z => congrFun hhc z
  have hhcm : Measurable hc := by
    rw [hhc]; exact measurable_const.max (measurable_const.min hh₀m)
  have hhcb : ∀ z, |hc z| ≤ K := fun z => by
    rw [hhcz]
    exact abs_le.mpr ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
  have hhce : hc =ᵐ[Q] h₀ := by
    filter_upwards [hh₀b] with z hz
    rw [hhcz, min_eq_right (abs_le.mp hz).2, max_eq_right (abs_le.mp hz).1]
  have hawz : ∫ z, projW Q u z * (ind true z - prop Q true z) ∂Q = 0 := by
    rw [integral_mul_condExp_of_bdd ham haB hwb.integrable]
    have : (fun z => projW Q u z * (Q[fun z => ind true z - prop Q true z | mX 𝒳]) z)
        =ᵐ[Q] fun _ => 0 := by
      filter_upwards [condExp_ind_sub_prop (Q := Q)] with z hz
      rw [hz]; simp
    rw [integral_congr_ae this]
    simp
  have hh₀0 : ∫ z, h₀ z ∂Q = 0 := by
    rw [hh₀, integral_sub (integrable_sub' huB.integrable (integrable_const cu))
      (haB.mul hwb).integrable, integral_sub huB.integrable (integrable_const cu), hawz, ← hcu]
    simp
  have hscore : IsScore Q hc := ⟨hhcm, ⟨K, hhcb⟩, by rw [integral_congr_ae hhce, hh₀0]⟩
  -- the score preserves the propensity
  have hcrit : Q[fun z => (ind true z - prop Q true z) * hc z | mX 𝒳] =ᵐ[Q] 0 := by
    have c0 : Q[fun z => (ind true z - prop Q true z) * hc z | mX 𝒳] =ᵐ[Q]
        Q[fun z => (ind true z - prop Q true z) * h₀ z | mX 𝒳] :=
      condExp_congr_ae (by filter_upwards [hhce] with z hz; rw [hz])
    have F2 : Integrable (cu • fun z : Obs 𝒳 => ind true z - prop Q true z) Q :=
      hwb.integrable.smul cu
    have F3 : Integrable (projW Q u * fun z => (ind true z - prop Q true z) ^ 2) Q :=
      (haB.mul hwb.sq).integrable
    have e : (fun z => (ind true z - prop Q true z) * h₀ z)
        = (fun z => (ind true z - prop Q true z) * u z)
          - ((cu • fun z : Obs 𝒳 => ind true z - prop Q true z)
            + projW Q u * fun z => (ind true z - prop Q true z) ^ 2) := by
      funext z
      rw [hh₀z]
      simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, Pi.mul_apply, smul_eq_mul]
      ring
    have s1 := condExp_sub hF1.integrable (F2.add F3) (mX 𝒳)
    have s2 := condExp_add F2 F3 (mX 𝒳)
    have s3 := condExp_smul (μ := Q) cu (fun z : Obs 𝒳 => ind true z - prop Q true z) (mX 𝒳)
    have s4 := condExp_mul_of_stronglyMeasurable_left ham F3 hwb.sq.integrable
    rw [e] at c0
    filter_upwards [c0, s1, s2, s3, s4, condExp_ind_sub_prop (Q := Q),
      condExp_sq_ind_sub_prop (Q := Q), haσ] with z k0 k1 k2 k3 k4 k5 k6 k7
    rw [k0, k1, Pi.sub_apply, k2, Pi.add_apply, k3, Pi.smul_apply, k5, k4, Pi.mul_apply, k6, k7]
    simp
  have hzero := H hc hscore hcrit
  have h1 : ∫ z, Δ₀ z * h₀ z ∂Q = 0 := by
    rw [← hzero]
    refine integral_congr_ae ?_
    filter_upwards [hae, hhce] with z a b
    rw [a, b]
  have iu : Integrable (fun z => Δ₀ z * u z) Q := integrable_mul_bddAE hΔ₀i huB
  have iaw : Integrable (fun z => Δ₀ z * (projW Q u z * (ind true z - prop Q true z))) Q :=
    integrable_mul_bddAE hΔ₀i (haB.mul hwb)
  have h2 : ∫ z, Δ₀ z * u z ∂Q
      = ∫ z, Δ₀ z * (projW Q u z * (ind true z - prop Q true z)) ∂Q := by
    have e : (fun z => Δ₀ z * h₀ z) = fun z =>
        Δ₀ z * u z - cu * Δ₀ z - Δ₀ z * (projW Q u z * (ind true z - prop Q true z)) := by
      funext z; rw [hh₀z]; ring
    rw [e, integral_sub (integrable_sub' iu (hΔ₀i.const_mul cu)) iaw,
      integral_sub iu (hΔ₀i.const_mul cu), integral_const_mul, hΔ₀0] at h1
    linarith
  have h3 : ∫ z, Δ₀ z * (projW Q u z * (ind true z - prop Q true z)) ∂Q
      = ∫ z, projW Q u z * (projW Q Δ₀ z * (prop Q true z * (1 - prop Q true z))) ∂Q := by
    have e : (fun z => Δ₀ z * (projW Q u z * (ind true z - prop Q true z)))
        = fun z => projW Q u z * ((ind true z - prop Q true z) * Δ₀ z) := by funext z; ring
    rw [e, integral_mul_condExp_of_bdd ham haB hGi]
    refine integral_congr_ae ?_
    filter_upwards [hγσ] with z hz
    rw [hz]
  have iγ : Integrable (fun z => projW Q Δ₀ z * ((ind true z - prop Q true z) * u z)) Q :=
    integrable_mul_bddAE hγi hF1
  have h4 : ∫ z, projW Q Δ₀ z * ((ind true z - prop Q true z) * u z) ∂Q
      = ∫ z, projW Q Δ₀ z * (projW Q u z * (prop Q true z * (1 - prop Q true z))) ∂Q := by
    rw [integral_mul_condExp hγm iγ hF1.integrable]
    refine integral_congr_ae ?_
    filter_upwards [haσ] with z hz
    rw [hz]
  have h5 : ∫ z, Δ' z * (Δ' z / (1 + |Δ' z|)) ∂Q = 0 := by
    have e : (fun z => Δ' z * (Δ' z / (1 + |Δ' z|)))
        = fun z => Δ₀ z * u z - projW Q Δ₀ z * ((ind true z - prop Q true z) * u z) := by
      funext z
      rw [huz]
      calc Δ' z * (Δ' z / (1 + |Δ' z|))
          = (Δ₀ z - projW Q Δ₀ z * (ind true z - prop Q true z)) * (Δ' z / (1 + |Δ' z|)) := by
            rw [← hΔ'z]
        _ = _ := by ring
    rw [e, integral_sub iu iγ, h2, h3, h4, sub_eq_zero]
    refine integral_congr_ae (ae_of_all _ fun z => ?_)
    ring
  have hΔ'0 := ae_eq_zero_of_integral_self_div hΔ'm hΔ'i h5
  obtain ⟨c, hcm, hcγ⟩ := hγm.measurable.exists_eq_measurable_comp
  have hcz : ∀ z : Obs 𝒳, projW Q Δ₀ z = c z.1 := fun z => congrFun hcγ z
  refine ⟨c, hcm, ?_, ?_⟩
  · refine hγ2.integrable_sq.congr (ae_of_all _ fun z => ?_)
    simp only [hcz]
  · filter_upwards [hae, hΔ'0] with z a b
    rw [hΔ'z] at b
    simp only [Pi.zero_apply] at b
    rw [a, ← hcz]
    linarith

end proj

section

variable (hY : ∀ᵐ z ∂Q, |z.2.2| ≤ C) (hε : 0 < ε)
  (hπ : ∀ᵐ z ∂Q, ε ≤ prop Q true z ∧ prop Q true z ≤ 1 - ε)
  (hT : Measurable That) (hTb : ∀ x, |That x| ≤ B)
include hY hε hπ hT hTb

/-- Theorem 2, known propensity score: the influence functions of the PEHE are exactly the
functions `ℓ̇_c = ℓ̇⁽¹⁾ + c(X) (W - π(X))` with `c ∈ L₂(η)`. -/
theorem isInfluenceFunctionKnownPropensity_iff {D : Obs 𝒳 → ℝ} :
    IsInfluenceFunctionKnownPropensity Q That D ↔
      ∃ c : 𝒳 → ℝ, Measurable c ∧ Integrable (fun z : Obs 𝒳 => c z.1 ^ 2) Q ∧
        D =ᵐ[Q] influenceC Q That c := by
  have hinf := bddAE_influence hY hε hπ hT hTb
  constructor
  · rintro ⟨hD2, hD0, hDd⟩
    have hDi : Integrable D Q := hD2.integrable one_le_two
    have hΔ2 : MemLp (fun z => D z - influence Q That z) 2 Q := hD2.sub (hinf.memLp 2)
    obtain ⟨c, hcm, hc2, hc⟩ := exists_c_of_orthogonal_scores hε hπ hΔ2
      (by rw [integral_sub hDi hinf.integrable, hD0, integral_influence hY hε hπ hT hTb]; simp)
      (fun h hh hcrit => by
        have e := (hDd h hh ((preservesPropensity_iff_condExp hh).mpr hcrit)).unique
          (hasDerivAt_pehe hY hε hπ hT hTb hh)
        obtain ⟨hm, ⟨M, hM⟩, _⟩ := hh
        have hb : BddAE Q h := BddAE.of_measurable hm hM
        have e2 : (fun z => (D z - influence Q That z) * h z)
            = fun z => D z * h z - influence Q That z * h z := by funext z; ring
        rw [e2, integral_sub (integrable_mul_bddAE hDi hb) (hinf.mul hb).integrable, e, sub_self])
    refine ⟨c, hcm, hc2, ?_⟩
    filter_upwards [hc] with z hz
    simp only [influenceC]
    linarith
  · rintro ⟨c, hcm, hc2, hae⟩
    refine ⟨(memLp_influenceC hcm hc2 hY hε hπ hT hTb).ae_eq hae.symm, ?_, fun h hh hP => ?_⟩
    · rw [integral_congr_ae hae, integral_influenceC hcm hc2 hY hε hπ hT hTb]
    · have hcrit := (preservesPropensity_iff_condExp hh).mp hP
      have hh' := hh
      obtain ⟨hm, ⟨M, hM⟩, _⟩ := hh
      have hb : BddAE Q h := BddAE.of_measurable hm hM
      have hwb : BddAE Q (fun z => ind true z - prop Q true z) := bddAE_ind_sub_prop'
      have z0 : ∫ z, c z.1 * ((ind true z - prop Q true z) * h z) ∂Q = 0 := by
        rw [integral_mul_condExp (stronglyMeasurable_comp_fst hcm)
          (integrable_c_mul hcm hc2 (hwb.mul hb)) (hwb.mul hb).integrable]
        have : (fun z : Obs 𝒳 => c z.1
            * (Q[fun z => (ind true z - prop Q true z) * h z | mX 𝒳]) z) =ᵐ[Q] fun _ => 0 := by
          filter_upwards [hcrit] with z hz
          rw [hz]; simp
        rw [integral_congr_ae this]
        simp
      have : ∫ z, D z * h z ∂Q = ∫ z, influence Q That z * h z ∂Q := by
        have e1 : ∫ z, D z * h z ∂Q = ∫ z, (influence Q That z * h z
            + c z.1 * ((ind true z - prop Q true z) * h z)) ∂Q :=
          integral_congr_ae (by
            filter_upwards [hae] with z hz
            rw [hz]; simp only [influenceC]; ring)
        rw [e1, integral_add (hinf.mul hb).integrable (integrable_c_mul hcm hc2 (hwb.mul hb)), z0,
          add_zero]
      rw [this]
      exact hasDerivAt_pehe hY hε hπ hT hTb hh'

end

end PEHE
