module

public import PEHE.Defs

@[expose] public section

/-!
# Basic facts: bounded functions, pull-out, and the nuisance functions of a law
-/

set_option linter.unusedSectionVars false

namespace PEHE

open MeasureTheory ProbabilityTheory Filter Topology

variable {𝒳 : Type u} [MeasurableSpace 𝒳]

lemma mX_le : mX 𝒳 ≤ (inferInstance : MeasurableSpace (Obs 𝒳)) := measurable_fst.comap_le

lemma measurable_ind (w : Bool) : Measurable (ind (𝒳 := 𝒳) w) :=
  (measurable_of_finite fun b : Bool => if b = w then (1 : ℝ) else 0).comp
    (measurable_fst.comp measurable_snd)

lemma measurable_outcome : Measurable fun z : Obs 𝒳 => z.2.2 := measurable_snd.comp measurable_snd

lemma ind_nonneg (w : Bool) (z : Obs 𝒳) : 0 ≤ ind w z := by unfold ind; split_ifs <;> norm_num

lemma ind_le_one (w : Bool) (z : Obs 𝒳) : ind w z ≤ 1 := by unfold ind; split_ifs <;> norm_num

lemma abs_ind_le (w : Bool) (z : Obs 𝒳) : |ind w z| ≤ 1 := by
  rw [abs_of_nonneg (ind_nonneg w z)]; exact ind_le_one w z

lemma ind_true_add_false (z : Obs 𝒳) : ind true z + ind false z = 1 := by
  unfold ind; cases z.2.1 <;> simp

lemma ind_mul_self (w : Bool) (z : Obs 𝒳) : ind w z * ind w z = ind w z := by
  unfold ind; split_ifs <;> simp

lemma ind_true_mul_false (z : Obs 𝒳) : ind true z * ind false z = 0 := by
  unfold ind; cases z.2.1 <;> simp

lemma stronglyMeasurable_comp_fst {f : 𝒳 → ℝ} (hf : Measurable f) :
    StronglyMeasurable[mX 𝒳] (fun z : Obs 𝒳 => f z.1) :=
  (hf.comp (comap_measurable Prod.fst)).stronglyMeasurable

/-- Almost-everywhere bounded and almost-everywhere strongly measurable. -/
def BddAE (P : Measure (Obs 𝒳)) (f : Obs 𝒳 → ℝ) : Prop :=
  AEStronglyMeasurable f P ∧ ∃ C : ℝ, ∀ᵐ z ∂P, |f z| ≤ C

namespace BddAE

variable {P : Measure (Obs 𝒳)} {f g : Obs 𝒳 → ℝ}

lemma of_bound (hf : AEStronglyMeasurable f P) {C : ℝ} (h : ∀ᵐ z ∂P, |f z| ≤ C) : BddAE P f :=
  ⟨hf, C, h⟩

lemma const (c : ℝ) : BddAE P (fun _ => c) :=
  ⟨aestronglyMeasurable_const, |c|, ae_of_all _ fun _ => le_rfl⟩

lemma add (hf : BddAE P f) (hg : BddAE P g) : BddAE P (fun z => f z + g z) := by
  obtain ⟨hf, C, hC⟩ := hf; obtain ⟨hg, D, hD⟩ := hg
  refine ⟨hf.add hg, C + D, ?_⟩
  filter_upwards [hC, hD] with z a b
  exact (abs_add_le _ _).trans (add_le_add a b)

lemma neg (hf : BddAE P f) : BddAE P (fun z => -f z) := by
  obtain ⟨hf, C, hC⟩ := hf
  exact ⟨hf.neg, C, by simpa using hC⟩

lemma sub (hf : BddAE P f) (hg : BddAE P g) : BddAE P (fun z => f z - g z) := by
  simpa [sub_eq_add_neg] using hf.add hg.neg

lemma mul (hf : BddAE P f) (hg : BddAE P g) : BddAE P (fun z => f z * g z) := by
  obtain ⟨hf, C, hC⟩ := hf; obtain ⟨hg, D, hD⟩ := hg
  refine ⟨hf.mul hg, C * D, ?_⟩
  filter_upwards [hC, hD] with z a b
  rw [abs_mul]
  exact mul_le_mul a b (abs_nonneg _) ((abs_nonneg _).trans a)

lemma sq (hf : BddAE P f) : BddAE P (fun z => f z ^ 2) := by
  simpa [pow_two] using hf.mul hf

lemma div_of_le {δ : ℝ} (hδ : 0 < δ) (hf : BddAE P f) (hg : AEStronglyMeasurable g P)
    (h : ∀ᵐ z ∂P, δ ≤ g z) : BddAE P (fun z => f z / g z) := by
  obtain ⟨hf, C, hC⟩ := hf
  refine ⟨(hf.aemeasurable.div hg.aemeasurable).aestronglyMeasurable, C / δ, ?_⟩
  filter_upwards [hC, h] with z a b
  have hg0 : 0 < g z := hδ.trans_le b
  rw [abs_div, abs_of_pos hg0]
  exact div_le_div₀ ((abs_nonneg _).trans a) a hδ b

lemma integrable [IsFiniteMeasure P] (hf : BddAE P f) : Integrable f P := by
  obtain ⟨hf, C, hC⟩ := hf
  exact Integrable.of_bound hf C (by simpa [Real.norm_eq_abs] using hC)

lemma memLp [IsFiniteMeasure P] (hf : BddAE P f) (p : ENNReal) : MemLp f p P := by
  obtain ⟨hf, C, hC⟩ := hf
  exact MemLp.of_bound hf C (by simpa [Real.norm_eq_abs] using hC)

lemma mono_ac {P' : Measure (Obs 𝒳)} (h : P' ≪ P) (hf : BddAE P f) : BddAE P' f := by
  obtain ⟨hf, C, hC⟩ := hf
  exact ⟨hf.mono_ac h, C, h.ae_le hC⟩

lemma congr (hf : BddAE P f) (h : f =ᵐ[P] g) : BddAE P g := by
  obtain ⟨hf, C, hC⟩ := hf
  refine ⟨hf.congr h, C, ?_⟩
  filter_upwards [hC, h] with z a b
  rwa [← b]

lemma of_measurable {C : ℝ} (hf : Measurable f) (h : ∀ z, |f z| ≤ C) : BddAE P f :=
  ⟨hf.aestronglyMeasurable, C, ae_of_all _ h⟩

end BddAE

variable {P : Measure (Obs 𝒳)}

lemma bddAE_ind (w : Bool) : BddAE P (ind (𝒳 := 𝒳) w) :=
  BddAE.of_measurable (measurable_ind w) (abs_ind_le w)

lemma bddAE_outcome {C : ℝ} (hY : ∀ᵐ z ∂P, |z.2.2| ≤ C) : BddAE P fun z : Obs 𝒳 => z.2.2 :=
  ⟨measurable_outcome.aestronglyMeasurable, C, hY⟩

lemma integrable_add' {f g : Obs 𝒳 → ℝ} (hf : Integrable f P) (hg : Integrable g P) :
    Integrable (fun z => f z + g z) P := hf.add hg

lemma integrable_sub' {f g : Obs 𝒳 → ℝ} (hf : Integrable f P) (hg : Integrable g P) :
    Integrable (fun z => f z - g z) P := hf.sub hg

/-- Pull-out property in integrated form. -/
lemma integral_mul_condExp [IsFiniteMeasure P] {A G : Obs 𝒳 → ℝ}
    (hA : StronglyMeasurable[mX 𝒳] A) (hAG : Integrable (fun z => A z * G z) P)
    (hG : Integrable G P) :
    ∫ z, A z * G z ∂P = ∫ z, A z * (P[G | mX 𝒳]) z ∂P := by
  have h : P[A * G | mX 𝒳] =ᵐ[P] A * P[G | mX 𝒳] :=
    condExp_mul_of_stronglyMeasurable_left hA hAG hG
  calc ∫ z, A z * G z ∂P = ∫ z, (P[A * G | mX 𝒳]) z ∂P := (integral_condExp mX_le).symm
    _ = ∫ z, A z * (P[G | mX 𝒳]) z ∂P := integral_congr_ae h

lemma setIntegral_mul_condExp [IsFiniteMeasure P] {A G : Obs 𝒳 → ℝ} {s : Set (Obs 𝒳)}
    (hs : MeasurableSet[mX 𝒳] s)
    (hA : StronglyMeasurable[mX 𝒳] A) (hAG : Integrable (fun z => A z * G z) P)
    (hG : Integrable G P) :
    ∫ z in s, A z * G z ∂P = ∫ z in s, A z * (P[G | mX 𝒳]) z ∂P := by
  have h : P[A * G | mX 𝒳] =ᵐ[P] A * P[G | mX 𝒳] :=
    condExp_mul_of_stronglyMeasurable_left hA hAG hG
  calc ∫ z in s, A z * G z ∂P = ∫ z in s, (P[A * G | mX 𝒳]) z ∂P :=
        (setIntegral_condExp mX_le hAG hs).symm
    _ = ∫ z in s, A z * (P[G | mX 𝒳]) z ∂P :=
        setIntegral_congr_ae (mX_le _ hs) (h.mono fun z hz _ => hz)

lemma integral_mul_condExp_of_bdd [IsFiniteMeasure P] {A G : Obs 𝒳 → ℝ}
    (hA : StronglyMeasurable[mX 𝒳] A) (hAb : BddAE P A) (hG : Integrable G P) :
    ∫ z, A z * G z ∂P = ∫ z, A z * (P[G | mX 𝒳]) z ∂P := by
  obtain ⟨hAm, C, hC⟩ := hAb
  exact integral_mul_condExp hA (hG.bdd_mul hAm (by simpa [Real.norm_eq_abs] using hC)) hG

/-! ### Nuisance functions of a finite measure -/

section nuisance

variable [IsFiniteMeasure P] {w : Bool} {C : ℝ}

lemma stronglyMeasurable_prop : StronglyMeasurable[mX 𝒳] (prop P w) := stronglyMeasurable_condExp

lemma stronglyMeasurable_jointReg : StronglyMeasurable[mX 𝒳] (jointReg P w) :=
  stronglyMeasurable_condExp

lemma stronglyMeasurable_reg : StronglyMeasurable[mX 𝒳] (reg P w) :=
  (stronglyMeasurable_jointReg.measurable.div stronglyMeasurable_prop.measurable).stronglyMeasurable

lemma stronglyMeasurable_cate : StronglyMeasurable[mX 𝒳] (cate P) :=
  stronglyMeasurable_reg.sub stronglyMeasurable_reg

lemma integrable_ind : Integrable (ind (𝒳 := 𝒳) w) P := (bddAE_ind w).integrable

lemma bddAE_indY (hY : ∀ᵐ z ∂P, |z.2.2| ≤ C) : BddAE P fun z : Obs 𝒳 => ind w z * z.2.2 :=
  (bddAE_ind w).mul (bddAE_outcome hY)

lemma prop_nonneg : ∀ᵐ z ∂P, 0 ≤ prop P w z :=
  condExp_nonneg (ae_of_all _ fun z => ind_nonneg w z)

lemma prop_true_add_false : ∀ᵐ z ∂P, prop P true z + prop P false z = 1 := by
  have h := condExp_add (integrable_ind (P := P) (w := true)) (integrable_ind (w := false)) (mX 𝒳)
  have h1 : (ind true + ind false : Obs 𝒳 → ℝ) = fun _ => 1 := by
    funext z; simp [ind_true_add_false]
  rw [h1, condExp_const mX_le] at h
  filter_upwards [h] with z hz
  simpa [prop] using hz.symm

lemma prop_false_eq : ∀ᵐ z ∂P, prop P false z = 1 - prop P true z := by
  filter_upwards [prop_true_add_false (P := P)] with z hz; linarith

lemma prop_le_one : ∀ᵐ z ∂P, prop P w z ≤ 1 := by
  filter_upwards [prop_true_add_false (P := P), prop_nonneg (P := P) (w := true),
    prop_nonneg (P := P) (w := false)] with z h1 h2 h3
  cases w <;> linarith

lemma bddAE_prop : BddAE P (prop P w) := by
  refine ⟨(stronglyMeasurable_prop.mono mX_le).aestronglyMeasurable, 1, ?_⟩
  filter_upwards [prop_nonneg (P := P) (w := w), prop_le_one (P := P) (w := w)] with z a b
  rwa [abs_of_nonneg a]

/-- `|E[1{W = w} G | X]| ≤ K E[1{W = w} | X]` for `|G| ≤ K`. -/
lemma abs_condExp_ind_mul_le {G : Obs 𝒳 → ℝ} {K : ℝ} (hG : AEStronglyMeasurable G P)
    (hK : ∀ᵐ z ∂P, |G z| ≤ K) :
    ∀ᵐ z ∂P, |(P[fun z => ind w z * G z | mX 𝒳]) z| ≤ K * prop P w z := by
  have hf : Integrable (fun z : Obs 𝒳 => ind w z * G z) P :=
    ((bddAE_ind w).mul ⟨hG, K, hK⟩).integrable
  have hg : Integrable (K • ind (𝒳 := 𝒳) w) P := (integrable_ind (w := w)).smul K
  have h1 : (fun z : Obs 𝒳 => ind w z * G z) ≤ᵐ[P] K • ind w := by
    filter_upwards [hK] with z hz
    have := (le_abs_self _).trans hz
    simpa [mul_comm] using mul_le_mul_of_nonneg_left this (ind_nonneg w z)
  have h2 : (-fun z : Obs 𝒳 => ind w z * G z) ≤ᵐ[P] K • ind w := by
    filter_upwards [hK] with z hz
    have := (neg_le_abs _).trans hz
    simpa [mul_comm] using mul_le_mul_of_nonneg_left this (ind_nonneg w z)
  have e1 := condExp_mono (m := mX 𝒳) hf hg h1
  have e2 := condExp_mono (m := mX 𝒳) hf.neg hg h2
  have e3 := condExp_smul (μ := P) K (ind (𝒳 := 𝒳) w) (mX 𝒳)
  have e4 := condExp_neg (μ := P) (fun z : Obs 𝒳 => ind w z * G z) (mX 𝒳)
  filter_upwards [e1, e2, e3, e4] with z a b c d
  rw [c] at a b
  rw [d] at b
  simp only [Pi.smul_apply, smul_eq_mul, Pi.neg_apply] at a b
  exact abs_le.mpr ⟨by simpa [prop] using neg_le.mp b, by simpa [prop] using a⟩

lemma abs_jointReg_le (hY : ∀ᵐ z ∂P, |z.2.2| ≤ C) :
    ∀ᵐ z ∂P, |jointReg P w z| ≤ C * prop P w z :=
  abs_condExp_ind_mul_le measurable_outcome.aestronglyMeasurable hY

/-- A conditional expectation of a bounded function is bounded. -/
lemma BddAE.condExp {f : Obs 𝒳 → ℝ} (hf : BddAE P f) : BddAE P (P[f | mX 𝒳]) := by
  obtain ⟨_, K, hK⟩ := hf
  exact ⟨(stronglyMeasurable_condExp.mono mX_le).aestronglyMeasurable, K,
    ae_bdd_abs_condExp_of_ae_bdd_abs hK⟩

lemma reg_mul_prop (hY : ∀ᵐ z ∂P, |z.2.2| ≤ C) :
    ∀ᵐ z ∂P, reg P w z * prop P w z = jointReg P w z := by
  filter_upwards [abs_jointReg_le (w := w) hY] with z h
  by_cases h0 : prop P w z = 0
  · rw [h0] at h ⊢
    have : jointReg P w z = 0 := abs_nonpos_iff.mp (by simpa using h)
    simp [this]
  · simp [reg, h0]

lemma abs_reg_le (hY : ∀ᵐ z ∂P, |z.2.2| ≤ C) : ∀ᵐ z ∂P, |reg P w z| ≤ C := by
  filter_upwards [abs_jointReg_le (w := w) hY, prop_nonneg (P := P) (w := w), hY] with z h hp hy
  have hC : 0 ≤ C := (abs_nonneg _).trans hy
  rcases hp.eq_or_lt with h0 | h0
  · simp [reg, ← h0, hC]
  · rw [reg, abs_div, abs_of_pos h0, div_le_iff₀ h0]; exact h

lemma bddAE_reg (hY : ∀ᵐ z ∂P, |z.2.2| ≤ C) : BddAE P (reg P w) :=
  ⟨(stronglyMeasurable_reg.mono mX_le).aestronglyMeasurable, C, abs_reg_le hY⟩

lemma bddAE_cate (hY : ∀ᵐ z ∂P, |z.2.2| ≤ C) : BddAE P (cate P) :=
  (bddAE_reg hY).sub (bddAE_reg hY)

/-- `E[1{W = w} (Y - r(X)) | X] = E[1{W = w} Y | X] - r(X) E[1{W = w} | X]`. -/
lemma condExp_ind_resid (hY : ∀ᵐ z ∂P, |z.2.2| ≤ C) {r : Obs 𝒳 → ℝ}
    (hr : StronglyMeasurable[mX 𝒳] r) (hrb : BddAE P r) :
    P[fun z => ind w z * (z.2.2 - r z) | mX 𝒳] =ᵐ[P]
      fun z => jointReg P w z - r z * prop P w z := by
  have e : (fun z : Obs 𝒳 => ind w z * (z.2.2 - r z))
      = (fun z => ind w z * z.2.2) - (r * ind w) := by
    funext z; simp only [Pi.sub_apply, Pi.mul_apply]; ring
  rw [e]
  have hri : Integrable (r * ind w) P := (hrb.mul (bddAE_ind w)).integrable
  have h1 := condExp_sub (bddAE_indY (w := w) hY).integrable hri (mX 𝒳)
  have h2 := condExp_mul_of_stronglyMeasurable_left hr hri (integrable_ind (w := w))
  filter_upwards [h1, h2] with z a b
  rw [a, Pi.sub_apply, b]
  rfl

lemma integral_mul_ind_resid (hY : ∀ᵐ z ∂P, |z.2.2| ≤ C) {A r : Obs 𝒳 → ℝ}
    (hA : StronglyMeasurable[mX 𝒳] A) (hAb : BddAE P A)
    (hr : StronglyMeasurable[mX 𝒳] r) (hrb : BddAE P r) :
    ∫ z, A z * (ind w z * (z.2.2 - r z)) ∂P
      = ∫ z, A z * (jointReg P w z - r z * prop P w z) ∂P := by
  rw [integral_mul_condExp_of_bdd hA hAb
    ((bddAE_ind w).mul ((bddAE_outcome hY).sub hrb)).integrable]
  refine integral_congr_ae ?_
  filter_upwards [condExp_ind_resid (w := w) hY hr hrb] with z hz
  rw [hz]

end nuisance

end PEHE
