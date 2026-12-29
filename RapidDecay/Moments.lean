module

public import RapidDecay.Defs
public import RapidDecay.Primitive

/-!
# Exponential moments and tails

`EM g` means that `g(x) e^{b|x|}` is integrable for every `b`. This is condition (1.5), see
`expMoments_iff`. For such functions we study the tails `tail g x = ∫_x^∞ g`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology Set

namespace RapidDecay

variable {𝕜 : Type*} [RCLike 𝕜]

/-- All exponential moments of `g` are finite. -/
def EM (g : ℝ → 𝕜) : Prop :=
  AEStronglyMeasurable g ∧ ∀ b : ℝ, Integrable fun x => ‖g x‖ * Real.exp (b * |x|)

theorem integrable_exp_neg_abs' : Integrable fun x : ℝ => Real.exp (-|x|) := by
  rw [← integrableOn_univ, ← Iic_union_Ioi (a := (0 : ℝ)), integrableOn_union]
  constructor
  · refine (integrableOn_exp_Iic 0).congr_fun (fun x hx => ?_) measurableSet_Iic
    simp [abs_of_nonpos (mem_Iic.1 hx)]
  · refine (integrableOn_exp_neg_Ioi 0).congr_fun (fun x hx => ?_) measurableSet_Ioi
    simp [abs_of_pos (mem_Ioi.1 hx)]

/-- `V ∈ L¹_loc(ℝ)` and for every `N > 0` there are `C` and `X` with `|V(x)| ≤ C e^{-N|x|}` for almost
all `|x| ≥ X`. The inverse scattering theorem produces potentials with this property. -/
def SuperexpDecreasing (V : ℝ → ℝ) : Prop :=
  LocallyIntegrable V ∧ ∀ N : ℝ, 0 < N → ∃ C X : ℝ, ∀ᵐ x : ℝ, X ≤ |x| →
    |V x| ≤ C * Real.exp (-N * |x|)

theorem SuperexpDecreasing.em {V : ℝ → ℝ} (hV : SuperexpDecreasing V) : EM V := by
  refine ⟨hV.1.aestronglyMeasurable, fun b => ?_⟩
  obtain ⟨C, X, hC⟩ := hV.2 (|b| + 1) (by positivity)
  have h1 : Integrable fun x => (Icc (-X) X).indicator (fun x => ‖V x‖ * Real.exp (b * |x|)) x := by
    rw [integrable_indicator_iff measurableSet_Icc]
    have : LocallyIntegrable fun x => ‖V x‖ := hV.1.mono hV.1.aestronglyMeasurable.norm (by simp)
    exact (this.mul_continuous (g := fun x : ℝ => Real.exp (b * |x|))
      (by fun_prop)).integrableOn_isCompact isCompact_Icc
  have h2 : Integrable fun x : ℝ => |C| * Real.exp (-|x|) := integrable_exp_neg_abs'.const_mul _
  have hm : Measurable fun x : ℝ => Real.exp (b * |x|) := by fun_prop
  refine (h1.add h2).mono' (hV.1.aestronglyMeasurable.norm.mul hm.aestronglyMeasurable) ?_
  filter_upwards [hC] with x hx
  simp only [norm_mul, Real.norm_eq_abs, Real.abs_exp, Pi.add_apply, abs_abs]
  by_cases h : x ∈ Icc (-X) X
  · rw [indicator_of_mem h]; exact le_add_of_nonneg_right (by positivity)
  · rw [indicator_of_notMem h, zero_add]
    have hx' : X ≤ |x| := by
      by_contra h'
      exact h (abs_le.1 (not_le.1 h').le)
    calc |V x| * Real.exp (b * |x|)
        ≤ |C| * Real.exp (-(|b| + 1) * |x|) * Real.exp (|b| * |x|) := by
          have h3 := hx hx'
          have h4 : C * Real.exp (-(|b| + 1) * |x|) ≤ |C| * Real.exp (-(|b| + 1) * |x|) := by
            gcongr; exact le_abs_self _
          have h5 := le_abs_self b
          gcongr
          exact h3.trans h4
      _ = _ := by rw [mul_assoc, ← Real.exp_add]; ring_nf

namespace EM

variable {g f : ℝ → 𝕜}

theorem integrable (hg : EM g) : Integrable g :=
  (integrable_norm_iff hg.1).1 (by simpa using hg.2 0)

theorem mul_bdd (hg : EM g) (hf : AEStronglyMeasurable f) {C a : ℝ}
    (h : ∀ x, ‖f x‖ ≤ C * Real.exp (a * |x|)) : EM fun x => g x * f x := by
  refine ⟨hg.1.mul hf, fun b => ?_⟩
  have hm : Measurable fun x : ℝ => Real.exp (b * |x|) := by fun_prop
  refine ((hg.2 (a + b)).mul_const C).mono'
    ((hg.1.mul hf).norm.mul hm.aestronglyMeasurable) (Eventually.of_forall fun x => ?_)
  simp only [norm_mul, Real.norm_eq_abs, Real.abs_exp, abs_norm]
  calc ‖g x‖ * ‖f x‖ * Real.exp (b * |x|)
      ≤ ‖g x‖ * (C * Real.exp (a * |x|)) * Real.exp (b * |x|) := by gcongr; exact h x
    _ = _ := by rw [add_mul, Real.exp_add]; ring

theorem neg_arg (hg : EM g) : EM fun x => g (-x) :=
  ⟨hg.1.comp_measurePreserving (Measure.measurePreserving_neg _), fun b => by
    simpa using (hg.2 b).comp_neg⟩

theorem ofReal {V : ℝ → ℝ} (hV : EM V) : EM fun x => (V x : ℂ) :=
  ⟨Complex.continuous_ofReal.comp_aestronglyMeasurable hV.1, fun b => by simpa using hV.2 b⟩

theorem mul_exp (hg : EM g) (c : ℝ) : Integrable fun x => ‖g x‖ * Real.exp (c * x) := by
  have hm : Measurable fun x : ℝ => Real.exp (c * x) := by fun_prop
  refine (hg.2 |c|).mono' (hg.1.norm.mul hm.aestronglyMeasurable)
    (Eventually.of_forall fun x => ?_)
  simp only [norm_mul, Real.abs_exp, Real.norm_eq_abs, abs_norm]
  have := (le_abs_self _).trans (abs_mul c x).le
  gcongr

end EM

/-- The tail `∫_x^∞ g`. -/
def tail (g : ℝ → 𝕜) (x : ℝ) : 𝕜 := ∫ y in Ioi x, g y

section tail

variable {g : ℝ → 𝕜}

theorem isPrim_tail (hg : Integrable g) : IsPrim (tail g) (fun x => -g x) := by
  refine ⟨hg.neg.locallyIntegrable, fun a b => ?_⟩
  rw [tail, tail, intervalIntegral.integral_neg,
    ← intervalIntegral.integral_interval_add_Ioi (a := a) (b := b) hg.integrableOn hg.integrableOn]
  ring

theorem tendsto_tail (hg : Integrable g) : Tendsto (tail g) atTop (𝓝 0) := by
  have h1 := intervalIntegral_tendsto_integral_Ioi (μ := volume) 0 hg.integrableOn tendsto_id
  have h2 := h1.const_sub (tail g 0)
  rw [show tail g 0 - ∫ x in Ioi 0, g x = 0 from sub_self _] at h2
  refine h2.congr fun x => ?_
  rw [tail, tail, ← intervalIntegral.integral_interval_add_Ioi (a := 0) (b := x)
    hg.integrableOn hg.integrableOn, id]
  ring

theorem tail_nonneg {g : ℝ → ℝ} (hg : ∀ x, 0 ≤ g x) (x : ℝ) : 0 ≤ tail g x :=
  setIntegral_nonneg measurableSet_Ioi fun y _ => hg y

theorem tail_anti {g : ℝ → ℝ} (hg : ∀ x, 0 ≤ g x) (hi : Integrable g) : Antitone (tail g) :=
  fun _ _ h => setIntegral_mono_set hi.integrableOn (Eventually.of_forall hg)
    (Eventually.of_forall fun _ hy => Ioi_subset_Ioi h hy)

theorem tail_le {g : ℝ → ℝ} (hg : ∀ x, 0 ≤ g x) (hi : Integrable g) (x : ℝ) :
    tail g x ≤ ∫ y, g y := setIntegral_le_integral hi (Eventually.of_forall hg)

/-- The ordered integral: `∫_x^∞ g T^n = T(x)^{n+1} / (n+1)`, where `T` is the tail of `g`. -/
theorem integral_mul_tail_pow {g : ℝ → ℝ} (hg : ∀ x, 0 ≤ g x) (hi : Integrable g) (n : ℕ)
    (x : ℝ) :
    IntegrableOn (fun y => g y * tail g y ^ n) (Ioi x) ∧
      ∫ y in Ioi x, g y * tail g y ^ n = tail g x ^ (n + 1) / (n + 1) := by
  have hp := isPrim_tail hi
  have h1 : Integrable fun y => g y * tail g y ^ n := by
    refine (hi.mul_const ((∫ y, g y) ^ n)).mono' (hi.1.mul
      (hp.continuous.pow n).aestronglyMeasurable) (Eventually.of_forall fun y => ?_)
    have := tail_nonneg hg y
    rw [Real.norm_of_nonneg (mul_nonneg (hg y) (by positivity))]
    have := hg y
    gcongr
    exact tail_le hg hi y
  refine ⟨h1.integrableOn, ?_⟩
  have h2 := intervalIntegral_tendsto_integral_Ioi (μ := volume) x h1.integrableOn tendsto_id
  refine tendsto_nhds_unique h2 ?_
  have h3 : Tendsto (fun b => (tail g x ^ (n + 1) - tail g b ^ (n + 1)) / (n + 1)) atTop
      (𝓝 ((tail g x ^ (n + 1) - 0 ^ (n + 1)) / (n + 1))) :=
    (((tendsto_tail hi).pow (n + 1)).const_sub _).div_const _
  simp only [ne_eq, Nat.succ_ne_zero, not_false_eq_true, zero_pow, sub_zero] at h3
  refine h3.congr fun b => ?_
  have h4 := (hp.pow n).eq x b
  rw [intervalIntegral.integral_const_mul] at h4
  have h5 : ∫ y in x..b, tail g y ^ n * -g y = -∫ y in x..b, g y * tail g y ^ n := by
    rw [← intervalIntegral.integral_neg]; congr 1; ext y; ring
  rw [h5] at h4
  rw [div_eq_iff (by positivity), id]
  linarith

end tail

end RapidDecay
