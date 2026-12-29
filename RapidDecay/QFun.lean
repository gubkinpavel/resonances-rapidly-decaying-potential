module

public import RapidDecay.StripO
public import RapidDecay.Laplace
public import RapidDecay.Factor

/-!
# An entire function comparable to `(1+k²)⁻¹` on the real line
-/

@[expose] public section

noncomputable section

open scoped ComplexConjugate
open MeasureTheory Filter Topology Complex Set

namespace RapidDecay

/-- The properties of `Q = (1 - θ)/(1 + k²)`. -/
structure QF (β : ℝ) (Q θ : ℂ → ℂ) : Prop where
  dQ : Differentiable ℂ Q
  eq : ∀ k, (1 + k ^ 2) * Q k = 1 - θ k
  even : ∀ k, Q (-k) = Q k
  sym : ∀ k, Q (-conj k) = conj (Q k)
  decθ : StripO 3 θ
  real : ∃ c : ℝ, 0 < c ∧ ∀ u : ℝ, c ≤ (1 + u ^ 2) * (Q u).re
  axis : ∀ y : ℝ, 0 < y → y ≠ 1 → 0 < (Q (y * I)).re
  growth : ∃ C : ℝ, 0 ≤ C ∧ ∀ k, (1 + ‖k‖) ^ 2 * ‖Q k‖ ≤ C * Real.exp (β * |k.im|)

/-- Division by a linear factor. -/
theorem exists_div_linear {f : ℂ → ℂ} (hf : Differentiable ℂ f) {a : ℂ} (h0 : f a = 0) :
    ∃ g : ℂ → ℂ, Differentiable ℂ g ∧ ∀ k, (k - a) * g k = f k := by
  refine ⟨dslope f a, ?_, fun k => ?_⟩
  · rw [← differentiableOn_univ, differentiableOn_dslope univ_mem]; exact hf.differentiableOn
  · have := sub_smul_dslope f a k
    rwa [h0, sub_zero, smul_eq_mul] at this

/-- The even part `∫ f(t) cos(kt) dt`. -/
def lapE (f : ℝ → ℝ) (k : ℂ) : ℂ := (lap f (-I * k) + lap f (I * k)) / 2

variable {t₀ T : ℝ} {f : ℝ → ℝ}

theorem lapE_eq (hf : SmoothOn t₀ T f) (k : ℂ) : lapE f k = ∫ t, (f t : ℂ) * Complex.cos (k * t) := by
  unfold lapE lap
  rw [← integral_add (hf.integrable_lap _) (hf.integrable_lap _), ← integral_div]
  congr 1; ext t
  rw [Complex.cos, show -(-I * k) * (t : ℂ) = k * t * I by ring,
    show -(I * k) * (t : ℂ) = -(k * t) * I by ring]; ring

theorem lapE_axis (hf : SmoothOn t₀ T f) (y : ℝ) :
    lapE f (y * I) = ((∫ t, f t * Real.cosh (y * t) : ℝ) : ℂ) := by
  rw [lapE_eq hf, ← integral_complex_ofReal]
  congr 1; ext t
  rw [show (y : ℂ) * I * t = ((y * t : ℝ) : ℂ) * I by push_cast; ring, cos_mul_I]
  push_cast; rfl

theorem lapE_real (hf : SmoothOn t₀ T f) (u : ℝ) :
    lapE f u = ((∫ t, f t * Real.cos (u * t) : ℝ) : ℂ) := by
  rw [lapE_eq hf, ← integral_complex_ofReal]
  congr 1; ext t; push_cast; rfl

/-- Integrals against a positive function are positive. -/
theorem integral_mul_pos (hf : SmoothOn t₀ T f) (h0 : ∀ t, 0 ≤ f t) (h1 : ∫ t, f t = 1) {g : ℝ → ℝ}
    (hg : Continuous g) (hpos : ∀ t ∈ Icc t₀ T, 0 < g t) : 0 < ∫ t, f t * g t := by
  have hc := hf.smooth.continuous
  have hnn : ∀ t, 0 ≤ f t * g t := fun t => by
    by_cases ht : t ∈ Icc t₀ T
    · exact mul_nonneg (h0 t) (hpos t ht).le
    · rw [hf.supp t ht, zero_mul]
  refine (hc.mul hg).integral_pos_of_hasCompactSupport_nonneg_ne_zero (hf.compact.mul_right) hnn
    (x := Classical.choose (show ∃ t, f t ≠ 0 by
      by_contra h2; push Not at h2
      simp [h2] at h1)) ?_
  have h2 := Classical.choose_spec (show ∃ t, f t ≠ 0 by
      by_contra h2; push Not at h2
      simp [h2] at h1)
  refine mul_ne_zero h2 (hpos _ ?_).ne'
  by_contra h3; exact h2 (hf.supp _ h3)

theorem SmoothOn.integrable_mul (hf : SmoothOn t₀ T f) {g : ℝ → ℝ} (hg : Continuous g) :
    Integrable fun t => f t * g t :=
  (hf.smooth.continuous.mul hg).integrable_of_hasCompactSupport hf.compact.mul_right

theorem dense_one_add_sq : Dense {k : ℂ | 1 + k ^ 2 ≠ 0} := by
  have : {k : ℂ | 1 + k ^ 2 ≠ 0} = ({I, -I} : Set ℂ)ᶜ := by
    ext k
    simp only [mem_ofPred, mem_compl_iff, mem_insert_iff, mem_singleton_iff, ne_eq]
    rw [show 1 + k ^ 2 = (k - I) * (k - -I) by linear_combination I_sq, mul_eq_zero, sub_eq_zero,
      sub_eq_zero]
  rw [this]; exact (Set.toFinite _).countable.dense_compl ℝ

/-- Bounds for the transform `lapE f`. -/
theorem lapE_bound {β : ℝ} (hβ : 0 < β) (hf : SmoothOn (β / 4) β f) (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ k, ‖k‖ ^ n * ‖lapE f k‖ ≤ C * Real.exp (β * |k.im|) := by
  obtain ⟨C, hC0, hC⟩ := SmoothOn.decay n hf
  have hem : ∀ z : ℂ, em (β / 4) β z ≤ Real.exp (β * |z.re|) := fun z => by
    refine Real.exp_le_exp.2 (max_le ?_ ?_)
    · calc -(β / 4) * z.re = β / 4 * -z.re := by ring
        _ ≤ β / 4 * |z.re| := by gcongr; exact neg_le_abs _
        _ ≤ _ := by gcongr; linarith
    · calc -β * z.re = β * -z.re := by ring
        _ ≤ _ := by gcongr; exact neg_le_abs _
  refine ⟨C, hC0, fun k => ?_⟩
  have i1 := (hC (-I * k)).trans (mul_le_mul_of_nonneg_left (hem _) hC0)
  have i2 := (hC (I * k)).trans (mul_le_mul_of_nonneg_left (hem _) hC0)
  have r1 : (-I * k).re = k.im := by simp
  have r2 : (I * k).re = -k.im := by simp
  rw [r1, norm_mul, norm_neg, norm_I, one_mul] at i1
  rw [r2, abs_neg, norm_mul, norm_I, one_mul] at i2
  rw [lapE, norm_div, norm_ofNat]
  have h3 := norm_add_le (lap f (-I * k)) (lap f (I * k))
  calc _ ≤ ‖k‖ ^ n * ((‖lap f (-I * k)‖ + ‖lap f (I * k)‖) / 2) := by
        gcongr
    _ = (‖k‖ ^ n * ‖lap f (-I * k)‖ + ‖k‖ ^ n * ‖lap f (I * k)‖) / 2 := by ring
    _ ≤ _ := by linarith

/-- The sign of `Q` on the imaginary axis. -/
theorem axis_sign (hf : SmoothOn t₀ T f) (h0 : ∀ t, 0 ≤ f t) (h1 : ∫ t, f t = 1) {N : ℝ}
    (hN : N = ∫ t, f t * Real.cosh t) (hNpos : 0 < N) {y q : ℝ} (hy : 0 < y) (hy1 : y ≠ 1)
    (h2 : (1 - y ^ 2) * q = 1 - (∫ t, f t * Real.cosh (y * t)) / N) : 0 < q := by
  have e3 : 1 - (∫ t, f t * Real.cosh (y * t)) / N =
      (∫ t, f t * (Real.cosh t - Real.cosh (y * t))) / N := by
    simp_rw [mul_sub]
    rw [integral_sub (hf.integrable_mul Real.continuous_cosh) (hf.integrable_mul (by fun_prop)), ← hN, sub_div,
      div_self hNpos.ne']
  rw [e3] at h2
  rcases lt_or_gt_of_ne hy1 with h | h
  · have := integral_mul_pos hf h0 h1 (g := fun t => Real.cosh t - Real.cosh (y * t))
      (by fun_prop) fun t ht => by
        have ht0 := hf.pos.trans_le ht.1
        rw [sub_pos, Real.cosh_lt_cosh, abs_of_pos ht0, abs_of_pos (mul_pos hy ht0)]
        nlinarith
    have h4 : 0 < (1 - y ^ 2) * q := by rw [h2]; positivity
    exact pos_of_mul_pos_right h4 (by nlinarith)
  · have := integral_mul_pos hf h0 h1 (g := fun t => Real.cosh (y * t) - Real.cosh t)
      (by fun_prop) fun t ht => by
        have ht0 := hf.pos.trans_le ht.1
        rw [sub_pos, Real.cosh_lt_cosh, abs_of_pos ht0, abs_of_pos (mul_pos hy ht0)]
        nlinarith
    have h4 : 0 < (y ^ 2 - 1) * q := by
      have e5 : (y ^ 2 - 1) * q =
          (∫ t, f t * (Real.cosh (y * t) - Real.cosh t)) / N := by
        have e6 : ∫ t, f t * (Real.cosh (y * t) - Real.cosh t) =
            -∫ t, f t * (Real.cosh t - Real.cosh (y * t)) := by
          rw [← integral_neg]; congr 1; ext t; ring
        rw [e6, neg_div, ← h2]; ring
      rw [e5]; positivity
    exact pos_of_mul_pos_right h4 (by nlinarith)

/-- The growth of `Q = (1 - θ)/(1 + k²)`. -/
theorem quot_growth {β C : ℝ} (hβ : 0 < β) (hC0 : 0 ≤ C) {Q θ : ℂ → ℂ} (hQc : Continuous Q)
    (hQ : ∀ k, (1 + k ^ 2) * Q k = 1 - θ k) (hC : ∀ k, ‖θ k‖ ≤ C * Real.exp (β * |k.im|)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ k, (1 + ‖k‖) ^ 2 * ‖Q k‖ ≤ C * Real.exp (β * |k.im|) := by
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : ℂ) 2).exists_bound_of_continuousOn
    hQc.continuousOn
  refine ⟨max (9 * M) (4 * (1 + C)), le_max_of_le_right (by positivity), fun k => ?_⟩
  have hE : 1 ≤ Real.exp (β * |k.im|) := Real.one_le_exp (by positivity)
  rcases le_total ‖k‖ 2 with h | h
  · have h2 := hM k (by simpa using h)
    have hM0 := (norm_nonneg _).trans h2
    calc (1 + ‖k‖) ^ 2 * ‖Q k‖ ≤ (1 + 2) ^ 2 * M := by gcongr
      _ = 9 * M * 1 := by ring
      _ ≤ _ := by gcongr; exact le_max_left _ _
  · have h2 : ‖1 - θ k‖ ≤ (1 + C) * Real.exp (β * |k.im|) := by
      have h3 := hC k
      calc _ ≤ 1 + ‖θ k‖ := (norm_sub_le _ _).trans (by simp)
        _ ≤ Real.exp (β * |k.im|) + C * Real.exp (β * |k.im|) := add_le_add hE h3
        _ = _ := by ring
    have h3 : ‖k‖ ^ 2 - 1 ≤ ‖1 + k ^ 2‖ := by
      have := norm_sub_le_norm_add (k ^ 2) 1
      rw [norm_pow, norm_one, add_comm (k ^ 2)] at this; exact this
    have h4 : (1 + ‖k‖) ^ 2 ≤ 4 * ‖1 + k ^ 2‖ := by nlinarith
    calc (1 + ‖k‖) ^ 2 * ‖Q k‖ ≤ 4 * ‖1 + k ^ 2‖ * ‖Q k‖ := by gcongr
      _ = 4 * ‖1 - θ k‖ := by rw [← hQ, norm_mul]; ring
      _ ≤ 4 * (1 + C) * Real.exp (β * |k.im|) := by rw [mul_assoc]; gcongr
      _ ≤ _ := by gcongr; exact le_max_right _ _

theorem exists_QF {β : ℝ} (hβ : 0 < β) : ∃ Q θ, QF β Q θ := by
  obtain ⟨f, hf, h0, h1⟩ := exists_kernel hβ
  have dE : Differentiable ℂ (lapE f) := by
    have := hf.differentiable_lap
    unfold lapE; fun_prop
  have hint : ∀ g : ℝ → ℝ, Continuous g → Integrable fun t => f t * g t := fun g hg =>
    hf.integrable_mul hg
  have hax := lapE_axis hf
  have hre := lapE_real hf
  set N := ∫ t, f t * Real.cosh t
  have hN : 1 < N := by
    have := integral_mul_pos hf h0 h1 (g := fun t => Real.cosh t - 1) (by fun_prop) fun t ht => by
      have : 1 < Real.cosh t := Real.one_lt_cosh.2 (hf.pos.trans_le ht.1).ne'
      linarith
    simp_rw [mul_sub, mul_one] at this
    rw [integral_sub (hint _ Real.continuous_cosh) hf.integrable, h1] at this
    linarith
  have hN0 : (N : ℂ) ≠ 0 := by exact_mod_cast (by linarith : N ≠ 0)
  set θ : ℂ → ℂ := fun k => lapE f k / N
  have dθ : Differentiable ℂ θ := dE.div_const _
  have eθ : ∀ k, θ (-k) = θ k := fun k => by
    simp only [θ, lapE]
    rw [show -I * -k = I * k by ring, show I * -k = -I * k by ring, add_comm]
  have sθ : ∀ k, θ (-conj k) = conj (θ k) := fun k => by
    simp only [θ, lapE]
    rw [show -I * -conj k = conj (-I * k) by simp, show I * -conj k = conj (I * k) by simp,
      lap_conj, lap_conj, map_div₀, map_div₀, map_add, conj_ofReal, map_ofNat]
  have hθI : θ I = 1 := by
    have := hax 1
    simp only [ofReal_one, one_mul] at this
    simp only [θ]; rw [this]; exact div_self hN0
  obtain ⟨F₁, dF₁, e₁⟩ := exists_div_linear (f := fun k => 1 - θ k) (by fun_prop) (a := I)
    (by rw [hθI, sub_self])
  obtain ⟨Q, dQ, e₂⟩ := exists_div_linear dF₁ (a := -I) (by
    have := e₁ (-I)
    rw [eθ, hθI, sub_self] at this
    refine (mul_eq_zero.1 this).resolve_left ?_
    rw [show -I - I = -(2 * I) by ring]; simp)
  have hQ : ∀ k, (1 + k ^ 2) * Q k = 1 - θ k := fun k => by
    rw [← e₁, ← e₂]; linear_combination Q k * I_sq
  have hd := dense_one_add_sq
  have hQc := dQ.continuous
  have uniq : ∀ g : ℂ → ℂ, Continuous g → (∀ k, (1 + k ^ 2) * g k = 1 - θ k) → g = Q :=
    fun g hg h => Continuous.ext_on hd hg hQc fun k hk =>
      mul_left_cancel₀ (show 1 + k ^ 2 ≠ 0 from hk) (by rw [h, hQ])
  -- bounds for `θ`
  have hθb : ∀ n : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ k, ‖k‖ ^ n * ‖θ k‖ ≤ C * Real.exp (β * |k.im|) := by
    intro n
    obtain ⟨C, hC0, hC⟩ := lapE_bound hβ hf n
    refine ⟨C, hC0, fun k => (mul_le_mul_of_nonneg_left ?_ (by positivity)).trans (hC k)⟩
    rw [norm_div, norm_real, Real.norm_of_nonneg (by linarith)]
    exact div_le_self (norm_nonneg _) hN.le
  refine ⟨Q, θ, dQ, hQ, fun k => congrFun (uniq (fun k => Q (-k)) (by fun_prop) fun k => ?_) k,
    fun k => ?_, ?_, ⟨1 - 1 / N, ?_, fun u => ?_⟩, fun y hy hy1 => ?_, ?_⟩
  · have := hQ (-k); rwa [neg_sq, eθ] at this
  · have := congrFun (uniq (fun k => conj (Q (-conj k))) (by fun_prop) fun k => by
      have h2 := congrArg conj (hQ (-conj k))
      rw [sθ] at h2; simpa using h2) (-conj k)
    simpa using this.symm
  · refine StripO.of_large dθ.continuous fun Y => ?_
    obtain ⟨C, hC0, hC⟩ := hθb 3
    refine ⟨8 * C * Real.exp (β * Y), 1, fun k hk hk1 => ?_⟩
    have h2 : 1 ≤ ‖k‖ := hk1.trans (abs_re_le_norm k)
    have h3 : 0 < ‖k‖ := by linarith
    have h4 : ‖θ k‖ ≤ C * Real.exp (β * Y) / ‖k‖ ^ 3 := by
      rw [le_div_iff₀ (by positivity), mul_comm]
      exact (hC k).trans (by gcongr)
    refine h4.trans ?_
    rw [div_eq_mul_inv]
    calc C * Real.exp (β * Y) * (‖k‖ ^ 3)⁻¹ ≤ C * Real.exp (β * Y) * (((1 + ‖k‖) / 2) ^ 3)⁻¹ := by
          gcongr; linarith
      _ = _ := by rw [div_pow, inv_div]; ring
  · have : 1 / N < 1 := (div_lt_one (by linarith)).2 hN
    linarith
  · have h2 := congrArg re (hQ u)
    have e : (1 + (u : ℂ) ^ 2) * Q u = ((1 + u ^ 2 : ℝ) : ℂ) * Q u := by push_cast; ring
    rw [e, re_ofReal_mul, sub_re, one_re] at h2
    rw [h2]
    simp only [θ]
    rw [hre, ← ofReal_div, ofReal_re]
    have h3 : ∫ t, f t * Real.cos (u * t) ≤ 1 := by
      rw [← h1]
      exact integral_mono (hint _ (by fun_prop)) hf.integrable fun t =>
        mul_le_of_le_one_right (h0 t) (Real.cos_le_one _)
    have : (∫ t, f t * Real.cos (u * t)) / N ≤ 1 / N := by gcongr
    linarith
  · have h2 := congrArg re (hQ (y * I))
    have e : (1 + ((y : ℂ) * I) ^ 2) * Q (y * I) = ((1 - y ^ 2 : ℝ) : ℂ) * Q (y * I) := by
      push_cast; linear_combination y ^ 2 * Q (y * I) * I_sq
    rw [e, re_ofReal_mul, sub_re, one_re] at h2
    simp only [θ] at h2
    rw [hax, ← ofReal_div, ofReal_re] at h2
    exact axis_sign hf h0 h1 rfl (by linarith) hy hy1 h2
  · obtain ⟨C, hC0, hC⟩ := hθb 0
    exact quot_growth hβ hC0 hQc hQ fun k => by simpa using hC k

end RapidDecay
