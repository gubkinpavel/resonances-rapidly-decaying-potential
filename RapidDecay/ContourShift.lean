module

public import Mathlib

/-!
# Integrals over horizontal lines

Shifts of the contour of integration between horizontal lines, and Cauchy's formula in a strip.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology Complex Set

namespace RapidDecay

/-- The point `u + iY`. -/
def ln (Y u : ℝ) : ℂ := u + Y * I

@[simp] theorem ln_re (Y u : ℝ) : (ln Y u).re = u := by simp [ln]
@[simp] theorem ln_im (Y u : ℝ) : (ln Y u).im = Y := by simp [ln]

@[fun_prop]
theorem continuous_ln (Y : ℝ) : Continuous (ln Y) := by unfold ln; fun_prop

theorem ln_zero (u : ℝ) : ln 0 u = u := by simp [ln]

theorem abs_le_norm_ln (Y u : ℝ) : |u| ≤ ‖ln Y u‖ := by simpa using abs_re_le_norm (ln Y u)

/-- The closed strip `Y₁ ≤ Im k ≤ Y₂`. -/
def strip (Y₁ Y₂ : ℝ) : Set ℂ := {k | Y₁ ≤ k.im ∧ k.im ≤ Y₂}

theorem strip_eq (Y₁ Y₂ : ℝ) : strip Y₁ Y₂ = Complex.im ⁻¹' Icc Y₁ Y₂ := rfl

theorem integrable_line {F : ℂ → ℂ} {Y C : ℝ} (hc : Continuous fun u => F (ln Y u))
    (hb : ∀ u : ℝ, ‖F (ln Y u)‖ ≤ C / (1 + u ^ 2)) : Integrable fun u => F (ln Y u) :=
  (integrable_inv_one_add_sq.const_mul C).mono' hc.aestronglyMeasurable (Eventually.of_forall hb)

/-- Shift of the contour. -/
theorem line_shift {F : ℂ → ℂ} {Y₁ Y₂ C : ℝ} (hY : Y₁ ≤ Y₂) (hc : ContinuousOn F (strip Y₁ Y₂))
    (hd : DifferentiableOn ℂ F (Complex.im ⁻¹' Ioo Y₁ Y₂))
    (hb : ∀ k ∈ strip Y₁ Y₂, ‖F k‖ ≤ C / (1 + k.re ^ 2)) :
    ∫ u, F (ln Y₁ u) = ∫ u, F (ln Y₂ u) := by
  have hl : ∀ Y ∈ Icc Y₁ Y₂, Continuous fun u => F (ln Y u) := fun Y hY' =>
    hc.comp_continuous (continuous_ln Y) fun u => by simpa [strip] using hY'
  have hi : ∀ Y ∈ Icc Y₁ Y₂, Integrable fun u => F (ln Y u) := fun Y hY' =>
    integrable_line (hl Y hY') fun u => by
      simpa using hb (ln Y u) (by simpa [strip] using hY')
  have h1 : ∀ R : ℝ, 0 ≤ R → (∫ u in -R..R, F (ln Y₁ u)) - (∫ u in -R..R, F (ln Y₂ u)) +
      I * (∫ y in Y₁..Y₂, F (R + y * I)) - I * (∫ y in Y₁..Y₂, F ((-R : ℝ) + y * I)) = 0 := by
    intro R hR
    have := Complex.integral_boundary_rect_eq_zero_of_continuousOn_of_differentiableOn F
      (ln Y₁ (-R)) (ln Y₂ R) (hc.mono fun z hz => ?_) (hd.mono fun z hz => ?_)
    · simpa [ln] using this
    · have := hz.2; rw [ln_im, ln_im, mem_preimage, uIcc_of_le hY] at this; exact this
    · have := hz.2; rw [ln_im, ln_im, min_eq_left hY, max_eq_right hY] at this; exact this
  have hv : ∀ s : ℝ → ℝ, (∀ R, s R ^ 2 = R ^ 2) →
      Tendsto (fun R : ℝ => ∫ y in Y₁..Y₂, F ((s R : ℝ) + y * I)) atTop (𝓝 0) := by
    intro s hs
    have h2 : Tendsto (fun R : ℝ => C / (1 + R ^ 2) * |Y₂ - Y₁|) atTop (𝓝 0) := by
      have h3 : Tendsto (fun R : ℝ => 1 + R ^ 2) atTop atTop :=
        tendsto_atTop_add_const_left _ _ (tendsto_pow_atTop two_ne_zero)
      simpa using (h3.const_div_atTop C).mul_const |Y₂ - Y₁|
    refine squeeze_zero_norm (fun R => ?_) h2
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun y hy => ?_
    rw [uIoc_of_le hY] at hy
    have := hb ((s R : ℝ) + y * I) (by simpa [strip] using ⟨hy.1.le, hy.2⟩)
    simpa [hs R] using this
  have h2 := (((intervalIntegral_tendsto_integral (hi Y₁ ⟨le_rfl, hY⟩) tendsto_neg_atTop_atBot
    tendsto_id).sub (intervalIntegral_tendsto_integral (hi Y₂ ⟨hY, le_rfl⟩)
    tendsto_neg_atTop_atBot tendsto_id)).add ((hv id fun R => rfl).const_mul I)).sub
      ((hv (fun R => -R) fun R => by ring).const_mul I)
  have h3 := tendsto_nhds_unique (h2.congr' ((eventually_ge_atTop 0).mono fun R hR => h1 R hR))
    tendsto_const_nhds
  simpa [sub_eq_zero] using h3

/-- A function that is `O(1/|k|²)` in the closed half-plane `Im k ≥ Y` and analytic inside has zero
integral over the line `Im k = Y`. -/
theorem integral_line_eq_zero {F : ℂ → ℂ} {Y C : ℝ} (hc : ContinuousOn F {k | Y ≤ k.im})
    (hd : DifferentiableOn ℂ F {k | Y < k.im})
    (hb : ∀ k : ℂ, Y ≤ k.im → ‖F k‖ ≤ C / (1 + k.re ^ 2 + (k.im - Y) ^ 2)) :
    ∫ u, F (ln Y u) = 0 := by
  have hC : 0 ≤ C := by
    have := (norm_nonneg _).trans (hb (ln Y 0) (by simp))
    simpa using this
  have h1 : ∀ R : ℝ, 0 ≤ R → ∫ u, F (ln Y u) = ∫ u, F (ln (Y + R) u) := fun R hR =>
    line_shift (C := C) (by linarith) (hc.mono fun k hk => hk.1) (hd.mono fun k hk => hk.1)
      fun k hk => (hb k hk.1).trans (div_le_div_of_nonneg_left hC (by positivity)
        (le_add_of_nonneg_right (sq_nonneg _)))
  have h2 : Tendsto (fun R : ℝ => ∫ u, F (ln (Y + R) u)) atTop (𝓝 (∫ _ : ℝ, (0 : ℂ))) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun u => C * (1 + u ^ 2)⁻¹) ?_ ?_
      (integrable_inv_one_add_sq.const_mul C) (Eventually.of_forall fun u => ?_)
    · filter_upwards [eventually_ge_atTop 0] with R hR
      exact (hc.comp_continuous (continuous_ln _) fun u => by
        simpa using hR).aestronglyMeasurable
    · filter_upwards [eventually_ge_atTop 0] with R hR
      refine Eventually.of_forall fun u => (hb _ (by simpa using hR)).trans ?_
      rw [← div_eq_mul_inv, ln_re, ln_im]
      exact div_le_div_of_nonneg_left hC (by positivity) (le_add_of_nonneg_right (sq_nonneg _))
    · have h3 : Tendsto (fun R : ℝ => C / R ^ 2) atTop (𝓝 0) :=
        (tendsto_pow_atTop two_ne_zero).const_div_atTop C
      refine squeeze_zero_norm' ?_ h3
      filter_upwards [eventually_gt_atTop 0] with R hR
      refine (hb _ (by simpa using hR.le)).trans ?_
      rw [ln_re, ln_im]
      gcongr
      nlinarith [sq_nonneg u]
  rw [integral_zero] at h2
  exact tendsto_nhds_unique (tendsto_const_nhds.congr'
    ((eventually_ge_atTop 0).mono fun R hR => h1 R hR)) h2

/-! ### Cauchy's formula in a strip -/

theorem le_mul_norm_sub_sq {a : ℂ} {Y : ℝ} (ha : a.im < Y) : ∃ c : ℝ, 0 < c ∧ ∀ k : ℂ, Y ≤ k.im →
    1 + k.re ^ 2 + (k.im - Y) ^ 2 ≤ c * ‖k - a‖ ^ 2 := by
  have hh : 0 < Y - a.im := by linarith
  refine ⟨3 + (1 + 2 * a.re ^ 2) / (Y - a.im) ^ 2, by positivity, fun k hk => ?_⟩
  have h1 : ‖k - a‖ ^ 2 = (k.re - a.re) ^ 2 + (k.im - a.im) ^ 2 := by
    rw [← normSq_eq_norm_sq, normSq_apply]; simp; ring
  have h2 : (k.im - Y) ^ 2 + (Y - a.im) ^ 2 ≤ ‖k - a‖ ^ 2 := by
    rw [h1]; nlinarith [sq_nonneg (k.re - a.re), mul_nonneg (sub_nonneg.2 hk) hh.le]
  have h3 : (k.re - a.re) ^ 2 ≤ ‖k - a‖ ^ 2 := by rw [h1]; nlinarith [sq_nonneg (k.im - a.im)]
  have h4 : 1 + 2 * a.re ^ 2 ≤ (1 + 2 * a.re ^ 2) / (Y - a.im) ^ 2 * ‖k - a‖ ^ 2 := by
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    exact mul_le_mul_of_nonneg_left (by linarith [sq_nonneg (k.im - Y)]) (by positivity)
  nlinarith [sq_nonneg (k.re - 2 * a.re), sq_nonneg (Y - a.im)]

theorem norm_inv_sub_inv_le {a b : ℂ} {Y : ℝ} (ha : a.im < Y) (hb : b.im < Y) :
    ∃ C : ℝ, ∀ k : ℂ, Y ≤ k.im →
      ‖(k - a)⁻¹ - (k - b)⁻¹‖ ≤ C / (1 + k.re ^ 2 + (k.im - Y) ^ 2) := by
  obtain ⟨c, hc, h1⟩ := le_mul_norm_sub_sq ha
  obtain ⟨d, hd, h2⟩ := le_mul_norm_sub_sq hb
  refine ⟨‖a - b‖ * (c + d), fun k hk => ?_⟩
  have ha' : k - a ≠ 0 := fun h => by
    have := congrArg im h; simp at this; linarith
  have hb' : k - b ≠ 0 := fun h => by
    have := congrArg im h; simp at this; linarith
  have e : (k - a)⁻¹ - (k - b)⁻¹ = (a - b) / ((k - a) * (k - b)) := by field_simp; ring
  have p1 : 0 < ‖k - a‖ := norm_pos_iff.2 ha'
  have p2 : 0 < ‖k - b‖ := norm_pos_iff.2 hb'
  rw [e, norm_div, norm_mul, div_le_div_iff₀ (by positivity) (by positivity), mul_assoc]
  gcongr
  have h1 := h1 k hk
  have h2 := h2 k hk
  set t := 1 + k.re ^ 2 + (k.im - Y) ^ 2
  have ht : 0 ≤ t := by positivity
  have h3 : t ^ 2 ≤ ((c + d) * (‖k - a‖ * ‖k - b‖)) ^ 2 := by
    calc t ^ 2 = t * t := sq t
      _ ≤ (c * ‖k - a‖ ^ 2) * (d * ‖k - b‖ ^ 2) := by gcongr
      _ = c * d * (‖k - a‖ * ‖k - b‖) ^ 2 := by ring
      _ ≤ (c + d) ^ 2 * (‖k - a‖ * ‖k - b‖) ^ 2 := by gcongr; nlinarith
      _ = _ := by ring
  exact le_of_sq_le_sq h3 (by positivity)

theorem integral_inv_sub_inv_below {a b : ℂ} {Y : ℝ} (ha : a.im < Y) (hb : b.im < Y) :
    ∫ u, ((ln Y u - a)⁻¹ - (ln Y u - b)⁻¹) = 0 := by
  obtain ⟨C, hC⟩ := norm_inv_sub_inv_le ha hb
  have hne : ∀ c k : ℂ, c.im < Y → Y ≤ k.im → k - c ≠ 0 := fun c k hc hk h => by
    have := congrArg im h; simp at this; linarith
  have hd : DifferentiableOn ℂ (fun k : ℂ => (k - a)⁻¹ - (k - b)⁻¹) {k | Y ≤ k.im} := fun k hk =>
    (((differentiableAt_id.sub_const a).inv (hne a k ha hk)).sub
      ((differentiableAt_id.sub_const b).inv (hne b k hb hk))).differentiableWithinAt
  exact integral_line_eq_zero hd.continuousOn (hd.mono fun k hk => (mem_ofPred.1 hk).le) hC

theorem integral_inv_sub_inv_above {a b : ℂ} {Y : ℝ} (ha : Y < a.im) (hb : Y < b.im) :
    ∫ u, ((ln Y u - a)⁻¹ - (ln Y u - b)⁻¹) = 0 := by
  have h := integral_inv_sub_inv_below (a := -a) (b := -b) (Y := -Y) (by simpa) (by simpa)
  rw [← integral_neg_eq_self, ← neg_eq_zero, ← integral_neg, ← h]
  congr 1; ext u
  have e : ∀ c : ℂ, (ln Y (-u) - c)⁻¹ = -(ln (-Y) u - -c)⁻¹ := fun c => by
    rw [← inv_neg]; congr 1; simp [ln]; ring
  rw [e, e]; ring

theorem integrable_inv_sub_inv {a b : ℂ} {Y : ℝ} (ha : a.im ≠ Y) (hb : b.im ≠ Y) :
    Integrable fun u => (ln Y u - a)⁻¹ - (ln Y u - b)⁻¹ := by
  have key : ∀ c : ℂ, c.im ≠ Y → ∃ C : ℝ, 0 < C ∧ ∀ u : ℝ, 1 + u ^ 2 ≤ C * ‖ln Y u - c‖ ^ 2 := by
    intro c hc
    rcases lt_or_gt_of_ne hc with h | h
    · obtain ⟨C, hC, h1⟩ := le_mul_norm_sub_sq h
      exact ⟨C, hC, fun u => by simpa using h1 (ln Y u) (by simp)⟩
    · obtain ⟨C, hC, h1⟩ := le_mul_norm_sub_sq (a := -c) (Y := -Y) (by simpa)
      refine ⟨C, hC, fun u => ?_⟩
      have := h1 (ln (-Y) (-u)) (by simp)
      have e : ln (-Y) (-u) - -c = -(ln Y u - c) := by simp [ln]; ring
      rw [e, norm_neg] at this
      simpa using this
  obtain ⟨C, hC, h1⟩ := key a ha
  obtain ⟨D, hD, h2⟩ := key b hb
  have hne : ∀ c : ℂ, c.im ≠ Y → ∀ u, ln Y u - c ≠ 0 := fun c hc u h => by
    have := congrArg im h; simp at this; exact hc (by linarith)
  refine integrable_line (F := fun k => (k - a)⁻¹ - (k - b)⁻¹) (C := ‖a - b‖ * (C + D))
    (((by fun_prop : Continuous fun u => ln Y u - a).inv₀ (hne a ha)).sub
      ((by fun_prop : Continuous fun u => ln Y u - b).inv₀ (hne b hb))) fun u => ?_
  have p1 : 0 < ‖ln Y u - a‖ := norm_pos_iff.2 (hne a ha u)
  have p2 : 0 < ‖ln Y u - b‖ := norm_pos_iff.2 (hne b hb u)
  have e : (ln Y u - a)⁻¹ - (ln Y u - b)⁻¹ = (a - b) / ((ln Y u - a) * (ln Y u - b)) := by
    have := hne a ha u; have := hne b hb u; field_simp; ring
  rw [e, norm_div, norm_mul, div_le_div_iff₀ (by positivity) (by positivity), mul_assoc]
  gcongr
  refine le_of_sq_le_sq ?_ (by positivity)
  calc (1 + u ^ 2) ^ 2 = (1 + u ^ 2) * (1 + u ^ 2) := sq _
    _ ≤ (C * ‖ln Y u - a‖ ^ 2) * (D * ‖ln Y u - b‖ ^ 2) := by
        gcongr; exacts [h1 u, h2 u]
    _ = C * D * (‖ln Y u - a‖ * ‖ln Y u - b‖) ^ 2 := by ring
    _ ≤ (C + D) ^ 2 * (‖ln Y u - a‖ * ‖ln Y u - b‖) ^ 2 := by gcongr; nlinarith
    _ = _ := by ring

/-- `∫ (1/(k-a) - 1/(k-b)) dk = -2πi` over a line that separates `a` below from `b` above. -/
theorem integral_inv_sub_inv {a b : ℂ} {Y : ℝ} (ha : a.im < Y) (hb : Y < b.im) :
    ∫ u, ((ln Y u - a)⁻¹ - (ln Y u - b)⁻¹) = -(2 * Real.pi * I) := by
  set a₀ : ℂ := (Y - 1 : ℝ) * I
  set b₀ : ℂ := (Y + 1 : ℝ) * I
  have ha₀ : a₀.im < Y := by simp [a₀]
  have hb₀ : Y < b₀.im := by simp [b₀]
  have h1 := integral_inv_sub_inv_below ha ha₀
  have h2 := integral_inv_sub_inv_above hb₀ hb
  have h3 : ∫ u, ((ln Y u - a₀)⁻¹ - (ln Y u - b₀)⁻¹) = -(2 * Real.pi * I) := by
    have : ∀ u : ℝ, (ln Y u - a₀)⁻¹ - (ln Y u - b₀)⁻¹ = -(2 * I) * ((1 + u ^ 2 : ℝ)⁻¹ : ℝ) := by
      intro u
      have e1 : ln Y u - a₀ = u + I := by simp [ln, a₀]; ring
      have e2 : ln Y u - b₀ = u - I := by simp [ln, b₀]; ring
      have n1 : (u + I : ℂ) ≠ 0 := fun h => by simpa using congrArg im h
      have n2 : (u - I : ℂ) ≠ 0 := fun h => by simpa using congrArg im h
      have n3 : (1 + u ^ 2 : ℂ) ≠ 0 := by
        have : (0 : ℝ) < 1 + u ^ 2 := by positivity
        exact_mod_cast this.ne'
      rw [e1, e2]; push_cast; field_simp; linear_combination (-2 * I) * I_sq
    simp_rw [this]
    rw [integral_const_mul, integral_complex_ofReal, integral_univ_inv_one_add_sq]; ring
  have i1 := integrable_inv_sub_inv ha.ne ha₀.ne
  have i2 := integrable_inv_sub_inv hb₀.ne' hb.ne'
  have i3 := integrable_inv_sub_inv ha₀.ne hb₀.ne'
  have h4 : ∫ u, ((ln Y u - a)⁻¹ - (ln Y u - b)⁻¹) =
      (∫ u, ((ln Y u - a)⁻¹ - (ln Y u - a₀)⁻¹)) + (∫ u, ((ln Y u - a₀)⁻¹ - (ln Y u - b₀)⁻¹)) +
        ∫ u, ((ln Y u - b₀)⁻¹ - (ln Y u - b)⁻¹) := by
    rw [← integral_add i1 i3, ← integral_add (i1.fun_add i3) i2]
    congr 1; ext u; ring
  rw [h4, h1, h2, h3]; ring

/-- A continuous function on a strip that is `O(1/u²)` at infinity. -/
theorem strip_bound {H : ℂ → ℂ} {Y₁ Y₂ R C : ℝ} (hc : ContinuousOn H (strip Y₁ Y₂))
    (hb : ∀ k ∈ strip Y₁ Y₂, R ≤ |k.re| → ‖H k‖ ≤ C / (1 + k.re ^ 2)) :
    ∃ C', ∀ k ∈ strip Y₁ Y₂, ‖H k‖ ≤ C' / (1 + k.re ^ 2) := by
  have hK : IsCompact (Icc (-R) R ×ℂ Icc Y₁ Y₂) := isCompact_Icc.reProdIm isCompact_Icc
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn (hc.mono fun k hk => hk.2)
  refine ⟨max C (M * (1 + R ^ 2)), fun k hk => ?_⟩
  rcases le_total R |k.re| with h | h
  · exact (hb k hk h).trans (by gcongr; exact le_max_left _ _)
  · have h1 := hM k ⟨abs_le.1 h, hk⟩
    have h2 : k.re ^ 2 ≤ R ^ 2 := sq_le_sq' (abs_le.1 h).1 (abs_le.1 h).2
    have h3 := (norm_nonneg _).trans h1
    rw [le_div_iff₀ (by positivity)]
    calc _ ≤ M * (1 + R ^ 2) := by gcongr
      _ ≤ _ := le_max_right _ _

/-- Cauchy's formula in a strip. -/
theorem cauchy_strip {F : ℂ → ℂ} {Y₁ Y₂ C : ℝ} (hd : DifferentiableOn ℂ F (strip Y₁ Y₂))
    (hb : ∀ k ∈ strip Y₁ Y₂, ‖F k‖ ≤ C / (1 + k.re ^ 2)) {k : ℂ} (h₁ : Y₁ < k.im)
    (h₂ : k.im < Y₂) :
    (∫ u, F (ln Y₁ u) * (ln Y₁ u - k)⁻¹) - ∫ u, F (ln Y₂ u) * (ln Y₂ u - k)⁻¹ =
      2 * Real.pi * I * F k := by
  have hY : Y₁ ≤ Y₂ := (h₁.trans h₂).le
  set ζ : ℂ := (Y₂ + 1 : ℝ) * I
  have hζ : Y₂ < ζ.im := by simp [ζ]
  have hζne : ∀ z ∈ strip Y₁ Y₂, z - ζ ≠ 0 := fun z hz h => by
    have := congrArg im h; simp only [sub_im, zero_im] at this; linarith [hz.2]
  set H : ℂ → ℂ := fun z => dslope F k z + F k * (z - ζ)⁻¹
  have hs : strip Y₁ Y₂ ∈ 𝓝 k := by
    have : Complex.im ⁻¹' Ioo Y₁ Y₂ ∈ 𝓝 k :=
      (isOpen_Ioo.preimage Complex.continuous_im).mem_nhds ⟨h₁, h₂⟩
    exact mem_of_superset this fun z hz => ⟨hz.1.le, hz.2.le⟩
  have hH : DifferentiableOn ℂ H (strip Y₁ Y₂) :=
    ((differentiableOn_dslope hs).2 hd).add ((DifferentiableOn.inv (by fun_prop) hζne).const_mul _)
  have hHe : ∀ z ∈ strip Y₁ Y₂, z ≠ k →
      H z = F z * (z - k)⁻¹ - F k * ((z - k)⁻¹ - (z - ζ)⁻¹) := by
    intro z _ hzk
    simp only [H]
    rw [dslope_of_ne _ hzk, slope_def_field, div_eq_mul_inv]; ring
  have hC : 0 ≤ C := by
    have := (norm_nonneg _).trans (hb k ⟨h₁.le, h₂.le⟩)
    by_contra h
    exact absurd this (not_le.2 (div_neg_of_neg_of_pos (not_le.1 h) (by positivity)))
  obtain ⟨C', hC'⟩ := strip_bound (R := 2 * |k.re| + 2) (C := C + ‖F k‖ * (4 * ‖k - ζ‖))
    hH.continuousOn (by
      intro z hz hR
      have g0 := abs_sub_abs_le_abs_sub z.re k.re
      have g1 : |z.re| / 2 ≤ ‖z - k‖ := by
        have := abs_re_le_norm (z - k); rw [sub_re] at this
        linarith [abs_nonneg k.re]
      have g2 : |z.re| ≤ ‖z - ζ‖ := by
        have := abs_re_le_norm (z - ζ); simpa [ζ] using this
      have g3 : 2 ≤ |z.re| := by linarith [abs_nonneg k.re]
      have hzk : z ≠ k := by rintro rfl; simp at g1; linarith
      have p1 : 1 ≤ ‖z - k‖ := by linarith
      have p2 : 0 < ‖z - ζ‖ := by linarith
      rw [hHe z hz hzk, add_div]
      refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
      · rw [norm_mul, norm_inv]
        exact (mul_le_of_le_one_right (norm_nonneg _) (inv_le_one_of_one_le₀ p1)).trans (hb z hz)
      · have e : (z - k)⁻¹ - (z - ζ)⁻¹ = (k - ζ) / ((z - k) * (z - ζ)) := by
          have := sub_ne_zero.2 hzk; have := hζne z hz; field_simp; ring
        rw [e, norm_mul, norm_div, norm_mul, mul_div_assoc]
        gcongr ‖F k‖ * ?_
        rw [div_le_div_iff₀ (by positivity) (by positivity), mul_comm 4, mul_assoc]
        gcongr
        have : |z.re| / 2 * |z.re| ≤ ‖z - k‖ * ‖z - ζ‖ := by gcongr
        nlinarith [sq_abs z.re])
  have hshift := line_shift hY hH.continuousOn (hH.mono fun z hz => ⟨hz.1.le, hz.2.le⟩) hC'
  have hline : ∀ Y ∈ Icc Y₁ Y₂, Y ≠ k.im → ∫ u, H (ln Y u) =
      (∫ u, F (ln Y u) * (ln Y u - k)⁻¹) -
        F k * ∫ u, ((ln Y u - k)⁻¹ - (ln Y u - ζ)⁻¹) := by
    intro Y hYm hYk
    have hmem : ∀ u, ln Y u ∈ strip Y₁ Y₂ := fun u => by simpa [strip] using hYm
    have hne : ∀ u, ln Y u ≠ k := fun u h => hYk (by simpa using congrArg im h)
    have i2 := (integrable_inv_sub_inv (a := k) (b := ζ) hYk.symm
      (by linarith [hYm.2] : Y < ζ.im).ne').const_mul (F k)
    have i1 : Integrable fun u => H (ln Y u) :=
      integrable_line (hH.continuousOn.comp_continuous (continuous_ln Y) hmem) fun u => by
        simpa using hC' _ (hmem u)
    rw [← integral_const_mul, eq_sub_iff_add_eq, ← integral_add i1 i2]
    congr 1; ext u
    rw [hHe _ (hmem u) (hne u)]; ring
  rw [hline Y₁ ⟨le_rfl, hY⟩ h₁.ne, hline Y₂ ⟨hY, le_rfl⟩ h₂.ne',
    integral_inv_sub_inv_above h₁ (hY.trans_lt hζ), integral_inv_sub_inv h₂ hζ] at hshift
  linear_combination hshift

end RapidDecay
