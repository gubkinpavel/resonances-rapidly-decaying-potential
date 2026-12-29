module

public import RapidDecay.InterpNum
public import RapidDecay.ContourShift
public import RapidDecay.Multiplier

/-!
# The function `sin k / k`
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Complex Set Topology Metric
open scoped ComplexConjugate

namespace RapidDecay

/-- The entire function `sin k / k`. -/
theorem exists_sinc : ∃ (g : ℂ → ℂ) (B : ℝ), Differentiable ℂ g ∧ 0 ≤ B ∧
    (∀ k, Complex.sin k = k * g k) ∧ (∀ k, g (-k) = g k) ∧ (∀ k, g (conj k) = conj (g k)) ∧
    g 0 = 1 ∧ ∀ k, ‖g k‖ * (1 + ‖k‖) ≤ B * Real.exp |k.im| := by
  have ds : Differentiable ℂ Complex.sin := Complex.differentiable_sin
  have h1 : ((1 : ℕ) : ℕ∞) ≤ analyticOrderAt Complex.sin 0 := by
    rw [Nat.cast_one]
    refine Order.one_le_iff_pos.2 (pos_iff_ne_zero.2 fun h => ?_)
    exact (ds.analyticAt 0).analyticOrderAt_eq_zero.1 h Complex.sin_zero
  obtain ⟨g, dg, hg⟩ := exists_pow_factor ds h1
  have hg' : ∀ k, Complex.sin k = k * g k := fun k => by simpa using hg k
  have g0 : g 0 = 1 := by
    have h2 : HasDerivAt Complex.sin (1 * g 0 + 0 * deriv g 0) 0 := by
      rw [show Complex.sin = fun k => k * g k from funext hg']
      exact (hasDerivAt_id (0 : ℂ)).fun_mul (dg 0).hasDerivAt
    have h3 := h2.unique (Complex.hasDerivAt_sin 0)
    simpa using h3
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_bound_of_continuousOn
    dg.continuous.continuousOn
  have M0 : 0 ≤ M := (norm_nonneg _).trans (hM 0 (by simp))
  refine ⟨g, max (2 * M) 2, dg, by positivity, hg', fun k => ?_, fun k => ?_, g0, fun k => ?_⟩
  · rcases eq_or_ne k 0 with rfl | hk
    · rw [neg_zero]
    · refine mul_left_cancel₀ (neg_ne_zero.2 hk) ?_
      rw [← hg', Complex.sin_neg, hg']; ring
  · rcases eq_or_ne k 0 with rfl | hk
    · rw [map_zero, g0, map_one]
    · refine mul_left_cancel₀ ((map_ne_zero (starRingEnd ℂ)).2 hk) ?_
      rw [← hg', Complex.sin_conj, hg', map_mul]
  · have e1 := Real.one_le_exp (abs_nonneg k.im)
    have n0 := norm_nonneg k
    rcases le_total ‖k‖ 1 with h | h
    · have h2 := hM k (by simpa using h)
      calc ‖g k‖ * (1 + ‖k‖) ≤ M * 2 := by gcongr; linarith
        _ = (2 * M) * 1 := by ring
        _ ≤ _ := mul_le_mul (le_max_left _ _) e1 zero_le_one (by positivity)
    · have h2 := norm_sin_le k
      rw [hg', norm_mul] at h2
      calc ‖g k‖ * (1 + ‖k‖) ≤ 2 * (‖k‖ * ‖g k‖) := by nlinarith [norm_nonneg (g k)]
        _ ≤ 2 * Real.exp |k.im| := by linarith
        _ ≤ _ := by gcongr; exact le_max_right _ _

/-- The basic block: a nonnegative even function of exponential type `1/2`. -/
theorem exists_block : ∃ (ψ : ℂ → ℂ) (B : ℝ), Differentiable ℂ ψ ∧ 0 ≤ B ∧
    (∀ k, ψ (-k) = ψ k) ∧ (∀ k, ψ (conj k) = conj (ψ k)) ∧
    (∀ x : ℝ, (ψ x).im = 0 ∧ 0 ≤ (ψ x).re) ∧ ψ 0 = 1 ∧
    ∀ k, ‖ψ k‖ ≤ B * Real.exp (|k.im| / 2) * ((1 + ‖k‖) ^ 4)⁻¹ := by
  obtain ⟨g, B, dg, B0, -, h1, h2, h3, h4⟩ := exists_sinc
  have hr : ∀ x : ℝ, g x = ((g x).re : ℂ) := fun x => by
    have := h2 x
    rw [conj_ofReal] at this
    exact (conj_eq_iff_re.1 this.symm).symm
  refine ⟨fun k => g (k / 8) ^ 4, (8 * B) ^ 4, by fun_prop, by positivity, fun k => ?_, fun k => ?_,
    fun x => ?_, by simp [h3], fun k => ?_⟩
  · simp only [neg_div, h1]
  · simp only
    rw [show conj k / 8 = conj (k / 8) by rw [map_div₀, map_ofNat], h2, map_pow]
  · have e : g ((x : ℂ) / 8) = ((g ((x / 8 : ℝ) : ℂ)).re : ℂ) := by rw [← hr]; push_cast; rfl
    simp only
    rw [e, ← ofReal_pow]
    exact ⟨ofReal_im _, by rw [ofReal_re]; positivity⟩
  · rw [← div_eq_mul_inv, le_div_iff₀ (by positivity), norm_pow, ← mul_pow]
    have h5 := h4 (k / 8)
    have e1 : ‖k / 8‖ = ‖k‖ / 8 := by simp
    have e2 : |(k / 8).im| = |k.im| / 8 := by
      rw [show (k / 8).im = k.im / 8 by simp, abs_div]; norm_num
    rw [e1, e2] at h5
    have h6 : ‖g (k / 8)‖ * (1 + ‖k‖) ≤ 8 * B * Real.exp (|k.im| / 8) := by
      nlinarith [norm_nonneg (g (k / 8)), norm_nonneg k]
    calc _ ≤ (8 * B * Real.exp (|k.im| / 8)) ^ 4 := pow_le_pow_left₀ (by positivity) h6 4
      _ = _ := by
        rw [mul_pow, ← Real.exp_natCast_mul]; congr 2; push_cast; ring

/-- The Fourier transform of the block vanishes outside `(-1, 1)`. -/
theorem block_ft_zero {ψ : ℂ → ℂ} {B : ℝ} (dψ : Differentiable ℂ ψ) (B0 : 0 ≤ B)
    (h : ∀ k, ‖ψ k‖ ≤ B * Real.exp (|k.im| / 2) * ((1 + ‖k‖) ^ 4)⁻¹) {ξ : ℝ} (hξ : 1 ≤ |ξ|) :
    ∫ x : ℝ, ψ x * cexp (-I * ξ * x) = 0 := by
  set F : ℂ → ℂ := fun k => ψ k * cexp (-I * ξ * k) with hF
  have dF : Differentiable ℂ F := by simp only [hF]; fun_prop
  have bF : ∀ k, ‖F k‖ ≤ B * Real.exp (|k.im| / 2 + ξ * k.im) / (1 + k.re ^ 2) := fun k => by
    rw [hF]; simp only
    rw [norm_mul, Complex.norm_exp, show (-I * ξ * k).re = ξ * k.im by simp]
    have h1 : 1 + k.re ^ 2 ≤ (1 + ‖k‖) ^ 4 := by
      have h2 : k.re ^ 2 ≤ ‖k‖ ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (abs_re_le_norm k) 2
      have h3 : (1 + ‖k‖) ^ 2 ≤ (1 + ‖k‖) ^ 4 :=
        pow_le_pow_right₀ (by linarith [norm_nonneg k]) (by norm_num)
      nlinarith [norm_nonneg k]
    calc _ ≤ B * Real.exp (|k.im| / 2) * ((1 + ‖k‖) ^ 4)⁻¹ * Real.exp (ξ * k.im) := by
          gcongr; exact h k
      _ ≤ B * Real.exp (|k.im| / 2) * (1 + k.re ^ 2)⁻¹ * Real.exp (ξ * k.im) := by gcongr
      _ = _ := by rw [Real.exp_add]; ring
  have key : ∀ y : ℝ, 0 ≤ y → ‖∫ x : ℝ, F x‖ ≤ B * Real.exp (-(y / 2)) * Real.pi := fun y hy => by
    -- shift to the line where the exponential decays
    obtain ⟨Y, hY1, hY2⟩ : ∃ Y : ℝ, |Y| = y ∧ ξ * Y ≤ -y := by
      rcases le_total 0 ξ with h0 | h0
      · exact ⟨-y, by rw [abs_neg, abs_of_nonneg hy], by rw [abs_of_nonneg h0] at hξ; nlinarith⟩
      · exact ⟨y, abs_of_nonneg hy, by rw [abs_of_nonpos h0] at hξ; nlinarith⟩
    have sh : ∀ Y₁ Y₂ : ℝ, Y₁ ≤ Y₂ → ∫ u, F (ln Y₁ u) = ∫ u, F (ln Y₂ u) := fun Y₁ Y₂ h12 => by
      refine line_shift (C := B * Real.exp ((|Y₁| + |Y₂|) / 2 + |ξ| * (|Y₁| + |Y₂|))) h12
        dF.continuous.continuousOn dF.differentiableOn fun k hk => (bF k).trans ?_
      have h3 : |k.im| ≤ |Y₁| + |Y₂| := by
        rw [abs_le]
        constructor
        · linarith [hk.1, neg_abs_le Y₁, abs_nonneg Y₂]
        · linarith [hk.2, le_abs_self Y₂, abs_nonneg Y₁]
      have h4 : ξ * k.im ≤ |ξ| * (|Y₁| + |Y₂|) := by
        refine (le_abs_self _).trans ?_
        rw [abs_mul]; exact mul_le_mul_of_nonneg_left h3 (abs_nonneg _)
      gcongr
    have e : ∫ x : ℝ, F x = ∫ u, F (ln Y u) := by
      have : ∫ x : ℝ, F x = ∫ u, F (ln 0 u) := by simp only [ln_zero]
      rw [this]
      rcases le_total 0 Y with h0 | h0
      · exact sh _ _ h0
      · exact (sh _ _ h0).symm
    rw [e, ← integral_univ_inv_one_add_sq, ← integral_const_mul]
    refine norm_integral_le_of_norm_le (integrable_inv_one_add_sq.const_mul _)
      (.of_forall fun u => (bF _).trans ?_)
    rw [ln_im, ln_re, div_eq_mul_inv, hY1]
    have : y / 2 + ξ * Y ≤ -(y / 2) := by linarith
    gcongr
  have lim : Tendsto (fun y : ℝ => B * Real.exp (-(y / 2)) * Real.pi) atTop (𝓝 0) := by
    have := ((Real.tendsto_exp_neg_atTop_nhds_zero.comp
      (tendsto_id.atTop_div_const two_pos)).const_mul B).mul_const Real.pi
    simpa using this
  have := ge_of_tendsto lim ((eventually_ge_atTop 0).mono key)
  exact norm_le_zero_iff.1 this

end RapidDecay
