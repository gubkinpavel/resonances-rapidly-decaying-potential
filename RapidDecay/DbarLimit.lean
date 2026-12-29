module

public import RapidDecay.DbarInterp

/-!
# Interpolation by entire functions: singular weights
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Complex Set Topology Metric
open scoped ComplexConjugate

namespace RapidDecay

variable {T B : ℂ → ℂ} {M : ℝ}

/-- Pointwise bounds from the weighted estimate. -/
theorem interp_point (dB : Differentiable ℂ B) (M0 : 0 ≤ M) {ψ : ℂ → ℝ}
    (h : ∫⁻ k, ENNReal.ofReal (‖T k - B k‖ ^ 2 * Real.exp (-2 * ψ k)) ≤ ENNReal.ofReal M) {k : ℂ}
    {t p : ℝ} (ht : ∀ z ∈ ball k 1, ‖T z‖ ≤ t) (hp : ∀ z ∈ ball k 1, ψ z ≤ p) :
    ‖B k‖ ^ 2 ≤ 2 * t ^ 2 + M * Real.exp (2 * p) := by
  have t0 : 0 ≤ t := (norm_nonneg _).trans (ht k (mem_ball_self one_pos))
  have h1 := area_mean (dB.pow 2) k
  have h2 : ∫⁻ z in ball 0 1, ‖(B ^ 2) (k + z)‖ₑ ≤
      ENNReal.ofReal (2 * t ^ 2 * Real.pi + 2 * Real.exp (2 * p) * M) := by
    calc ∫⁻ z in ball 0 1, ‖(B ^ 2) (k + z)‖ₑ
        ≤ ∫⁻ z in ball 0 1, (ENNReal.ofReal (2 * t ^ 2) + ENNReal.ofReal (2 * Real.exp (2 * p)) *
            ENNReal.ofReal (‖T (k + z) - B (k + z)‖ ^ 2 * Real.exp (-2 * ψ (k + z)))) := by
          refine lintegral_mono_ae ((ae_restrict_iff' measurableSet_ball).2 (.of_forall fun z hz => ?_))
          have hz1 : k + z ∈ ball k 1 := by simpa [dist_eq_norm] using hz
          rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity)
            (by positivity), ← ofReal_norm, Pi.pow_apply, norm_pow]
          refine ENNReal.ofReal_le_ofReal ?_
          have a1 := ht _ hz1
          have a2 : 1 ≤ Real.exp (2 * p) * Real.exp (-2 * ψ (k + z)) := by
            rw [← Real.exp_add]; exact Real.one_le_exp (by linarith [hp _ hz1])
          have a3 : ‖B (k + z)‖ ≤ ‖T (k + z)‖ + ‖T (k + z) - B (k + z)‖ := by
            have := norm_sub_le (T (k + z)) (T (k + z) - B (k + z))
            rwa [sub_sub_cancel] at this
          set x := ‖T (k + z) - B (k + z)‖
          have x0 : 0 ≤ x := norm_nonneg _
          calc ‖B (k + z)‖ ^ 2 ≤ (t + x) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (by linarith) 2
            _ ≤ 2 * t ^ 2 + 2 * x ^ 2 * 1 := by nlinarith [sq_nonneg (t - x)]
            _ ≤ 2 * t ^ 2 + 2 * x ^ 2 * (Real.exp (2 * p) * Real.exp (-2 * ψ (k + z))) := by
                have := mul_le_mul_of_nonneg_left a2 (by positivity : 0 ≤ 2 * x ^ 2)
                linarith
            _ = _ := by ring
      _ ≤ ENNReal.ofReal (2 * t ^ 2) * ENNReal.ofReal Real.pi +
            ENNReal.ofReal (2 * Real.exp (2 * p)) * ENNReal.ofReal M := by
          rw [lintegral_add_left measurable_const, setLIntegral_const, Complex.volume_ball,
            lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
          refine add_le_add (le_of_eq ?_) (mul_le_mul_right ((setLIntegral_le_lintegral _ _).trans
            ((lintegral_add_left_eq_self (fun z => ENNReal.ofReal (‖T z - B z‖ ^ 2 *
              Real.exp (-2 * ψ z))) k).trans_le h)) _)
          congr 1
          rw [ENNReal.ofReal_one, one_pow, one_mul, ← ENNReal.ofReal_coe_nnreal]
          rfl
      _ = _ := by
          rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
            ← ENNReal.ofReal_add (by positivity) (by positivity)]
  have h3 := h1.trans h2
  rw [← ofReal_norm, ← ENNReal.ofReal_mul Real.pi_pos.le, Pi.pow_apply, norm_pow,
    ENNReal.ofReal_le_ofReal_iff (by positivity)] at h3
  have h4 : 2 * Real.exp (2 * p) * M ≤ Real.pi * (Real.exp (2 * p) * M) := by
    have : 0 ≤ Real.exp (2 * p) * M := by positivity
    nlinarith [Real.pi_gt_three]
  have h5 : Real.pi * ‖B k‖ ^ 2 ≤ Real.pi * (2 * t ^ 2 + M * Real.exp (2 * p)) := by linarith
  exact le_of_mul_le_mul_left h5 Real.pi_pos

/-- **Interpolation.** -/
theorem dbar_interp (hT : ContDiff ℝ 2 T) (M0 : 0 ≤ M) {ψ : ℕ → ℂ → ℝ} (hψ : ∀ n, ContDiff ℝ 2 (ψ n))
    {μ : ℂ → ℝ} (cμ : Continuous μ) (hμ : ∀ k, 0 < μ k) (h : ∀ n k, μ k ≤ 2 * lapl (ψ n) k)
    {Ψ : ℂ → ℝ} (cΨ : Continuous Ψ) (hΨ : ∀ n k, ψ n k ≤ Ψ k)
    (hM : ∀ n, Integrable fun k => (‖dbar T k‖ * Real.exp (-ψ n k)) ^ 2 / μ k)
    (hM' : ∀ n, ∫ k, (‖dbar T k‖ * Real.exp (-ψ n k)) ^ 2 / μ k ≤ M) :
    ∃ B : ℂ → ℂ, Differentiable ℂ B ∧
      (∫⁻ k, ENNReal.ofReal (‖T k - B k‖ ^ 2 * Real.exp (-2 * Ψ k)) ≤ ENNReal.ofReal M) ∧
      ∀ (ζ : ℂ) (m : ℕ) (r C : ℝ) (ε : ℕ → ℝ) (f : ℂ → ℂ), Differentiable ℂ f → 0 < r →
        (∀ n, 0 < ε n) → Tendsto ε atTop (𝓝 0) → (∀ k ∈ ball ζ r, T k = f k) →
        (∀ᶠ n in atTop, ∀ k ∈ ball ζ r, 2 * ψ n k ≤ m * Real.log (‖k - ζ‖ ^ 2 + ε n) + C) →
        (m : ℕ∞) ≤ analyticOrderAt (fun k => B k - f k) ζ := by
  choose Bn dBn hBn using fun n => dbar_entire (hψ n) cμ hμ (h n) hT (hM n)
  have hBn1 : ∀ n, ∫⁻ k, ENNReal.ofReal (‖T k - Bn n k‖ ^ 2 * Real.exp (-2 * ψ n k)) ≤
      ENNReal.ofReal M := fun n => (hBn n).trans (ENNReal.ofReal_le_ofReal (hM' n))
  have hBn2 : ∀ n, ∫⁻ k, ENNReal.ofReal (‖T k - Bn n k‖ ^ 2 * Real.exp (-2 * Ψ k)) ≤
      ENNReal.ofReal M := fun n => (lintegral_mono fun k => ENNReal.ofReal_le_ofReal
        (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by linarith [hΨ n k])) (by positivity))).trans
          (hBn1 n)
  obtain ⟨φ, B, hφ, dB, hB⟩ := montel_entire Bn fun m => by
    obtain ⟨t, ht⟩ := (isCompact_closedBall (0 : ℂ) (m + 1)).exists_bound_of_continuousOn
      hT.continuous.continuousOn
    obtain ⟨p, hp⟩ := (isCompact_closedBall (0 : ℂ) (m + 1)).exists_bound_of_continuousOn
      cΨ.continuousOn
    refine ⟨√(2 * t ^ 2 + M * Real.exp (2 * p)), .of_forall fun n =>
      ⟨(dBn n).differentiableOn, fun z hz => ?_⟩⟩
    have hb : ∀ w ∈ ball z 1, w ∈ closedBall (0 : ℂ) (m + 1) := fun w hw => by
      rw [mem_closedBall_zero_iff]
      rw [mem_ball, dist_eq_norm] at hw
      calc ‖w‖ = ‖(w - z) + z‖ := by rw [sub_add_cancel]
        _ ≤ _ := (norm_add_le _ _).trans (by linarith)
    exact Real.le_sqrt_of_sq_le (interp_point (dBn n) M0 (hBn2 n)
      (fun w hw => ht w (hb w hw)) fun w hw => (le_abs_self _).trans (hp w (hb w hw)))
  refine ⟨B, dB, ?_, fun ζ m r C ε f df hr hε tε hTζ hw => ?_⟩
  · calc _ = ∫⁻ k, liminf (fun n => ENNReal.ofReal (‖T k - Bn (φ n) k‖ ^ 2 *
          Real.exp (-2 * Ψ k))) atTop := by
          refine lintegral_congr fun k => (Tendsto.liminf_eq ?_).symm
          exact (ENNReal.continuous_ofReal.tendsto _).comp
            ((((tendsto_const_nhds.sub (hB k)).norm).pow 2).mul_const _)
      _ ≤ _ := lintegral_liminf_le fun n => by
          have := hT.continuous.measurable
          have := (dBn (φ n)).continuous.measurable
          have := cΨ.measurable
          fun_prop
      _ ≤ _ := liminf_le_of_le (by isBoundedDefault) fun b hb => by
          obtain ⟨n, hn⟩ := hb.exists
          exact hn.trans (hBn2 _)
  · refine order_of_lintegral hr ((dB.sub df).analyticAt ζ) ?_
    have e1 : ∫⁻ k in ball ζ r, ENNReal.ofReal (‖B k - f k‖ ^ 2 * ((‖k - ζ‖ ^ 2) ^ m)⁻¹ *
        Real.exp (-C)) ≤ ENNReal.ofReal M := by
      calc _ ≤ ∫⁻ k in ball ζ r, liminf (fun n => ENNReal.ofReal (‖T k - Bn (φ n) k‖ ^ 2 *
            Real.exp (-2 * ψ (φ n) k))) atTop := by
            refine lintegral_mono_ae ?_
            have h0 : ∀ᵐ k : ℂ ∂volume.restrict (ball ζ r), k ≠ ζ :=
              ae_restrict_of_ae (by simp [ae_iff])
            filter_upwards [h0, ae_restrict_mem measurableSet_ball] with k hk hkb
            have x0 : 0 < ‖k - ζ‖ ^ 2 := by
              have := norm_pos_iff.2 (sub_ne_zero.2 hk); positivity
            have t1 : Tendsto (fun n => ENNReal.ofReal (‖T k - Bn (φ n) k‖ ^ 2 *
                (((‖k - ζ‖ ^ 2 + ε (φ n)) ^ m)⁻¹ * Real.exp (-C)))) atTop
                (𝓝 (ENNReal.ofReal (‖B k - f k‖ ^ 2 * ((‖k - ζ‖ ^ 2) ^ m)⁻¹ * Real.exp (-C)))) := by
              have t2 : Tendsto (fun n => ((‖k - ζ‖ ^ 2 + ε (φ n)) ^ m)⁻¹) atTop
                  (𝓝 ((‖k - ζ‖ ^ 2) ^ m)⁻¹) := by
                have := ((tendsto_const_nhds (x := ‖k - ζ‖ ^ 2)).add
                  (tε.comp hφ.tendsto_atTop)).pow m
                rw [add_zero] at this
                exact this.inv₀ (by positivity)
              have := (((tendsto_const_nhds (x := T k)).sub (hB k)).norm.pow 2).mul
                (t2.mul_const (Real.exp (-C)))
              refine (ENNReal.continuous_ofReal.tendsto _).comp ?_
              rw [mul_assoc, ← norm_neg (B k - f k), neg_sub, ← hTζ k hkb]
              exact this
            rw [← t1.liminf_eq]
            refine liminf_le_liminf ?_
            filter_upwards [hφ.tendsto_atTop.eventually hw] with n hn
            refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ?_ (by positivity))
            have x1 : 0 < ‖k - ζ‖ ^ 2 + ε (φ n) := by have := hε (φ n); positivity
            have e2 : ((‖k - ζ‖ ^ 2 + ε (φ n)) ^ m)⁻¹ =
                Real.exp (-(m * Real.log (‖k - ζ‖ ^ 2 + ε (φ n)))) := by
              rw [Real.exp_neg, Real.exp_natCast_mul, Real.exp_log x1]
            rw [e2, ← Real.exp_add]
            exact Real.exp_le_exp.2 (by linarith [hn k hkb])
        _ ≤ ∫⁻ k, liminf (fun n => ENNReal.ofReal (‖T k - Bn (φ n) k‖ ^ 2 *
            Real.exp (-2 * ψ (φ n) k))) atTop := setLIntegral_le_lintegral _ _
        _ ≤ _ := lintegral_liminf_le fun n => by
            have := hT.continuous.measurable
            have := (dBn (φ n)).continuous.measurable
            have := (hψ (φ n)).continuous.measurable
            fun_prop
        _ ≤ _ := liminf_le_of_le (by isBoundedDefault) fun b hb => by
            obtain ⟨n, hn⟩ := hb.exists
            exact hn.trans (hBn1 _)
    have e3 : ∀ k, ENNReal.ofReal (‖B k - f k‖ ^ 2 * ((‖k - ζ‖ ^ 2) ^ m)⁻¹) =
        ENNReal.ofReal (Real.exp C) * ENNReal.ofReal (‖B k - f k‖ ^ 2 * ((‖k - ζ‖ ^ 2) ^ m)⁻¹ *
          Real.exp (-C)) := fun k => by
      rw [← ENNReal.ofReal_mul (by positivity)]
      congr 1
      have : Real.exp C * Real.exp (-C) = 1 := by rw [← Real.exp_add]; simp
      linear_combination (-(‖B k - f k‖ ^ 2 * ((‖k - ζ‖ ^ 2) ^ m)⁻¹)) * this
    simp only [e3]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (e1.trans_lt ENNReal.ofReal_lt_top)

end RapidDecay
