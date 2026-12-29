module

public import RapidDecay.DerivTail

/-!
# The bounds on the sums of inverse powers for potentials of the class `𝒲_δ`

Necessity in Theorem 1.5: Cauchy's formula for `log(𝒰(k)/(4k²))` near the half-line `(eⁿ,∞)`.
-/

@[expose] public section

noncomputable section

open scoped ComplexConjugate ENNReal
open MeasureTheory Filter Topology Complex Set Metric

namespace RapidDecay

variable {S : ℂ → ℕ} {V : ℝ → ℝ} {q m n : ℕ} {Q : Polynomial ℝ} {δ σ : ℝ}

/-- Cauchy's formula for the logarithm. -/
theorem FullData.log_cauchy (h : FullData S δ m Q) {r X : ℝ} {B : ℝ≥0∞} (hr : 0 < r) (hX : 0 < X)
    (hn : 0 < n) (hz : ∀ x : ℝ, X < x → ∀ z ∈ closedBall (x : ℂ) r,
      x ≤ 2 * ‖z‖ ∧ ‖Hm S δ m Q z‖ ≤ 2 * ‖z‖ ^ 2)
    (hB : ∀ y : ℝ, |y| ≤ r → ∫⁻ u, ‖Hm S δ m Q (ln y u)‖ₑ ≤ B) :
    ∫⁻ x in Ioi X, ENNReal.ofReal (x ^ 2 * ‖tc (Lm S δ m Q) (n - 1) x‖) ≤
      ENNReal.ofReal (2 * n / r ^ n) * B := by
  obtain ⟨l, rfl⟩ : ∃ l, n = l + 1 := ⟨n - 1, by omega⟩
  rw [Nat.add_sub_cancel]
  have dU := differentiable_calU h.gen m Q
  have dH : Differentiable ℂ (Hm S δ m Q) := dU.sub (by fun_prop)
  have hf : (0 : ℝ) < l.factorial := by positivity
  set c := ENNReal.ofReal ((l + 1).factorial / (2 * Real.pi * r ^ (l + 1)))
  have key : ∀ x ∈ Ioi X, ENNReal.ofReal (x ^ 2 * ‖tc (Lm S δ m Q) l x‖) ≤
      ENNReal.ofReal (2 / l.factorial) *
        (c * ∫⁻ θ in Ioc 0 (2 * Real.pi), ‖Hm S δ m Q (circleMap x r θ)‖ₑ) := fun x hx => by
    have hx0 : 0 < x := hX.trans hx
    have hne : ∀ z ∈ closedBall (x : ℂ) r, z ≠ 0 := fun z hzz h0 => by
      have := (hz x hx z hzz).1
      rw [h0, norm_zero] at this; linarith
    have hE : ∀ z ∈ closedBall (x : ℂ) r, Ex S δ m Q z = 1 + Hm S δ m Q z / (4 * z ^ 2) ∧
        ‖Hm S δ m Q z / (4 * z ^ 2)‖ ≤ 1 / 2 := fun z hzz => by
      have h0 := hne z hzz
      have h1 : 0 < ‖z‖ := norm_pos_iff.2 h0
      refine ⟨by rw [Ex, Hm]; field_simp; ring, ?_⟩
      rw [norm_div, norm_mul, norm_pow, norm_ofNat, div_le_iff₀ (by positivity)]
      linarith [(hz x hx z hzz).2]
    set G : ℂ → ℂ := fun k => log (Ex S δ m Q k)
    have hdE : ∀ z ∈ closedBall (x : ℂ) r, DifferentiableAt ℂ (Ex S δ m Q) z := fun z hzz => by
      have := hne z hzz
      exact (dU z).div (by fun_prop) (by positivity)
    have hslit : ∀ z ∈ closedBall (x : ℂ) r, Ex S δ m Q z ∈ slitPlane := fun z hzz => by
      rw [(hE z hzz).1]
      exact mem_slitPlane_of_norm_lt_one ((hE z hzz).2.trans_lt (by norm_num))
    have hdG : DiffContOnCl ℂ G (ball (x : ℂ) r) :=
      DifferentiableOn.diffContOnCl_ball (U := closedBall (x : ℂ) r) (fun z hzz =>
        ((hdE z hzz).clog (hslit z hzz)).differentiableWithinAt) subset_rfl
    have hG : deriv G =ᶠ[𝓝 (x : ℂ)] Lm S δ m Q := by
      filter_upwards [h.Ex_ode hx0, closedBall_mem_nhds (x : ℂ) hr] with z h1 h2
      have h3 := ((hdE z h2).hasDerivAt.clog (hslit z h2)).deriv
      rw [h1, mul_div_cancel_right₀ _ (slitPlane_ne_zero (hslit z h2))] at h3
      exact h3
    have h1 := eNorm_iteratedDeriv_le (l + 1) hr hdG
    rw [iteratedDeriv_succ', hG.iteratedDeriv_eq l] at h1
    have h2 : ENNReal.ofReal (x ^ 2 * ‖tc (Lm S δ m Q) l x‖) =
        ENNReal.ofReal (x ^ 2 / l.factorial) * ‖iteratedDeriv l (Lm S δ m Q) x‖ₑ := by
      rw [tc, norm_div, Complex.norm_natCast, ← ofReal_norm, ← ENNReal.ofReal_mul (by positivity)]
      congr 1; ring
    rw [h2]
    refine (mul_le_mul_right h1 _).trans ?_
    rw [mul_left_comm, mul_left_comm (ENNReal.ofReal (2 / l.factorial))]
    refine mul_le_mul_right ?_ _
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_mono fun θ => ?_
    have hθ : circleMap (x : ℂ) r θ ∈ closedBall (x : ℂ) r :=
      sphere_subset_closedBall (circleMap_mem_sphere _ hr.le θ)
    set z := circleMap (x : ℂ) r θ
    have h0 : 0 < ‖z‖ := norm_pos_iff.2 (hne z hθ)
    rw [← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have h3 : ‖G z‖ ≤ 3 / 2 * ‖Hm S δ m Q z / (4 * z ^ 2)‖ := by
      simp only [G]; rw [(hE z hθ).1]; exact norm_log_one_add_half_le_self (hE z hθ).2
    rw [norm_div, norm_mul, norm_pow, norm_ofNat] at h3
    have h4 : x ^ 2 ≤ 4 * ‖z‖ ^ 2 := by
      calc x ^ 2 ≤ (2 * ‖z‖) ^ 2 := by gcongr; exact (hz x hx z hθ).1
        _ = _ := by ring
    have h5 : x ^ 2 * ‖G z‖ ≤ 2 * ‖Hm S δ m Q z‖ := by
      calc _ ≤ (4 * ‖z‖ ^ 2) * (3 / 2 * (‖Hm S δ m Q z‖ / (4 * ‖z‖ ^ 2))) := by gcongr
        _ = 3 / 2 * ‖Hm S δ m Q z‖ := by field_simp
        _ ≤ _ := by linarith [norm_nonneg (Hm S δ m Q z)]
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div]
    gcongr
  refine (setLIntegral_mono_ae' measurableSet_Ioi (Eventually.of_forall key)).trans
    ((setLIntegral_le_lintegral _ _).trans ?_)
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine (mul_le_mul_right (lintegral_circle_le dH (l + 1) hr hB) _).trans (le_of_eq ?_)
  rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
  congr 2
  rw [Nat.factorial_succ]; push_cast; field_simp

/-- **Necessity in Theorem 1.5.** -/
theorem FullData.coeffBounds_of (h : FullData S δ m Q) {C : ℝ} (hC : 0 ≤ C)
    (hL : LineL1 (Hm S δ m Q) δ C)
    (hb : ∀ k : ℂ, ‖Hm S δ m Q k‖ ≤ Real.exp (C * (1 + |k.im|) ^ rho δ)) :
    CoeffBounds δ (Lm S δ m Q) := by
  have hρ := one_le_rho h.pos
  have hρ0 : 0 < rho δ := by linarith
  -- the general estimate
  have gen : ∀ (n : ℕ) (r X : ℝ), 0 < n → 0 < r → 2 * r ≤ X → 0 < X →
      Real.exp (C * (1 + r) ^ rho δ) ≤ X ^ 2 / 2 →
      ∫⁻ x in Ioi X, ENNReal.ofReal (x ^ 2 * ‖tc (Lm S δ m Q) (n - 1) x‖) ≤
        ENNReal.ofReal (2 * n / r ^ n * Real.exp (C * (1 + r) ^ rho δ)) := by
    intro n r X hn hr hrX hX hexp
    have hle : ∀ y : ℝ, |y| ≤ r → Real.exp (C * (1 + |y|) ^ rho δ) ≤ Real.exp (C * (1 + r) ^ rho δ) :=
      fun y hy => Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (by positivity) (by linarith) hρ0.le) hC)
    refine (h.log_cauchy (B := ENNReal.ofReal (Real.exp (C * (1 + r) ^ rho δ))) hr hX hn
      (fun x hx z hz => ?_) fun y hy => (hL.lintegral_le y).trans
        (ENNReal.ofReal_le_ofReal (hle y hy))).trans (le_of_eq ?_)
    · have h1 : ‖z - x‖ ≤ r := by simpa [dist_eq_norm] using hz
      have h2 : x ≤ 2 * ‖z‖ := by
        have := norm_sub_norm_le (x : ℂ) z
        rw [norm_sub_rev, norm_real, Real.norm_of_nonneg (by linarith)] at this
        linarith
      have h3 : |z.im| ≤ r := by
        have := (abs_im_le_norm (z - x)).trans h1
        rwa [sub_im, ofReal_im, sub_zero] at this
      refine ⟨h2, ((hb z).trans (hle _ h3)).trans (hexp.trans ?_)⟩
      have h4 : X ≤ 2 * ‖z‖ := by linarith
      nlinarith [norm_nonneg z]
    · rw [ENNReal.ofReal_mul (by positivity)]
  -- the choice of the radius
  set α := (1 + C * 2 ^ rho δ) ^ (-(1 / rho δ))
  have hb0 : 1 ≤ 1 + C * 2 ^ rho δ := by linarith [(by positivity : 0 ≤ C * 2 ^ rho δ)]
  have hα0 : 0 < α := by positivity
  have hα1 : α ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hb0 (by
    have : 0 < 1 / rho δ := by positivity
    linarith)
  have hαρ : C * 2 ^ rho δ * α ^ rho δ ≤ 1 := by
    rw [← Real.rpow_mul (by positivity), neg_mul, one_div_mul_cancel hρ0.ne', Real.rpow_neg_one,
      ← div_eq_mul_inv, div_le_one (by positivity)]
    linarith
  set c0 := C * 2 ^ rho δ
  have hc0 : 0 ≤ c0 := by positivity
  have hrad : ∀ n : ℕ, 0 < n → C * (1 + α * (n : ℝ) ^ (1 / rho δ)) ^ rho δ ≤ c0 + n := fun n hn => by
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
    set t := α * (n : ℝ) ^ (1 / rho δ)
    have ht : 0 ≤ t := by positivity
    have h1 : (1 + t) ^ rho δ ≤ 2 ^ rho δ * (1 + t ^ rho δ) := by
      rcases le_total t 1 with h2 | h2
      · calc (1 + t) ^ rho δ ≤ 2 ^ rho δ := Real.rpow_le_rpow (by positivity) (by linarith) hρ0.le
          _ ≤ _ := le_mul_of_one_le_right (by positivity) (by linarith [Real.rpow_nonneg ht (rho δ)])
      · calc (1 + t) ^ rho δ ≤ (2 * t) ^ rho δ := Real.rpow_le_rpow (by positivity) (by linarith) hρ0.le
          _ = 2 ^ rho δ * t ^ rho δ := Real.mul_rpow two_pos.le ht
          _ ≤ _ := by gcongr; linarith
    have h2 : t ^ rho δ = α ^ rho δ * n := by
      simp only [t]
      rw [Real.mul_rpow hα0.le (by positivity), ← Real.rpow_mul hn0.le, one_div_mul_cancel hρ0.ne',
        Real.rpow_one]
    calc _ ≤ C * (2 ^ rho δ * (1 + t ^ rho δ)) := by gcongr
      _ = c0 + c0 * α ^ rho δ * n := by rw [h2]; simp only [c0]; ring
      _ ≤ c0 + 1 * n := by gcongr
      _ = _ := by ring
  obtain ⟨n0, hn0⟩ : ∃ n0 : ℕ, c0 + 2 < n0 := exists_nat_gt _
  -- finiteness for every `n`
  have hfin : ∀ n : ℕ, 0 < n →
      ∫⁻ x in Ioi (Real.exp n), ENNReal.ofReal (x ^ 2 * ‖tc (Lm S δ m Q) (n - 1) x‖) < ⊤ := fun n hn => by
    set E := Real.exp (C * (1 + 1) ^ rho δ)
    have hE : 1 ≤ E := Real.one_le_exp (by positivity)
    set X := 2 * E
    have h1 := gen n 1 X hn one_pos (by simp only [X]; linarith) (by positivity) (by
      change E ≤ X ^ 2 / 2
      simp only [X]; nlinarith)
    have hsub : Ioi (Real.exp n) ⊆ Icc (Real.exp n) X ∪ Ioi X := fun x hx => by
      rcases le_or_gt x X with h' | h'
      · exact Or.inl ⟨le_of_lt hx, h'⟩
      · exact Or.inr h'
    refine (lintegral_mono_set hsub).trans_lt ((lintegral_union_le _ _ _).trans_lt
      (ENNReal.add_lt_top.2 ⟨?_, h1.trans_lt ENNReal.ofReal_lt_top⟩))
    have h2 : ContinuousOn (fun x : ℝ => x ^ 2 * ‖tc (Lm S δ m Q) (n - 1) x‖) (Icc (Real.exp n) X) :=
      ((continuous_pow 2).continuousOn.mul (continuousOn_tc (X := 0) (fun x hx => h.analytic hx)
        (n - 1)).norm).mono fun x hx => (Real.exp_pos _).trans_le hx.1
    have h3 := (h2.integrableOn_compact (μ := volume) isCompact_Icc).2
    rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun x => by positivity)] at h3
    exact h3
  set T : ℕ → ℝ := fun n =>
    (∫⁻ x in Ioi (Real.exp n), ENNReal.ofReal (x ^ 2 * ‖tc (Lm S δ m Q) (n - 1) x‖)).toReal
  have hT : ∀ n, 0 ≤ T n := fun n => ENNReal.toReal_nonneg
  have hbw := bw_pos (rho δ)
  set D := ∑ n ∈ Finset.range n0, T n / bw (rho δ) n
  have hD : 0 ≤ D := Finset.sum_nonneg fun n _ => div_nonneg (hT n) (hbw n).le
  set K := 4 * Real.exp 1 * Real.exp c0 / α
  have hK : 0 < K := by positivity
  refine ⟨1 + D + K, by positivity, fun n hn3 hnr => ?_⟩
  have hn : 0 < n := by omega
  rw [pow_eq_bw]
  rcases Nat.lt_or_ge n n0 with hlt | hge
  · rw [← ENNReal.ofReal_toReal (hfin n hn).ne]
    refine ENNReal.ofReal_le_ofReal ?_
    have h1 : T n / bw (rho δ) n ≤ D := Finset.single_le_sum
      (f := fun n => T n / bw (rho δ) n) (fun i _ => div_nonneg (hT i) (hbw i).le) (Finset.mem_range.2 hlt)
    rw [div_le_iff₀ (hbw n)] at h1
    refine h1.trans (mul_le_mul_of_nonneg_right ?_ (hbw n).le)
    calc D ≤ 1 + D + K := by linarith
      _ ≤ _ := le_self_pow₀ (by linarith) hn.ne'
  · have hnn : c0 + 2 < n := hn0.trans_le (by exact_mod_cast hge)
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    set r := α * (n : ℝ) ^ (1 / rho δ)
    have hr0 : 0 < r := by positivity
    have hrn : r ≤ n := by
      calc r ≤ 1 * (n : ℝ) ^ (1 : ℝ) := by
            simp only [r]
            gcongr
            rw [div_le_one hρ0]; exact hρ
        _ = n := by rw [one_mul, Real.rpow_one]
    have h2n : 2 * (n : ℝ) ≤ Real.exp n := by
      have h1 := Real.quadratic_le_exp_of_nonneg (by linarith : (0 : ℝ) ≤ n)
      nlinarith
    have h1 := gen n r (Real.exp n) hn hr0 (by linarith) (Real.exp_pos _) (by
      refine (Real.exp_le_exp.2 (hrad n hn)).trans ?_
      have h3 : Real.exp (c0 + n) * 2 ≤ Real.exp n ^ 2 := by
        have h4 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp 1]
        calc Real.exp (c0 + n) * 2 ≤ Real.exp (c0 + n) * Real.exp 1 := by gcongr
          _ = Real.exp (c0 + n + 1) := (Real.exp_add _ _).symm
          _ ≤ Real.exp ((2 : ℕ) * n) := Real.exp_le_exp.2 (by push_cast; linarith)
          _ = _ := Real.exp_natCast_mul _ _
      linarith)
    refine h1.trans (ENNReal.ofReal_le_ofReal ?_)
    have h5 : (r ^ n)⁻¹ = (α⁻¹) ^ n * bw (rho δ) n := by
      have := pow_eq_bw (σ := rho δ) 1 n
      rw [one_pow, one_mul, one_div, inv_pow] at this
      simp only [r]
      rw [mul_pow, mul_inv, this, inv_pow]
    have h6 : 2 * (n : ℝ) ≤ 4 ^ n := by
      have : (n : ℝ) ≤ 2 ^ n := by exact_mod_cast (Nat.lt_two_pow_self (n := n)).le
      have h2 : (2 : ℝ) ≤ 2 ^ n := le_self_pow₀ one_le_two hn.ne'
      calc _ ≤ (2 : ℝ) ^ n * 2 ^ n := by gcongr
        _ = _ := by rw [← mul_pow]; norm_num
    have h7 : Real.exp (C * (1 + r) ^ rho δ) ≤ (Real.exp 1 * Real.exp c0) ^ n := by
      rw [← Real.exp_add, ← Real.exp_natCast_mul]
      refine Real.exp_le_exp.2 ((hrad n hn).trans ?_)
      nlinarith
    have hb1 := (hbw n).le
    calc _ = 2 * n * ((α⁻¹) ^ n * bw (rho δ) n) * Real.exp (C * (1 + r) ^ rho δ) := by
          rw [← h5]; ring
      _ ≤ 4 ^ n * ((α⁻¹) ^ n * bw (rho δ) n) * (Real.exp 1 * Real.exp c0) ^ n := by gcongr
      _ = K ^ n * bw (rho δ) n := by
          simp only [K]; rw [div_eq_mul_inv, mul_pow _ α⁻¹, mul_assoc 4, mul_pow 4]; ring
      _ ≤ _ := by gcongr; linarith

end RapidDecay
