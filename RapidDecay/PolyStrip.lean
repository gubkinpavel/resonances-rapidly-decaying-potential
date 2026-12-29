module

public import RapidDecay.LowFactor

/-!
# Polynomials in exponents

Two facts for the Hadamard factorization of `b`: the polynomial in the exponent is determined up to a
constant, and an odd polynomial `iφ`, `φ` real of degree at least three, has a large real part on one of
the lines `Im k = ±t`, `t ∈ [1,2]`.
-/

@[expose] public section

noncomputable section

open Filter Topology Complex Set

namespace RapidDecay

theorem coeff_eq_of_exp_eq {A B : Polynomial ℂ} {G : ℂ → ℂ} (dG : Differentiable ℂ G)
    (h0 : ∀ z, analyticOrderAt G z ≠ ⊤)
    (h : ∀ k, G k ≠ 0 → cexp (A.eval k) = cexp (B.eval k)) {j : ℕ} (hj : j ≠ 0) :
    A.coeff j = B.coeff j := by
  set D := A - B
  have h1 : ∀ k, cexp (D.eval k) = 1 := fun z => by
    have h2 : ∀ᶠ k in 𝓝[≠] z, cexp (D.eval k) = 1 := by
      filter_upwards [(dG.analyticAt z).eventually_eq_zero_or_eventually_ne_zero.resolve_left
        fun h3 => h0 z (analyticOrderAt_eq_top.2 h3)] with k hk
      rw [Polynomial.eval_sub, Complex.exp_sub, h k hk, div_self (Complex.exp_ne_zero _)]
    have h3 : Tendsto (fun k => cexp (D.eval k)) (𝓝[≠] z) (𝓝 (cexp (D.eval z))) :=
      ((Complex.continuous_exp.comp D.continuous).tendsto z).mono_left nhdsWithin_le_nhds
    exact tendsto_nhds_unique (h3.congr' h2) tendsto_const_nhds
  have h2 : Polynomial.derivative D = 0 := by
    refine Polynomial.funext fun z => ?_
    have h3 : HasDerivAt (fun k => cexp (D.eval k)) (cexp (D.eval z) * (Polynomial.derivative D).eval z) z :=
      (D.hasDerivAt z).cexp
    rw [funext h1, h1, one_mul] at h3
    rw [Polynomial.eval_zero]
    exact h3.unique (hasDerivAt_const z 1)
  have h3 := Polynomial.derivative_eq_zero.1 h2
  have h4 : D.coeff j = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
  rwa [Polynomial.coeff_sub, sub_eq_zero] at h4

theorem im_pow_ge {x t : ℝ} {d : ℕ} (hd : d ≠ 0) (ht : 0 < t) (hx : d * t ≤ x) :
    t * x ^ (d - 1) ≤ (((x : ℂ) + t * I) ^ d).im := by
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast Nat.one_le_iff_ne_zero.2 hd
  have hx0 : 0 < x := by nlinarith
  set k : ℂ := x + t * I
  have hre : k.re = x := by simp [k]
  have him : k.im = t := by simp [k]
  have hk : 0 < ‖k‖ := norm_pos_iff.2 fun h => by rw [h] at hre; simp at hre; linarith
  have hxk : x ≤ ‖k‖ := by rw [← hre]; exact re_le_norm k
  have hθ0 : 0 ≤ arg k := arg_nonneg_iff.2 (by rw [him]; exact ht.le)
  have hθ1 : arg k ≤ Real.pi / 2 := arg_le_pi_div_two_iff.2 (Or.inl (by rw [hre]; exact hx0.le))
  have hs : Real.sin (arg k) = t / ‖k‖ := by rw [sin_arg, him]
  have hd2 : d * arg k ≤ Real.pi / 2 := by
    have h1 := Real.mul_le_sin hθ0 hθ1
    rw [hs, le_div_iff₀ hk] at h1
    have h2 : arg k * ‖k‖ ≤ Real.pi / 2 * t := by
      have := mul_le_mul_of_nonneg_left h1 (show 0 ≤ Real.pi / 2 by positivity)
      calc _ = Real.pi / 2 * (2 / Real.pi * arg k * ‖k‖) := by field_simp
        _ ≤ _ := this
    have h3 : (d * arg k) * ‖k‖ ≤ Real.pi / 2 * ‖k‖ := by
      calc _ = d * (arg k * ‖k‖) := by ring
        _ ≤ d * (Real.pi / 2 * t) := by gcongr
        _ = Real.pi / 2 * (d * t) := by ring
        _ ≤ _ := by gcongr; linarith
    exact le_of_mul_le_mul_right h3 hk
  have e : (k ^ d).im = ‖k‖ ^ d * Real.sin (d * arg k) := by
    conv_lhs => rw [← norm_mul_exp_arg_mul_I k]
    rw [mul_pow, ← Complex.exp_natCast_mul, ← ofReal_pow, im_ofReal_mul]
    congr 1
    rw [← mul_assoc, ← ofReal_natCast, ← ofReal_mul, exp_ofReal_mul_I_im]
  rw [e]
  have h4 : Real.sin (arg k) ≤ Real.sin (d * arg k) :=
    Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos]) hd2 (by nlinarith)
  calc _ ≤ t * ‖k‖ ^ (d - 1) := by gcongr
    _ = ‖k‖ ^ d * (t / ‖k‖) := by
        obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hd
        rw [Nat.succ_sub_one, pow_succ]; field_simp
    _ ≤ _ := by rw [← hs]; gcongr

theorem abs_im_pow_le (k : ℂ) (j : ℕ) : |(k ^ j).im| ≤ j * |k.im| * ‖k‖ ^ (j - 1) := by
  induction j with
  | zero => simp
  | succ n ih =>
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    rw [pow_succ, mul_im, Nat.succ_sub_one]
    calc _ ≤ |(k ^ n).re| * |k.im| + |(k ^ n).im| * |k.re| := by
          rw [← abs_mul, ← abs_mul]; exact abs_add_le _ _
      _ ≤ ‖k‖ ^ n * |k.im| + n * |k.im| * ‖k‖ ^ (n - 1) * ‖k‖ := by
          gcongr
          · rw [← norm_pow]; exact abs_re_le_norm _
          · exact abs_re_le_norm k
      _ = _ := by
          have : ‖k‖ ^ n = ‖k‖ ^ (n - 1) * ‖k‖ := by rw [← pow_succ]; congr 1; omega
          rw [this]; push_cast; ring

theorem re_lower_strip {P : Polynomial ℂ} (hd : 3 ≤ P.natDegree)
    (h1 : ∀ j, j ≠ 0 → (P.coeff j).re = 0) (h2 : P.coeff (P.natDegree - 1) = 0) :
    ∃ s a C R : ℝ, (s = 1 ∨ s = -1) ∧ 0 < a ∧ 1 ≤ R ∧ ∀ x t : ℝ, R ≤ x → 1 ≤ t → t ≤ 2 →
      a * x ^ 2 - C ≤ (P.eval ((x : ℂ) + (s * t : ℝ) * I)).re := by
  set d := P.natDegree
  have hc : P.coeff d ≠ 0 := by
    rw [Polynomial.coeff_natDegree, Polynomial.leadingCoeff_ne_zero]
    rintro h; simp [d, h] at hd
  have hα : (P.coeff d).im ≠ 0 := fun h => hc (Complex.ext (h1 d (by omega)) h)
  set α := (P.coeff d).im
  set M := ∑ j ∈ Finset.range (d + 1), ‖P.coeff j‖ * (j * 2)
  have hM : 0 ≤ M := Finset.sum_nonneg fun _ _ => by positivity
  obtain ⟨s, hs, hsα⟩ : ∃ s : ℝ, (s = 1 ∨ s = -1) ∧ -α * s = |α| := by
    rcases le_total 0 α with h | h
    · exact ⟨-1, Or.inr rfl, by rw [abs_of_nonneg h]; ring⟩
    · exact ⟨1, Or.inl rfl, by rw [abs_of_nonpos h]; ring⟩
  have hα0 : 0 < |α| := abs_pos.2 hα
  set C' := M * 3 ^ (d - 3)
  refine ⟨s, |α|, C' + ‖P.coeff 0‖, max (2 * d) (max 1 (C' / |α|)), hs, hα0,
    (le_max_left _ _).trans (le_max_right _ _), fun x t hx ht1 ht2 => ?_⟩
  have hx1 : 1 ≤ x := ((le_max_left _ _).trans (le_max_right _ _)).trans hx
  have hx2 : 2 * d ≤ x := (le_max_left _ _).trans hx
  have hx3 : C' ≤ |α| * x := by
    have := ((le_max_right _ _).trans (le_max_right _ _)).trans hx
    rwa [div_le_iff₀' hα0] at this
  set k : ℂ := (x : ℂ) + (s * t : ℝ) * I
  have him : |k.im| ≤ 2 := by
    have : k.im = s * t := by simp [k]
    rw [this, abs_mul, abs_of_nonneg (show 0 ≤ t by linarith)]
    rcases hs with rfl | rfl <;> simp <;> linarith
  have hkn : ‖k‖ ≤ 3 * x := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_I, norm_real, norm_real, Real.norm_of_nonneg (by linarith), Real.norm_eq_abs,
      abs_mul, abs_of_nonneg (show 0 ≤ t by linarith)]
    rcases hs with rfl | rfl <;> simp <;> linarith
  have hkn0 : 1 ≤ ‖k‖ := hx1.trans (by
    have := re_le_norm k
    simpa [k] using this)
  -- the leading term
  have hlead : |α| * x ^ (d - 1) ≤ (P.coeff d * k ^ d).re := by
    have h3 : (P.coeff d * k ^ d).re = -α * (k ^ d).im := by rw [mul_re, h1 d (by omega)]; ring
    have h4 : (k ^ d).im = s * (((x : ℂ) + t * I) ^ d).im := by
      rcases hs with h5 | h5
      · simp [k, h5]
      · have : k = (starRingEnd ℂ) ((x : ℂ) + t * I) := by simp [k, h5]
        rw [this, ← map_pow, conj_im, h5]; ring
    rw [h3, h4, ← mul_assoc, hsα]
    gcongr
    refine le_trans ?_ (im_pow_ge (by omega) (by linarith) ?_)
    · have : 0 ≤ x ^ (d - 1) := by positivity
      nlinarith
    · have : (0 : ℝ) ≤ d := d.cast_nonneg
      nlinarith
  -- the remaining terms
  have hrest : ∀ j ∈ Finset.range d, -(‖P.coeff j‖ * (j * 2) * (3 * x) ^ (d - 3)) -
      (if j = 0 then ‖P.coeff 0‖ else 0) ≤ (P.coeff j * k ^ j).re := fun j hj => by
    have hj' := Finset.mem_range.1 hj
    rcases eq_or_ne j 0 with rfl | hj0
    · simp; exact (abs_le.1 (abs_re_le_norm _)).1
    rw [ite_eq_right hj0, sub_zero]
    rcases eq_or_ne j (d - 1) with h3 | h3
    · rw [h3, h2]; simp
    have h4 : (P.coeff j * k ^ j).re = -((P.coeff j).im * (k ^ j).im) := by
      rw [mul_re, h1 j hj0]; ring
    rw [h4]
    refine neg_le_neg ((le_abs_self _).trans ?_)
    rw [abs_mul, mul_assoc]
    gcongr
    · exact abs_im_le_norm _
    · refine (abs_im_pow_le k j).trans ?_
      gcongr
      calc ‖k‖ ^ (j - 1) ≤ ‖k‖ ^ (d - 3) := pow_le_pow_right₀ hkn0 (by omega)
        _ ≤ _ := by gcongr
  have hsum := Finset.sum_le_sum hrest
  rw [Finset.sum_sub_distrib, Finset.sum_ite_eq' , ite_eq_left (Finset.mem_range.2 (by omega)),
    Finset.sum_neg_distrib, ← Finset.sum_mul] at hsum
  have h5 : (P.eval k).re = ∑ j ∈ Finset.range d, (P.coeff j * k ^ j).re + (P.coeff d * k ^ d).re := by
    rw [Polynomial.eval_eq_sum_range, Finset.sum_range_succ, add_re, re_sum]
  have h6 : (∑ j ∈ Finset.range d, ‖P.coeff j‖ * (j * 2)) * (3 * x) ^ (d - 3) ≤ C' * x ^ (d - 3) := by
    rw [mul_pow, ← mul_assoc]
    refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (by positivity))
      (by positivity)
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.2 (Nat.le_succ d))
      fun _ _ _ => by positivity
  have h7 : x ^ (d - 1) = x ^ (d - 3) * x ^ 2 := by rw [← pow_add]; congr 1; omega
  have h8 : 1 ≤ x ^ (d - 3) := one_le_pow₀ hx1
  have h9 : 0 ≤ |α| * x ^ 2 - C' := by nlinarith [mul_nonneg hα0.le (show 0 ≤ x * (x - 1) by nlinarith)]
  rw [h5]
  rw [h7] at hlead
  nlinarith [mul_le_mul_of_nonneg_right h8 h9]

end RapidDecay
