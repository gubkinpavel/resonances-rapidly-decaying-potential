module

public import RapidDecay.DerivTail

/-!
# The bounds (9.7) from the bounds on the sums of inverse powers

Sufficiency in Theorem 1.5: near the origin Cauchy's estimate is used, far from it the bounds for the
coefficients of `g`.
-/

@[expose] public section

noncomputable section

open scoped ComplexConjugate ENNReal
open MeasureTheory Filter Topology Complex Set Metric

namespace RapidDecay

variable {S : ℂ → ℕ} {q m n : ℕ} {Q : Polynomial ℝ} {δ σ : ℝ}

/-- Cauchy's estimate on the bounded part. -/
theorem tc_middle {H : ℂ → ℂ} {C : ℝ} (hσ : 1 ≤ σ) (dH : Differentiable ℂ H) (hC : 0 ≤ C)
    (hb : ∀ k : ℂ, ‖H k‖ ≤ (1 + |k.re|) ^ 2 * Real.exp (C * (1 + |k.im|) ^ σ)) (hn : 0 < n) {x : ℝ}
    (hx : |x| ≤ Real.exp (n + 1)) :
    ‖tc H n x‖ ≤ (9 * Real.exp 4 * Real.exp (C * 2 ^ σ)) ^ n * bw σ n := by
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  set R := (n : ℝ) ^ (1 / σ)
  have hR1 : 1 ≤ R := Real.one_le_rpow hn1 (by positivity)
  have hR0 : 0 < R := by linarith
  have hRn : R ≤ n := by
    calc R ≤ (n : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hn1 (by
          rw [div_le_one (by linarith)]; exact hσ)
      _ = n := Real.rpow_one _
  have hRE : R ≤ Real.exp (n + 1) := by linarith [Real.add_one_le_exp ((n : ℝ) + 1)]
  have hE1 : 1 ≤ Real.exp ((n : ℝ) + 1) := Real.one_le_exp (by positivity)
  have hRσ : (1 + R) ^ σ ≤ 2 ^ σ * n := by
    calc (1 + R) ^ σ ≤ (2 * R) ^ σ := Real.rpow_le_rpow (by positivity) (by linarith) (by linarith)
      _ = _ := by
        rw [Real.mul_rpow two_pos.le hR0.le, ← Real.rpow_mul hn0.le, one_div_mul_cancel (by linarith),
          Real.rpow_one]
  have hsup : ∀ z ∈ sphere (x : ℂ) R, ‖H z‖ ≤
      (3 * Real.exp (n + 1)) ^ 2 * Real.exp (C * (2 ^ σ * n)) := fun z hz => by
    have hz' : ‖z - x‖ = R := by simpa [dist_eq_norm] using hz
    have h1 : |z.re| ≤ |x| + R := by
      have := (abs_re_le_norm (z - x)).trans hz'.le
      rw [sub_re, ofReal_re] at this
      linarith [abs_sub_abs_le_abs_sub z.re x]
    have h2 : |z.im| ≤ R := by
      have := (abs_im_le_norm (z - x)).trans hz'.le
      rwa [sub_im, ofReal_im, sub_zero] at this
    refine (hb z).trans (mul_le_mul ?_ (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left ?_ hC))
      (Real.exp_pos _).le (by positivity))
    · gcongr; linarith
    · exact (Real.rpow_le_rpow (by positivity) (by linarith) (by linarith)).trans hRσ
  have h1 := norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le n hR0 dH.diffContOnCl hsup
  have hf : (0 : ℝ) < n.factorial := by positivity
  have e : (R ^ n)⁻¹ = bw σ n := by
    have := pow_eq_bw (σ := σ) 1 n
    rwa [one_div, one_pow, one_mul, inv_pow] at this
  rw [tc, norm_div, norm_natCast, div_le_iff₀ hf]
  refine h1.trans ?_
  rw [mul_assoc, div_eq_mul_inv, e]
  have h3 : (3 * Real.exp (n + 1)) ^ 2 * Real.exp (C * (2 ^ σ * n)) ≤
      (9 * Real.exp 4 * Real.exp (C * 2 ^ σ)) ^ n := by
    rw [mul_pow, mul_pow, mul_pow, ← Real.exp_natCast_mul, ← Real.exp_natCast_mul, ← Real.exp_natCast_mul]
    have h4 : (3 : ℝ) ^ 2 ≤ 9 ^ n := by
      calc (3 : ℝ) ^ 2 = 9 ^ 1 := by norm_num
        _ ≤ _ := pow_le_pow_right₀ (by norm_num) hn
    refine mul_le_mul (mul_le_mul h4 (Real.exp_le_exp.2 ?_) (Real.exp_pos _).le (by positivity))
      (Real.exp_le_exp.2 (le_of_eq (by ring))) (Real.exp_pos _).le (by positivity)
    push_cast; linarith
  have := (bw_pos σ n).le
  calc _ = (3 * Real.exp (n + 1)) ^ 2 * Real.exp (C * (2 ^ σ * n)) * (n.factorial * bw σ n) := by ring
    _ ≤ (9 * Real.exp 4 * Real.exp (C * 2 ^ σ)) ^ n * (n.factorial * bw σ n) := by gcongr
    _ = _ := by ring

theorem norm_tc_neg {H : ℂ → ℂ} (he : ∀ k, H (-k) = H k) (l : ℕ) (x : ℂ) : ‖tc H l (-x)‖ = ‖tc H l x‖ := by
  have h1 := iteratedDeriv_comp_neg l H (-x)
  rw [show (fun k => H (-k)) = H from funext he, neg_neg] at h1
  rw [tc, tc, h1, norm_div, norm_div, norm_smul]
  simp

/-- The integral over the line through a half-line and a segment. -/
theorem lintegral_even_le {f : ℝ → ℝ≥0∞} (he : ∀ x, f (-x) = f x) (X : ℝ) :
    ∫⁻ x, f x ≤ 2 * (∫⁻ x in Ioi X, f x) + ∫⁻ x in Icc (-X) X, f x := by
  have h1 : ∫⁻ x in Iio (-X), f x = ∫⁻ x in Ioi X, f x := by
    have := (Measure.measurePreserving_neg (volume : Measure ℝ)).setLIntegral_comp_preimage_emb
      (MeasurableEquiv.neg ℝ).measurableEmbedding f (Iio (-X))
    simpa [he] using this.symm
  have h2 : (univ : Set ℝ) ⊆ (Iio (-X) ∪ Ioi X) ∪ Icc (-X) X := fun x _ => by
    rcases lt_or_ge x (-X) with h | h
    · exact Or.inl (Or.inl h)
    · rcases le_or_gt x X with h' | h'
      · exact Or.inr ⟨h, h'⟩
      · exact Or.inl (Or.inr h')
  rw [← setLIntegral_univ]
  refine (lintegral_mono_set h2).trans ((lintegral_union_le _ _ _).trans ?_)
  gcongr
  refine (lintegral_union_le _ _ _).trans (le_of_eq ?_)
  rw [h1, two_mul]

theorem factorial_bw_le (hδ : 0 < δ) (n : ℕ) :
    n.factorial * bw (rho δ) n ≤ (n : ℝ) ^ ((n : ℝ) / (1 + δ)) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [bw]
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have h1 : (n.factorial : ℝ) ≤ (n : ℝ) ^ (n : ℝ) := by
    rw [Real.rpow_natCast]; exact_mod_cast n.factorial_le_pow
  have h2 := one_div_rho hδ
  calc _ ≤ (n : ℝ) ^ (n : ℝ) * bw (rho δ) n := mul_le_mul_of_nonneg_right h1 (bw_pos _ _).le
    _ = _ := by
        rw [bw, ← Real.rpow_add hn0]
        congr 1
        rw [div_eq_mul_one_div (n : ℝ) (1 + δ), h2]; ring

/-- **Sufficiency in Theorem 1.5**, the bounds (9.7). -/
theorem FullData.derivBounds (h : FullData S δ m Q) (hN : RectGrowth S (rho δ))
    (hA : Admissible S ⌊rho δ / 2⌋₊ m Q fun x => x ^ 2) (hc : CoeffBounds δ (Lm S δ m Q)) :
    DerivBounds δ S ⌊rho δ / 2⌋₊ m Q := by
  have hρ := one_le_rho h.pos
  obtain ⟨hw, ⟨C, hC, hb⟩, M, hM, hg⟩ := admissible_bounds h.pos (le_refl (0 : ℝ)) zero_le_one h.im h.symm hN
    (m := m) (Q := Q) ⟨hA.1, hA.2.1, hA.2.2.1, by simpa using hA.2.2.2⟩
  have dH : Differentiable ℂ (Hm S δ m Q) := (differentiable_calU h.gen m Q).sub (by fun_prop)
  have hH : Integrable fun x : ℝ => Hm S δ m Q x := by
    refine (integrable_norm_iff (dH.continuous.comp continuous_ofReal).aestronglyMeasurable).1 ?_
    simpa using hw
  obtain ⟨N, K, hN3, hK, ht1, ht2⟩ := h.tail hc hA.2.2.2 hH hM hg
  have he : ∀ k, Hm S δ m Q (-k) = Hm S δ m Q k := fun k => by simp only [Hm, calU_neg, neg_sq]
  have hct : ∀ l, Continuous fun x : ℝ => tc (Hm S δ m Q) l x := fun l =>
    ((differentiable_iteratedDeriv dH l).continuous.comp continuous_ofReal).div_const _
  have heven : ∀ (l : ℕ) (X : ℝ), ∫⁻ x : ℝ, ENNReal.ofReal ‖tc (Hm S δ m Q) l x‖ ≤
      2 * (∫⁻ x in Ioi X, ENNReal.ofReal ‖tc (Hm S δ m Q) l x‖) +
        ∫⁻ x in Icc (-X) X, ENNReal.ofReal ‖tc (Hm S δ m Q) l x‖ := fun l X =>
    lintegral_even_le (f := fun x : ℝ => ENNReal.ofReal ‖tc (Hm S δ m Q) l x‖)
      (fun x => by rw [ofReal_neg, norm_tc_neg he]) X
  set K1 := 9 * Real.exp 4 * Real.exp (C * 2 ^ rho δ)
  have hK1 : 0 < K1 := by positivity
  set K2 := 2 * Real.exp 2 * K1
  -- high derivatives
  have hhigh : ∀ n, N ≤ n → ∫⁻ x : ℝ, ENNReal.ofReal ‖tc (Hm S δ m Q) n x‖ ≤
      ENNReal.ofReal ((2 * K + K2) ^ n * bw (rho δ) n) := fun n hn => by
    have hn0 : 0 < n := by omega
    have hbn := (bw_pos (rho δ) n).le
    have h1 : ∫⁻ x in Icc (-Real.exp ((n : ℝ) + 1)) (Real.exp (n + 1)),
        ENNReal.ofReal ‖tc (Hm S δ m Q) n x‖ ≤ ENNReal.ofReal (K2 ^ n * bw (rho δ) n) := by
      refine (setLIntegral_mono_ae' measurableSet_Icc (Eventually.of_forall fun x hx =>
        ENNReal.ofReal_le_ofReal (tc_middle hρ dH hC hb hn0 (abs_le.2 hx)))).trans ?_
      rw [setLIntegral_const, Real.volume_Icc, ← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      have h2 : Real.exp ((n : ℝ) + 1) - -Real.exp (n + 1) ≤ (2 * Real.exp 2) ^ n := by
        rw [mul_pow, ← Real.exp_natCast_mul, sub_neg_eq_add, ← two_mul]
        have : (1 : ℝ) ≤ n := by exact_mod_cast hn0
        gcongr
        · exact le_self_pow₀ one_le_two hn0.ne'
        · linarith
      calc _ ≤ K1 ^ n * bw (rho δ) n * (2 * Real.exp 2) ^ n := by gcongr
        _ = _ := by simp only [K2]; rw [mul_pow (2 * Real.exp 2)]; ring
    have h2 : (2 : ℝ≥0∞) = ENNReal.ofReal 2 := by simp
    refine (heven n _).trans ((add_le_add (mul_le_mul_right (ht1 n hn) 2) h1).trans ?_)
    rw [h2, ← ENNReal.ofReal_mul two_pos.le, ← ENNReal.ofReal_add (by positivity) (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have h3 : 2 * K ^ n ≤ (2 * K) ^ n := by
      rw [mul_pow]; gcongr; exact le_self_pow₀ one_le_two hn0.ne'
    calc _ = (2 * K ^ n + K2 ^ n) * bw (rho δ) n := by ring
      _ ≤ ((2 * K) ^ n + K2 ^ n) * bw (rho δ) n := by gcongr
      _ ≤ _ := by gcongr; exact pow_add_pow_le (by positivity) (by positivity) hn0.ne'
  -- low derivatives
  have hlow : ∀ n ≤ N, ∫⁻ x : ℝ, ENNReal.ofReal ‖tc (Hm S δ m Q) n x‖ < ⊤ := fun n hn => by
    refine (heven n (Real.exp (N + 1))).trans_lt (ENNReal.add_lt_top.2
      ⟨ENNReal.mul_lt_top (by simp) (ht2 n hn), ?_⟩)
    have h1 : IntegrableOn (fun x : ℝ => ‖tc (Hm S δ m Q) n x‖)
        (Icc (-Real.exp ((N : ℝ) + 1)) (Real.exp (N + 1))) :=
      (hct n).norm.continuousOn.integrableOn_compact isCompact_Icc
    simpa using (hasFiniteIntegral_iff_norm _).1 h1.2
  set T : ℕ → ℝ := fun n => (∫⁻ x : ℝ, ENNReal.ofReal ‖tc (Hm S δ m Q) n x‖).toReal
  set B := ∑ n ∈ Finset.range N, n.factorial * T n
  have hT : ∀ n, 0 ≤ T n := fun n => ENNReal.toReal_nonneg
  have hB : 0 ≤ B := Finset.sum_nonneg fun n _ => mul_nonneg (by positivity) (hT n)
  set A := 1 + B + (2 * K + K2)
  have hA1 : 1 ≤ A := by simp only [A]; linarith [(by positivity : 0 < K2)]
  refine ⟨A, fun n => ?_⟩
  rw [iteratedDeriv_ofReal dH n]
  have e : ∫⁻ x : ℝ, ‖iteratedDeriv n (Hm S δ m Q) x‖ₑ =
      ENNReal.ofReal n.factorial * ∫⁻ x : ℝ, ENNReal.ofReal ‖tc (Hm S δ m Q) n x‖ := by
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_congr fun x => ?_
    rw [← ENNReal.ofReal_mul (by positivity), ← ofReal_norm, tc, norm_div, Complex.norm_natCast,
      mul_div_cancel₀ _ (by exact_mod_cast n.factorial_ne_zero)]
  have hp : 0 ≤ (n : ℝ) ^ ((n : ℝ) / (1 + δ)) := by positivity
  refine integral_norm_le_of_lintegral
    ((differentiable_iteratedDeriv dH n).continuous.comp continuous_ofReal) (by positivity) ?_
  refine (le_of_eq e).trans ?_
  rcases Nat.lt_or_ge n N with hn | hn
  · rw [← ENNReal.ofReal_toReal (hlow n hn.le).ne, ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have h1 : n.factorial * T n ≤ B := Finset.single_le_sum
      (f := fun n : ℕ => (n.factorial : ℝ) * T n) (fun i _ => mul_nonneg (by positivity) (hT i))
      (Finset.mem_range.2 hn)
    have h2 : 1 ≤ (n : ℝ) ^ ((n : ℝ) / (1 + δ)) := by
      rcases Nat.eq_zero_or_pos n with rfl | h0
      · simp
      · have := h.pos
        exact Real.one_le_rpow (by exact_mod_cast h0) (by positivity)
    calc _ ≤ B := h1
      _ ≤ A := by simp only [A]; linarith [(by positivity : 0 < K2)]
      _ ≤ A ^ (n + 1) := le_self_pow₀ hA1 (by omega)
      _ ≤ _ := le_mul_of_one_le_right (by positivity) h2
  · refine (mul_le_mul_right (hhigh n hn) _).trans ?_
    rw [← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have h1 : (2 * K + K2) ^ n ≤ A ^ (n + 1) := by
      calc (2 * K + K2) ^ n ≤ A ^ n := by gcongr; simp only [A]; linarith
        _ ≤ _ := pow_le_pow_right₀ hA1 (by omega)
    calc _ = (2 * K + K2) ^ n * (n.factorial * bw (rho δ) n) := by ring
      _ ≤ _ := mul_le_mul h1 (factorial_bw_le h.pos n) (mul_nonneg (by positivity) (bw_pos _ _).le)
          (by positivity)

end RapidDecay
