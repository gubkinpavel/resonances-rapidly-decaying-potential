module

public import RapidDecay.CompactProd

/-!
# The growth of a product of genus zero in the upper half-plane

Let the number of points of `S` in the disc of radius `r` be `O(r)`. If the canonical product of
genus zero is bounded on the real line by `C (1 + |t|)ⁿ e^{G(t)}` with an integrable `G`, then it is
bounded by `(1 + |x|)ⁿ e^{C (1 + y)}` at the points `x + iy`, `y ≥ 1`.
-/

@[expose] public section

noncomputable section

open Filter Topology Complex Set MeasureTheory

namespace RapidDecay

variable {S : ℂ → ℕ} {c N : ℝ} {G : ℝ → ℝ}

theorem real_div_sq_ne_one {z : ℂ} (hz : z.im ≠ 0) (t : ℝ) : ((t : ℂ) / z) ^ 2 ≠ 1 := fun h1 => by
  have hz0 : z ≠ 0 := fun h => hz (by rw [h]; rfl)
  rw [div_pow, div_eq_one_iff_eq (pow_ne_zero 2 hz0)] at h1
  rcases sq_eq_sq_iff_eq_or_eq_neg.1 h1 with h2 | h2
  · exact hz (by rw [← h2]; simp)
  · exact hz (by rw [show z = -(t : ℂ) by rw [h2, neg_neg]]; simp)

/-- An estimate of the finite product on the real line. -/
theorem finite_prod_real (hS : ∀ z, S z ≠ 0 → z.im ≠ 0) (hc : 0 ≤ c)
    (h : ∀ s : ℝ, 0 < s → countIn S {z | ‖z‖ ≤ s} ≤ ENNReal.ofReal (c * s)) (hN : 0 < N)
    (hG : GenSum 2 0 S) {A : ℝ} {t : ℝ} (hA0 : 0 ≤ A)
    (hA : ‖genProd 2 0 S t‖ ≤ Real.exp A) {F : Finset ℂ}
    (hF : ∀ z, z ∈ F ↔ ‖z‖ ≤ N ∧ S z ≠ 0) :
    ∑ z ∈ F, (S z : ℝ) * Real.log ‖1 - ((t : ℂ) / z) ^ 2‖ ≤
      A + 100 * c * (t ^ 2 / N * hk (t / N)) := by
  have h0 : ∀ z, S z ≠ 0 → z ≠ 0 := fun z hz h1 => hS z hz (by rw [h1]; rfl)
  have ha : ‖(t : ℂ)‖ = |t| := by rw [norm_real, Real.norm_eq_abs]
  have hkn := hk_nonneg (t / N)
  have hs2 : (t / N) ^ 2 = (|t| / N) ^ 2 := by rw [div_pow, div_pow, sq_abs]
  have hs1 : |t / N| = |t| / N := by rw [abs_div, abs_of_pos hN]
  have hsq := Real.sq_sqrt (show 0 ≤ |t| / N by positivity)
  rcases le_total |t| (N / 2) with ht | ht
  · have h1 := (tail_prod hc h hN (offSet_le S F) (fun z hz => by
      by_contra h2
      refine hz ?_
      have : z ∈ F := (hF z).2 ⟨(not_le.1 h2).le, fun h3 => hz (by simp [offSet, h3])⟩
      simp [offSet, this]) (t : ℂ)).2 (by rwa [ha])
    rw [hG.split F, norm_mul, norm_prod] at hA
    have hpos : ∀ z ∈ F, 0 < ‖genFac 2 0 S z t‖ := fun z hz => by
      exact norm_pos_iff.2 (genFac_ne_zero fun hz1 => real_div_sq_ne_one (hS z hz1) t)
    have hp := Finset.prod_pos hpos
    have h2 : (∏ z ∈ F, ‖genFac 2 0 S z t‖) * Real.exp (-(40 * c * ‖(t : ℂ)‖ ^ 2 / N)) ≤
        Real.exp A := (mul_le_mul_of_nonneg_left h1 hp.le).trans hA
    have h3 := Real.log_le_log (by positivity) h2
    rw [Real.log_exp, Real.log_mul hp.ne' (Real.exp_pos _).ne', Real.log_exp,
      Real.log_prod fun z hz => (hpos z hz).ne', ha, sq_abs] at h3
    have h4 : ∀ z ∈ F, Real.log ‖genFac 2 0 S z t‖ =
        (S z : ℝ) * Real.log ‖1 - ((t : ℂ) / z) ^ 2‖ := fun z _ => by
      rw [genFac_two_zero, norm_pow, Real.log_pow]
    rw [Finset.sum_congr rfl h4] at h3
    have h5 : 4 / 5 ≤ hk (t / N) := by
      unfold hk
      rw [← div_eq_mul_inv, le_div_iff₀ (by positivity), hs2]
      have h6 : |t| / N ≤ 1 / 2 := by rw [div_le_iff₀ hN]; linarith
      have h7 : 0 ≤ |t| / N := by positivity
      nlinarith [Real.sqrt_nonneg |t / N|]
    have h6 : 40 * c * t ^ 2 / N ≤ 100 * c * (t ^ 2 / N * hk (t / N)) := by
      calc _ = 40 * c * (t ^ 2 / N * 1) := by ring
        _ ≤ 40 * c * (t ^ 2 / N * (5 / 4 * hk (t / N))) := by gcongr; linarith
        _ = 50 * c * (t ^ 2 / N * hk (t / N)) := by ring
        _ ≤ _ := by gcongr; norm_num
    linarith
  · refine (finite_prod_far hc h hN h0 (fun z hz => (hF z).1 hz) t).trans ?_
    set s := |t| / N
    have hs : 1 / 2 ≤ s := by rw [le_div_iff₀ hN]; linarith
    have h1 : t ^ 2 / N = N * s ^ 2 := by simp only [s]; rw [div_pow, sq_abs]; field_simp
    have h2 : (1 + √s) / 5 ≤ s ^ 2 * hk (t / N) := by
      unfold hk
      rw [hs2, hs1, div_le_iff₀ (by norm_num)]
      have h3 : 1 ≤ s ^ 2 * (s ^ 2 + 1 ^ 2)⁻¹ * 5 := by
        rw [← div_eq_mul_inv, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]; nlinarith
      calc 1 + √s = (1 + √s) * 1 := (mul_one _).symm
        _ ≤ (1 + √s) * (s ^ 2 * (s ^ 2 + 1 ^ 2)⁻¹ * 5) := by gcongr
        _ = _ := by ring
    rw [h1]
    have h3 : 100 * c * (N * s ^ 2 * hk (t / N)) ≥ 100 * c * N * ((1 + √s) / 5) := by
      calc _ = 100 * c * N * (s ^ 2 * hk (t / N)) := by ring
        _ ≥ _ := by gcongr
    have h4 : 0 ≤ c * N := by positivity
    nlinarith [mul_nonneg h4 (Real.sqrt_nonneg s)]

/-- Integration of the weight against the Poisson kernel. -/
theorem poisson_weight {k : ℂ} (hk0 : 0 < k.im) (hN : 0 < N) :
    Integrable (fun t : ℝ => t ^ 2 / N * hk (t / N) * pk k t) ∧
      ∫ t : ℝ, t ^ 2 / N * hk (t / N) * pk k t ≤
        k.im * (∫ s, hk s) + 4 * k.re ^ 2 / N := by
  obtain ⟨p1, p2⟩ := integral_pk hk0
  have h1 : Integrable fun t : ℝ => hk (t / N) := integrable_hk.comp_div hN.ne'
  have h2 : ∫ t : ℝ, hk (t / N) = N * ∫ s, hk s := by
    rw [Measure.integral_comp_div, abs_of_pos hN, smul_eq_mul]
  have hle : ∀ t : ℝ, t ^ 2 / N * hk (t / N) * pk k t ≤
      k.im / N * hk (t / N) + 4 * k.re ^ 2 / N * pk k t := fun t => by
    have h3 := hk_nonneg (t / N)
    have h4 := hk_le (t / N)
    have h5 := pk_nonneg hk0 t
    have h6 : (t - k.re) ^ 2 * pk k t ≤ k.im / 3 := by
      unfold pk
      have h7 : (t - k.re) ^ 2 * ((t - k.re) ^ 2 + k.im ^ 2)⁻¹ ≤ 1 := by
        rw [← div_eq_mul_inv, div_le_one (by positivity)]; nlinarith
      calc _ = k.im / Real.pi * ((t - k.re) ^ 2 * ((t - k.re) ^ 2 + k.im ^ 2)⁻¹) := by ring
        _ ≤ k.im / 3 * 1 := by gcongr; exact Real.pi_gt_three.le
        _ = _ := mul_one _
    have h8 : t ^ 2 * pk k t ≤ k.im + 2 * k.re ^ 2 * pk k t := by
      have : t ^ 2 ≤ 2 * (t - k.re) ^ 2 + 2 * k.re ^ 2 := by nlinarith [sq_nonneg (t - 2 * k.re)]
      nlinarith [mul_le_mul_of_nonneg_right this h5]
    calc _ = hk (t / N) / N * (t ^ 2 * pk k t) := by ring
      _ ≤ hk (t / N) / N * (k.im + 2 * k.re ^ 2 * pk k t) := by gcongr
      _ = k.im / N * hk (t / N) + hk (t / N) * (2 * k.re ^ 2 / N * pk k t) := by ring
      _ ≤ k.im / N * hk (t / N) + 2 * (2 * k.re ^ 2 / N * pk k t) := by gcongr
      _ = _ := by ring
  have hi := (h1.const_mul (k.im / N)).add (p1.const_mul (4 * k.re ^ 2 / N))
  have hi' : Integrable fun t : ℝ => t ^ 2 / N * hk (t / N) * pk k t := by
    refine hi.mono' ?_ (Eventually.of_forall fun t => ?_)
    · exact (((continuous_id.pow 2).div_const N).aestronglyMeasurable.mul
        h1.aestronglyMeasurable).mul p1.aestronglyMeasurable
    · rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg (by positivity) (hk_nonneg _))
        (pk_nonneg hk0 t))]
      exact hle t
  refine ⟨hi', (integral_mono hi' hi hle).trans (le_of_eq ?_)⟩
  have v := integral_add (h1.const_mul (k.im / N)) (p1.const_mul (4 * k.re ^ 2 / N))
  simp only [Pi.add_apply]
  rw [v, integral_const_mul, integral_const_mul, h2, p2]
  field_simp

/-- The Poisson integral of `log (1 + |t|)`. -/
theorem poisson_log_one_add : ∃ C : ℝ, 0 ≤ C ∧ ∀ k : ℂ, 1 ≤ k.im →
    Integrable (fun t : ℝ => Real.log (1 + |t|) * pk k t) ∧
      ∫ t : ℝ, Real.log (1 + |t|) * pk k t ≤ Real.log (1 + |k.re|) + C * k.im := by
  have h0 := integrable_sqrt_ker one_pos
  refine ⟨∫ u : ℝ, √|u| * (u ^ 2 + 1 ^ 2)⁻¹, integral_nonneg fun u => by positivity,
    fun k hk1 => ?_⟩
  have hk0 : 0 < k.im := by linarith
  obtain ⟨p1, p2⟩ := integral_pk hk0
  have h1 := (h0.comp_sub_right k.re).const_mul k.im
  have hle : ∀ t : ℝ, Real.log (1 + |t|) * pk k t ≤ Real.log (1 + |k.re|) * pk k t +
      k.im * (√|t - k.re| * ((t - k.re) ^ 2 + 1 ^ 2)⁻¹) := fun t => by
    have h2 : Real.log (1 + |t|) ≤ Real.log (1 + |k.re|) + 2 * √|t - k.re| := by
      have h3 := log_one_add_le_sqrt (abs_nonneg (t - k.re))
      have h4 : 1 + |t| ≤ (1 + |k.re|) * (1 + |t - k.re|) := by
        have : |t| ≤ |k.re| + |t - k.re| := by
          simpa using abs_add_le k.re (t - k.re)
        nlinarith [mul_nonneg (abs_nonneg k.re) (abs_nonneg (t - k.re))]
      have h5 := Real.log_le_log (by positivity) h4
      rw [Real.log_mul (by positivity) (by positivity)] at h5
      linarith
    have h6 : 2 * pk k t ≤ k.im * ((t - k.re) ^ 2 + 1 ^ 2)⁻¹ := by
      unfold pk
      calc _ = k.im * (2 / Real.pi) * ((t - k.re) ^ 2 + k.im ^ 2)⁻¹ := by ring
        _ ≤ k.im * 1 * ((t - k.re) ^ 2 + 1 ^ 2)⁻¹ := by
          gcongr
          rw [div_le_one Real.pi_pos]; linarith [Real.pi_gt_three]
        _ = _ := by ring
    calc _ ≤ (Real.log (1 + |k.re|) + 2 * √|t - k.re|) * pk k t :=
          mul_le_mul_of_nonneg_right h2 (pk_nonneg hk0 t)
      _ = Real.log (1 + |k.re|) * pk k t + √|t - k.re| * (2 * pk k t) := by ring
      _ ≤ Real.log (1 + |k.re|) * pk k t +
          √|t - k.re| * (k.im * ((t - k.re) ^ 2 + 1 ^ 2)⁻¹) := by gcongr
      _ = _ := by ring
  have hi := (p1.const_mul (Real.log (1 + |k.re|))).add h1
  have hl : ∀ t : ℝ, 0 ≤ Real.log (1 + |t|) := fun t =>
    Real.log_nonneg (by linarith [abs_nonneg t])
  have hi' : Integrable fun t : ℝ => Real.log (1 + |t|) * pk k t := by
    refine hi.mono' ?_ (Eventually.of_forall fun t => ?_)
    · refine Continuous.aestronglyMeasurable ?_ |>.mul p1.aestronglyMeasurable
      exact (continuous_const.add continuous_abs).log fun t =>
        (add_pos_of_pos_of_nonneg one_pos (abs_nonneg t)).ne'
    · rw [Real.norm_of_nonneg (mul_nonneg (hl t) (pk_nonneg hk0 t))]
      exact hle t
  refine ⟨hi', (integral_mono hi' hi hle).trans (le_of_eq ?_)⟩
  have v := integral_add (p1.const_mul (Real.log (1 + |k.re|))) h1
  simp only [Pi.add_apply]
  rw [v, integral_const_mul, integral_const_mul, p2, mul_one,
    integral_sub_right_eq_self (fun t : ℝ => √|t| * (t ^ 2 + 1 ^ 2)⁻¹) k.re, mul_comm k.im]

/-- The bound of the product in the upper half-plane. -/
theorem prod_bound (hS : ∀ z, S z ≠ 0 → z.im ≠ 0) (hD : DiscGrowth S 1) (n : ℕ)
    (hGi : Integrable G) (hG0 : ∀ t, 0 ≤ G t) {A : ℝ} (hA0 : 0 ≤ A)
    (hA : ∀ t : ℝ, ‖genProd 2 0 S t‖ ≤ Real.exp (A + n * Real.log (1 + |t|) + G t)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ k : ℂ, 1 ≤ k.im →
      ‖genProd 2 0 S k‖ ≤ (1 + |k.re|) ^ n * Real.exp (C * (1 + k.im)) := by
  have h00 : S 0 = 0 := by by_contra h; exact hS 0 h rfl
  obtain ⟨c, hc, hcount⟩ := hD.linear h00
  have hG : GenSum 2 0 S := hD.genSum zero_le_one (by norm_num)
  obtain ⟨C1, hC1, hlog⟩ := poisson_log_one_add
  set J := ∫ s, hk s
  have hJ : 0 ≤ J := integral_nonneg hk_nonneg
  set M := ∫ t, G t
  have hM : 0 ≤ M := integral_nonneg hG0
  refine ⟨A + n * C1 + M + 100 * c * J + 400 * c + 20 * c, by positivity, fun k hk1 => ?_⟩
  have hk0 : 0 < k.im := by linarith
  set N := ‖k‖ ^ 2 + 1
  have hN : 0 < N := by positivity
  have hf := hD.finite N
  set F := hf.toFinset
  have hF : ∀ z, z ∈ F ↔ ‖z‖ ≤ N ∧ S z ≠ 0 := fun z => by simp [F]
  -- the tail
  have ht := (tail_prod hc hcount hN (offSet_le S F) (fun z hz => by
    by_contra h2
    refine hz ?_
    have : z ∈ F := (hF z).2 ⟨(not_le.1 h2).le, fun h3 => hz (by simp [offSet, h3])⟩
    simp [offSet, this]) k).1
  -- the finite product
  have hfac : ∀ z ∈ F, z.im ≠ 0 := fun z hz => hS z ((hF z).1 hz).2
  have hpr : ‖∏ z ∈ F, genFac 2 0 S z k‖ ≤ Real.exp (∑ z ∈ F, (S z : ℝ) *
      ∫ t : ℝ, Real.log ‖1 - ((t : ℂ) / z) ^ 2‖ * pk k t) := by
    rw [norm_prod, Real.exp_sum]
    refine Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun z hz => ?_
    rw [genFac_two_zero, norm_pow, Real.exp_natCast_mul]
    gcongr
    exact (factor_le_poisson (hfac z hz) hk0).2
  have hint : ∀ z ∈ F, Integrable fun t : ℝ =>
      (S z : ℝ) * (Real.log ‖1 - ((t : ℂ) / z) ^ 2‖ * pk k t) := fun z hz =>
    (factor_le_poisson (hfac z hz) hk0).1.const_mul _
  obtain ⟨w1, w2⟩ := poisson_weight hk0 hN
  obtain ⟨l1, l2⟩ := hlog k hk1
  obtain ⟨p1, p2⟩ := integral_pk hk0
  have hpk1 : ∀ t, pk k t ≤ 1 := fun t => by
    unfold pk
    have h1 : k.im * ((t - k.re) ^ 2 + k.im ^ 2)⁻¹ ≤ 1 := by
      rw [← div_eq_mul_inv, div_le_one (by positivity)]; nlinarith [sq_nonneg (t - k.re)]
    calc _ = k.im * ((t - k.re) ^ 2 + k.im ^ 2)⁻¹ / Real.pi := by ring
      _ ≤ 1 := by rw [div_le_one Real.pi_pos]; linarith [Real.pi_gt_three]
  have g1 : Integrable fun t => G t * pk k t := by
    refine hGi.mono' (hGi.aestronglyMeasurable.mul p1.aestronglyMeasurable)
      (Eventually.of_forall fun t => ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (hG0 t) (pk_nonneg hk0 t))]
    exact mul_le_of_le_one_right (hG0 t) (hpk1 t)
  have g2 : ∫ t, G t * pk k t ≤ M :=
    integral_mono g1 hGi fun t => mul_le_of_le_one_right (hG0 t) (hpk1 t)
  have hmain : ∑ z ∈ F, (S z : ℝ) * ∫ t : ℝ, Real.log ‖1 - ((t : ℂ) / z) ^ 2‖ * pk k t ≤
      A + n * (Real.log (1 + |k.re|) + C1 * k.im) + M +
        100 * c * (k.im * J + 4 * k.re ^ 2 / N) := by
    simp_rw [← integral_const_mul]
    rw [← integral_finsetSum _ hint]
    have hi1 := ((p1.const_mul A).add (l1.const_mul (n : ℝ))).add g1
    have hi := hi1.add (w1.const_mul (100 * c))
    refine (integral_mono (integrable_finsetSum _ hint) hi fun t => ?_).trans ?_
    · have h3 := finite_prod_real hS hc hcount hN hG (t := t)
        (add_nonneg (add_nonneg hA0 (mul_nonneg n.cast_nonneg
          (Real.log_nonneg (by linarith [abs_nonneg t])))) (hG0 t)) (hA t) hF
      have h4 := mul_le_mul_of_nonneg_right h3 (pk_nonneg hk0 t)
      rw [Finset.sum_mul] at h4
      simp only [Pi.add_apply]
      calc _ = ∑ z ∈ F, (S z : ℝ) * Real.log ‖1 - ((t : ℂ) / z) ^ 2‖ * pk k t :=
            Finset.sum_congr rfl fun z _ => by ring
        _ ≤ _ := h4
        _ = _ := by ring
    · have v1 := integral_add hi1 (w1.const_mul (100 * c))
      have v2 := integral_add ((p1.const_mul A).add (l1.const_mul (n : ℝ))) g1
      have v3 := integral_add (p1.const_mul A) (l1.const_mul (n : ℝ))
      simp only [Pi.add_apply] at v1 v2 v3 ⊢
      rw [v1, v2, v3, integral_const_mul, integral_const_mul, integral_const_mul, p2, mul_one]
      gcongr
  have hre : k.re ^ 2 ≤ N := by
    have := sq_le_sq₀ (abs_nonneg _) (norm_nonneg _) |>.2 (abs_re_le_norm k)
    rw [sq_abs] at this; simp only [N]; linarith
  have h5 : 4 * k.re ^ 2 / N ≤ 4 := by rw [div_le_iff₀ hN]; linarith
  have h6 : 20 * c * ‖k‖ ^ 2 / N ≤ 20 * c := by
    rw [div_le_iff₀ hN]; gcongr; simp only [N]; linarith
  rw [hG.split F, norm_mul]
  refine (mul_le_mul hpr ht (norm_nonneg _) (Real.exp_pos _).le).trans ?_
  have hx : (1 + |k.re|) ^ n = Real.exp (n * Real.log (1 + |k.re|)) := by
    rw [Real.exp_natCast_mul, Real.exp_log (by positivity)]
  rw [hx, ← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
  have h7 : 100 * c * (k.im * J + 4 * k.re ^ 2 / N) ≤ 100 * c * (k.im * J + 4) := by gcongr
  have h8 : 0 ≤ A * k.im := by positivity
  have h9 : 0 ≤ M * k.im := by positivity
  have h10 : 0 ≤ c * k.im := by positivity
  have h11 : 0 ≤ c * J := by positivity
  have h12 : 0 ≤ n * C1 := by positivity
  nlinarith

end RapidDecay
