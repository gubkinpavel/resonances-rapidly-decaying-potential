module

public import RapidDecay.GenusOne

/-!
# A lower bound for canonical products of genus one

If `n(r) = O(r)` and the sums `∑_{|z| < r} 1/z` are bounded, then for every large real `x` there is
`y ∈ [1,2]` with `|Π(x + iy)| ≥ exp(-C x^{3/2})`, and one may take the same `y` for `x - iy`.
-/

@[expose] public section

noncomputable section

open Filter Topology Complex Set MeasureTheory

namespace RapidDecay

variable {S : ℂ → ℕ}

/-- A point of `[1,2]` that is far from a given finite set. -/
theorem exists_far (T : Finset ℝ) :
    ∃ y : ℝ, 1 ≤ y ∧ y ≤ 2 ∧ ∀ t ∈ T, 1 / (4 * ((T.card : ℝ) + 1)) ≤ |y - t| := by
  set η : ℝ := 1 / (4 * ((T.card : ℝ) + 1))
  have hη : 0 < η := by positivity
  by_contra! h
  have h1 : Icc (1 : ℝ) 2 ⊆ ⋃ t ∈ T, Metric.ball t η := fun y hy => by
    obtain ⟨t, ht, h2⟩ := h y hy.1 hy.2
    exact mem_iUnion₂.2 ⟨t, ht, by rwa [Metric.mem_ball, Real.dist_eq]⟩
  have h2 := (measure_mono (μ := volume) h1).trans (measure_biUnion_finset_le T _)
  simp_rw [Real.volume_ball, Real.volume_Icc, Finset.sum_const, nsmul_eq_mul] at h2
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
    ENNReal.ofReal_le_ofReal_iff (by positivity)] at h2
  have h3 : (T.card : ℝ) * (2 * η) < 1 := by
    simp only [η]
    rw [mul_one_div, mul_div_assoc', div_lt_one (by positivity)]
    linarith [(Nat.cast_nonneg T.card : (0 : ℝ) ≤ T.card)]
  linarith

theorem le_norm_primE_one {v : ℂ} {δ : ℝ} (hδ : 0 < δ) (h : 1 / 2 < ‖v‖ → δ ≤ ‖1 - v‖) :
    Real.exp ((if 1 / 2 < ‖v‖ then v.re + Real.log δ else 0) - 4 * Real.log (1 + ‖v‖ ^ 2)) ≤
      ‖primE 1 v‖ := by
  have h0 : 0 < 1 + ‖v‖ ^ 2 := by positivity
  have hl : 0 ≤ Real.log (1 + ‖v‖ ^ 2) := Real.log_nonneg (by nlinarith [sq_nonneg ‖v‖])
  split_ifs with h1
  · have e : primE 1 v = (1 - v) * cexp v := by simp [primE]
    rw [e, norm_mul, Complex.norm_exp]
    calc _ ≤ Real.exp (v.re + Real.log δ) := Real.exp_le_exp.2 (by linarith)
      _ = δ * Real.exp v.re := by rw [Real.exp_add, Real.exp_log hδ, mul_comm]
      _ ≤ _ := by gcongr; exact h h1
  · obtain ⟨r, h1, h2⟩ := primE_eq_exp 1 (not_lt.1 h1)
    rw [h1, Complex.norm_exp, zero_sub]
    refine Real.exp_le_exp.2 ?_
    have h3 : 1 - (1 + ‖v‖ ^ 2)⁻¹ ≤ Real.log (1 + ‖v‖ ^ 2) := Real.one_sub_inv_le_log_of_pos h0
    have h4 : ‖v‖ ^ 2 ≤ 1 / 4 := by nlinarith [norm_nonneg v]
    have h5 : ‖v‖ ^ 2 / 2 ≤ 1 - (1 + ‖v‖ ^ 2)⁻¹ := by
      rw [show 1 - (1 + ‖v‖ ^ 2)⁻¹ = ‖v‖ ^ 2 / (1 + ‖v‖ ^ 2) by field_simp; ring]
      gcongr
      linarith
    have h6 := (abs_le.1 (abs_re_le_norm r)).1
    norm_num at h2 ⊢
    linarith

theorem exp_le_norm_tprod {ι : Type*} {f : ι → ℂ} {c : ι → ℝ} (hf : Multipliable f)
    (h : ∀ i, Real.exp (c i) ≤ ‖f i‖) (hc : Summable c) :
    Real.exp (∑' i, c i) ≤ ‖∏' i, f i‖ := by
  refine le_of_tendsto_of_tendsto hc.hasSum.rexp hf.hasProd.norm (Eventually.of_forall fun F => ?_)
  simp only [Function.comp_def]
  exact Finset.prod_le_prod₀ (fun _ _ => (Real.exp_pos _).le) fun i _ => h i

/-- A lower bound at a point `k` whose distance from the points of `S` is at least `η`. -/
theorem le_norm_genProd_one (h : GenSum 1 1 S) {c : ℝ} (hc : 0 ≤ c)
    (hcount : ∀ s : ℝ, 0 < s → countIn S {z | ‖z‖ ≤ s} ≤ ENNReal.ofReal (c * s))
    {k : ℂ} (hk : 1 ≤ ‖k‖) {η : ℝ} (hη : 0 < η) (hη1 : η ≤ 1)
    (hfar : ∀ z, S z ≠ 0 → ‖z‖ < 2 * ‖k‖ → η ≤ ‖k - z‖) :
    Real.exp ((k * invSum S ‖k‖).re - 40 * c * ‖k‖ - 2 * c * ‖k‖ * Real.log (2 * ‖k‖ / η)) ≤
      ‖genProd 1 1 S k‖ := by
  classical
  have hk0 : 0 < ‖k‖ := by linarith
  have hs := summable_logSum hc hcount hk0
  have h1 := ((h.summable_inv ‖k‖).mul_left k)
  have h2 := (hasSum_re h1.hasSum).summable
  set δ := η / (2 * ‖k‖)
  have hδ : 0 < δ := by positivity
  have hL : Real.log δ = -Real.log (2 * ‖k‖ / η) := by rw [← Real.log_inv, inv_div]
  have hL0 : 0 ≤ Real.log (2 * ‖k‖ / η) :=
    Real.log_nonneg ((one_le_div hη).2 (by linarith))
  -- the points with `|z| < 2|k|`
  have hfin := h.finite_ball (2 * ‖k‖)
  set F := hfin.toFinset
  have hF0 : ∀ z ∉ F, (if ‖z‖ < 2 * ‖k‖ then (S z : ℝ) * Real.log δ else 0) = 0 ∨ z = 0 :=
    fun z hz => by
      rcases eq_or_ne z 0 with h0 | h0
      · exact Or.inr h0
      left
      split_ifs with h3
      · have : S z = 0 := by by_contra h4; exact hz (hfin.mem_toFinset.2 ⟨h0, h3, h4⟩)
        simp [this]
      · rfl
  have hS0 : S 0 = 0 := by
    by_contra h0
    have h3 := (countIn_le_iff (S := S) (A := {z | ‖z‖ ≤ 1 / (2 * (c + 1))}) (by positivity)).1
      (hcount (1 / (2 * (c + 1))) (by positivity)) {0} (by simp; positivity)
    rw [Finset.sum_singleton, mul_one_div, le_div_iff₀ (by positivity)] at h3
    have h4 : (1 : ℝ) ≤ S 0 := by exact_mod_cast Nat.one_le_iff_ne_zero.2 h0
    nlinarith
  have hF : ∀ z ∉ F, (if ‖z‖ < 2 * ‖k‖ then (S z : ℝ) * Real.log δ else 0) = 0 := fun z hz =>
    (hF0 z hz).elim id fun h0 => by simp [h0, hS0]
  have h3 : Summable fun z : ℂ => if ‖z‖ < 2 * ‖k‖ then (S z : ℝ) * Real.log δ else 0 :=
    summable_of_ne_finset_zero hF
  have h4 : -(2 * c * ‖k‖ * Real.log (2 * ‖k‖ / η)) ≤
      ∑' z : ℂ, if ‖z‖ < 2 * ‖k‖ then (S z : ℝ) * Real.log δ else 0 := by
    rw [tsum_eq_sum hF]
    have h5 := (countIn_le_iff (by positivity)).1 (hcount (2 * ‖k‖) (by positivity)) F
      fun z hz => (hfin.mem_toFinset.1 hz).2.1.le
    calc _ = (c * (2 * ‖k‖)) * Real.log δ := by rw [hL]; ring
      _ ≤ (∑ z ∈ F, (S z : ℝ)) * Real.log δ :=
        mul_le_mul_of_nonpos_right h5 (by rw [hL]; linarith)
      _ = _ := by
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun z hz => by rw [ite_eq_left (hfin.mem_toFinset.1 hz).2.1]
  have h5 : (k * invSum S ‖k‖).re - 40 * c * ‖k‖ - 2 * c * ‖k‖ * Real.log (2 * ‖k‖ / η) ≤
      ∑' z : ℂ, (((k * if ‖z‖ < 2 * ‖k‖ then (S z : ℂ) / z else 0).re +
        (if ‖z‖ < 2 * ‖k‖ then (S z : ℝ) * Real.log δ else 0)) -
          4 * ((S z : ℝ) * Real.log (1 + (‖k‖ / ‖z‖) ^ 2))) := by
    rw [(h2.add h3).tsum_sub (hs.mul_left 4), h2.tsum_add h3, tsum_mul_left]
    have h6 := logSum_le hc hcount hk0
    rw [logSum] at h6
    have h7 : (k * invSum S ‖k‖).re =
        ∑' z : ℂ, (k * if ‖z‖ < 2 * ‖k‖ then (S z : ℂ) / z else 0).re := by
      rw [invSum, ← tsum_mul_left, ← (hasSum_re h1.hasSum).tsum_eq]
    rw [h7]; linarith
  refine (Real.exp_le_exp.2 h5).trans (exp_le_norm_tprod (h.multipliable k) (fun z => ?_)
    ((h2.add h3).sub (hs.mul_left 4)))
  rcases eq_or_ne (S z) 0 with hz | hz
  · simp [genFac, hz]
  have hz0 : z ≠ 0 := by rintro rfl; exact hz hS0
  have hz1 : 0 < ‖z‖ := norm_pos_iff.2 hz0
  have h6 : 1 / 2 < ‖k / z‖ ↔ ‖z‖ < 2 * ‖k‖ := by
    rw [norm_div, lt_div_iff₀ hz1]; constructor <;> intro h <;> linarith
  rw [genFac, norm_pow, pow_one]
  refine le_trans (le_of_eq ?_) (pow_le_pow_left₀ (Real.exp_pos _).le
    (le_norm_primE_one (v := k / z) hδ fun h7 => ?_) (S z))
  · rw [← Real.exp_natCast_mul, norm_div]
    congr 1
    rw [← norm_div]
    simp only [h6]
    split_ifs
    · have : k * ((S z : ℂ) / z) = ((S z : ℝ) : ℂ) * (k / z) := by push_cast; ring
      rw [this, re_ofReal_mul]; ring
    · simp; ring
  · have h8 := h6.1 h7
    have e : ‖1 - k / z‖ = ‖k - z‖ / ‖z‖ := by
      rw [← norm_div, ← norm_neg, sub_div, div_self hz0, neg_sub]
    rw [e]
    simp only [δ]
    gcongr
    exact hfar z hz h8

end RapidDecay
