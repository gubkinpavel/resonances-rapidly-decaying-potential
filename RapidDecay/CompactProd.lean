module

public import RapidDecay.GenusOneLower
public import RapidDecay.HadamardFactor
public import RapidDecay.LogPoisson

/-!
# A Poisson bound for a product of genus zero

If the number of points of `S` in the disc of radius `r` is `O(r)`, then the product
`∏ (1 - k² / z²)^(S z)` is estimated in the upper half-plane through its values on the real line.
-/

@[expose] public section

noncomputable section

open Filter Topology Complex Set MeasureTheory

namespace RapidDecay

variable {S : ℂ → ℕ} {c N : ℝ}

/-- The weight in the estimate of the finite products. -/
def hk (s : ℝ) : ℝ := (1 + √|s|) * (s ^ 2 + 1 ^ 2)⁻¹

theorem hk_nonneg (s : ℝ) : 0 ≤ hk s := by unfold hk; positivity

theorem hk_le (s : ℝ) : hk s ≤ 2 := by
  unfold hk
  rw [← div_eq_mul_inv, div_le_iff₀ (by positivity)]
  have h1 := Real.sq_sqrt (abs_nonneg s)
  nlinarith [sq_nonneg (√|s| - 1), sq_nonneg (|s| - 1), sq_abs s]

theorem integrable_hk : Integrable hk := by
  have h := (integrable_inv_sq_add one_pos).1.add (integrable_sqrt_ker one_pos)
  refine h.congr (Eventually.of_forall fun s => ?_)
  simp only [Pi.add_apply, hk]; ring

theorem genFac_two_zero (S : ℂ → ℕ) (z k : ℂ) : genFac 2 0 S z k = (1 - (k / z) ^ 2) ^ S z := by
  simp [genFac, primE]

/-- The tail of `∑ S z / ‖z‖²`. -/
theorem tail_sum (hc : 0 ≤ c)
    (h : ∀ s : ℝ, 0 < s → countIn S {z | ‖z‖ ≤ s} ≤ ENNReal.ofReal (c * s)) (hN : 0 < N)
    {T : ℂ → ℕ} (hT : T ≤ S) (hTN : ∀ z, T z ≠ 0 → N ≤ ‖z‖) :
    Summable (fun z : ℂ => (T z : ℝ) * (‖z‖ ^ 2)⁻¹) ∧
      ∑' z : ℂ, (T z : ℝ) * (‖z‖ ^ 2)⁻¹ ≤ 20 * c / N := by
  have hs := (summable_logSum hc h hN).mul_left (2 / N ^ 2)
  have hle : ∀ z : ℂ, (T z : ℝ) * (‖z‖ ^ 2)⁻¹ ≤
      2 / N ^ 2 * ((S z : ℝ) * Real.log (1 + (N / ‖z‖) ^ 2)) := fun z => by
    by_cases hz : T z = 0
    · rw [hz, Nat.cast_zero, zero_mul]
      have := logTerm_nonneg S N z
      positivity
    have h1 := hTN z hz
    have hz0 : 0 < ‖z‖ := hN.trans_le h1
    set s := (N / ‖z‖) ^ 2
    have hs0 : 0 ≤ s := by positivity
    have hs1 : s ≤ 1 := pow_le_one₀ (by positivity) ((div_le_one hz0).2 h1)
    have h2 : s / 2 ≤ Real.log (1 + s) := by
      refine le_trans ?_ (Real.le_log_one_add_of_nonneg hs0)
      rw [div_le_div_iff₀ (by norm_num) (by positivity)]
      nlinarith
    have h3 : (‖z‖ ^ 2)⁻¹ = 2 / N ^ 2 * (s / 2) := by simp only [s]; field_simp
    have h4 : (T z : ℝ) ≤ S z := by exact_mod_cast hT z
    rw [h3]
    calc _ ≤ (S z : ℝ) * (2 / N ^ 2 * Real.log (1 + s)) := by gcongr
      _ = _ := by ring
  have hs' := Summable.of_nonneg_of_le (fun z => by positivity) hle hs
  refine ⟨hs', (hs'.tsum_le_tsum hle hs).trans ?_⟩
  rw [tsum_mul_left]
  calc _ ≤ 2 / N ^ 2 * (10 * c * N) := by gcongr; exact logSum_le hc h hN
    _ = _ := by field_simp; ring

/-- The product over the distant points is close to one. -/
theorem tail_prod (hc : 0 ≤ c)
    (h : ∀ s : ℝ, 0 < s → countIn S {z | ‖z‖ ≤ s} ≤ ENNReal.ofReal (c * s)) (hN : 0 < N)
    {T : ℂ → ℕ} (hT : T ≤ S) (hTN : ∀ z, T z ≠ 0 → N ≤ ‖z‖) (k : ℂ) :
    ‖genProd 2 0 T k‖ ≤ Real.exp (20 * c * ‖k‖ ^ 2 / N) ∧
      (‖k‖ ≤ N / 2 → Real.exp (-(40 * c * ‖k‖ ^ 2 / N)) ≤ ‖genProd 2 0 T k‖) := by
  obtain ⟨h1, h2⟩ := tail_sum hc h hN hT hTN
  have hG : GenSum 2 0 T := by simpa [GenSum] using h1
  have hw : ∀ z : ℂ, ‖(k / z) ^ 2‖ = ‖k‖ ^ 2 * (‖z‖ ^ 2)⁻¹ := fun z => by
    rw [norm_pow, norm_div, div_pow, div_eq_mul_inv]
  constructor
  · refine (norm_tprod_le_exp (hG.multipliable k) (c := fun z => ‖k‖ ^ 2 * (T z * (‖z‖ ^ 2)⁻¹))
      (fun z => ?_) (h1.mul_left _)).trans ?_
    · rw [genFac_two_zero, norm_pow]
      calc _ ≤ Real.exp (‖(k / z) ^ 2‖) ^ T z := by
            gcongr
            refine (norm_sub_le _ _).trans ?_
            rw [norm_one, add_comm]
            exact Real.add_one_le_exp _
        _ = _ := by rw [← Real.exp_natCast_mul, hw]; congr 1; ring
    · rw [tsum_mul_left, Real.exp_le_exp]
      calc _ ≤ ‖k‖ ^ 2 * (20 * c / N) := by gcongr
        _ = _ := by ring
  · intro hk
    refine le_trans ?_ (exp_le_norm_tprod (hG.multipliable k)
      (c := fun z => -(2 * ‖k‖ ^ 2) * (T z * (‖z‖ ^ 2)⁻¹)) (fun z => ?_) (h1.mul_left _))
    · rw [tsum_mul_left, Real.exp_le_exp]
      have : 2 * ‖k‖ ^ 2 * ∑' z : ℂ, (T z : ℝ) * (‖z‖ ^ 2)⁻¹ ≤ 2 * ‖k‖ ^ 2 * (20 * c / N) := by
        gcongr
      have e : 40 * c * ‖k‖ ^ 2 / N = 2 * ‖k‖ ^ 2 * (20 * c / N) := by ring
      rw [e]; linarith
    · rw [genFac_two_zero, norm_pow]
      by_cases hz : T z = 0
      · simp [hz]
      have hz0 : 0 < ‖z‖ := hN.trans_le (hTN z hz)
      set s := ‖(k / z) ^ 2‖
      have hs0 : 0 ≤ s := norm_nonneg _
      have hs1 : s ≤ 1 / 4 := by
        have h3 : ‖k / z‖ ≤ 1 / 2 := by
          rw [norm_div, div_le_iff₀ hz0]; linarith [hTN z hz]
        calc s = ‖k / z‖ ^ 2 := norm_pow _ _
          _ ≤ (1 / 2) ^ 2 := by gcongr
          _ = _ := by norm_num
      have h4 : Real.exp (-(2 * s)) ≤ ‖1 - (k / z) ^ 2‖ := by
        have h5 : 1 - s ≤ ‖1 - (k / z) ^ 2‖ := by
          have h6 := norm_sub_norm_le (1 : ℂ) ((k / z) ^ 2)
          rwa [norm_one] at h6
        refine le_trans ?_ h5
        rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by linarith)]
        refine le_trans ?_ (Real.add_one_le_exp _)
        rw [inv_le_comm₀ (by linarith) (by linarith), inv_le_iff_one_le_mul₀ (by linarith)]
        nlinarith
      calc _ = Real.exp (-(2 * s)) ^ T z := by 
            rw [← Real.exp_natCast_mul, show s = _ from hw z]; congr 1; ring
        _ ≤ _ := by gcongr

/-- An estimate of a finite product at a distant real point. -/
theorem finite_prod_far (hc : 0 ≤ c)
    (h : ∀ s : ℝ, 0 < s → countIn S {z | ‖z‖ ≤ s} ≤ ENNReal.ofReal (c * s)) (hN : 0 < N)
    (h0 : ∀ z, S z ≠ 0 → z ≠ 0) {F : Finset ℂ} (hF : ∀ z ∈ F, ‖z‖ ≤ N ∧ S z ≠ 0) (t : ℝ) :
    ∑ z ∈ F, (S z : ℝ) * Real.log ‖1 - ((t : ℂ) / z) ^ 2‖ ≤
      10 * c * N + 4 * c * N * √(|t| / N) := by
  have h1 : ∀ z ∈ F, (S z : ℝ) * Real.log ‖1 - ((t : ℂ) / z) ^ 2‖ ≤
      S z * Real.log (1 + (N / ‖z‖) ^ 2) + S z * (4 * √(|t| / N)) := fun z hz => by
    obtain ⟨hz1, hz2⟩ := hF z hz
    have hz0 : 0 < ‖z‖ := norm_pos_iff.2 (h0 z hz2)
    rw [← mul_add]
    gcongr
    have h2 : ‖1 - ((t : ℂ) / z) ^ 2‖ ≤ (1 + (N / ‖z‖) ^ 2) * (1 + |t| / N) ^ 2 := by
      refine (norm_sub_le _ _).trans ?_
      rw [norm_one, norm_pow, norm_div, norm_real, Real.norm_eq_abs]
      have h3 : |t| / ‖z‖ = N / ‖z‖ * (|t| / N) := by field_simp
      rw [h3]
      have h4 : 0 ≤ |t| / N := by positivity
      nlinarith [mul_nonneg (sq_nonneg (N / ‖z‖)) h4]
    have h5 : 0 ≤ |t| / N := by positivity
    rcases (norm_nonneg (1 - ((t : ℂ) / z) ^ 2)).eq_or_lt with h6 | h6
    · rw [← h6, Real.log_zero]
      have : 0 ≤ Real.log (1 + (N / ‖z‖) ^ 2) := Real.log_nonneg (by nlinarith [sq_nonneg (N / ‖z‖)])
      positivity
    · refine (Real.log_le_log h6 h2).trans ?_
      rw [Real.log_mul (by positivity) (by positivity), Real.log_pow]
      have := log_one_add_le_sqrt h5
      push_cast; linarith
  refine (Finset.sum_le_sum h1).trans ?_
  rw [Finset.sum_add_distrib, ← Finset.sum_mul]
  have h2 : ∑ z ∈ F, (S z : ℝ) ≤ c * N :=
    (countIn_le_iff (by positivity)).1 (h N hN) F fun z hz => (hF z hz).1
  have h3 := logSum_finset hc h hN F
  calc _ ≤ 10 * c * N + c * N * (4 * √(|t| / N)) := by gcongr
    _ = _ := by ring

end RapidDecay
