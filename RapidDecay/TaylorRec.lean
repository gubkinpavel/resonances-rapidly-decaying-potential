module

public import Mathlib

/-!
# Taylor coefficients of an exponential

If `E' = Λ E`, then the Taylor coefficients of `E` at real points are bounded through those of `Λ`, both
uniformly and in `L¹` with the weight `x²`.
-/

@[expose] public section

noncomputable section

open scoped ENNReal
open MeasureTheory Filter Topology Set Complex

namespace RapidDecay

/-- The Taylor coefficients. -/
def tc (f : ℂ → ℂ) (l : ℕ) (x : ℂ) : ℂ := iteratedDeriv l f x / l.factorial

theorem tc_zero (f : ℂ → ℂ) (x : ℂ) : tc f 0 x = f x := by simp [tc]

/-- Leibniz's rule. -/
theorem tc_mul {f g : ℂ → ℂ} {x : ℂ} (hf : AnalyticAt ℂ f x) (hg : AnalyticAt ℂ g x) (l : ℕ) :
    tc (fun k => f k * g k) l x = ∑ j ∈ Finset.range (l + 1), tc f j x * tc g (l - j) x := by
  have h1 := iteratedDeriv_mul (n := l) (x := x) (f := f) (g := g) hf.contDiffAt hg.contDiffAt
  change iteratedDeriv l (fun k => f k * g k) x = _ at h1
  rw [tc, h1, Finset.sum_div]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hj' : j ≤ l := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
  have h2 : ((l.choose j : ℕ) : ℂ) * j.factorial * (l - j).factorial = l.factorial := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hj'
  have a1 : (j.factorial : ℂ) ≠ 0 := by exact_mod_cast j.factorial_ne_zero
  have a2 : ((l - j).factorial : ℂ) ≠ 0 := by exact_mod_cast (l - j).factorial_ne_zero
  have a3 : (l.choose j : ℂ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hj').ne'
  rw [tc, tc, ← h2]
  field_simp

theorem tc_deriv (f : ℂ → ℂ) (l : ℕ) (x : ℂ) : tc (deriv f) l x = (l + 1) * tc f (l + 1) x := by
  have a1 : (l.factorial : ℂ) ≠ 0 := by exact_mod_cast l.factorial_ne_zero
  have a2 : (l + 1 : ℂ) ≠ 0 := by exact_mod_cast l.succ_ne_zero
  rw [tc, tc, ← iteratedDeriv_succ', Nat.factorial_succ]
  push_cast; field_simp

/-- The recurrence for the coefficients. -/
theorem tc_rec {E L : ℂ → ℂ} {x : ℂ} (hE : AnalyticAt ℂ E x) (hL : AnalyticAt ℂ L x)
    (h : deriv E =ᶠ[𝓝 x] fun k => L k * E k) (l : ℕ) :
    ‖tc E (l + 1) x‖ ≤ ∑ j ∈ Finset.range (l + 1), ‖tc L j x‖ * ‖tc E (l - j) x‖ := by
  have h1 : (l + 1 : ℂ) * tc E (l + 1) x =
      ∑ j ∈ Finset.range (l + 1), tc L j x * tc E (l - j) x := by
    rw [← tc_deriv, ← tc_mul hL hE, tc, tc, h.iteratedDeriv_eq l]
  have h2 : ‖tc E (l + 1) x‖ ≤ ‖(l + 1 : ℂ) * tc E (l + 1) x‖ := by
    rw [norm_mul]
    refine le_mul_of_one_le_left (norm_nonneg _) ?_
    have : ((l : ℂ) + 1) = ((l + 1 : ℕ) : ℂ) := by push_cast; ring
    rw [this, norm_natCast]; exact_mod_cast Nat.le_add_left 1 l
  refine h2.trans ?_
  rw [h1]
  exact (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun j _ => norm_mul _ _)

/-- The weights `l^{-l/σ}`. -/
def bw (σ : ℝ) (l : ℕ) : ℝ := (l : ℝ) ^ (-(l / σ))

theorem bw_pos (σ : ℝ) (l : ℕ) : 0 < bw σ l := by
  rcases Nat.eq_zero_or_pos l with rfl | h
  · simp [bw]
  · have : (0 : ℝ) < l := by exact_mod_cast h
    unfold bw; positivity

theorem bw_zero (σ : ℝ) : bw σ 0 = 1 := by simp [bw]

theorem bw_mul {σ : ℝ} (hσ : 1 ≤ σ) (i j : ℕ) : bw σ i * bw σ j ≤ 2 ^ (i + j) * bw σ (i + j) := by
  have one : ∀ l : ℕ, bw σ l ≤ 2 ^ l * bw σ l := fun l =>
    le_mul_of_one_le_left (bw_pos σ l).le (one_le_pow₀ one_le_two)
  rcases Nat.eq_zero_or_pos i with rfl | hi
  · rw [bw_zero, one_mul, zero_add]; exact one j
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · rw [bw_zero, mul_one, add_zero]; exact one i
  have hi' : (0 : ℝ) < i := by exact_mod_cast hi
  have hj' : (0 : ℝ) < j := by exact_mod_cast hj
  have hs : (0 : ℝ) < i + j := by positivity
  have h1 := Real.geom_mean_le_arith_mean2_weighted (w₁ := i / (i + j)) (w₂ := j / (i + j))
    (p₁ := (i : ℝ)⁻¹) (p₂ := (j : ℝ)⁻¹) (by positivity) (by positivity) (by positivity) (by positivity)
    (by field_simp)
  have h2 : (i / (i + j) : ℝ) * (i : ℝ)⁻¹ + j / (i + j) * (j : ℝ)⁻¹ = 2 / (i + j) := by
    field_simp; norm_num
  rw [h2] at h1
  have h3 := Real.rpow_le_rpow (by positivity) h1 (by positivity : (0 : ℝ) ≤ (i + j) / σ)
  rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul (by positivity),
    ← Real.rpow_mul (by positivity), show (i / (i + j) : ℝ) * ((i + j) / σ) = i / σ by field_simp,
    show (j / (i + j) : ℝ) * ((i + j) / σ) = j / σ by field_simp, Real.inv_rpow hi'.le,
    Real.inv_rpow hj'.le, ← Real.rpow_neg hi'.le, ← Real.rpow_neg hj'.le,
    Real.div_rpow two_pos.le hs.le, div_eq_mul_inv (2 ^ _), ← Real.rpow_neg hs.le] at h3
  unfold bw
  push_cast
  refine h3.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
  rw [← Real.rpow_natCast]
  refine Real.rpow_le_rpow_of_exponent_le one_le_two ?_
  push_cast
  exact div_le_self hs.le hσ

/-- A pointwise bound through the integral of the derivative. -/
theorem sup_of_integral {f f' : ℝ → ℝ} {a : ℝ} (ha : 0 < a) (hd : ∀ x ∈ Ioi a, HasDerivAt f (f' x) x)
    (hc : ContinuousOn f' (Ioi a)) (hi : IntegrableOn f (Ioi a))
    (hi' : IntegrableOn (fun x => x ^ 2 * |f' x|) (Ioi a)) {x : ℝ} (hx : a < x) :
    x ^ 2 * |f x| ≤ ∫ t in Ioi a, t ^ 2 * |f' t| := by
  have h1 : IntegrableOn f' (Ioi a) := by
    refine (hi'.const_mul (a ^ 2)⁻¹).mono' (hc.aestronglyMeasurable measurableSet_Ioi) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    rw [← mul_assoc, Real.norm_eq_abs]
    refine le_mul_of_one_le_left (abs_nonneg _) ?_
    rw [← div_eq_inv_mul, one_le_div (by positivity)]
    have : a < t := ht
    gcongr
  have h2 := tendsto_zero_of_hasDerivAt_of_integrableOn_Ioi hd h1 hi
  have hsub : Ioi x ⊆ Ioi a := Ioi_subset_Ioi hx.le
  have h3 := integral_Ioi_of_hasDerivAt_of_tendsto (hd x hx).continuousAt.continuousWithinAt
    (fun t ht => hd t (hsub ht)) (h1.mono_set hsub) h2
  have h4 : |f x| = |∫ t in Ioi x, f' t| := by rw [h3, zero_sub, abs_neg]
  rw [h4]
  calc x ^ 2 * |∫ t in Ioi x, f' t| ≤ x ^ 2 * ∫ t in Ioi x, |f' t| := by
        gcongr; exact abs_integral_le_integral_abs
    _ = ∫ t in Ioi x, x ^ 2 * |f' t| := (integral_const_mul _ _).symm
    _ ≤ ∫ t in Ioi x, t ^ 2 * |f' t| := by
        refine setIntegral_mono_on ((h1.mono_set hsub).abs.const_mul _) (hi'.mono_set hsub)
          measurableSet_Ioi fun t ht => ?_
        have : x < t := ht
        have : 0 < x := ha.trans hx
        gcongr
    _ ≤ _ := setIntegral_mono_set hi' (Eventually.of_forall fun t => by positivity)
        (ae_of_all _ hsub)

variable {E L : ℂ → ℂ} {σ D M X : ℝ} {n : ℕ}

theorem geom_aux {D : ℝ} (hD : 1 ≤ D) (l : ℕ) :
    ∑ j ∈ Finset.range (l + 1), D ^ (j + 2) * (4 * D ^ 2) ^ (l - j) ≤ (4 * D ^ 2) ^ (l + 1) := by
  have h1 : ∀ j ∈ Finset.range (l + 1), D ^ (j + 2) * (4 * D ^ 2) ^ (l - j) ≤
      (4 * D ^ 2) ^ (l + 1) * ((1 / 2) ^ (j + 1)) := fun j hj => by
    have hj' : j ≤ l := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
    have e : (4 * D ^ 2) ^ (l + 1) = (4 * D ^ 2) ^ (j + 1) * (4 * D ^ 2) ^ (l - j) := by
      rw [← pow_add]; congr 1; omega
    have h2 : D ^ (j + 2) ≤ (4 * D ^ 2) ^ (j + 1) * (1 / 2) ^ (j + 1) := by
      rw [← mul_pow]
      calc D ^ (j + 2) ≤ D ^ (2 * (j + 1)) := pow_le_pow_right₀ hD (by omega)
        _ = (D ^ 2) ^ (j + 1) := pow_mul _ _ _
        _ ≤ _ := by gcongr; nlinarith [sq_nonneg D]
    rw [e]
    calc _ ≤ (4 * D ^ 2) ^ (j + 1) * (1 / 2) ^ (j + 1) * (4 * D ^ 2) ^ (l - j) := by gcongr
      _ = _ := by ring
  refine (Finset.sum_le_sum h1).trans ?_
  rw [← Finset.mul_sum]
  refine mul_le_of_le_one_right (by positivity) ?_
  have h3 : ∀ m : ℕ, ∑ j ∈ Finset.range m, (1 / 2 : ℝ) ^ (j + 1) = 1 - (1 / 2) ^ m := fun m => by
    induction m with
    | zero => simp
    | succ m ih => rw [Finset.sum_range_succ, ih]; ring
  rw [h3]
  linarith [pow_pos (by norm_num : (0 : ℝ) < 1 / 2) (l + 1)]

/-- The uniform bounds. -/
theorem exp_coeff_sup (hσ : 1 ≤ σ) (hD : 1 ≤ D) (hM : 0 ≤ M) (hX : 2 ^ n ≤ X)
    (hE : ∀ x : ℝ, X < x → AnalyticAt ℂ E x) (hL : ∀ x : ℝ, X < x → AnalyticAt ℂ L x)
    (hd : ∀ x : ℝ, X < x → deriv E =ᶠ[𝓝 (x : ℂ)] fun k => L k * E k)
    (h0 : ∀ x : ℝ, X < x → ‖E x‖ ≤ M)
    (hb : ∀ j < n, ∀ x : ℝ, X < x → x ^ 2 * ‖tc L j x‖ ≤ D ^ (j + 2) * bw σ (j + 1)) {x : ℝ} (hx : X < x)
    (l : ℕ) : l ≤ n → ‖tc E l x‖ ≤ M * (4 * D ^ 2) ^ l * bw σ l := by
  induction l using Nat.strong_induction_on with
  | _ l ih =>
    intro hl
    rcases l with _ | l
    · simpa [tc_zero, bw_zero] using h0 x hx
    refine (tc_rec (hE x hx) (hL x hx) (hd x hx) l).trans ?_
    have h2n : (0 : ℝ) < 2 ^ n := by positivity
    have hx2 : (4 : ℝ) ^ n ≤ x ^ 2 := by
      calc (4 : ℝ) ^ n = (2 ^ n) ^ 2 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
        _ ≤ _ := by have := hX.trans hx.le; gcongr
    have key : ∀ j ∈ Finset.range (l + 1), ‖tc L j x‖ * ‖tc E (l - j) x‖ ≤
        M * bw σ (l + 1) * (D ^ (j + 2) * (4 * D ^ 2) ^ (l - j)) := fun j hj => by
      have hj' : j ≤ l := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
      have h1 := hb j (by omega) x hx
      have h2 := ih (l - j) (by omega) (by omega)
      have h3 := bw_mul hσ (j + 1) (l - j)
      rw [show j + 1 + (l - j) = l + 1 by omega] at h3
      have h4 : (2 : ℝ) ^ (l + 1) ≤ 4 ^ n := by
        calc (2 : ℝ) ^ (l + 1) ≤ 2 ^ n := pow_le_pow_right₀ one_le_two hl
          _ ≤ _ := by gcongr; norm_num
      have h5 : (2 : ℝ) ^ (l + 1) * ‖tc L j x‖ ≤ D ^ (j + 2) * bw σ (j + 1) := by
        refine le_trans ?_ h1
        gcongr
        exact h4.trans hx2
      have b1 := bw_pos σ (l - j)
      refine le_of_mul_le_mul_left ?_ (by positivity : (0 : ℝ) < 2 ^ (l + 1))
      calc _ = (2 ^ (l + 1) * ‖tc L j x‖) * ‖tc E (l - j) x‖ := by ring
        _ ≤ (D ^ (j + 2) * bw σ (j + 1)) * (M * (4 * D ^ 2) ^ (l - j) * bw σ (l - j)) :=
          mul_le_mul h5 h2 (norm_nonneg _) (mul_nonneg (by positivity) (bw_pos _ _).le)
        _ = M * (D ^ (j + 2) * (4 * D ^ 2) ^ (l - j)) * (bw σ (j + 1) * bw σ (l - j)) := by ring
        _ ≤ M * (D ^ (j + 2) * (4 * D ^ 2) ^ (l - j)) * (2 ^ (l + 1) * bw σ (l + 1)) := by gcongr
        _ = _ := by ring
    refine (Finset.sum_le_sum key).trans ?_
    rw [← Finset.mul_sum]
    calc _ ≤ M * bw σ (l + 1) * (4 * D ^ 2) ^ (l + 1) := by
          have := (bw_pos σ (l + 1)).le
          gcongr; exact geom_aux hD l
      _ = _ := by ring

theorem continuousOn_tc {F : ℂ → ℂ} (h : ∀ x : ℝ, X < x → AnalyticAt ℂ F x) (l : ℕ) :
    ContinuousOn (fun x : ℝ => tc F l x) (Ioi X) := fun x hx => by
  have h1 : AnalyticAt ℂ (iteratedDeriv l F) x := by
    rw [iteratedDeriv_eq_iterate]; exact (h x hx).iterated_deriv l
  exact ((h1.continuousAt.comp continuous_ofReal.continuousAt).div_const _).continuousWithinAt

/-- The integral bounds. -/
theorem exp_coeff_integral (hσ : 1 ≤ σ) (hD : 1 ≤ D) (hM : 0 ≤ M) (hX : 2 ^ n ≤ X)
    (hE : ∀ x : ℝ, X < x → AnalyticAt ℂ E x) (hL : ∀ x : ℝ, X < x → AnalyticAt ℂ L x)
    (hd : ∀ x : ℝ, X < x → deriv E =ᶠ[𝓝 (x : ℂ)] fun k => L k * E k)
    (h0 : ∀ x : ℝ, X < x → ‖E x‖ ≤ M)
    (hb : ∀ j < n, ∀ x : ℝ, X < x → x ^ 2 * ‖tc L j x‖ ≤ D ^ (j + 2) * bw σ (j + 1))
    (hi : ∀ j < n, ∫⁻ x in Ioi X, ENNReal.ofReal (x ^ 2 * ‖tc L j x‖) ≤
      ENNReal.ofReal (D ^ (j + 2) * bw σ (j + 1))) {l : ℕ} (hl : l < n) :
    ∫⁻ x in Ioi X, ENNReal.ofReal (x ^ 2 * ‖tc E (l + 1) x‖) ≤
      ENNReal.ofReal (M * (8 * D ^ 2) ^ (l + 1) * bw σ (l + 1)) := by
  have hbw := fun l => (bw_pos σ l).le
  have hc := fun j => continuousOn_tc hL j
  have key : ∀ x ∈ Ioi X, ENNReal.ofReal (x ^ 2 * ‖tc E (l + 1) x‖) ≤ ∑ j ∈ Finset.range (l + 1),
      ENNReal.ofReal (M * (4 * D ^ 2) ^ (l - j) * bw σ (l - j)) *
        ENNReal.ofReal (x ^ 2 * ‖tc L j x‖) := fun x hx => by
    have h1 := tc_rec (hE x hx) (hL x hx) (hd x hx) l
    rw [Finset.sum_congr rfl fun j _ => (ENNReal.ofReal_mul (mul_nonneg (mul_nonneg hM
        (by positivity : (0 : ℝ) ≤ (4 * D ^ 2) ^ (l - j))) (hbw (l - j)))).symm, ← ENNReal.ofReal_sum_of_nonneg fun j _ =>
      mul_nonneg (mul_nonneg (mul_nonneg hM (by positivity)) (hbw _)) (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    calc _ ≤ x ^ 2 * ∑ j ∈ Finset.range (l + 1), ‖tc L j x‖ * ‖tc E (l - j) x‖ := by gcongr
      _ = ∑ j ∈ Finset.range (l + 1), ‖tc E (l - j) x‖ * (x ^ 2 * ‖tc L j x‖) := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
      _ ≤ _ := Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right
          (exp_coeff_sup hσ hD hM hX hE hL hd h0 hb hx (l - j) (by omega)) (by positivity)
  have hm : ∀ j, AEMeasurable (fun x : ℝ => ENNReal.ofReal (x ^ 2 * ‖tc L j x‖))
      (volume.restrict (Ioi X)) := fun j => by
    have h1 : ContinuousOn (fun x : ℝ => x ^ 2 * ‖tc L j x‖) (Ioi X) :=
      (continuous_pow 2).continuousOn.mul (hc j).norm
    exact (h1.aemeasurable measurableSet_Ioi).ennreal_ofReal
  refine (setLIntegral_mono_ae' measurableSet_Ioi (Eventually.of_forall key)).trans ?_
  rw [lintegral_finsetSum' _ fun j _ => (hm j).const_mul _]
  calc _ ≤ ∑ j ∈ Finset.range (l + 1), ENNReal.ofReal (M * (4 * D ^ 2) ^ (l - j) * bw σ (l - j)) *
        ENNReal.ofReal (D ^ (j + 2) * bw σ (j + 1)) := by
        refine Finset.sum_le_sum fun j hj => ?_
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        gcongr
        exact hi j (by have := Finset.mem_range.1 hj; omega)
    _ = ENNReal.ofReal (∑ j ∈ Finset.range (l + 1), M * (4 * D ^ 2) ^ (l - j) * bw σ (l - j) *
        (D ^ (j + 2) * bw σ (j + 1))) := by
        rw [ENNReal.ofReal_sum_of_nonneg fun j _ => mul_nonneg (mul_nonneg (mul_nonneg hM (by positivity))
          (hbw _)) (mul_nonneg (by positivity) (hbw _))]
        exact Finset.sum_congr rfl fun j _ => (ENNReal.ofReal_mul (mul_nonneg (mul_nonneg hM
          (by positivity)) (hbw _))).symm
    _ ≤ _ := by
        refine ENNReal.ofReal_le_ofReal ?_
        calc _ ≤ ∑ j ∈ Finset.range (l + 1), M * 2 ^ (l + 1) * bw σ (l + 1) *
              (D ^ (j + 2) * (4 * D ^ 2) ^ (l - j)) := by
              refine Finset.sum_le_sum fun j hj => ?_
              have hj' : j ≤ l := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
              have h3 := bw_mul hσ (j + 1) (l - j)
              rw [show j + 1 + (l - j) = l + 1 by omega] at h3
              calc _ = M * (D ^ (j + 2) * (4 * D ^ 2) ^ (l - j)) * (bw σ (j + 1) * bw σ (l - j)) := by ring
                _ ≤ M * (D ^ (j + 2) * (4 * D ^ 2) ^ (l - j)) * (2 ^ (l + 1) * bw σ (l + 1)) := by gcongr
                _ = _ := by ring
          _ ≤ M * 2 ^ (l + 1) * bw σ (l + 1) * (4 * D ^ 2) ^ (l + 1) := by
              rw [← Finset.mul_sum]
              have := hbw (l + 1)
              gcongr; exact geom_aux hD l
          _ = _ := by rw [show 8 * D ^ 2 = 2 * (4 * D ^ 2) by ring, mul_pow 2]; ring

end RapidDecay
