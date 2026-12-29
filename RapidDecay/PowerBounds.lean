module

public import RapidDecay.LogCoeff
public import RapidDecay.TaylorRec
public import RapidDecay.FullDeriv

/-!
# The bounds on the sums of inverse powers and the coefficients of `g`

The bounds (1.16) are equivalent to bounds for the derivatives of `g`.
-/

@[expose] public section

noncomputable section

open scoped ComplexConjugate ENNReal
open MeasureTheory Filter Topology Complex Set Metric

namespace RapidDecay

variable {S : ℂ → ℕ} {q m n : ℕ} {Q : Polynomial ℝ} {δ σ : ℝ}

/-- The integral of the power that comes from the logarithm. -/
theorem tail_power (hσ : 1 ≤ σ) (hn : 3 < n) :
    ∫⁻ x in Ioi (Real.exp n), ENNReal.ofReal (x ^ 2 * (x ^ n)⁻¹) ≤
      ENNReal.ofReal ((Real.exp 3 / (n : ℝ) ^ (1 / σ)) ^ n) := by
  have hn' : (4 : ℝ) ≤ n := by exact_mod_cast hn
  have hE := Real.exp_pos (n : ℝ)
  have hlt : (2 - n : ℝ) < -1 := by linarith
  have e : ∀ x ∈ Ioi (Real.exp n), x ^ 2 * (x ^ n)⁻¹ = x ^ (2 - n : ℝ) := fun x hx => by
    have hx0 : 0 < x := hE.trans hx
    rw [Real.rpow_sub hx0, Real.rpow_two, Real.rpow_natCast, div_eq_mul_inv]
  have h1 : ∫⁻ x in Ioi (Real.exp n), ENNReal.ofReal (x ^ 2 * (x ^ n)⁻¹) =
      ∫⁻ x in Ioi (Real.exp n), ENNReal.ofReal (x ^ (2 - n : ℝ)) :=
    setLIntegral_congr_fun measurableSet_Ioi fun x hx => by rw [e x hx]
  rw [h1, ← ofReal_integral_eq_lintegral_ofReal (integrableOn_Ioi_rpow_of_lt hlt hE)
    ((ae_restrict_mem measurableSet_Ioi).mono fun x hx => by
      have : 0 < x := hE.trans hx
      positivity), integral_Ioi_rpow_of_lt hlt hE]
  refine ENNReal.ofReal_le_ofReal ?_
  have h2 : -Real.exp n ^ (2 - n + 1 : ℝ) / (2 - n + 1) ≤ Real.exp n ^ (3 - n : ℝ) := by
    rw [show (2 - n + 1 : ℝ) = -(n - 3) by ring, neg_div_neg_eq, show -(n - 3 : ℝ) = 3 - n by ring]
    exact div_le_self (by positivity) (by linarith)
  refine h2.trans ?_
  rw [← Real.exp_mul, show (n : ℝ) * (3 - n) = n * (3 - n) from rfl, Real.exp_natCast_mul]
  gcongr
  rw [Real.exp_sub]
  gcongr
  calc (n : ℝ) ^ (1 / σ) ≤ (n : ℝ) ^ (1 : ℝ) := by
        refine Real.rpow_le_rpow_of_exponent_le (by linarith) ?_
        rw [div_le_one (by linarith)]; exact hσ
    _ ≤ _ := by rw [Real.rpow_one]; linarith [Real.add_one_le_exp (n : ℝ)]

theorem two_add_pow_le {a b t : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (ht : 0 < t) (hn : n ≠ 0) :
    2 * (a / t) ^ n + 2 * (b / t) ^ n ≤ ((2 * a + 2 * b) / t) ^ n := by
  have h1 : ∀ c : ℝ, 0 ≤ c → 2 * (c / t) ^ n ≤ (2 * c / t) ^ n := fun c hc => by
    rw [mul_div_assoc, mul_pow]
    have : (2 : ℝ) ≤ 2 ^ n := le_self_pow₀ one_le_two hn
    gcongr
  calc _ ≤ (2 * a / t) ^ n + (2 * b / t) ^ n := add_le_add (h1 a ha) (h1 b hb)
    _ ≤ (2 * a / t + 2 * b / t) ^ n := pow_add_pow_le (by positivity) (by positivity) hn
    _ = _ := by rw [add_div]

theorem summable_inv_pow (hσ : 0 ≤ σ) (hD : DiscGrowth S σ) (hn : σ < n) (x : ℝ) :
    Summable fun z : ℂ => (S z : ℂ) / ((x : ℂ) - z) ^ n := by
  have h1 := (hD.summable hσ hn).mul_left (2 ^ n)
  refine Summable.of_norm_bounded_eventually h1 ?_
  filter_upwards [(hD.finite (2 * |x|)).compl_mem_cofinite] with z hz
  by_cases h0 : S z = 0
  · simp [h0]
  have hz1 : 2 * |x| < ‖z‖ := by by_contra h; exact hz ⟨not_lt.1 h, h0⟩
  have hz0 : 0 < ‖z‖ := by linarith [abs_nonneg x]
  have h2 : ‖z‖ / 2 ≤ ‖(x : ℂ) - z‖ := by
    have := norm_sub_norm_le z (x : ℂ)
    rw [norm_sub_rev, norm_real, Real.norm_eq_abs] at this
    linarith
  rw [norm_div, norm_pow, norm_natCast, Real.rpow_neg hz0.le, Real.rpow_natCast]
  calc _ ≤ (S z : ℝ) / (‖z‖ / 2) ^ n := by gcongr
    _ = _ := by rw [div_pow]; field_simp

/-- The setting of the theorems on full resonance sets. -/
structure FullData (S : ℂ → ℕ) (δ : ℝ) (m : ℕ) (Q : Polynomial ℝ) : Prop where
  pos : 0 < δ
  im : ∀ z, S z ≠ 0 → z.im ≠ 0
  symm : IsSymmetric S
  disc : DiscGrowth S (rho δ)
  mle : m ≤ 1
  deg : Q.natDegree ≤ ⌊rho δ / 2⌋₊

/-- `g'` in the setting of the theorems. -/
abbrev Lm (S : ℂ → ℕ) (δ : ℝ) (m : ℕ) (Q : Polynomial ℝ) : ℂ → ℂ := lamU S ⌊rho δ / 2⌋₊ m Q

theorem FullData.gen (h : FullData S δ m Q) : GenSum 2 ⌊rho δ / 2⌋₊ S := genSum_of_discGrowth h.pos h.disc

theorem two_floor_le (hδ : 0 < δ) (hn : rho δ < n + 1) : 2 * ⌊rho δ / 2⌋₊ ≤ n := by
  have hρ := one_le_rho hδ
  have h1 : (⌊rho δ / 2⌋₊ : ℝ) ≤ rho δ / 2 := Nat.floor_le (by positivity)
  have h2 : ((2 * ⌊rho δ / 2⌋₊ : ℕ) : ℝ) < ((n + 1 : ℕ) : ℝ) := by push_cast; linarith
  have h3 : 2 * ⌊rho δ / 2⌋₊ < n + 1 := by exact_mod_cast h2
  omega

theorem FullData.tc_eq (h : FullData S δ m Q) (hn : rho δ < n + 1) (hn0 : 0 < n) {x : ℝ} (hx : 0 < x) :
    tc (Lm S δ m Q) n x = (((-1) ^ n * 2 * ((∑' z : ℂ, (S z : ℂ) / ((x : ℂ) - z) ^ (n + 1)).re -
      (1 - m) * (x ^ (n + 1))⁻¹) : ℝ) : ℂ) := by
  have hρ := one_le_rho h.pos
  have h1 := iteratedDeriv_lamU (m := m) h.gen h.im h.symm h.deg hx (two_floor_le h.pos hn) hn0
    (summable_inv_pow (by linarith) h.disc (by push_cast; exact hn) x)
  have h2 : (n.factorial : ℂ) ≠ 0 := by exact_mod_cast n.factorial_ne_zero
  rw [tc, h1]
  push_cast; field_simp

theorem FullData.norm_tc (h : FullData S δ m Q) (hn : rho δ < n + 1) (hn0 : 0 < n) {x : ℝ} (hx : 0 < x) :
    ‖tc (Lm S δ m Q) n x‖ ≤ 2 * |(∑' z : ℂ, (S z : ℂ) / ((x : ℂ) - z) ^ (n + 1)).re| +
        2 * (x ^ (n + 1))⁻¹ ∧
      |(∑' z : ℂ, (S z : ℂ) / ((x : ℂ) - z) ^ (n + 1)).re| ≤
        2 * ‖tc (Lm S δ m Q) n x‖ + 2 * (x ^ (n + 1))⁻¹ := by
  set P := (∑' z : ℂ, (S z : ℂ) / ((x : ℂ) - z) ^ (n + 1)).re
  have hX : 0 < (x ^ (n + 1))⁻¹ := by positivity
  set X := (x ^ (n + 1))⁻¹
  have e : ‖tc (Lm S δ m Q) n x‖ = 2 * |P - (1 - m) * X| := by
    rw [h.tc_eq hn hn0 hx, norm_real, Real.norm_eq_abs, abs_mul, abs_mul, abs_pow, abs_neg, abs_one,
      one_pow, one_mul, abs_two]
  have h1 : |(1 - m : ℝ) * X| ≤ X := by
    have hm : (m : ℝ) ≤ 1 := by exact_mod_cast h.mle
    have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg _
    rw [abs_of_nonneg (mul_nonneg (by linarith) hX.le)]
    exact mul_le_of_le_one_left hX.le (by linarith)
  rw [e]
  constructor
  · linarith [abs_sub P ((1 - m) * X)]
  · have h2 : |P| ≤ |P - (1 - m) * X| + |(1 - m : ℝ) * X| := by
      simpa using abs_add_le (P - (1 - m) * X) ((1 - m) * X)
    linarith [abs_nonneg (P - (1 - m) * X)]

/-- The bounds on the coefficients. -/
def CoeffBounds (δ : ℝ) (L : ℂ → ℂ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 3 < n → rho δ < n →
    ∫⁻ x in Ioi (Real.exp n), ENNReal.ofReal (x ^ 2 * ‖tc L (n - 1) x‖) ≤
      ENNReal.ofReal ((C / (n : ℝ) ^ (1 / rho δ)) ^ n)

/-- Two weighted bounds that differ by the power. -/
theorem transfer {a b : ℝ → ℝ} {C : ℝ} (hσ : 1 ≤ σ) (hC : 0 < C) (hn : 3 < n)
    (h1 : ∀ x ∈ Ioi (Real.exp n), a x ≤ 2 * b x + 2 * (x ^ n)⁻¹) (hb0 : ∀ x, 0 ≤ b x)
    (h2 : ∫⁻ x in Ioi (Real.exp n), ENNReal.ofReal (x ^ 2 * b x) ≤
      ENNReal.ofReal ((C / (n : ℝ) ^ (1 / σ)) ^ n)) :
    ∫⁻ x in Ioi (Real.exp n), ENNReal.ofReal (x ^ 2 * a x) ≤
      ENNReal.ofReal (((2 * C + 2 * Real.exp 3) / (n : ℝ) ^ (1 / σ)) ^ n) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have ht : 0 < (n : ℝ) ^ (1 / σ) := by positivity
  have hp : ∀ x ∈ Ioi (Real.exp n), 0 < x := fun x hx => (Real.exp_pos _).trans hx
  calc _ ≤ ∫⁻ x in Ioi (Real.exp n), (ENNReal.ofReal 2 * ENNReal.ofReal (x ^ 2 * b x) +
        ENNReal.ofReal 2 * ENNReal.ofReal (x ^ 2 * (x ^ n)⁻¹)) := by
        refine setLIntegral_mono_ae' measurableSet_Ioi (Eventually.of_forall fun x hx => ?_)
        have hx0 := hp x hx
        have := hb0 x
        rw [← ENNReal.ofReal_mul two_pos.le, ← ENNReal.ofReal_mul two_pos.le,
          ← ENNReal.ofReal_add (by positivity) (by positivity)]
        refine ENNReal.ofReal_le_ofReal ?_
        calc _ ≤ x ^ 2 * (2 * b x + 2 * (x ^ n)⁻¹) := by gcongr; exact h1 x hx
          _ = _ := by ring
    _ ≤ ENNReal.ofReal 2 * ENNReal.ofReal ((C / (n : ℝ) ^ (1 / σ)) ^ n) +
        ENNReal.ofReal 2 * ENNReal.ofReal ((Real.exp 3 / (n : ℝ) ^ (1 / σ)) ^ n) := by
        rw [lintegral_add_right _ (by fun_prop), lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        gcongr
        exact tail_power hσ hn
    _ ≤ _ := by
        rw [← ENNReal.ofReal_mul two_pos.le, ← ENNReal.ofReal_mul two_pos.le,
          ← ENNReal.ofReal_add (by positivity) (by positivity)]
        exact ENNReal.ofReal_le_ofReal (two_add_pow_le hC.le (Real.exp_pos 3).le ht (by omega))

/-- The bounds (1.16) through the coefficients of `g`. -/
theorem FullData.powerSum_iff (h : FullData S δ m Q) :
    PowerSumBounds δ S ↔ CoeffBounds δ (Lm S δ m Q) := by
  have hρ := one_le_rho h.pos
  have key : ∀ n : ℕ, 3 < n → rho δ < n → ∀ x ∈ Ioi (Real.exp n), _ := fun n hn hn' x hx =>
    h.norm_tc (n := n - 1) (by rw [Nat.cast_sub (by omega)]; simpa using hn') (by omega)
      ((Real.exp_pos _).trans hx)
  constructor
  · rintro ⟨C, hC, hb⟩
    refine ⟨2 * C + 2 * Real.exp 3, by positivity, fun n hn hn' => ?_⟩
    refine transfer hρ hC hn (fun x hx => ?_) (fun x => abs_nonneg _) (hb n hn hn')
    have := (key n hn hn' x hx).1
    rwa [show n - 1 + 1 = n by omega] at this
  · rintro ⟨C, hC, hb⟩
    refine ⟨2 * C + 2 * Real.exp 3, by positivity, fun n hn hn' => ?_⟩
    refine transfer hρ hC hn (fun x hx => ?_) (fun x => norm_nonneg _) (hb n hn hn')
    have := (key n hn hn' x hx).2
    rwa [show n - 1 + 1 = n by omega] at this

end RapidDecay
