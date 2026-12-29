module

public import RapidDecay.WeightLocal
public import RapidDecay.InterpB
public import RapidDecay.LocalCount
public import RapidDecay.FullSmooth

/-!
# The weights for the class of superexponentially decaying potentials

The local weights are placed at the points `±ζ`, where `ζ` runs over the given multiset. The negative
part of the sum of their Laplacians is compensated by the Laplacian of `A (1 + y²)^{σ/2}`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Complex Set Topology Metric
open scoped ComplexConjugate

namespace RapidDecay

variable {η a r σ C A : ℝ} {S : ℂ → ℕ}

/-- The squared radius of the disc around the point `ζ`. -/
def sqr (ζ : ℂ) : ℝ := (ζ.im / 4) ^ 2

theorem norm_le_of_sqr {k ζ : ℂ} (h : ‖k - ζ‖ ^ 2 ≤ sqr ζ) : ‖k - ζ‖ ≤ |ζ.im| / 4 := by
  rw [sqr, ← sq_abs (ζ.im / 4), abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 4)] at h
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 h

theorem hgt_neg (η a u : ℝ) : hgt η a (-u) = hgt η a u := by simp [hgt, lgp]

/-- The discs do not meet the support of the data. -/
theorem sqr_le (hη : 0 < η) (hη4 : η ≤ 1 / 4) (ha : 0 ≤ a) (ha1 : a ≤ 1) (hrη : 4 * r ≤ η) {ζ : ℂ}
    (hd : hgt η a ζ.re ≤ |ζ.im|) {k : ℂ}
    (hk : (1 / 2 * hgt η a k.re ≤ |k.im| ∧ |k.im| ≤ 7 / 10 * hgt η a k.re) ∨
      (r ≤ ‖k‖ ∧ ‖k‖ ≤ 2 * r)) : sqr ζ ≤ ‖k - ζ‖ ^ 2 := by
  by_contra! h
  have h1 := norm_le_of_sqr h.le
  have h2 : |k.re - ζ.re| ≤ |ζ.im| / 4 := by simpa using (abs_re_le_norm (k - ζ)).trans h1
  have h3 : |k.im - ζ.im| ≤ |ζ.im| / 4 := by simpa using (abs_im_le_norm (k - ζ)).trans h1
  have h4 : 3 / 4 * |ζ.im| ≤ |k.im| := by
    have := abs_sub_abs_le_abs_sub ζ.im k.im
    rw [abs_sub_comm] at this
    linarith
  have d0 : η ≤ |ζ.im| := (le_hgt hη.le ha _).trans hd
  rcases hk with hk | hk
  · have h5 := (abs_le.1 (hgt_lipschitz hη.le ha ha1 k.re ζ.re)).2
    have h6 : η * |k.re - ζ.re| ≤ 1 / 4 * (|ζ.im| / 4) :=
      mul_le_mul hη4 h2 (abs_nonneg _) (by norm_num)
    linarith [hk.2]
  · linarith [abs_im_le_norm k, hk.2]

/-- The total negative part of the Laplacians. -/
theorem sum_near_le (hη : 0 < η) (hN : RectGrowth S σ)
    (hd : ∀ z, S z ≠ 0 → η ≤ |z.im|) {C0 : ℝ} (hC0 : 0 ≤ C0) : ∃ C1 : ℝ, 0 ≤ C1 ∧
    ∀ (F : Finset ℂ) (k : ℂ), ∑ ζ ∈ F, (S ζ : ℝ) * (if ‖k - ζ‖ ^ 2 ≤ sqr ζ then C0 / sqr ζ else 0) ≤
      C1 * (1 + k.im ^ 2) ^ (σ / 2 - 1) := by
  obtain ⟨A1, A10, hA1⟩ := hN.discCount
  set K := 16 * (1 / η ^ 2 + 2) with hK
  refine ⟨C0 * K * (A1 * 2 ^ σ), by positivity, fun F k => ?_⟩
  set x := 1 + k.im ^ 2 with hx
  have x0 : 0 < x := by positivity
  have sx : |k.im| ≤ √x := Real.abs_le_sqrt (by linarith)
  have sx1 : 1 ≤ √x := Real.one_le_sqrt.2 (by nlinarith [sq_nonneg k.im])
  have h1 := hA1 k.re (2 * √x) (by linarith) F
  have h2 : ∀ ζ ∈ F, (S ζ : ℝ) * (if ‖k - ζ‖ ^ 2 ≤ sqr ζ then C0 / sqr ζ else 0) ≤
      C0 * K / x * (if ‖ζ - (k.re : ℂ)‖ ≤ 2 * √x then (S ζ : ℝ) else 0) := fun ζ _ => by
    by_cases h0 : S ζ = 0
    · simp [h0]
    split_ifs with h3 h4 h4
    · have h5 := norm_le_of_sqr h3
      have h6 : |k.im - ζ.im| ≤ |ζ.im| / 4 := by simpa using (abs_im_le_norm (k - ζ)).trans h5
      have h7 : |k.im| ≤ 5 / 4 * |ζ.im| := by
        have := abs_sub_abs_le_abs_sub k.im ζ.im
        linarith
      have d0 := hd ζ h0
      have h8 : x ≤ K * sqr ζ := by
        have e1 : 1 ≤ 1 / η ^ 2 * |ζ.im| ^ 2 := by
          rw [one_div, inv_mul_eq_div, one_le_div (by positivity)]
          exact pow_le_pow_left₀ hη.le d0 2
        have e2 : k.im ^ 2 ≤ 2 * |ζ.im| ^ 2 := by
          rw [← sq_abs k.im]
          nlinarith [pow_le_pow_left₀ (abs_nonneg _) h7 2, sq_nonneg |ζ.im|]
        rw [hK, sqr, hx, div_pow, ← sq_abs ζ.im]
        linarith
      have s0 : 0 < sqr ζ := by
        have : 0 < |ζ.im| := hη.trans_le d0
        rw [sqr, ← sq_abs, abs_div]; positivity
      have h9 : C0 / sqr ζ ≤ C0 * K / x := by
        rw [div_le_div_iff₀ s0 x0]
        calc C0 * x ≤ C0 * (K * sqr ζ) := mul_le_mul_of_nonneg_left h8 hC0
          _ = _ := by ring
      calc _ ≤ (S ζ : ℝ) * (C0 * K / x) := mul_le_mul_of_nonneg_left h9 (Nat.cast_nonneg _)
        _ = _ := mul_comm _ _
    · refine absurd ?_ h4
      have h5 := norm_le_of_sqr h3
      have h6 : |k.im - ζ.im| ≤ |ζ.im| / 4 := by simpa using (abs_im_le_norm (k - ζ)).trans h5
      have h7 : 3 / 4 * |ζ.im| ≤ |k.im| := by
        have := abs_sub_abs_le_abs_sub ζ.im k.im
        rw [abs_sub_comm] at this
        linarith
      calc ‖ζ - (k.re : ℂ)‖ = ‖-(k - ζ) + (k - k.re)‖ := by congr 1; ring
        _ ≤ ‖k - ζ‖ + |k.im| := by
          refine (norm_add_le _ _).trans (add_le_add (norm_neg _).le ?_)
          have : k - k.re = k.im * I := by
            apply Complex.ext <;> simp
          rw [this, norm_mul, norm_I, mul_one, norm_real, Real.norm_eq_abs]
        _ ≤ _ := by linarith
    · rw [mul_zero]; positivity
    · simp
  refine (Finset.sum_le_sum h2).trans ?_
  rw [← Finset.mul_sum, ← Finset.sum_filter]
  refine (mul_le_mul_of_nonneg_left h1 (by positivity)).trans (le_of_eq ?_)
  rw [Real.mul_rpow (by norm_num) (by positivity), Real.sqrt_eq_rpow, ← Real.rpow_mul x0.le,
    Real.rpow_sub_one x0.ne', show 1 / 2 * σ = σ / 2 by ring]
  ring

/-- The compensating term. -/
theorem lapl_pow_ge (hσ : 1 < σ) (k : ℂ) :
    min 1 (σ - 1) * (1 + k.im ^ 2) ^ (σ / 2 - 1) ≤ lapl (fun k => (1 + k.im ^ 2) ^ (σ / 2)) k := by
  rw [lapl_pow]
  have x0 : 0 < 1 + k.im ^ 2 := by positivity
  have e : (1 + k.im ^ 2) ^ (σ / 2 - 1) = (1 + k.im ^ 2) * (1 + k.im ^ 2) ^ (σ / 2 - 2) := by
    rw [mul_comm, ← Real.rpow_add_one x0.ne']; congr 1; ring
  rw [e, ← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  have m1 := min_le_left 1 (σ - 1)
  have m2 := min_le_right 1 (σ - 1)
  have m0 : 0 < min 1 (σ - 1) := lt_min one_pos (by linarith)
  have : min 1 (σ - 1) * (1 + k.im ^ 2) ≤ 1 + (σ - 1) * k.im ^ 2 := by
    nlinarith [sq_nonneg k.im]
  have p : 0 ≤ 1 + (σ - 1) * k.im ^ 2 := by nlinarith [sq_nonneg k.im]
  nlinarith

/-- The term `A (1 + y²)^{σ/2}` dominates the logarithm on the support of the data. -/
theorem log_le_on_support (hη : 0 < η) (hσ : 1 ≤ σ) (haσ : a * σ = 1) (r : ℝ) :
    ∃ A C : ℝ, 0 ≤ A ∧ 0 ≤ C ∧ ∀ k : ℂ,
      (1 / 2 * hgt η a k.re ≤ |k.im| ∧ |k.im| ≤ 7 / 10 * hgt η a k.re) ∨
      (r ≤ ‖k‖ ∧ ‖k‖ ≤ 2 * r) →
      9 * Real.log (1 + ‖k‖ ^ 2) ≤ C + A * (1 + k.im ^ 2) ^ (σ / 2) := by
  refine ⟨9 * (2 * (2 / η) ^ σ + 2), 9 * Real.log (1 + (2 * r) ^ 2), by positivity,
    mul_nonneg (by norm_num) (Real.log_nonneg (by nlinarith [sq_nonneg (2 * r)])), fun k hk => ?_⟩
  have c0 : 0 ≤ Real.log (1 + (2 * r) ^ 2) := Real.log_nonneg (by nlinarith [sq_nonneg (2 * r)])
  set X := (1 + k.im ^ 2) ^ (σ / 2) with hX
  have X0 : 0 ≤ X := by positivity
  have q0 : 0 ≤ (2 / η) ^ σ := by positivity
  rcases hk with hk | hk
  · have L1 := one_le_lgp k.re
    have eX : X = (√(1 + k.im ^ 2)) ^ σ := by
      rw [hX, Real.sqrt_eq_rpow, ← Real.rpow_mul (by positivity)]; congr 1; ring
    have s1 : 1 ≤ √(1 + k.im ^ 2) := Real.one_le_sqrt.2 (by nlinarith [sq_nonneg k.im])
    have h1 : lgp k.re ≤ (2 / η) ^ σ * X := by
      have h2 : lgp k.re ^ a ≤ 2 / η * √(1 + k.im ^ 2) := by
        have : |k.im| ≤ √(1 + k.im ^ 2) := Real.abs_le_sqrt (by linarith)
        have h3 := hk.1.trans this
        rw [hgt] at h3
        rw [div_mul_eq_mul_div, le_div_iff₀ hη]; linarith
      calc lgp k.re = (lgp k.re ^ a) ^ σ := by
            rw [← Real.rpow_mul (by linarith), haσ, Real.rpow_one]
        _ ≤ (2 / η * √(1 + k.im ^ 2)) ^ σ := Real.rpow_le_rpow (by positivity) h2 (by linarith)
        _ = _ := by rw [Real.mul_rpow (by positivity) (by positivity), eX]
    have h4 : Real.log (1 + k.im ^ 2) ≤ 2 * X := by
      have h5 : √(1 + k.im ^ 2) ≤ X := by
        rw [eX]
        exact Real.self_le_rpow_of_one_le s1 hσ
      have h6 := Real.log_le_self (Real.sqrt_nonneg (1 + k.im ^ 2))
      rw [Real.log_sqrt (by positivity)] at h6
      linarith
    have h7 : Real.log (1 + k.re ^ 2) ≤ 2 * lgp k.re := by
      have h8 : Real.log (√(1 + k.re ^ 2)) ≤ lgp k.re :=
        Real.log_le_log (by positivity) (by linarith [Real.exp_pos 1])
      rw [Real.log_sqrt (by positivity)] at h8
      linarith
    have h9 : Real.log (1 + ‖k‖ ^ 2) ≤ Real.log (1 + k.re ^ 2) + Real.log (1 + k.im ^ 2) := by
      rw [← Real.log_mul (by positivity) (by positivity)]
      refine Real.log_le_log (by positivity) ?_
      rw [← normSq_eq_norm_sq, normSq_apply]
      nlinarith [mul_nonneg (sq_nonneg k.re) (sq_nonneg k.im)]
    nlinarith
  · have : Real.log (1 + ‖k‖ ^ 2) ≤ Real.log (1 + (2 * r) ^ 2) :=
      Real.log_le_log (by positivity) (by gcongr; exact hk.2)
    have : 0 ≤ 9 * (2 * (2 / η) ^ σ + 2) * X := by positivity
    linarith

end RapidDecay
