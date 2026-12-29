module

public import RapidDecay.Split
public import RapidDecay.QFun
public import RapidDecay.FactorProblem

/-!
# The outer factor of `4k² + b(k) b(-k)`

For an entire `b = O(|k|^{-4})` in strips with `b(0) ≠ 0` the function `U(k) = 4k² + b(k) b(-k)` is
positive on `ℝ`, and `U(k) = v(k) v(-k)` near `ℝ` with `v = W₁ e^g`, where
`W₁(k) = 2i (k+3i)(k+4i)/(k+5i)` and `g = O(1/k)` in the closed upper half-plane.
-/

@[expose] public section

noncomputable section

open scoped ComplexConjugate
open MeasureTheory Filter Topology Complex Set

namespace RapidDecay

/-- The rational factor `2i (k+3i)(k+4i)/(k+5i) = 2ik + O(1)`. -/
def W1 (k : ℂ) : ℂ := 2 * I * ((k + 3 * I) * (k + 4 * I) / (k + 5 * I))

theorem add_ne_of_im {k : ℂ} {s : ℝ} (hk : -s < k.im) : k + s * I ≠ 0 := fun h => by
  have := congrArg im h
  simp at this; linarith

theorem W1_ne {k : ℂ} (hk : -3 < k.im) : W1 k ≠ 0 := by
  have h3 := add_ne_of_im (s := 3) (k := k) (by linarith)
  have h4 := add_ne_of_im (s := 4) (k := k) (by linarith)
  have h5 := add_ne_of_im (s := 5) (k := k) (by linarith)
  push_cast at h3 h4 h5
  exact mul_ne_zero (mul_ne_zero two_ne_zero I_ne_zero) (div_ne_zero (mul_ne_zero h3 h4) h5)

theorem differentiableOn_W1 : DifferentiableOn ℂ W1 {k | -3 < k.im} := fun k hk => by
  have h5 := add_ne_of_im (s := 5) (k := k) (by have : -3 < k.im := hk; linarith)
  push_cast at h5
  unfold W1
  exact (by fun_prop (disch := exact h5) : DifferentiableAt ℂ (fun k : ℂ =>
    2 * I * ((k + 3 * I) * (k + 4 * I) / (k + 5 * I))) k).differentiableWithinAt

theorem W1_conj (k : ℂ) : W1 (-conj k) = conj (W1 k) := by
  simp only [W1, map_mul, map_div₀, map_add, conj_I, map_ofNat]
  have e : ∀ s : ℂ, -conj k + s * I = -(conj k + s * -I) := fun s => by ring
  rw [e, e, e, neg_mul_neg, div_neg]; ring

theorem W1_mul {k : ℂ} (hk : |k.im| < 3) :
    W1 k * W1 (-k) * (k ^ 2 + 25) = 4 * ((k ^ 2 + 9) * (k ^ 2 + 16)) := by
  have h1 := (abs_lt.1 hk).1
  have h2 := (abs_lt.1 hk).2
  have h5 := add_ne_of_im (s := 5) (k := k) (by linarith)
  have h5' := add_ne_of_im (s := 5) (k := -k) (by simp; linarith)
  push_cast at h5 h5'
  have e : k ^ 2 + 25 = -((k + 5 * I) * (-k + 5 * I)) := by linear_combination 25 * I_sq
  have e9 : k ^ 2 + 9 = -((k + 3 * I) * (-k + 3 * I)) := by linear_combination 9 * I_sq
  have e16 : k ^ 2 + 16 = -((k + 4 * I) * (-k + 4 * I)) := by linear_combination 16 * I_sq
  rw [e, e9, e16, W1, W1]
  generalize k + 3 * I = a
  generalize k + 4 * I = a'
  generalize -k + 3 * I = c
  generalize -k + 4 * I = c'
  generalize k + 5 * I = d at *
  generalize -k + 5 * I = d' at *
  field_simp
  linear_combination (-4 * a * a' * c * c') * I_sq

theorem norm_W1_sub_le {k : ℂ} (hk : 0 ≤ k.im) : ‖W1 k - 2 * I * k‖ ≤ 10 := by
  have h5 := add_ne_of_im (s := 5) (k := k) (by linarith)
  push_cast at h5
  have e : W1 k - 2 * I * k = 2 * I * (2 * I * k - 12) / (k + 5 * I) := by
    have := div_mul_cancel₀ ((k + 3 * I) * (k + 4 * I)) h5
    rw [W1, eq_div_iff h5]; linear_combination 2 * I * this + 24 * I * I_sq
  have n1 : ‖k‖ ^ 2 + 25 ≤ ‖k + 5 * I‖ ^ 2 := by
    rw [← normSq_eq_norm_sq, ← normSq_eq_norm_sq, normSq_apply, normSq_apply]
    simp; nlinarith
  have n2 : ‖k‖ ≤ ‖k + 5 * I‖ := by
    refine le_of_sq_le_sq ?_ (norm_nonneg _); linarith
  have n3 : 5 ≤ ‖k + 5 * I‖ := by
    refine le_of_sq_le_sq ?_ (norm_nonneg _); nlinarith [sq_nonneg ‖k‖]
  rw [e, norm_div, div_le_iff₀ (by linarith)]
  have h2 : ‖2 * I * k - 12‖ ≤ 2 * ‖k‖ + 12 := (norm_sub_le _ _).trans (by simp)
  calc _ = 2 * ‖2 * I * k - 12‖ := by simp
    _ ≤ 10 * ‖k + 5 * I‖ := by linarith
where
  le_of_sq_le_sq {a b : ℝ} (h : a ^ 2 ≤ b ^ 2) (hb : 0 ≤ b) : a ≤ b := by
    exact abs_le_of_sq_le_sq' h hb |>.2

/-- `U(k) = 4k² + b(k) b(-k)`. -/
def Ub (b : ℂ → ℂ) (k : ℂ) : ℂ := 4 * k ^ 2 + b k * b (-k)

variable {b : ℂ → ℂ}

theorem Ub_neg (b : ℂ → ℂ) (k : ℂ) : Ub b (-k) = Ub b k := by simp only [Ub, neg_neg]; ring

theorem Ub_conj (sb : ∀ k, b (-conj k) = conj (b k)) (k : ℂ) : Ub b (-conj k) = conj (Ub b k) := by
  have h := sb (-k); rw [map_neg] at h
  simp only [Ub, map_add, map_mul, map_pow, sb, h, map_ofNat]; ring

theorem Ub_real (sb : ∀ k, b (-conj k) = conj (b k)) (u : ℝ) :
    Ub b u = ((4 * u ^ 2 + ‖b u‖ ^ 2 : ℝ) : ℂ) := by
  have h := sb u; rw [conj_ofReal] at h
  rw [Ub, h, mul_conj, normSq_eq_norm_sq]; push_cast; ring

theorem norm_sq_add_ge {k : ℂ} (hk : |k.im| ≤ 1) {s : ℝ} (hs : 3 ≤ s) :
    (1 + ‖k‖) ^ 2 ≤ 9 * ‖k ^ 2 + s ^ 2‖ := by
  have h1 := (abs_le.1 hk).1
  have h2 := (abs_le.1 hk).2
  have key : ∀ t : ℝ, |t| = s → 1 + ‖k‖ ≤ 3 * ‖k + t * I‖ := fun t ht => by
    have n1 : ‖k‖ ≤ ‖k + t * I‖ + s := by
      have := norm_sub_le (k + t * I) (t * I)
      rw [add_sub_cancel_right, norm_mul, norm_I, mul_one, norm_real, Real.norm_eq_abs, ht] at this
      exact this
    have n2 : s - 1 ≤ ‖k + t * I‖ := by
      have h3 := abs_im_le_norm (k + t * I)
      have h4 : (k + t * I).im = k.im + t := by simp
      rw [h4] at h3
      have h5 := abs_sub_abs_le_abs_sub t (-k.im)
      rw [abs_neg, ht, sub_neg_eq_add, add_comm t] at h5
      linarith
    linarith
  have e : k ^ 2 + s ^ 2 = (k + s * I) * (k + (-s : ℝ) * I) := by
    push_cast; linear_combination ((s : ℂ) ^ 2) * I_sq
  rw [e, norm_mul]
  have a1 := key s (abs_of_nonneg (by linarith))
  have a2 := key (-s) (by rw [abs_neg, abs_of_nonneg (by linarith)])
  calc (1 + ‖k‖) ^ 2 = (1 + ‖k‖) * (1 + ‖k‖) := sq _
    _ ≤ (3 * ‖k + s * I‖) * (3 * ‖k + (-s : ℝ) * I‖) := by gcongr
    _ = _ := by ring

/-- The function to be factored. -/
def Gb (b : ℂ → ℂ) (k : ℂ) : ℂ := Ub b k * (k ^ 2 + 25) / (4 * ((k ^ 2 + 9) * (k ^ 2 + 16)))

theorem den_ne {k : ℂ} (hk : |k.im| < 3) : (4 * ((k ^ 2 + 9) * (k ^ 2 + 16)) : ℂ) ≠ 0 := by
  have h1 := (abs_lt.1 hk).1
  have h2 := (abs_lt.1 hk).2
  have key : ∀ s : ℝ, 3 ≤ s → k ^ 2 + s ^ 2 ≠ 0 := fun s hs => by
    have e : k ^ 2 + s ^ 2 = -((k + s * I) * (-k + s * I)) := by
      linear_combination ((s : ℂ) ^ 2) * I_sq
    rw [e]
    exact neg_ne_zero.2 (mul_ne_zero (add_ne_of_im (by linarith))
      (add_ne_of_im (by simp; linarith)))
  have a := key 3 le_rfl
  have b := key 4 (by norm_num)
  norm_num at a b
  exact mul_ne_zero (by norm_num) (mul_ne_zero a b)

theorem dec3_Gb (hb : StripDecay b) : Dec3 fun k => Gb b k - 1 := by
  obtain ⟨C, hC⟩ := hb 1
  have C0 : 0 ≤ C := by simpa using (norm_nonneg _).trans (hC 0 (by simp))
  refine ⟨81 * (576 + C ^ 2 * 26), fun k hk => ?_⟩
  have hd := den_ne (k := k) (by linarith)
  have e : Gb b k - 1 = (-576 + b k * b (-k) * (k ^ 2 + 25)) /
      (4 * ((k ^ 2 + 9) * (k ^ 2 + 16))) := by
    rw [Gb, Ub, div_sub_one hd]; congr 1; ring
  have a := norm_sq_add_ge hk (s := 3) le_rfl
  have a' := norm_sq_add_ge hk (s := 4) (by norm_num)
  norm_num at a a'
  set n := ‖k‖
  have n0 : 0 ≤ n := norm_nonneg _
  have c1 : ‖b k * b (-k) * (k ^ 2 + 25)‖ ≤ C ^ 2 * 26 := by
    have b1 := hC k hk
    have b2 := hC (-k) (by simpa using hk)
    rw [norm_neg] at b2
    have b3 : ‖k ^ 2 + 25‖ ≤ n ^ 2 + 25 := (norm_add_le _ _).trans (by simp [n])
    have b4 : ((1 + n) ^ 3)⁻¹ * ((1 + n) ^ 3)⁻¹ * (n ^ 2 + 25) ≤ 26 := by
      have : 1 ≤ (1 + n) ^ 3 := one_le_pow₀ (by linarith)
      have h1 : ((1 + n) ^ 3)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ this
      have h2 : ((1 + n) ^ 3)⁻¹ * n ^ 2 ≤ 1 := by
        rw [inv_mul_le_iff₀ (by positivity), mul_one]
        calc n ^ 2 ≤ (1 + n) ^ 2 := by gcongr; linarith
          _ ≤ (1 + n) ^ 3 := pow_le_pow_right₀ (by linarith) (by norm_num)
      have h3 : 0 ≤ ((1 + n) ^ 3)⁻¹ := by positivity
      calc _ = ((1 + n) ^ 3)⁻¹ * (((1 + n) ^ 3)⁻¹ * n ^ 2 + 25 * ((1 + n) ^ 3)⁻¹) := by ring
        _ ≤ 1 * (1 + 25 * 1) := by gcongr
        _ = 26 := by norm_num
    calc _ = ‖b k‖ * ‖b (-k)‖ * ‖k ^ 2 + 25‖ := by rw [norm_mul, norm_mul]
      _ ≤ (C * ((1 + n) ^ 3)⁻¹) * (C * ((1 + n) ^ 3)⁻¹) * (n ^ 2 + 25) := by gcongr
      _ = C ^ 2 * (((1 + n) ^ 3)⁻¹ * ((1 + n) ^ 3)⁻¹ * (n ^ 2 + 25)) := by ring
      _ ≤ _ := by gcongr
  have c2 : ‖-576 + b k * b (-k) * (k ^ 2 + 25)‖ ≤ 576 + C ^ 2 * 26 :=
    (norm_add_le _ _).trans (add_le_add (by norm_num) c1)
  have c3 : (1 + n) ^ 3 ≤ 81 * ‖4 * ((k ^ 2 + 9) * (k ^ 2 + 16))‖ := by
    rw [norm_mul, norm_mul, norm_ofNat]
    calc (1 + n) ^ 3 ≤ (1 + n) ^ 4 := pow_le_pow_right₀ (by linarith) (by norm_num)
      _ = (1 + n) ^ 2 * (1 + n) ^ 2 := by ring
      _ ≤ (9 * ‖k ^ 2 + 9‖) * (9 * ‖k ^ 2 + 16‖) := by gcongr
      _ ≤ _ := by nlinarith [mul_nonneg (norm_nonneg (k ^ 2 + 9)) (norm_nonneg (k ^ 2 + 16))]
  simp only
  rw [e, norm_div, div_le_iff₀ (norm_pos_iff.2 hd)]
  calc _ ≤ (576 + C ^ 2 * 26) * 1 := by rw [mul_one]; exact c2
    _ ≤ (576 + C ^ 2 * 26) * (((1 + n) ^ 3)⁻¹ * (81 * ‖4 * ((k ^ 2 + 9) * (k ^ 2 + 16))‖)) := by
        gcongr
        rw [le_inv_mul_iff₀ (by positivity), mul_one]; exact c3
    _ = _ := by ring

/-- The outer factor near the closed upper half-plane. -/
theorem outer_split (db : Differentiable ℂ b) (sb : ∀ k, b (-conj k) = conj (b k))
    (hb : StripDecay b) (b0 : b 0 ≠ 0) :
    ∃ (δ : ℝ) (g : ℂ → ℂ), 0 < δ ∧ δ < 1 ∧ DifferentiableOn ℂ g {k | -δ < k.im} ∧
      (∀ k : ℂ, |k.im| < δ → W1 k * cexp (g k) * (W1 (-k) * cexp (g (-k))) = Ub b k) ∧
      (∀ k, g (-conj k) = conj (g k)) ∧
      ∃ C : ℝ, ∀ k : ℂ, 0 ≤ k.im → ‖g k‖ ≤ C ∧ ‖k‖ * ‖g k‖ ≤ C := by
  have dU : Differentiable ℂ (Ub b) := by
    unfold Ub; fun_prop
  obtain ⟨δ, g, h1, h2, h3, h4, h5, h6⟩ := exists_split (G := Gb b) (fun k hk => by
      have := den_ne (k := k) (lt_trans hk (by norm_num))
      unfold Gb
      exact (by fun_prop (disch := exact this) : DifferentiableAt ℂ (fun k => Ub b k *
        (k ^ 2 + 25) / (4 * ((k ^ 2 + 9) * (k ^ 2 + 16)))) k).differentiableWithinAt)
    (fun k => by simp only [Gb, Ub_neg, neg_sq])
    (fun k => by simp only [Gb, Ub_conj sb, neg_sq, map_div₀, map_mul, map_add, map_pow, map_ofNat])
    (fun u => by
      have e : Gb b u = (((4 * u ^ 2 + ‖b u‖ ^ 2) * (u ^ 2 + 25) /
          (4 * ((u ^ 2 + 9) * (u ^ 2 + 16))) : ℝ) : ℂ) := by
        rw [Gb, Ub_real sb]; push_cast; ring
      rw [e, ofReal_re]
      have : 0 < 4 * u ^ 2 + ‖b u‖ ^ 2 := by
        rcases eq_or_ne u 0 with rfl | hu
        · have := norm_pos_iff.2 b0
          simp only [ofReal_zero]; positivity
        · positivity
      positivity) (dec3_Gb hb)
  refine ⟨δ, g, h1, h2, h3, fun k hk => ?_, h5, h6⟩
  have hk3 : |k.im| < 3 := by linarith
  have e1 := h4 k hk
  have e2 := W1_mul hk3
  have hd := den_ne hk3
  have hd' : k ^ 2 + 25 ≠ 0 := fun h => by rw [h, mul_zero] at e2; exact hd e2.symm
  rw [show W1 k * cexp (g k) * (W1 (-k) * cexp (g (-k))) =
    W1 k * W1 (-k) * (cexp (g k) * cexp (g (-k))) by ring, e1]
  refine mul_right_cancel₀ hd' ?_
  rw [show W1 k * W1 (-k) * Gb b k * (k ^ 2 + 25) = W1 k * W1 (-k) * (k ^ 2 + 25) * Gb b k by ring,
    e2, Gb, ← mul_div_assoc, mul_div_cancel_left₀ _ hd]

end RapidDecay
