module

public import RapidDecay.InterpTarget
public import RapidDecay.DbarLimit
public import RapidDecay.ChangeFn

/-!
# The numerator with prescribed values

For weights with the properties listed in `IsWeight` there is an entire function `b` which decays in
strips and satisfies `b(k) = 2ik + O((k - ζ)^m)`, `b(-k) = 2ik + O((k - ζ)^m)` at the points `ζ` of
the given multiset. Thus `4k² + b(k) b(-k)` vanishes there.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Complex Set Topology Metric
open scoped ComplexConjugate

namespace RapidDecay

variable {η a r σ C A : ℝ} {S : ℂ → ℕ} {φ : ℕ → ℂ → ℝ}

/-- The weights `φ_n` tend to `m log |k - ζ|²` near `ζ`, up to a bounded term. -/
def Node (φ : ℕ → ℂ → ℝ) (ζ : ℂ) (m : ℕ) : Prop :=
  ∃ (r C : ℝ) (ε : ℕ → ℝ), 0 < r ∧ (∀ n, 0 < ε n) ∧ Tendsto ε atTop (𝓝 0) ∧
    ∀ᶠ n in atTop, ∀ k ∈ ball ζ r, φ n k ≤ m * Real.log (‖k - ζ‖ ^ 2 + ε n) + C

/-- The properties of the weights. -/
structure IsWeight (η a r σ C A : ℝ) (S : ℂ → ℕ) (φ : ℕ → ℂ → ℝ) : Prop where
  smooth : ∀ n, ContDiff ℝ 2 (φ n)
  lap : ∀ n k, ((1 + ‖k‖ ^ 2) ^ 2)⁻¹ ≤ lapl (φ n) k
  up : ∀ n k, φ n k ≤ C + A * (1 + k.im ^ 2) ^ (σ / 2) - 4 * Real.log (1 + ‖k‖ ^ 2)
  low : ∀ n k, (1 / 2 * hgt η a k.re ≤ |k.im| ∧ |k.im| ≤ 7 / 10 * hgt η a k.re) ∨
      (r ≤ ‖k‖ ∧ ‖k‖ ≤ 2 * r) → 5 * Real.log (1 + ‖k‖ ^ 2) - C ≤ φ n k
  orig : Node φ 0 1
  node : ∀ ζ, S ζ ≠ 0 → Node φ ζ (S ζ) ∧ Node φ (-ζ) (S ζ)

theorem exp_neg_log_mul {x : ℝ} (hx : 0 < x) (n : ℕ) : Real.exp (-(n * Real.log x)) = (x ^ n)⁻¹ := by
  rw [Real.exp_neg, Real.exp_natCast_mul, Real.exp_log hx]

/-- The integrals of the data. -/
theorem IsWeight.integral (h : IsWeight η a r σ C A S φ) (hη : 0 < η) (ha : 0 ≤ a) (ha1 : a ≤ 1)
    (hr : 0 < r) (hrη : 4 * r ≤ η) : ∃ M : ℝ, 0 ≤ M ∧ ∀ n,
      Integrable (fun k => (‖dbar (tgt η a r) k‖ * Real.exp (-(1 / 2 * φ n k))) ^ 2 /
        ((1 + ‖k‖ ^ 2) ^ 2)⁻¹) ∧
      ∫ k, (‖dbar (tgt η a r) k‖ * Real.exp (-(1 / 2 * φ n k))) ^ 2 / ((1 + ‖k‖ ^ 2) ^ 2)⁻¹ ≤ M := by
  obtain ⟨D, D0, hD⟩ := dbar_tgt_le (a := a) hη ha ha1 hr
  have i1 : Integrable fun k : ℂ => 2 * D ^ 2 * Real.exp C * (1 + ‖k‖ ^ 2) ^ (-(4 : ℝ) / 2) :=
    (integrable_rpow_neg_one_add_norm_sq (r := 4)
      (by rw [Complex.finrank_real_complex]; norm_num)).const_mul _
  have key : ∀ n k, (‖dbar (tgt η a r) k‖ * Real.exp (-(1 / 2 * φ n k))) ^ 2 /
      ((1 + ‖k‖ ^ 2) ^ 2)⁻¹ ≤ 2 * D ^ 2 * Real.exp C * (1 + ‖k‖ ^ 2) ^ (-(4 : ℝ) / 2) := by
    intro n k
    set x := 1 + ‖k‖ ^ 2 with hx
    have x0 : 0 < x := by positivity
    by_cases h0 : dbar (tgt η a r) k = 0
    · rw [h0, norm_zero, zero_mul]
      norm_num
      positivity
    have h1 := h.low n k (dbar_tgt_zero hη ha hr hrη h0)
    have h2 : ‖dbar (tgt η a r) k‖ ^ 2 ≤ 2 * D ^ 2 * x := by
      calc _ ≤ (D * (1 + ‖k‖)) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hD k) 2
        _ = D ^ 2 * (1 + ‖k‖) ^ 2 := by ring
        _ ≤ D ^ 2 * (2 * x) := mul_le_mul_of_nonneg_left
            (by rw [hx]; nlinarith [sq_nonneg (1 - ‖k‖)]) (by positivity)
        _ = _ := by ring
    have h3 : Real.exp (-φ n k) ≤ Real.exp C * (x ^ 5)⁻¹ := by
      rw [← exp_neg_log_mul x0, ← Real.exp_add]
      exact Real.exp_le_exp.2 (by push_cast; linarith)
    have e : (x : ℝ) ^ (-(4 : ℝ) / 2) = (x ^ 2)⁻¹ := by
      rw [show -(4 : ℝ) / 2 = -(2 : ℕ) by norm_num, Real.rpow_neg x0.le, Real.rpow_natCast]
    rw [div_inv_eq_mul, mul_pow, ← Real.exp_natCast_mul,
      show ((2 : ℕ) : ℝ) * -(1 / 2 * φ n k) = -φ n k by push_cast; ring, e]
    calc _ ≤ 2 * D ^ 2 * x * (Real.exp C * (x ^ 5)⁻¹) * x ^ 2 := by
          refine mul_le_mul_of_nonneg_right (mul_le_mul h2 h3 (Real.exp_pos _).le (by positivity))
            (by positivity)
      _ = _ := by field_simp
  have cT := dbar_continuous (tgt_contDiff (a := a) hη ha r)
  refine ⟨∫ k : ℂ, 2 * D ^ 2 * Real.exp C * (1 + ‖k‖ ^ 2) ^ (-(4 : ℝ) / 2),
    integral_nonneg fun k => by positivity, fun n => ?_⟩
  have cφ := (h.smooth n).continuous
  have i2 : Integrable (fun k => (‖dbar (tgt η a r) k‖ * Real.exp (-(1 / 2 * φ n k))) ^ 2 /
        ((1 + ‖k‖ ^ 2) ^ 2)⁻¹) := by
    refine i1.mono' (Continuous.aestronglyMeasurable (Continuous.div (by fun_prop)
      (Continuous.inv₀ (by fun_prop) fun k => by positivity) fun k => by positivity))
      (.of_forall fun k => ?_)
    rw [Real.norm_of_nonneg (by positivity)]
    exact key n k
  exact ⟨i2, integral_mono i2 i1 (key n)⟩

/-- Decay of the target function near the real axis. -/
theorem tgt_decay (hη : 0 < η) (ha : 0 ≤ a) (ha1 : a ≤ 1) (hr : 0 < r) (hσ : 1 ≤ σ)
    (haσ : a * σ = 1) : ∃ D E : ℝ, 0 ≤ D ∧ 0 ≤ E ∧ ∀ k, ∀ z ∈ ball k 1,
      ‖tgt η a r z‖ ≤ D * ((1 + ‖k‖) ^ 4)⁻¹ * Real.exp (E * (1 + |k.im|) ^ σ) := by
  set K := ((2 + η) / η) ^ σ with hK
  have K0 : 0 ≤ K := by positivity
  refine ⟨3 + 3 * (2 + 2 * r) ^ 5, 5 * (K + 1), by positivity, by positivity, fun k z hz => ?_⟩
  set Y := 1 + |k.im| with hY
  have Y1 : 1 ≤ Y := by rw [hY]; linarith [abs_nonneg k.im]
  have Y2 : Y ≤ Y ^ σ := by
    calc Y = Y ^ (1 : ℝ) := (Real.rpow_one Y).symm
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le Y1 hσ
  have n0 := norm_nonneg k
  have hz1 : ‖z - k‖ < 1 := by rwa [mem_ball, dist_eq_norm] at hz
  have hzn : ‖z‖ ≤ ‖k‖ + 1 := by
    calc ‖z‖ = ‖k + (z - k)‖ := by congr 1; ring
      _ ≤ _ := (norm_add_le _ _).trans (by linarith)
  have hT : ‖tgt η a r z‖ ≤ 3 * (1 + ‖k‖) := by linarith [norm_tgt_le η a r z]
  -- it is enough to bound `(1 + |k|)^5`
  have fin : ∀ x : ℝ, 0 ≤ x → 3 * (1 + ‖k‖) ^ 5 ≤ x * Real.exp (5 * (K + 1) * Y ^ σ) →
      ‖tgt η a r z‖ ≤ x * ((1 + ‖k‖) ^ 4)⁻¹ * Real.exp (5 * (K + 1) * Y ^ σ) := fun x hx h => by
    refine hT.trans ?_
    rw [mul_right_comm, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
    calc _ = 3 * (1 + ‖k‖) ^ 5 := by ring
      _ ≤ _ := h
  have mono : ∀ x : ℝ, 0 ≤ x → x ≤ 3 + 3 * (2 + 2 * r) ^ 5 →
      ‖tgt η a r z‖ ≤ x * ((1 + ‖k‖) ^ 4)⁻¹ * Real.exp (5 * (K + 1) * Y ^ σ) →
      ‖tgt η a r z‖ ≤ (3 + 3 * (2 + 2 * r) ^ 5) * ((1 + ‖k‖) ^ 4)⁻¹ *
        Real.exp (5 * (K + 1) * Y ^ σ) := fun x _ hx h => h.trans (by gcongr)
  by_cases h1 : |z.im| ≤ 1 / 2 * hgt η a z.re
  · by_cases h2 : 2 * r ≤ ‖z‖
    · rw [tgt_strip hη ha h1, bmp_zero hr h2]
      simp only [ofReal_zero, neg_zero, norm_zero]
      positivity
    · rw [not_le] at h2
      have h3 : ‖k‖ ≤ 1 + 2 * r := by
        calc ‖k‖ = ‖z - (z - k)‖ := by congr 1; ring
          _ ≤ _ := (norm_sub_le _ _).trans (by linarith)
      refine mono (3 * (2 + 2 * r) ^ 5) (by positivity) (by linarith) (fin _ (by positivity) ?_)
      calc 3 * (1 + ‖k‖) ^ 5 ≤ 3 * (2 + 2 * r) ^ 5 := by
            have := pow_le_pow_left₀ (by positivity) (show 1 + ‖k‖ ≤ 2 + 2 * r by linarith) 5
            linarith
        _ ≤ _ := le_mul_of_one_le_right (by positivity) (Real.one_le_exp (by positivity))
  · rw [not_le] at h1
    refine mono 3 (by norm_num) (by linarith [(by positivity : 0 ≤ 3 * (2 + 2 * r) ^ 5)])
      (fin _ (by norm_num) ?_)
    have h2 : |z.im| ≤ Y := by
      have : |(z - k).im| ≤ 1 := (abs_im_le_norm _).trans hz1.le
      rw [sub_im] at this
      have := abs_sub_abs_le_abs_sub z.im k.im
      rw [hY]; linarith
    have h3 : hgt η a k.re ≤ hgt η a z.re + η := by
      have h4 := hgt_lipschitz (a := a) hη.le ha ha1 k.re z.re
      have h5 : |k.re - z.re| ≤ 1 := by
        rw [abs_sub_comm, ← sub_re]; exact (abs_re_le_norm _).trans hz1.le
      have := le_abs_self (hgt η a k.re - hgt η a z.re)
      nlinarith
    have h4 : lgp k.re ^ a ≤ (2 + η) / η * Y := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hη]
      have : hgt η a k.re = η * lgp k.re ^ a := rfl
      nlinarith
    have p0 : 0 < lgp k.re := by linarith [one_le_lgp k.re]
    have h5 : lgp k.re ≤ K * Y ^ σ := by
      calc lgp k.re = (lgp k.re ^ a) ^ σ := by rw [← Real.rpow_mul p0.le, haσ, Real.rpow_one]
        _ ≤ ((2 + η) / η * Y) ^ σ := Real.rpow_le_rpow (by positivity) h4 (by linarith)
        _ = _ := by rw [Real.mul_rpow (by positivity) (by linarith)]
    have h6 : 1 + ‖k‖ ≤ Real.exp ((K + 1) * Y ^ σ) := by
      have a1 : ‖k‖ ≤ |k.re| + |k.im| := norm_le_abs_re_add_abs_im k
      have a2 : Real.exp 1 + |k.re| ≤ Real.exp (K * Y ^ σ) := by
        rw [← Real.log_le_iff_le_exp (by positivity)]
        exact (log_le_lgp _).trans h5
      have a3 : Y ≤ Real.exp (Y ^ σ) := Y2.trans (by linarith [Real.add_one_le_exp (Y ^ σ)])
      have a4 : (1 : ℝ) ≤ Real.exp 1 := Real.one_le_exp zero_le_one
      calc 1 + ‖k‖ ≤ (Real.exp 1 + |k.re|) * Y := by
            rw [hY]
            nlinarith [abs_nonneg k.re, abs_nonneg k.im,
              mul_nonneg (abs_nonneg k.re) (abs_nonneg k.im)]
        _ ≤ Real.exp (K * Y ^ σ) * Real.exp (Y ^ σ) := mul_le_mul a2 a3 (by linarith)
            (Real.exp_pos _).le
        _ = _ := by rw [← Real.exp_add]; ring_nf
    have h7 := pow_le_pow_left₀ (by positivity) h6 5
    rw [← Real.exp_natCast_mul] at h7
    have e : ((5 : ℕ) : ℝ) * ((K + 1) * Y ^ σ) = 5 * (K + 1) * Y ^ σ := by push_cast; ring
    rw [e] at h7
    linarith

end RapidDecay
