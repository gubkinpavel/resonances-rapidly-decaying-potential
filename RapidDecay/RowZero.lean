module

public import RapidDecay.RowSeries

/-!
# Zeros of `4k² + (1+4k²) (sinc(k)^N P(k))²`

On the circle of radius `1/4` about `m - iH_j` the series `P` of `RowSeries` is at least
`exp((d-ε) H_j^ρ)`, and at the centre it is at most `exp(ε H_j^ρ)`. By the minimum modulus principle
the function `4k² + (1+4k²) (sinc(k)^N P(k))²` has a zero in the disc if `N log m` is slightly less
than `d H_j^ρ`.
-/

@[expose] public section

noncomputable section

open Filter Complex Set Topology

namespace RapidDecay

/-- A function that is larger on a circle than at the centre has a zero in the disc. -/
theorem exists_zero_of_circle {U : ℂ → ℂ} (dU : Differentiable ℂ U) {c : ℂ} {r L : ℝ} (hr : 0 < r)
    (hc : ‖U c‖ < L) (h : ∀ z, ‖z - c‖ = r → L ≤ ‖U z‖) : ∃ z, ‖z - c‖ < r ∧ U z = 0 := by
  by_contra hn
  push Not at hn
  have L0 : 0 < L := (norm_nonneg _).trans_lt hc
  have hne : ∀ z, ‖z - c‖ ≤ r → U z ≠ 0 := fun z hz => by
    rcases hz.lt_or_eq with h1 | h1
    · exact hn z h1
    · intro h0
      have := h z h1; rw [h0, norm_zero] at this; linarith
  have hd : DiffContOnCl ℂ (fun z => (U z)⁻¹) (Metric.ball c r) := by
    refine DifferentiableOn.diffContOnCl fun z hz => ?_
    rw [closure_ball c hr.ne', mem_closedBall_iff_norm] at hz
    exact ((dU z).inv (hne z hz)).differentiableWithinAt
  have h1 := Complex.norm_le_of_forall_mem_frontier_norm_le Metric.isBounded_ball hd (C := L⁻¹)
    (fun z hz => by
      rw [frontier_ball c hr.ne', mem_sphere_iff_norm] at hz
      rw [norm_inv]
      exact inv_anti₀ L0 (h z hz)) (subset_closure (Metric.mem_ball_self hr))
  rw [norm_inv, inv_le_inv₀ (norm_pos_iff.2 (hne c (by simpa using hr.le))) L0] at h1
  linarith

theorem exists_sin_lower : ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ z : ℂ, ‖z‖ = 1 / 4 →
    c₀ ≤ ‖Complex.sin ((Real.pi : ℂ) * z)‖ := by
  have hc : IsCompact (Metric.sphere (0 : ℂ) (1 / 4)) := isCompact_sphere _ _
  have hne : (Metric.sphere (0 : ℂ) (1 / 4)).Nonempty := ⟨((1 / 4 : ℝ) : ℂ), by simp⟩
  obtain ⟨z₀, hz₀, hm⟩ := hc.exists_isMinOn hne
    (f := fun z : ℂ => ‖Complex.sin ((Real.pi : ℂ) * z)‖) (by fun_prop)
  refine ⟨_, norm_pos_iff.2 fun h0 => ?_, fun z hz => hm (by simpa using hz)⟩
  obtain ⟨n, hn⟩ := Complex.sin_eq_zero_iff.1 h0
  have e : z₀ = n := by
    have : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    exact mul_left_cancel₀ this (hn.trans (mul_comm _ _))
  rw [mem_sphere_zero_iff_norm, e, norm_intCast] at hz₀
  rcases eq_or_ne n 0 with rfl | h1
  · norm_num at hz₀
  · have : (1 : ℝ) ≤ |(n : ℝ)| := by exact_mod_cast Int.one_le_abs h1
    rw [hz₀] at this; norm_num at this

theorem exp_le_sinh {x : ℝ} (hx : 1 ≤ x) : Real.exp x / 4 ≤ Real.sinh x := by
  have h1 : Real.exp x * Real.exp (-x) = 1 := by rw [← Real.exp_add]; simp
  have h2 : 2 ≤ Real.exp x := by linarith [Real.add_one_le_exp x]
  have h3 := Real.exp_pos (-x)
  rw [Real.sinh_eq]
  nlinarith

/-- The centre `m - iH`. -/
def cen (m : ℕ) (H : ℝ) : ℂ := m - H * I

@[simp] theorem cen_im (m : ℕ) (H : ℝ) : (cen m H).im = -H := by simp [cen]

@[simp] theorem cen_re (m : ℕ) (H : ℝ) : (cen m H).re = m := by simp [cen]

theorem cos_cen (m : ℕ) (H : ℝ) :
    Complex.cos ((2 * Real.pi : ℝ) * cen m H) = Complex.cosh ((2 * Real.pi * H : ℝ)) := by
  have e : ((2 * Real.pi : ℝ) : ℂ) * cen m H =
      m * (2 * Real.pi) - ((2 * Real.pi * H : ℝ) : ℂ) * I := by
    rw [cen]; push_cast; ring
  rw [e, Complex.cos_nat_mul_two_pi_sub, Complex.cos_mul_I]

theorem Cn_cen (n : ℝ) (m : ℕ) (H : ℝ) : Cn n H (cen m H) = 0 := by
  rw [Cn, cos_cen, sub_self, mul_zero, zero_mul]

theorem abs_im_near {m : ℕ} {H : ℝ} {k : ℂ} (hk : ‖k - cen m H‖ ≤ 1 / 4) :
    -H - 1 / 4 ≤ k.im ∧ k.im ≤ -H + 1 / 4 := by
  have h := abs_le.1 ((abs_im_le_norm _).trans hk)
  rw [sub_im, cen_im] at h
  constructor <;> linarith [h.1, h.2]

/-- The lower bound of the building block on the circle. -/
theorem exists_Cn_lower : ∃ c₁ : ℝ, 0 < c₁ ∧ ∀ (n H : ℝ) (m : ℕ) (k : ℂ), 1 ≤ n → 1 ≤ H →
    ‖k - cen m H‖ = 1 / 4 → c₁ * Real.exp (2 * Real.pi * n * (H - 1 / 4)) ≤ ‖Cn n H k‖ := by
  obtain ⟨c₀, h0, hc⟩ := exists_sin_lower
  have hpi := Real.pi_gt_three
  refine ⟨1 / 4 * (2 * (Real.exp (-(Real.pi / 4)) / 4) * c₀), by positivity,
    fun n H m k hn hH hk => ?_⟩
  obtain ⟨i1, i2⟩ := abs_im_near hk.le
  have hy : H - 1 / 4 ≤ |k.im| := le_trans (by linarith) (neg_le_abs k.im)
  have a1 : 1 / 4 * Real.exp (2 * Real.pi * n * (H - 1 / 4)) ≤
      ‖Complex.cos ((2 * Real.pi * n : ℝ) * k)‖ := by
    refine le_trans ?_ (sinh_le_norm_cos _)
    rw [im_real_mul, abs_of_nonneg (by positivity)]
    have h1 : 2 * Real.pi * n * (H - 1 / 4) ≤ 2 * Real.pi * n * |k.im| := by gcongr
    have h2 : 1 ≤ 2 * Real.pi * n * (H - 1 / 4) := by
      calc (1 : ℝ) ≤ 2 * 3 * 1 * (1 - 1 / 4) := by norm_num
        _ ≤ _ := by gcongr
    calc _ = Real.exp (2 * Real.pi * n * (H - 1 / 4)) / 4 := by ring
      _ ≤ Real.sinh (2 * Real.pi * n * (H - 1 / 4)) := exp_le_sinh h2
      _ ≤ _ := Real.sinh_le_sinh.2 h1
  have a2 : Real.exp (2 * Real.pi * H) * Real.exp (-(Real.pi / 4)) / 4 ≤
      ‖Complex.sin ((Real.pi : ℂ) * (cen m H + k))‖ := by
    refine le_trans ?_ (sinh_le_norm_sin _)
    rw [im_real_mul, abs_of_nonneg Real.pi_pos.le, ← Real.exp_add]
    have h1 : 2 * H - 1 / 4 ≤ |(cen m H + k).im| := by
      rw [add_im, cen_im]; exact le_trans (by linarith) (neg_le_abs _)
    have h2 : 2 * Real.pi * H + -(Real.pi / 4) = Real.pi * (2 * H - 1 / 4) := by ring
    rw [h2]
    refine (exp_le_sinh ?_).trans (Real.sinh_le_sinh.2 (by gcongr))
    calc (1 : ℝ) ≤ 3 * (2 * 1 - 1 / 4) := by norm_num
      _ ≤ _ := by gcongr
  have a3 : c₀ ≤ ‖Complex.sin ((Real.pi : ℂ) * (cen m H - k))‖ :=
    hc _ (by rw [norm_sub_rev]; exact hk)
  have e : Complex.cosh ((2 * Real.pi * H : ℝ)) - Complex.cos ((2 * Real.pi : ℝ) * k) =
      -2 * Complex.sin ((Real.pi : ℂ) * (cen m H + k)) * Complex.sin ((Real.pi : ℂ) * (cen m H - k)) := by
    rw [← cos_cen m H, Complex.cos_sub_cos]
    congr 2
    · congr 1; push_cast; ring
    · push_cast; ring
  rw [Cn, e, norm_mul, norm_mul, norm_mul, norm_mul, norm_real,
    Real.norm_of_nonneg (Real.exp_pos _).le, norm_neg, norm_ofNat]
  have e2 : Real.exp (2 * Real.pi * H) * Real.exp (-(2 * Real.pi * H)) = 1 := by
    rw [← Real.exp_add]; simp
  calc _ = 1 / 4 * Real.exp (2 * Real.pi * n * (H - 1 / 4)) *
        (2 * (Real.exp (2 * Real.pi * H) * Real.exp (-(Real.pi / 4)) / 4) * c₀) *
          Real.exp (-(2 * Real.pi * H)) := by
        linear_combination (-(1 / 4 * (2 * (Real.exp (-(Real.pi / 4)) / 4) * c₀) *
          Real.exp (2 * Real.pi * n * (H - 1 / 4)))) * e2
    _ ≤ _ := by gcongr

end RapidDecay
