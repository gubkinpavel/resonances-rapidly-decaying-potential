module

public import RapidDecay.RowZero

/-!
# Two-sided bounds of the sparse series and the zeros

Here `n = j!`, `H = n^δ`, `t = n^{1+δ} = H^ρ`. For large `j` the series `P` is at most `exp(εt)` at
`m - iH` and at least `exp((d-ε)t)` on the circle of radius `1/4` about this point.
-/

@[expose] public section

noncomputable section

open Filter Complex Set Topology

namespace RapidDecay

variable {δ ε : ℝ}

theorem tendsto_nj : Tendsto nj atTop atTop :=
  tendsto_atTop_mono (fun j => by unfold nj; exact_mod_cast Nat.self_le_factorial j)
    tendsto_natCast_atTop_atTop

/-- All errors are `o(t)`. -/
theorem ev_small (hδ : 0 < δ) (hε : 0 < ε) {C : ℝ} (hC : 0 ≤ C) :
    ∀ᶠ j in atTop, C * (1 + nj j + nj j ^ δ) ≤ ε * nj j ^ (1 + δ) := by
  have h1 := (tendsto_rpow_atTop hδ).eventually_ge_atTop (3 * C / ε)
  have key : ∀ᶠ x : ℝ in atTop, C * (1 + x + x ^ δ) ≤ ε * x ^ (1 + δ) := by
    filter_upwards [h1, eventually_ge_atTop (3 * C / ε), eventually_ge_atTop 1] with x a b c
    have x0 : 0 < x := by linarith
    have p1 : 1 ≤ x ^ δ := Real.one_le_rpow c hδ.le
    rw [div_le_iff₀ hε] at a b
    rw [Real.rpow_add x0, Real.rpow_one]
    have q1 : C * x ≤ ε * (x * x ^ δ) / 3 := by nlinarith
    have q2 : C * x ^ δ ≤ ε * (x * x ^ δ) / 3 := by nlinarith
    have q3 : C * 1 ≤ C * x := by gcongr
    linarith
  exact tendsto_nj.eventually key

theorem nj_split (hδ : 0 < δ) {j : ℕ} (hj : 1 ≤ j) (h : 2 * (1 + δ) ≤ ((j : ℝ) + 1) ^ δ) {y : ℝ}
    (hy : y ≤ 2 * nj j ^ δ) (i : ℕ) (hi : i ≠ j) : nj i ≤ nj j / j ∨ (1 + δ) * y ≤ nj i ^ δ := by
  have j0 : (0 : ℝ) < j := by exact_mod_cast hj
  rcases lt_or_gt_of_ne hi with h1 | h1
  · left
    rw [le_div_iff₀ j0]
    have h2 : i.factorial ≤ (j - 1).factorial := Nat.factorial_le (by omega)
    have h3 := Nat.mul_factorial_pred (n := j) (by omega)
    unfold nj
    rw [← h3]; push_cast
    have : (i.factorial : ℝ) ≤ ((j - 1).factorial : ℝ) := by exact_mod_cast h2
    nlinarith
  · right
    have h2 : (j + 1).factorial ≤ i.factorial := Nat.factorial_le h1
    have h3 : ((j : ℝ) + 1) * nj j ≤ nj i := by
      unfold nj
      have : ((j + 1).factorial : ℝ) ≤ (i.factorial : ℝ) := by exact_mod_cast h2
      rwa [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one] at this
    have n1 := one_le_nj j
    calc (1 + δ) * y ≤ (1 + δ) * (2 * nj j ^ δ) := by gcongr
      _ = 2 * (1 + δ) * nj j ^ δ := by ring
      _ ≤ ((j : ℝ) + 1) ^ δ * nj j ^ δ := by gcongr
      _ = (((j : ℝ) + 1) * nj j) ^ δ := by rw [Real.mul_rpow (by positivity) (by linarith)]
      _ ≤ _ := by gcongr

theorem exp_neg_nj_le (j : ℕ) : Real.exp (-nj j) ≤ (1 / 2 : ℝ) ^ j := by
  have h1 : (j : ℝ) ≤ nj j := by unfold nj; exact_mod_cast Nat.self_le_factorial j
  calc Real.exp (-nj j) ≤ Real.exp (-(j : ℝ)) := by gcongr
    _ = Real.exp (-1) ^ j := by rw [← Real.exp_natCast_mul]; ring_nf
    _ ≤ _ := by
        gcongr
        rw [Real.exp_neg, one_div]
        exact inv_anti₀ two_pos (by linarith [Real.exp_one_gt_d9])

theorem dd_mul (hδ : 0 < δ) {n : ℝ} (hn : 0 < n) :
    -ph δ n + 2 * Real.pi * n * n ^ δ = dd δ * n ^ (1 + δ) := by
  unfold ph dd rho
  rw [Real.rpow_add hn, Real.rpow_one]; field_simp; ring

theorem dd_pos (hδ : 0 < δ) : 0 < dd δ := by unfold dd rho; positivity

/-- The bounds of `P` near `m - iH`. -/
theorem row_est (hδ : 0 < δ) (hε : 0 < ε) (hd : 2 * ε ≤ dd δ) : ∀ᶠ j in atTop, ∀ m : ℕ,
    ‖Ps δ (cen m (nj j ^ δ))‖ ≤ Real.exp (ε * nj j ^ (1 + δ)) ∧
    ∀ k, ‖k - cen m (nj j ^ δ)‖ = 1 / 4 →
      Real.exp ((dd δ - ε) * nj j ^ (1 + δ)) ≤ ‖Ps δ k‖ := by
  have hpi := Real.pi_pos
  obtain ⟨c₁, h1, hc⟩ := exists_Cn_lower
  have t1 : ∀ᶠ j : ℕ in atTop, 2 * (1 + δ) ≤ ((j : ℝ) + 1) ^ δ :=
    ((tendsto_rpow_atTop hδ).comp (tendsto_natCast_atTop_atTop.atTop_add
      tendsto_const_nhds)).eventually_ge_atTop _
  have t2 : ∀ᶠ j : ℕ in atTop, 32 * Real.pi / ε ≤ (j : ℝ) :=
    tendsto_natCast_atTop_atTop.eventually_ge_atTop _
  filter_upwards [t1, t2, eventually_ge_atTop 1, ev_small hδ (by positivity : 0 < ε / 8)
    (by positivity : 0 ≤ 4 * Real.pi + |Real.log c₁| + 2)] with j a1 a2 a3 a4 m
  have n1 := one_le_nj j
  set n := nj j
  set H := n ^ δ
  set t := n ^ (1 + δ)
  have n0 : 0 < n := by linarith
  have H1 : 1 ≤ H := Real.one_le_rpow n1 hδ.le
  have et : t = n * H := by simp only [t, H]; rw [Real.rpow_add n0, Real.rpow_one]
  have t0 : 0 < t := by positivity
  have j0 : (0 : ℝ) < j := by exact_mod_cast a3
  have l0 := abs_nonneg (Real.log c₁)
  have b1 : 4 * Real.pi * H ≤ ε / 8 * t := le_trans (by
    nlinarith [mul_nonneg l0 (by linarith : 0 ≤ H), mul_nonneg l0 n0.le]) a4
  have b2 : 2 ≤ ε / 8 * t := le_trans (by
    nlinarith [mul_nonneg l0 (by linarith : 0 ≤ H), mul_nonneg l0 n0.le,
      mul_pos hpi n0, mul_pos hpi (by linarith : 0 < H)]) a4
  have b3 : 4 * Real.pi * (n / j) * H ≤ ε / 8 * t := by
    rw [div_le_iff₀ hε] at a2
    rw [et, show 4 * Real.pi * (n / j) * H = 4 * Real.pi * n * H / j by ring, div_le_iff₀ j0]
    nlinarith [mul_pos n0 (by linarith : 0 < H)]
  have b4 : n + Real.pi / 2 * n - Real.log c₁ ≤ ε / 8 * t := le_trans (by
    have := neg_abs_le (Real.log c₁)
    nlinarith [mul_nonneg l0 (by linarith : 0 ≤ H), mul_nonneg l0 n0.le,
      mul_pos hpi n0, mul_pos hpi (by linarith : 0 < H)]) a4
  have five : (5 : ℝ) ≤ Real.exp 2 := by
    have e2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
    rw [e2]; nlinarith [Real.exp_one_gt_d9]
  have other : ∀ k, ‖k - cen m H‖ ≤ 1 / 4 → ‖Ps δ k - Pt δ j k‖ ≤ Real.exp (ε / 2 * t) := by
    intro k hk
    obtain ⟨i1, i2⟩ := abs_im_near hk
    have hy : |k.im| ≤ 2 * H := abs_le.2 ⟨by linarith, by linarith⟩
    refine (norm_Ps_sub_le hδ j (M := n / j) (by positivity)
      (nj_split hδ a3 a1 hy)).trans ?_
    calc _ ≤ Real.exp 2 * Real.exp (2 * Real.pi * (n / j + 1) * (2 * H)) := by gcongr
      _ = Real.exp (2 + (4 * Real.pi * (n / j) * H + 4 * Real.pi * H)) := by
          rw [← Real.exp_add]; ring_nf
      _ ≤ _ := Real.exp_le_exp.2 (by linarith)
  constructor
  · have h2 := other (cen m H) (by rw [sub_self, norm_zero]; norm_num)
    have h3 : Pt δ j (cen m H) = 0 := by rw [Pt, Cn_cen, mul_zero]
    rw [h3, sub_zero] at h2
    exact h2.trans (Real.exp_le_exp.2 (by nlinarith))
  · intro k hk
    have h2 := other k hk.le
    have h3 : Real.exp ((dd δ - ε / 8) * t) ≤ ‖Pt δ j k‖ := by
      rw [Pt, norm_mul, norm_real, Real.norm_of_nonneg (by positivity)]
      calc _ ≤ Real.exp (-n + -ph δ n + (Real.log c₁ + 2 * Real.pi * n * (H - 1 / 4))) := by
            refine Real.exp_le_exp.2 ?_
            have := dd_mul hδ n0
            linarith
        _ = Real.exp (-n) * Real.exp (-ph δ n) *
              (c₁ * Real.exp (2 * Real.pi * n * (H - 1 / 4))) := by
            rw [Real.exp_add, Real.exp_add, Real.exp_add, Real.exp_log h1]
        _ ≤ _ := by
            gcongr
            · exact exp_neg_nj_le j
            · exact hc n H m k n1 H1 hk
    have h4 : Real.exp (ε / 2 * t) ≤ Real.exp ((dd δ - ε) * t) := by
      gcongr; linarith
    have h5 : 2 * Real.exp ((dd δ - ε) * t) ≤ Real.exp ((dd δ - ε / 8) * t) := by
      calc _ ≤ Real.exp 2 * Real.exp ((dd δ - ε) * t) := by gcongr; linarith
        _ = Real.exp (2 + (dd δ - ε) * t) := by rw [Real.exp_add]
        _ ≤ _ := Real.exp_le_exp.2 (by nlinarith)
    have h6 := norm_sub_norm_le (Pt δ j k) (Pt δ j k - Ps δ k)
    rw [sub_sub_cancel, norm_sub_rev (Pt δ j k)] at h6
    linarith

/-- The function `4k² + (1+4k²)(g(k)^N P(k))²`. -/
def Urow (δ : ℝ) (g : ℂ → ℂ) (N : ℕ) (k : ℂ) : ℂ :=
  4 * k ^ 2 + (1 + 4 * k ^ 2) * (g k ^ N * Ps δ k) ^ 2

end RapidDecay
