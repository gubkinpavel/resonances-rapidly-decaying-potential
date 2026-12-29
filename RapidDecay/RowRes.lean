module

public import RapidDecay.RowEst

/-!
# Zeros near the prescribed heights

The function `4k² + (1+4k²)(sinc(k)^N P(k))²` has zeros `z_j` with `|Im z_j| ≤ H_j + 1/4` and
`N log |z_j| ≥ (d-2ε) H_j^ρ - N log 4`.
-/

@[expose] public section

noncomputable section

open Filter Complex Set Topology

namespace RapidDecay

variable {δ ε B : ℝ} {g : ℂ → ℂ} {N : ℕ}

theorem norm_near {m : ℕ} {H : ℝ} (hH : 0 ≤ H) (hm : 2 * (H + 1) ≤ m) {k : ℂ}
    (hk : ‖k - cen m H‖ ≤ 1 / 4) : (m : ℝ) / 2 ≤ ‖k‖ ∧ ‖k‖ ≤ 2 * m := by
  have h1 : ‖(m : ℂ) - k‖ ≤ H + 1 / 4 := by
    have e : (m : ℂ) - k = H * I - (k - cen m H) := by rw [cen]; ring
    rw [e]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul, norm_I, mul_one, norm_real, Real.norm_of_nonneg hH]
    gcongr
  have h2 : ‖(m : ℂ)‖ = m := Complex.norm_natCast m
  have h3 := norm_sub_norm_le (m : ℂ) k
  have h4 := norm_sub_norm_le k (m : ℂ)
  rw [norm_sub_rev] at h4
  rw [h2] at h3 h4
  constructor <;> linarith

/-- The lower bound of `U` on the circle. -/
theorem Urow_lower {k : ℂ} {G m : ℝ} (hm : 2 ≤ m) (h1 : m / 2 ≤ ‖k‖) (hG : 8 ≤ G)
    (h : G ≤ ‖g k ^ N * Ps δ k‖) : 40 * m ^ 2 ≤ ‖Urow δ g N k‖ := by
  set q := ‖g k ^ N * Ps δ k‖
  have hk : 1 ≤ ‖k‖ := by linarith
  have h2 : 1 ≤ ‖k‖ ^ 2 := one_le_pow₀ hk
  have h3 : 4 * ‖k‖ ^ 2 - 1 ≤ ‖1 + 4 * k ^ 2‖ := by
    have := norm_sub_norm_le (4 * k ^ 2) (-1)
    rw [sub_neg_eq_add, norm_neg, norm_one, norm_mul, norm_pow, norm_ofNat, add_comm] at this
    exact this
  have h4 := norm_sub_norm_le ((1 + 4 * k ^ 2) * (g k ^ N * Ps δ k) ^ 2) (-(4 * k ^ 2))
  rw [sub_neg_eq_add, norm_neg, norm_mul, norm_pow (g k ^ N * Ps δ k), norm_mul 4, norm_pow k,
    norm_ofNat] at h4
  have h5 : 64 ≤ q ^ 2 := by nlinarith
  have h6 : 3 * ‖k‖ ^ 2 * q ^ 2 ≤ ‖1 + 4 * k ^ 2‖ * q ^ 2 := by gcongr; linarith
  have h7 : m ^ 2 / 4 ≤ ‖k‖ ^ 2 := by nlinarith
  rw [Urow, add_comm (4 * k ^ 2) (_ * _)]
  refine le_trans ?_ h4
  nlinarith

/-- The upper bound of `U` at the centre. -/
theorem Urow_upper {k : ℂ} {m : ℝ} (hm : 2 ≤ m) (h1 : ‖k‖ ≤ 2 * m)
    (h : ‖g k ^ N * Ps δ k‖ ≤ 1) : ‖Urow δ g N k‖ < 40 * m ^ 2 := by
  have h3 : ‖1 + 4 * k ^ 2‖ ≤ 1 + 4 * ‖k‖ ^ 2 := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_one, norm_mul, norm_pow, norm_ofNat]
  have h2 : ‖k‖ ^ 2 ≤ 4 * m ^ 2 := by nlinarith [norm_nonneg k]
  have h4 : ‖g k ^ N * Ps δ k‖ ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg _) h
  calc ‖Urow δ g N k‖ ≤ 4 * ‖k‖ ^ 2 + ‖1 + 4 * k ^ 2‖ * ‖g k ^ N * Ps δ k‖ ^ 2 := by
        refine (norm_add_le _ _).trans ?_
        rw [norm_mul, norm_pow, norm_ofNat, norm_mul, norm_pow (g k ^ N * Ps δ k)]
    _ ≤ 4 * ‖k‖ ^ 2 + (1 + 4 * ‖k‖ ^ 2) * 1 := by gcongr
    _ < _ := by nlinarith

theorem differentiable_Urow (hδ : 0 < δ) (dg : Differentiable ℂ g) :
    Differentiable ℂ (Urow δ g N) := by
  have := differentiable_Ps hδ
  unfold Urow; fun_prop

/-- **Zeros near the heights `H_j`.** -/
theorem row_zero (hδ : 0 < δ) (dg : Differentiable ℂ g) (B0 : 0 ≤ B)
    (hg : ∀ k, Complex.sin k = k * g k) (hB : ∀ k, ‖g k‖ * (1 + ‖k‖) ≤ B * Real.exp |k.im|)
    (hN : 0 < N) (hε : 0 < ε) (hd : 4 * ε ≤ dd δ) :
    ∀ᶠ j in atTop, ∃ z : ℂ, Urow δ g N z = 0 ∧ z.im < 0 ∧ |z.im| ≤ nj j ^ δ + 1 / 4 ∧
      Real.exp ((dd δ - 2 * ε) * nj j ^ (1 + δ) / N) / 4 ≤ ‖z‖ := by
  have N0 : (0 : ℝ) < N := by exact_mod_cast hN
  have N1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have l1 := abs_nonneg (Real.log (4 * B + 1))
  filter_upwards [row_est hδ hε (by linarith), ev_small hδ hε
    (by positivity : 0 ≤ N * |Real.log (4 * B + 1)| + 4 * N + 8)] with j hj hs
  have n1 := one_le_nj j
  set n := nj j
  set H := n ^ δ
  set t := n ^ (1 + δ)
  have H1 : 1 ≤ H := Real.one_le_rpow n1 hδ.le
  have a0 : 0 ≤ N * |Real.log (4 * B + 1)| := by positivity
  have p1 : 0 ≤ N * |Real.log (4 * B + 1)| * (n + H) := by positivity
  have p2 : 0 ≤ (N : ℝ) * n := by positivity
  have b1 : N * |Real.log (4 * B + 1)| + N * H ≤ ε * t := le_trans (by nlinarith) hs
  have b2 : 4 * N + 8 ≤ ε * t := le_trans (by nlinarith) hs
  have b3 : N * (4 * H + 4) ≤ ε * t := le_trans (by nlinarith) hs
  set X := Real.exp ((dd δ - 2 * ε) * t / N)
  have X0 : 0 < X := Real.exp_pos _
  have XN : X ^ N = Real.exp ((dd δ - 2 * ε) * t) := by
    rw [← Real.exp_natCast_mul]; congr 1; field_simp
  have hX : 4 * H + 4 ≤ X := by
    have h1 : 4 * H + 4 ≤ (dd δ - 2 * ε) * t / N := by
      rw [le_div_iff₀ N0]
      have h2 : ε * t ≤ (dd δ - 2 * ε) * t := by gcongr; linarith
      linarith
    linarith [Real.add_one_le_exp ((dd δ - 2 * ε) * t / N)]
  set m := ⌊X⌋₊
  have m1 : (m : ℝ) ≤ X := Nat.floor_le X0.le
  have m2 : X < m + 1 := Nat.lt_floor_add_one X
  have m3 : 2 * (H + 1) ≤ m := by linarith
  have m4 : (2 : ℝ) ≤ m := by linarith
  have m5 : X / 2 ≤ m := by linarith
  have m0 : (0 : ℝ) < m := by linarith
  obtain ⟨u1, u2⟩ := hj m
  have low : ∀ z, ‖z - cen m H‖ = 1 / 4 → 40 * (m : ℝ) ^ 2 ≤ ‖Urow δ g N z‖ := fun z hz => by
    obtain ⟨k1, k2⟩ := norm_near (by linarith) m3 hz.le
    obtain ⟨i1, i2⟩ := abs_im_near hz.le
    have g1 : (4 * X)⁻¹ ≤ ‖g z‖ := by
      have h1 := sinh_le_norm_sin z
      have h2 : 3 / 4 ≤ |z.im| := le_trans (by linarith) (neg_le_abs z.im)
      have h3 : |z.im| ≤ Real.sinh |z.im| := Real.self_le_sinh_iff.2 (abs_nonneg _)
      rw [hg, norm_mul] at h1
      rw [inv_le_iff_one_le_mul₀ (by positivity)]
      have h4 : ‖z‖ * ‖g z‖ ≤ 2 * X * ‖g z‖ := by gcongr; linarith
      nlinarith
    refine Urow_lower (G := (4 * X)⁻¹ ^ N * Real.exp ((dd δ - ε) * t)) m4 k1 ?_ ?_
    · have e1 : (4 * X)⁻¹ ^ N * Real.exp ((dd δ - ε) * t) = Real.exp (ε * t) / 4 ^ N := by
        rw [inv_pow, mul_pow, XN, show (dd δ - ε) * t = (dd δ - 2 * ε) * t + ε * t by ring,
          Real.exp_add]
        field_simp
      have h4 : (4 : ℝ) ≤ Real.exp 4 := by linarith [Real.add_one_le_exp (4 : ℝ)]
      have h8 : (8 : ℝ) ≤ Real.exp 8 := by linarith [Real.add_one_le_exp (8 : ℝ)]
      rw [e1, le_div_iff₀ (by positivity)]
      calc 8 * 4 ^ N ≤ Real.exp 8 * Real.exp 4 ^ N := by gcongr
        _ = Real.exp (8 + N * 4) := by rw [← Real.exp_natCast_mul, ← Real.exp_add]
        _ ≤ _ := Real.exp_le_exp.2 (by linarith)
    · rw [norm_mul, norm_pow]
      gcongr
      exact u2 z hz
  have upp : ‖Urow δ g N (cen m H)‖ < 40 * (m : ℝ) ^ 2 := by
    obtain ⟨k1, k2⟩ := norm_near (k := cen m H) (by linarith) m3 (by simp)
    refine Urow_upper m4 k2 ?_
    have g1 : ‖g (cen m H)‖ ≤ Real.exp (Real.log (4 * B + 1) + H) / X := by
      have h1 := hB (cen m H)
      rw [cen_im, abs_neg, abs_of_pos (by linarith)] at h1
      have h2 : X / 4 ≤ 1 + ‖cen m H‖ := by linarith
      have h3 : ‖g (cen m H)‖ * (X / 4) ≤ B * Real.exp H := le_trans (by gcongr) h1
      rw [Real.exp_add, Real.exp_log (by positivity), le_div_iff₀ X0]
      nlinarith [Real.exp_pos H]
    rw [norm_mul, norm_pow]
    calc _ ≤ (Real.exp (Real.log (4 * B + 1) + H) / X) ^ N * Real.exp (ε * t) := by gcongr
      _ = Real.exp (N * (Real.log (4 * B + 1) + H) - (dd δ - 2 * ε) * t + ε * t) := by
          rw [div_pow, XN, ← Real.exp_natCast_mul, Real.exp_add, Real.exp_sub]
      _ ≤ 1 := by
          rw [Real.exp_le_one_iff]
          have h2 : ε * t ≤ (dd δ - 3 * ε) * t := by gcongr; linarith
          have h3 : N * Real.log (4 * B + 1) ≤ N * |Real.log (4 * B + 1)| := by
            gcongr; exact le_abs_self _
          linarith
  obtain ⟨z, h1, h2⟩ := exists_zero_of_circle (differentiable_Urow (N := N) hδ dg)
    (by norm_num : (0 : ℝ) < 1 / 4) upp low
  obtain ⟨i1, i2⟩ := abs_im_near h1.le
  obtain ⟨k1, k2⟩ := norm_near (by linarith) m3 h1.le
  exact ⟨z, h2, by linarith, abs_le.2 ⟨by linarith, by linarith⟩, by linarith⟩

end RapidDecay
