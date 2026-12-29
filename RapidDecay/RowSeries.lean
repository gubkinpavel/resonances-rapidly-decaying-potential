module

public import RapidDecay.SincFn

/-!
# A sparse series with zeros on prescribed heights

`P(k) = 1 + ∑ 2^{-j} exp(-φ(n_j)) cos(2πn_j k) (cosh 2πH_j - cos 2πk) e^{-2πH_j}` with `n_j = j!`,
`H_j = n_j^δ`, `φ(n) = 2π n^{1+δ}/(1+δ)`. By Young's inequality `|P(k)| ≤ 5 exp(d|y|^ρ + 2π|y|)`,
`d = 2π/ρ`, `ρ = 1 + 1/δ`, `y = Im k`. The term number `j` vanishes at `m ± iH_j`; at this height the
other terms are small, since `n_j` is sparse.
-/

@[expose] public section

noncomputable section

open Filter Complex Set Topology
open scoped ComplexConjugate

namespace RapidDecay

theorem norm_cos_le (z : ℂ) : ‖Complex.cos z‖ ≤ Real.exp |z.im| := by
  have h1 : ‖cexp (z * I)‖ = Real.exp (-z.im) := by rw [Complex.norm_exp]; simp
  have h2 : ‖cexp (-z * I)‖ = Real.exp z.im := by rw [Complex.norm_exp]; simp
  rw [Complex.cos, norm_div, norm_ofNat, div_le_iff₀ two_pos]
  refine (norm_add_le _ _).trans ?_
  rw [h1, h2]
  have h3 : Real.exp (-z.im) ≤ Real.exp |z.im| := Real.exp_le_exp.2 (neg_le_abs _)
  have h4 : Real.exp z.im ≤ Real.exp |z.im| := Real.exp_le_exp.2 (le_abs_self _)
  linarith

theorem sinh_le_abs_sub (y : ℝ) : 2 * Real.sinh |y| ≤ |Real.exp (-y) - Real.exp y| := by
  rcases le_total 0 y with h | h
  · rw [abs_of_nonneg h, abs_sub_comm, Real.sinh_eq]
    exact le_trans (by linarith) (le_abs_self _)
  · rw [abs_of_nonpos h, Real.sinh_eq, neg_neg]
    exact le_trans (by linarith) (le_abs_self _)

theorem sinh_le_norm_cos (z : ℂ) : Real.sinh |z.im| ≤ ‖Complex.cos z‖ := by
  have h1 : ‖cexp (z * I)‖ = Real.exp (-z.im) := by rw [Complex.norm_exp]; simp
  have h2 : ‖cexp (-z * I)‖ = Real.exp z.im := by rw [Complex.norm_exp]; simp
  rw [Complex.cos, norm_div, norm_ofNat, le_div_iff₀ two_pos]
  have h3 := abs_norm_sub_norm_le (cexp (z * I)) (-cexp (-z * I))
  rw [norm_neg, h1, h2, sub_neg_eq_add] at h3
  linarith [sinh_le_abs_sub z.im]

theorem sinh_le_norm_sin (z : ℂ) : Real.sinh |z.im| ≤ ‖Complex.sin z‖ := by
  have h1 : ‖cexp (z * I)‖ = Real.exp (-z.im) := by rw [Complex.norm_exp]; simp
  have h2 : ‖cexp (-z * I)‖ = Real.exp z.im := by rw [Complex.norm_exp]; simp
  rw [Complex.sin, norm_div, norm_mul, norm_I, mul_one, norm_ofNat, le_div_iff₀ two_pos]
  have h3 := abs_norm_sub_norm_le (cexp (-z * I)) (cexp (z * I))
  rw [h1, h2, abs_sub_comm] at h3
  linarith [sinh_le_abs_sub z.im]

/-- The building block. -/
def Cn (n H : ℝ) (k : ℂ) : ℂ :=
  Complex.cos ((2 * Real.pi * n : ℝ) * k) * (Complex.cosh ((2 * Real.pi * H : ℝ)) -
    Complex.cos ((2 * Real.pi : ℝ) * k)) * (Real.exp (-(2 * Real.pi * H)) : ℂ)

theorem Cn_neg (n H : ℝ) (k : ℂ) : Cn n H (-k) = Cn n H k := by
  simp only [Cn, mul_neg, Complex.cos_neg]

theorem Cn_conj (n H : ℝ) (k : ℂ) : Cn n H (conj k) = conj (Cn n H k) := by
  simp only [Cn, map_mul, map_sub, ← Complex.cos_conj, ← Complex.cosh_conj, conj_ofReal]

theorem differentiable_Cn (n H : ℝ) : Differentiable ℂ (Cn n H) := by
  unfold Cn; fun_prop

theorem Cn_zero_re (n H : ℝ) : 0 ≤ (Cn n H 0).re := by
  have e : Cn n H 0 = (((Real.cosh (2 * Real.pi * H) - 1) * Real.exp (-(2 * Real.pi * H)) : ℝ) : ℂ) := by
    simp only [Cn, mul_zero, Complex.cos_zero, one_mul]; push_cast; rfl
  rw [e, ofReal_re]
  exact mul_nonneg (by linarith [Real.one_le_cosh (2 * Real.pi * H)]) (Real.exp_pos _).le

theorem im_real_mul (t : ℝ) (k : ℂ) : |((t : ℂ) * k).im| = |t| * |k.im| := by
  rw [im_ofReal_mul, abs_mul]

theorem norm_Cn_le {n H : ℝ} (hn : 0 ≤ n) (hH : 0 ≤ H) (k : ℂ) :
    ‖Cn n H k‖ ≤ 2 * Real.exp (2 * Real.pi * (n + 1) * |k.im|) := by
  have hpi := Real.pi_pos
  have h1 := norm_cos_le ((2 * Real.pi * n : ℝ) * k)
  have h2 := norm_cos_le ((2 * Real.pi : ℝ) * k)
  rw [im_real_mul, abs_of_nonneg (by positivity)] at h1 h2
  have h3 : ‖Complex.cosh ((2 * Real.pi * H : ℝ))‖ ≤ Real.exp (2 * Real.pi * H) := by
    rw [← Complex.ofReal_cosh, norm_real, Real.norm_of_nonneg (Real.cosh_pos _).le, Real.cosh_eq]
    have : Real.exp (-(2 * Real.pi * H)) ≤ Real.exp (2 * Real.pi * H) :=
      Real.exp_le_exp.2 (by linarith [mul_nonneg (by positivity : 0 ≤ 2 * Real.pi) hH])
    linarith
  have e1 : 1 ≤ Real.exp (2 * Real.pi * H) := Real.one_le_exp (by positivity)
  have e2 : 1 ≤ Real.exp (2 * Real.pi * |k.im|) := Real.one_le_exp (by positivity)
  rw [Cn, norm_mul, norm_mul, norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_neg,
    ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
  calc _ ≤ Real.exp (2 * Real.pi * n * |k.im|) *
        (Real.exp (2 * Real.pi * H) + Real.exp (2 * Real.pi * |k.im|)) :=
        mul_le_mul h1 ((norm_sub_le _ _).trans (add_le_add h3 h2)) (norm_nonneg _)
          (Real.exp_pos _).le
    _ ≤ Real.exp (2 * Real.pi * n * |k.im|) *
        (2 * Real.exp (2 * Real.pi * |k.im|) * Real.exp (2 * Real.pi * H)) := by
        gcongr; nlinarith
    _ = _ := by
        rw [show 2 * Real.pi * (n + 1) * |k.im| = 2 * Real.pi * n * |k.im| +
          2 * Real.pi * |k.im| by ring, Real.exp_add]; ring

/-- The frequencies. -/
def nj (j : ℕ) : ℝ := (j.factorial : ℝ)

theorem one_le_nj (j : ℕ) : 1 ≤ nj j := by
  unfold nj; exact_mod_cast Nat.one_le_iff_ne_zero.2 (Nat.factorial_ne_zero j)

/-- The exponent `φ`. -/
def ph (δ n : ℝ) : ℝ := 2 * Real.pi * n ^ (1 + δ) / (1 + δ)

/-- The constant `d = 2π/ρ`. -/
def dd (δ : ℝ) : ℝ := 2 * Real.pi / rho δ

/-- The terms of the series. -/
def Pt (δ : ℝ) (j : ℕ) (k : ℂ) : ℂ :=
  (((1 / 2) ^ j * Real.exp (-ph δ (nj j)) : ℝ) : ℂ) * Cn (nj j) (nj j ^ δ) k

/-- The function `P`. -/
def Ps (δ : ℝ) (k : ℂ) : ℂ := 1 + ∑' j, Pt δ j k

variable {δ : ℝ}

theorem young_ph (hδ : 0 < δ) {n y : ℝ} (hn : 0 ≤ n) (hy : 0 ≤ y) :
    2 * Real.pi * n * y ≤ ph δ n + dd δ * y ^ rho δ := by
  have hpq : (1 + δ).HolderConjugate (rho δ) :=
    Real.holderConjugate_iff.2 ⟨by linarith, by unfold rho; field_simp; ring⟩
  have h := Real.young_inequality_of_nonneg hn hy hpq
  have := mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ 2 * Real.pi)
  unfold ph dd
  calc _ = 2 * Real.pi * (n * y) := by ring
    _ ≤ _ := this
    _ = _ := by ring

theorem norm_Pt_le (j : ℕ) (k : ℂ) : ‖Pt δ j k‖ ≤
    (1 / 2) ^ j * (2 * Real.exp (-ph δ (nj j) + 2 * Real.pi * (nj j + 1) * |k.im|)) := by
  have h1 := one_le_nj j
  rw [Pt, norm_mul, norm_real, Real.norm_of_nonneg (by positivity), Real.exp_add]
  calc _ ≤ (1 / 2) ^ j * Real.exp (-ph δ (nj j)) *
        (2 * Real.exp (2 * Real.pi * (nj j + 1) * |k.im|)) := by
        gcongr; exact norm_Cn_le (by linarith) (by positivity) k
    _ = _ := by ring

theorem norm_Pt_le' (hδ : 0 < δ) (j : ℕ) (k : ℂ) : ‖Pt δ j k‖ ≤
    (1 / 2) ^ j * (2 * Real.exp (dd δ * |k.im| ^ rho δ + 2 * Real.pi * |k.im|)) := by
  have h1 := one_le_nj j
  have h2 := young_ph hδ (n := nj j) (by linarith) (abs_nonneg k.im)
  refine (norm_Pt_le j k).trans ?_
  have h3 : -ph δ (nj j) + 2 * Real.pi * (nj j + 1) * |k.im| ≤
      dd δ * |k.im| ^ rho δ + 2 * Real.pi * |k.im| := by linarith
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 h3) zero_le_two)
    (by positivity)

theorem summable_half_mul (A : ℝ) : Summable fun j : ℕ => (1 / 2 : ℝ) ^ j * A :=
  summable_geometric_two.mul_right A

theorem summable_Pt (hδ : 0 < δ) (k : ℂ) : Summable fun j => Pt δ j k :=
  .of_norm_bounded (summable_half_mul _) fun j => norm_Pt_le' hδ j k

theorem norm_Ps_le (hδ : 0 < δ) (k : ℂ) :
    ‖Ps δ k‖ ≤ 5 * Real.exp (dd δ * |k.im| ^ rho δ + 2 * Real.pi * |k.im|) := by
  have h1 := tsum_of_norm_bounded (summable_half_mul _).hasSum fun j => norm_Pt_le' hδ j k
  rw [tsum_mul_right, tsum_geometric_two] at h1
  have hd : 0 ≤ dd δ := by unfold dd rho; positivity
  have h2 : 1 ≤ Real.exp (dd δ * |k.im| ^ rho δ + 2 * Real.pi * |k.im|) :=
    Real.one_le_exp (by positivity)
  refine (norm_add_le _ _).trans ?_
  rw [norm_one]; linarith

theorem differentiable_Ps (hδ : 0 < δ) : Differentiable ℂ (Ps δ) := by
  have hd : 0 ≤ dd δ := by unfold dd rho; positivity
  have hρ : 0 < rho δ := by unfold rho; positivity
  intro k
  have h1 : DifferentiableOn ℂ (fun k => ∑' j, Pt δ j k) (Metric.ball 0 (‖k‖ + 1)) := by
    refine differentiableOn_tsum_of_summable_norm
      (u := fun j => (1 / 2) ^ j * (2 * Real.exp (dd δ * (‖k‖ + 1) ^ rho δ +
        2 * Real.pi * (‖k‖ + 1)))) (summable_half_mul _)
      (fun j => ((differentiable_Cn _ _).const_mul _).differentiableOn) Metric.isOpen_ball ?_
    intro j z hz
    refine (norm_Pt_le' hδ j z).trans ?_
    have : |z.im| ≤ ‖k‖ + 1 := (abs_im_le_norm z).trans (mem_ball_zero_iff.1 hz).le
    gcongr
  exact ((h1.differentiableAt (Metric.isOpen_ball.mem_nhds (by simp))).const_add 1)

theorem Ps_neg (k : ℂ) : Ps δ (-k) = Ps δ k := by simp only [Ps, Pt, Cn_neg]

theorem Ps_conj (k : ℂ) : Ps δ (conj k) = conj (Ps δ k) := by
  simp only [Ps, Pt, Cn_conj, map_add, map_one, Complex.conj_tsum, map_mul, conj_ofReal]

theorem one_le_Ps_zero (hδ : 0 < δ) : 1 ≤ (Ps δ 0).re := by
  rw [Ps, add_re, one_re, Complex.re_tsum (summable_Pt hδ 0)]
  have : 0 ≤ ∑' j, (Pt δ j 0).re := tsum_nonneg fun j => by
    rw [Pt, re_ofReal_mul]
    exact mul_nonneg (by positivity) (Cn_zero_re _ _)
  linarith

/-- The remaining terms at the height of the term number `j`. -/
theorem norm_Ps_sub_le (hδ : 0 < δ) (j : ℕ) {k : ℂ} {M : ℝ} (hM : 0 ≤ M)
    (h : ∀ i, i ≠ j → nj i ≤ M ∨ (1 + δ) * |k.im| ≤ nj i ^ δ) :
    ‖Ps δ k - Pt δ j k‖ ≤ 5 * Real.exp (2 * Real.pi * (M + 1) * |k.im|) := by
  have hpi := Real.pi_pos
  set y := |k.im|
  have hy : 0 ≤ y := abs_nonneg _
  have e : Ps δ k - Pt δ j k = 1 + ∑' i, if i = j then 0 else Pt δ i k := by
    rw [Ps, (summable_Pt hδ k).tsum_eq_add_tsum_ite j]; ring
  have h1 : ∀ i, ‖if i = j then 0 else Pt δ i k‖ ≤
      (1 / 2) ^ i * (2 * Real.exp (2 * Real.pi * (M + 1) * y)) := fun i => by
    split_ifs with hi
    · rw [norm_zero]; positivity
    refine (norm_Pt_le i k).trans ?_
    have n1 := one_le_nj i
    have p0 : 0 ≤ ph δ (nj i) := by unfold ph; positivity
    gcongr
    rcases h i hi with h2 | h2
    · have : 2 * Real.pi * (nj i + 1) * y ≤ 2 * Real.pi * (M + 1) * y := by gcongr
      linarith
    · have h3 : 2 * Real.pi * nj i * y ≤ ph δ (nj i) := by
        rw [ph, le_div_iff₀ (by linarith), Real.rpow_add (by linarith), Real.rpow_one]
        calc _ = 2 * Real.pi * nj i * ((1 + δ) * y) := by ring
          _ ≤ 2 * Real.pi * nj i * nj i ^ δ := by gcongr
          _ = _ := by ring
      have h4 : 0 ≤ 2 * Real.pi * M * y := by positivity
      linarith
  have h2 := tsum_of_norm_bounded (summable_half_mul _).hasSum h1
  rw [tsum_mul_right, tsum_geometric_two] at h2
  have h3 : 1 ≤ Real.exp (2 * Real.pi * (M + 1) * y) := Real.one_le_exp (by positivity)
  rw [e]
  refine (norm_add_le _ _).trans ?_
  rw [norm_one]; linarith

end RapidDecay
