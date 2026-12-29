module

public import RapidDecay.SincFn
public import RapidDecay.Realize

/-!
# A function with sparse blocks

The sum `∑ a_n (h_n(k - x_n) + h_n(k + x_n))`, `h_n(z) = ψ(z) (1 + cos(nz))`, where `ψ` is the block
of `SincFn`, `x_n = 2π ⌈exp(n^s)⌉` and `a_n = n^{-2} Ω(x_n)^{-1}`. It is nonnegative on the real
line and has the growth of the class `𝒲_δ`, `s = 1 + δ`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Complex Set Topology
open scoped ComplexConjugate

namespace RapidDecay

variable {ψ : ℂ → ℂ} {B δ γ : ℝ}

/-- The properties of the block. -/
structure IsBlock (ψ : ℂ → ℂ) (B : ℝ) : Prop where
  diff : Differentiable ℂ ψ
  nonneg : 0 ≤ B
  even : ∀ k, ψ (-k) = ψ k
  cj : ∀ k, ψ (conj k) = conj (ψ k)
  real : ∀ x : ℝ, (ψ x).im = 0 ∧ 0 ≤ (ψ x).re
  zero : ψ 0 = 1
  bound : ∀ k, ‖ψ k‖ ≤ B * Real.exp (|k.im| / 2) * ((1 + ‖k‖) ^ 4)⁻¹

theorem exists_isBlock : ∃ ψ B, IsBlock ψ B := by
  obtain ⟨ψ, B, h1, h2, h3, h4, h5, h6, h7⟩ := exists_block
  exact ⟨ψ, B, h1, h2, h3, h4, h5, h6, h7⟩

/-- The modulated block. -/
def modB (ψ : ℂ → ℂ) (n : ℕ) (z : ℂ) : ℂ := ψ z * (1 + Complex.cos (z * n))

/-- The centers. -/
def cenX (δ : ℝ) (n : ℕ) : ℝ := 2 * Real.pi * ⌈Real.exp ((n : ℝ) ^ (1 + δ))⌉₊

/-- The weight `exp(log^γ(2 + |x|))`. -/
def omW (γ x : ℝ) : ℝ := Real.exp (Real.log (2 + |x|) ^ γ)

/-- The coefficients. -/
def coA (δ γ : ℝ) (n : ℕ) : ℝ := 1 / ((n : ℝ) ^ 2) / omW γ (cenX δ n)

/-- The pair of blocks. -/
def pairB (ψ : ℂ → ℂ) (δ : ℝ) (n : ℕ) (k : ℂ) : ℂ :=
  modB ψ n (k - cenX δ n) + modB ψ n (k + cenX δ n)

/-- The function. -/
def sparseH (ψ : ℂ → ℂ) (δ γ : ℝ) (k : ℂ) : ℂ := ∑' n : ℕ, (coA δ γ n : ℂ) * pairB ψ δ n k

theorem one_le_omW (γ x : ℝ) : 1 ≤ omW γ x :=
  Real.one_le_exp (Real.rpow_nonneg (Real.log_nonneg (by linarith [abs_nonneg x])) _)

theorem coA_nonneg (δ γ : ℝ) (n : ℕ) : 0 ≤ coA δ γ n := by
  have := one_le_omW γ (cenX δ n); rw [coA]; positivity

theorem coA_le (δ γ : ℝ) (n : ℕ) : coA δ γ n ≤ 1 / (n : ℝ) ^ 2 :=
  div_le_self (by positivity) (one_le_omW _ _)

theorem cenX_nonneg (δ : ℝ) (n : ℕ) : 0 ≤ cenX δ n := by
  have := Real.pi_pos; rw [cenX]; positivity

theorem exp_le_cenX (δ : ℝ) (n : ℕ) : Real.exp ((n : ℝ) ^ (1 + δ)) ≤ cenX δ n := by
  rw [cenX]
  have h1 := Nat.le_ceil (Real.exp ((n : ℝ) ^ (1 + δ)))
  have h2 := Real.pi_gt_three
  nlinarith [Real.exp_pos ((n : ℝ) ^ (1 + δ))]

theorem summable_sq : Summable fun n : ℕ => 1 / (n : ℝ) ^ 2 :=
  Real.summable_one_div_nat_pow.2 (by norm_num)

theorem norm_one_add_cos (z : ℂ) (n : ℕ) :
    ‖1 + Complex.cos (z * n)‖ ≤ 2 * Real.exp (|z.im| * n) := by
  have h1 : ‖Complex.cos (z * n)‖ ≤ Real.exp (|z.im| * n) := by
    have e : |(z * n).im| = |z.im| * n := by
      rw [show (z * n).im = z.im * n by simp, abs_mul, Nat.abs_cast]
    rw [Complex.cos, norm_div, norm_ofNat, div_le_iff₀ (by norm_num), ← e]
    refine (norm_add_le _ _).trans ?_
    have e1 : ‖cexp (-(z * n) * I)‖ ≤ Real.exp |(z * n).im| := by
      rw [Complex.norm_exp]; exact Real.exp_le_exp.2 (by simpa using le_abs_self (z * n).im)
    have e2 : ‖cexp (z * n * I)‖ ≤ Real.exp |(z * n).im| := by
      rw [Complex.norm_exp]; exact Real.exp_le_exp.2 (by simpa using neg_le_abs (z * n).im)
    linarith
  refine (norm_add_le _ _).trans ?_
  rw [norm_one]
  linarith [Real.one_le_exp (show 0 ≤ |z.im| * n by positivity)]

namespace IsBlock

variable (h : IsBlock ψ B)
include h

theorem modB_le (n : ℕ) (z : ℂ) : ‖modB ψ n z‖ ≤
    2 * B * Real.exp (|z.im| / 2) * Real.exp (|z.im| * n) * ((1 + ‖z‖) ^ 4)⁻¹ := by
  have B0 := h.nonneg
  rw [modB, norm_mul]
  calc _ ≤ B * Real.exp (|z.im| / 2) * ((1 + ‖z‖) ^ 4)⁻¹ * (2 * Real.exp (|z.im| * n)) :=
        mul_le_mul (h.bound z) (norm_one_add_cos z n) (norm_nonneg _) (by positivity)
    _ = _ := by ring

theorem modB_diff (n : ℕ) : Differentiable ℂ (modB ψ n) := by
  have := h.diff; unfold modB; fun_prop

theorem modB_neg (n : ℕ) (z : ℂ) : modB ψ n (-z) = modB ψ n z := by
  rw [modB, modB, h.even, neg_mul, Complex.cos_neg]

theorem modB_conj (n : ℕ) (z : ℂ) : modB ψ n (conj z) = conj (modB ψ n z) := by
  rw [modB, modB, h.cj, map_mul, map_add, map_one, ← Complex.cos_conj, map_mul, conj_natCast]

theorem modB_real (n : ℕ) (x : ℝ) : (modB ψ n x).im = 0 ∧ 0 ≤ (modB ψ n x).re := by
  obtain ⟨h1, h2⟩ := h.real x
  have e : modB ψ n x = (((ψ x).re * (1 + Real.cos (x * n)) : ℝ) : ℂ) := by
    rw [modB]
    push_cast
    congr 1
    exact Complex.ext rfl (by simpa using h1)
  rw [e, ofReal_im, ofReal_re]
  exact ⟨rfl, mul_nonneg h2 (by linarith [Real.neg_one_le_cos (x * n)])⟩

theorem pairB_diff (δ : ℝ) (n : ℕ) : Differentiable ℂ (pairB ψ δ n) := by
  have := h.modB_diff n
  unfold pairB
  exact (this.comp (differentiable_id.sub_const _)).add (this.comp (differentiable_id.add_const _))

theorem pairB_neg (n : ℕ) (k : ℂ) : pairB ψ δ n (-k) = pairB ψ δ n k := by
  rw [pairB, pairB, ← h.modB_neg n (-k - _), ← h.modB_neg n (-k + _), add_comm]
  congr 2 <;> ring

theorem pairB_conj (n : ℕ) (k : ℂ) : pairB ψ δ n (conj k) = conj (pairB ψ δ n k) := by
  rw [pairB, pairB, map_add, ← h.modB_conj, ← h.modB_conj, map_sub, map_add, conj_ofReal]

theorem pairB_real (n : ℕ) (x : ℝ) : (pairB ψ δ n x).im = 0 ∧ 0 ≤ (pairB ψ δ n x).re := by
  have h1 := h.modB_real n (x - cenX δ n)
  have h2 := h.modB_real n (x + cenX δ n)
  push_cast at h1 h2
  rw [pairB, add_im, add_re, h1.1, h2.1]
  exact ⟨by norm_num, add_nonneg h1.2 h2.2⟩

/-- The growth of a block. -/
theorem pairB_le (hδ : 0 < δ) (n : ℕ) (k : ℂ) : ‖pairB ψ δ n k‖ ≤
    4 * B * (1 + |k.re|) * Real.exp (2 * (1 + |k.im|) ^ rho δ) := by
  have B0 := h.nonneg
  have hσ := one_lt_rho hδ
  have y0 := abs_nonneg k.im
  have hY : |k.im| * n ≤ (n : ℝ) ^ (1 + δ) + |k.im| ^ rho δ := by
    have hc : (rho δ).HolderConjugate (1 + δ) := by
      rw [Real.holderConjugate_iff]
      refine ⟨hσ, ?_⟩
      rw [rho]; field_simp; ring
    refine (Real.young_inequality_of_nonneg y0 (Nat.cast_nonneg n) hc).trans ?_
    have h1 : |k.im| ^ rho δ / rho δ ≤ |k.im| ^ rho δ := div_le_self (by positivity) hσ.le
    have h2 : (n : ℝ) ^ (1 + δ) / (1 + δ) ≤ (n : ℝ) ^ (1 + δ) :=
      div_le_self (by positivity) (by linarith)
    linarith
  have hE : Real.exp (|k.im| / 2) * Real.exp (|k.im| * n) ≤
      Real.exp (2 * (1 + |k.im|) ^ rho δ) * cenX δ n := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (exp_le_cenX δ n) (Real.exp_pos _).le)
    rw [← Real.exp_add, ← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    have h1 : |k.im| ^ rho δ ≤ (1 + |k.im|) ^ rho δ :=
      Real.rpow_le_rpow y0 (by linarith) (by linarith)
    have h2 : 1 + |k.im| ≤ (1 + |k.im|) ^ rho δ :=
      Real.self_le_rpow_of_one_le (by linarith) hσ.le
    linarith
  have one : ∀ z : ℂ, |z.im| = |k.im| → cenX δ n ≤ (1 + |k.re|) * (1 + ‖z‖) →
      ‖modB ψ n z‖ ≤ 2 * B * (1 + |k.re|) * Real.exp (2 * (1 + |k.im|) ^ rho δ) := fun z hz hc => by
    refine (h.modB_le n z).trans ?_
    rw [hz, ← div_eq_mul_inv, div_le_iff₀ (by positivity)]
    have p : 1 ≤ 1 + ‖z‖ := by linarith [norm_nonneg z]
    calc 2 * B * Real.exp (|k.im| / 2) * Real.exp (|k.im| * n) =
          2 * B * (Real.exp (|k.im| / 2) * Real.exp (|k.im| * n)) := by ring
      _ ≤ 2 * B * (Real.exp (2 * (1 + |k.im|) ^ rho δ) * ((1 + |k.re|) * (1 + ‖z‖))) := by
          refine mul_le_mul_of_nonneg_left (hE.trans ?_) (by positivity)
          exact mul_le_mul_of_nonneg_left hc (Real.exp_pos _).le
      _ = 2 * B * (1 + |k.re|) * Real.exp (2 * (1 + |k.im|) ^ rho δ) * (1 + ‖z‖) ^ 1 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ p (by norm_num)) (by positivity)
  have c0 := cenX_nonneg δ n
  rw [pairB]
  refine (norm_add_le _ _).trans ((add_le_add (one _ (by simp) ?_) (one _ (by simp) ?_)).trans
    (le_of_eq (by ring)))
  · have h1 : |k.re - cenX δ n| ≤ ‖k - cenX δ n‖ := by simpa using abs_re_le_norm (k - cenX δ n)
    have h2 := neg_abs_le (k.re - cenX δ n)
    nlinarith [abs_nonneg k.re, le_abs_self k.re, norm_nonneg (k - cenX δ n)]
  · have h1 : |k.re + cenX δ n| ≤ ‖k + cenX δ n‖ := by simpa using abs_re_le_norm (k + cenX δ n)
    have h2 := le_abs_self (k.re + cenX δ n)
    nlinarith [abs_nonneg k.re, neg_abs_le k.re, norm_nonneg (k + cenX δ n)]

theorem term_le (hδ : 0 < δ) (γ : ℝ) (n : ℕ) (k : ℂ) : ‖(coA δ γ n : ℂ) * pairB ψ δ n k‖ ≤
    1 / (n : ℝ) ^ 2 * (4 * B * (1 + |k.re|) * Real.exp (2 * (1 + |k.im|) ^ rho δ)) := by
  rw [norm_mul, norm_real, Real.norm_of_nonneg (coA_nonneg δ γ n)]
  exact mul_le_mul (coA_le δ γ n) (h.pairB_le hδ n k) (norm_nonneg _) (by positivity)

theorem summable_term (hδ : 0 < δ) (γ : ℝ) (k : ℂ) :
    Summable fun n => (coA δ γ n : ℂ) * pairB ψ δ n k :=
  Summable.of_norm_bounded (summable_sq.mul_right _) fun n => h.term_le hδ γ n k

theorem sparseH_le (hδ : 0 < δ) (γ : ℝ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ k, ‖sparseH ψ δ γ k‖ ≤
    C * (1 + |k.re|) * Real.exp (2 * (1 + |k.im|) ^ rho δ) := by
  have B0 := h.nonneg
  refine ⟨(∑' n : ℕ, 1 / (n : ℝ) ^ 2) * (4 * B), mul_nonneg (tsum_nonneg fun n => by positivity)
    (by positivity), fun k => ?_⟩
  refine (tsum_of_norm_bounded (summable_sq.mul_right _).hasSum fun n =>
    h.term_le hδ γ n k).trans (le_of_eq ?_)
  rw [tsum_mul_right]; ring

theorem sparseH_diff (hδ : 0 < δ) (γ : ℝ) : Differentiable ℂ (sparseH ψ δ γ) := fun k₀ => by
  have B0 := h.nonneg
  have hσ := one_lt_rho hδ
  have h1 : DifferentiableOn ℂ (sparseH ψ δ γ) (Metric.ball k₀ 1) := by
    refine differentiableOn_tsum_of_summable_norm (summable_sq.mul_right (4 * B * (1 + (‖k₀‖ + 1)) *
      Real.exp (2 * (1 + (‖k₀‖ + 1)) ^ rho δ))) (fun n =>
      ((h.pairB_diff δ n).const_mul _).differentiableOn) Metric.isOpen_ball fun n k hk => ?_
    refine (h.term_le hδ γ n k).trans ?_
    have h2 : ‖k‖ ≤ ‖k₀‖ + 1 := by
      rw [Metric.mem_ball, dist_eq_norm] at hk
      calc ‖k‖ = ‖k₀ + (k - k₀)‖ := by congr 1; ring
        _ ≤ _ := (norm_add_le _ _).trans (by linarith)
    have h3 := (abs_re_le_norm k).trans h2
    have h4 := (abs_im_le_norm k).trans h2
    gcongr
  exact h1.differentiableAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self one_pos))

theorem sparseH_neg (γ : ℝ) (k : ℂ) : sparseH ψ δ γ (-k) = sparseH ψ δ γ k :=
  tsum_congr fun n => by rw [h.pairB_neg]

theorem sparseH_conj (γ : ℝ) (k : ℂ) : sparseH ψ δ γ (conj k) = conj (sparseH ψ δ γ k) := by
  rw [sparseH, sparseH, conj_tsum]
  exact tsum_congr fun n => by rw [h.pairB_conj, map_mul, conj_ofReal]

theorem term_real (γ : ℝ) (n : ℕ) (x : ℝ) : (coA δ γ n : ℂ) * pairB ψ δ n x =
    ((coA δ γ n * (pairB ψ δ n x).re : ℝ) : ℂ) := by
  push_cast
  congr 1
  exact Complex.ext rfl (by simpa using (h.pairB_real (δ := δ) n x).1)

theorem sparseH_real (γ : ℝ) (x : ℝ) :
    sparseH ψ δ γ x = ((∑' n : ℕ, coA δ γ n * (pairB ψ δ n x).re : ℝ) : ℂ) := by
  rw [sparseH, ofReal_tsum]
  exact tsum_congr fun n => h.term_real γ n x

theorem sparseH_nonneg (γ : ℝ) (x : ℝ) : (sparseH ψ δ γ x).im = 0 ∧ 0 ≤ (sparseH ψ δ γ x).re := by
  rw [h.sparseH_real, ofReal_im, ofReal_re]
  exact ⟨rfl, tsum_nonneg fun n => mul_nonneg (coA_nonneg _ _ _) (h.pairB_real n x).2⟩

end IsBlock

end RapidDecay
