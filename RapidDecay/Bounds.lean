module

public import RapidDecay.Coefficients

/-!
# Estimates for the scattering coefficients

[PartI, Lemma 2.1] with unspecified constants. Everything is evaluated at the point `x = 0`, where the
Wronskians are polynomials in `a₊ - 1`, `a₋ - 1` and the tails `jostJ`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology Complex Set

namespace RapidDecay

variable {q : ℝ → ℂ}

/-- The exponent `2 max(0, -Im k)`. -/
def sig (k : ℂ) : ℝ := max 0 (-2 * k.im)

theorem sig_nonneg (k : ℂ) : 0 ≤ sig k := le_max_left _ _

theorem norm_kap_le_sig {k : ℂ} (hk : 1 ≤ ‖k‖) {s : ℝ} (hs : 0 ≤ s) :
    ‖kap k s‖ ≤ ‖k‖⁻¹ * Real.exp (sig k * s) :=
  norm_kap_le_inv (norm_pos_iff.1 (by linarith)) (sig_nonneg k) (le_max_right _ _) hs

theorem wtail_zero_le (hq : EM q) (x : ℝ) : wtail q 0 x ≤ ∫ y, ‖q y‖ := by
  simpa using wtail_le hq 0 x

theorem norm_jostA_sub_one_le_sig (hq : EM q) {k : ℂ} (hk : 1 ≤ ‖k‖) (x : ℝ) :
    ‖jostA q k x - 1‖ ≤ ‖k‖⁻¹ * (Real.exp (-sig k * x) * wtail q (sig k) x *
      Real.exp (∫ y, ‖q y‖)) := by
  refine (norm_jostA_sub_one_le hq (fun s hs => norm_kap_le_sig hk hs) x).trans ?_
  have h1 : ‖k‖⁻¹ * wtail q 0 x ≤ ∫ y, ‖q y‖ :=
    (mul_le_of_le_one_left (wtail_nonneg _ _ _) (inv_le_one_of_one_le₀ hk)).trans
      (wtail_zero_le hq x)
  have := wtail_nonneg q (sig k) x
  calc _ = ‖k‖⁻¹ * (Real.exp (-sig k * x) * wtail q (sig k) x *
        Real.exp (‖k‖⁻¹ * wtail q 0 x)) := by ring
    _ ≤ _ := by gcongr

theorem norm_jostJ_le (hq : EM q) {k : ℂ} {x A : ℝ}
    (hA : ∀ y, x < y → ‖jostA q k y - 1‖ ≤ A) : ‖jostJ q k x‖ ≤ wtail q 0 x * (1 + A) := by
  have hi : Integrable fun y => ‖q y‖ := hq.integrable.norm
  refine (norm_integral_le_of_norm_le (hi.integrableOn.mul_const (1 + A))
    ((ae_restrict_mem measurableSet_Ioi).mono fun y hy => ?_)).trans ?_
  · rw [norm_mul]
    gcongr
    calc ‖jostA q k y‖ = ‖1 + (jostA q k y - 1)‖ := by ring_nf
      _ ≤ ‖(1 : ℂ)‖ + ‖jostA q k y - 1‖ := norm_add_le _ _
      _ ≤ _ := by rw [norm_one]; gcongr; exact hA y hy
  · rw [integral_mul_const]; simp [wtail, tail]

theorem norm_jostJ_le_sig (hq : EM q) {k : ℂ} (hk : 1 ≤ ‖k‖) (x : ℝ) :
    ‖jostJ q k x‖ ≤ (∫ y, ‖q y‖) * (1 + Real.exp (-sig k * x) * wtail q (sig k) x *
      Real.exp (∫ y, ‖q y‖)) := by
  have h0 := wtail_nonneg q (sig k) x
  refine (norm_jostJ_le hq (A := Real.exp (-sig k * x) * wtail q (sig k) x *
      Real.exp (∫ y, ‖q y‖)) fun y hy => ?_).trans ?_
  · refine (norm_jostA_sub_one_le_sig hq hk y).trans ?_
    have h1 := wtail_nonneg q (sig k) y
    refine (mul_le_of_le_one_left (by positivity) (inv_le_one_of_one_le₀ hk)).trans ?_
    have h2 := wtail_anti hq (sig k) hy.le
    have h3 : Real.exp (-sig k * y) ≤ Real.exp (-sig k * x) := by
      apply Real.exp_le_exp.2; nlinarith [sig_nonneg k]
    gcongr
  · gcongr; exact wtail_zero_le hq x

/-- `w - 2ik` in terms of the values at `x = 0`. -/
theorem wJ_sub (q : ℝ → ℂ) (k : ℂ) : wJ q k - 2 * I * k =
    -(2 * I * k * ((jostA (refl q) k 0 - 1) * (jostA q k 0 - 1))) - jostJ q k 0 -
      jostJ (refl q) k 0 - (jostA (refl q) k 0 - 1) * jostJ q k 0 -
      (jostA q k 0 - 1) * jostJ (refl q) k 0 := by
  simp only [wJ, wr, fM, fM', fP, fP', neg_zero, ofReal_zero, mul_zero, Complex.exp_zero]
  ring

theorem bJ_eq' (q : ℝ → ℂ) (k : ℂ) : bJ q k =
    2 * I * k * (jostA q (-k) 0 - 1) - 2 * I * k * (jostA (refl q) k 0 - 1) - jostJ q (-k) 0 -
      jostJ (refl q) k 0 - (jostA (refl q) k 0 - 1) * jostJ q (-k) 0 -
      (jostA q (-k) 0 - 1) * jostJ (refl q) k 0 := by
  simp only [bJ, wr, fM, fM', fP, fP', neg_zero, ofReal_zero, mul_zero, Complex.exp_zero]
  ring

theorem integral_norm_refl (q : ℝ → ℂ) : ∫ y, ‖refl q y‖ = ∫ y, ‖q y‖ :=
  integral_neg_eq_self (fun y => ‖q y‖) volume

/-- The constant in the estimates of this section. -/
def cst (q : ℝ → ℂ) : ℝ := 1 + (∫ y, ‖q y‖) + Real.exp (∫ y, ‖q y‖)

theorem cst_bounds (q : ℝ → ℂ) : 1 ≤ cst q ∧ (∫ y, ‖q y‖) ≤ cst q ∧ 0 ≤ (∫ y, ‖q y‖) ∧
    Real.exp (∫ y, ‖q y‖) ≤ cst q := by
  have h1 : 0 ≤ ∫ y, ‖q y‖ := integral_nonneg fun y => norm_nonneg _
  have h2 := Real.exp_pos (∫ y, ‖q y‖)
  unfold cst
  exact ⟨by linarith, by linarith, h1, by linarith⟩

theorem cst_refl (q : ℝ → ℂ) : cst (refl q) = cst q := by simp [cst, integral_norm_refl]

theorem at_zero_bounds (hq : EM q) {k : ℂ} (hk : 1 ≤ ‖k‖) {m : ℝ} (hm : wtail q (sig k) 0 ≤ m) :
    ‖jostA q k 0 - 1‖ ≤ ‖k‖⁻¹ * (cst q * (1 + m)) ∧ ‖jostJ q k 0‖ ≤ 2 * cst q ^ 2 * (1 + m) := by
  obtain ⟨h1, h2, h3, h4⟩ := cst_bounds q
  have h0 := wtail_nonneg q (sig k) 0
  have hm0 := h0.trans hm
  constructor
  · refine (norm_jostA_sub_one_le_sig hq hk 0).trans ?_
    rw [mul_zero, Real.exp_zero, one_mul]
    gcongr ‖k‖⁻¹ * ?_
    calc _ ≤ m * cst q := by gcongr
      _ ≤ _ := by nlinarith
  · refine (norm_jostJ_le_sig hq hk 0).trans ?_
    rw [mul_zero, Real.exp_zero, one_mul]
    calc _ ≤ cst q * (1 + m * cst q) := by gcongr
      _ ≤ cst q * (cst q * (1 + m) + cst q * (1 + m)) := by
          have : m * cst q ≤ cst q * (1 + m) := by nlinarith
          have : 1 ≤ cst q * (1 + m) := by nlinarith
          gcongr
      _ = _ := by ring

/-- The estimate for the Jost function with a polynomial dependence on the exponential moment. -/
theorem norm_wJ_sub_le (hq : EM q) {k : ℂ} (hk : 1 ≤ ‖k‖) {m : ℝ} (hm : wtail q (sig k) 0 ≤ m)
    (hm' : wtail (refl q) (sig k) 0 ≤ m) :
    ‖wJ q k - 2 * I * k‖ ≤ 10 * cst q ^ 3 * (1 + m) ^ 2 := by
  obtain ⟨a1, a2⟩ := at_zero_bounds hq hk hm
  obtain ⟨b1, b2⟩ := at_zero_bounds (em_refl hq) hk hm'
  rw [cst_refl] at b1 b2
  have hm0 := (wtail_nonneg q (sig k) 0).trans hm
  obtain ⟨h1, -⟩ := cst_bounds q
  have hk0 : 0 < ‖k‖ := by linarith
  set c := cst q
  have hi : ‖k‖⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hk
  have hcm : 1 ≤ c * (1 + m) := by nlinarith
  have hcm0 : 0 ≤ c * (1 + m) := by positivity
  have a1' : ‖jostA q k 0 - 1‖ ≤ c * (1 + m) := a1.trans (mul_le_of_le_one_left hcm0 hi)
  have b1' : ‖jostA (refl q) k 0 - 1‖ ≤ c * (1 + m) := b1.trans (mul_le_of_le_one_left hcm0 hi)
  have e1 : ‖2 * I * k * ((jostA (refl q) k 0 - 1) * (jostA q k 0 - 1))‖ ≤
      2 * (c * (1 + m)) ^ 2 := by
    rw [norm_mul, norm_mul, norm_mul, norm_mul, norm_I, norm_ofNat]
    calc _ ≤ 2 * 1 * ‖k‖ * ((‖k‖⁻¹ * (c * (1 + m))) * (c * (1 + m))) := by gcongr
      _ = _ := by field_simp
  have e2 : ‖(jostA (refl q) k 0 - 1) * jostJ q k 0‖ ≤
      (c * (1 + m)) * (2 * c ^ 2 * (1 + m)) := by rw [norm_mul]; gcongr
  have e3 : ‖(jostA q k 0 - 1) * jostJ (refl q) k 0‖ ≤
      (c * (1 + m)) * (2 * c ^ 2 * (1 + m)) := by rw [norm_mul]; gcongr
  rw [wJ_sub]
  calc _ ≤ 2 * (c * (1 + m)) ^ 2 + 2 * c ^ 2 * (1 + m) + 2 * c ^ 2 * (1 + m) +
        (c * (1 + m)) * (2 * c ^ 2 * (1 + m)) + (c * (1 + m)) * (2 * c ^ 2 * (1 + m)) := by
        refine (norm_sub_le _ _).trans (add_le_add ((norm_sub_le _ _).trans (add_le_add
          ((norm_sub_le _ _).trans (add_le_add ((norm_sub_le _ _).trans (add_le_add ?_ a2)) b2))
          e2)) e3)
        rw [norm_neg]; exact e1
    _ ≤ 10 * c ^ 3 * (1 + m) ^ 2 := by
        have g1 : c ^ 2 ≤ c ^ 3 := pow_le_pow_right₀ h1 (by norm_num)
        have g2 : 1 + m ≤ (1 + m) ^ 2 := by nlinarith
        have g3 : c ^ 2 * (1 + m) ≤ c ^ 3 * (1 + m) ^ 2 := by gcongr
        have g4 : c ^ 2 * (1 + m) ^ 2 ≤ c ^ 3 * (1 + m) ^ 2 := by gcongr
        nlinarith

/-- The estimate for `kB(k)`: `m₊` bounds the moment of order `2 Im k` on the positive half-line
if `Im k ≥ 0`. -/
theorem norm_bJ_le (hq : EM q) {k : ℂ} (hk : 1 ≤ ‖k‖) {m m' : ℝ}
    (hm : wtail q (sig (-k)) 0 ≤ m) (hm' : wtail (refl q) (sig k) 0 ≤ m') :
    ‖bJ q k‖ ≤ 12 * cst q ^ 3 * ((1 + m) * (1 + m')) := by
  have hk' : 1 ≤ ‖-k‖ := by rwa [norm_neg]
  obtain ⟨a1, a2⟩ := at_zero_bounds hq hk' hm
  obtain ⟨b1, b2⟩ := at_zero_bounds (em_refl hq) hk hm'
  rw [cst_refl] at b1 b2
  rw [norm_neg] at a1
  have hm0 := (wtail_nonneg q _ 0).trans hm
  have hm0' := (wtail_nonneg (refl q) _ 0).trans hm'
  obtain ⟨h1, -⟩ := cst_bounds q
  have hk0 : 0 < ‖k‖ := by linarith
  set c := cst q
  have hi : ‖k‖⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hk
  have a1' : ‖jostA q (-k) 0 - 1‖ ≤ c * (1 + m) :=
    a1.trans (mul_le_of_le_one_left (by positivity) hi)
  have b1' : ‖jostA (refl q) k 0 - 1‖ ≤ c * (1 + m') :=
    b1.trans (mul_le_of_le_one_left (by positivity) hi)
  have e0 : ‖2 * I * k * (jostA q (-k) 0 - 1)‖ ≤ 2 * (c * (1 + m)) := by
    rw [norm_mul, norm_mul, norm_mul, norm_I, norm_ofNat]
    calc _ ≤ 2 * 1 * ‖k‖ * (‖k‖⁻¹ * (c * (1 + m))) := by gcongr
      _ = _ := by field_simp
  have e1 : ‖2 * I * k * (jostA (refl q) k 0 - 1)‖ ≤ 2 * (c * (1 + m')) := by
    rw [norm_mul, norm_mul, norm_mul, norm_I, norm_ofNat]
    calc _ ≤ 2 * 1 * ‖k‖ * (‖k‖⁻¹ * (c * (1 + m'))) := by gcongr
      _ = _ := by field_simp
  have e2 : ‖(jostA (refl q) k 0 - 1) * jostJ q (-k) 0‖ ≤
      (c * (1 + m')) * (2 * c ^ 2 * (1 + m)) := by rw [norm_mul]; gcongr
  have e3 : ‖(jostA q (-k) 0 - 1) * jostJ (refl q) k 0‖ ≤
      (c * (1 + m)) * (2 * c ^ 2 * (1 + m')) := by rw [norm_mul]; gcongr
  rw [bJ_eq']
  calc _ ≤ 2 * (c * (1 + m)) + 2 * (c * (1 + m')) + 2 * c ^ 2 * (1 + m) + 2 * c ^ 2 * (1 + m') +
        (c * (1 + m')) * (2 * c ^ 2 * (1 + m)) + (c * (1 + m)) * (2 * c ^ 2 * (1 + m')) :=
        (norm_sub_le _ _).trans (add_le_add ((norm_sub_le _ _).trans (add_le_add
          ((norm_sub_le _ _).trans (add_le_add ((norm_sub_le _ _).trans (add_le_add
            ((norm_sub_le _ _).trans (add_le_add e0 e1)) a2)) b2)) e2)) e3)
    _ ≤ _ := by
        have g1 : c ^ 2 ≤ c ^ 3 := pow_le_pow_right₀ h1 (by norm_num)
        have g0 : c ≤ c ^ 3 := le_self_pow₀ h1 (by norm_num)
        have g2 : 1 + m ≤ (1 + m) * (1 + m') := by nlinarith
        have g3 : 1 + m' ≤ (1 + m) * (1 + m') := by nlinarith
        have k1 : c * (1 + m) ≤ c ^ 3 * ((1 + m) * (1 + m')) := by gcongr
        have k2 : c * (1 + m') ≤ c ^ 3 * ((1 + m) * (1 + m')) := by gcongr
        have k3 : c ^ 2 * (1 + m) ≤ c ^ 3 * ((1 + m) * (1 + m')) := by gcongr
        have k4 : c ^ 2 * (1 + m') ≤ c ^ 3 * ((1 + m) * (1 + m')) := by gcongr
        nlinarith

/-- `D(k) = 1 + O(1/|k|)` in every half-plane `Im k ≥ -Y`. -/
theorem norm_cD_sub_one_le (hq : EM q) (Y : ℝ) :
    ∃ C : ℝ, ∀ k : ℂ, 1 ≤ ‖k‖ → -Y ≤ k.im → ‖cD q k - 1‖ ≤ C / ‖k‖ := by
  set c := max 0 (2 * Y)
  set m := max (∫ y, ‖q y‖ * Real.exp (|c| * |y|)) (∫ y, ‖refl q y‖ * Real.exp (|c| * |y|))
  refine ⟨5 * cst q ^ 3 * (1 + m) ^ 2, fun k hk hY => ?_⟩
  have hs : sig k ≤ c := max_le_max le_rfl (by linarith)
  have hmon : ∀ {q : ℝ → ℂ}, EM q → wtail q (sig k) 0 ≤ ∫ y, ‖q y‖ * Real.exp (|c| * |y|) := by
    intro q hq
    refine (wtail_le hq _ _).trans (integral_mono (hq.2 _) (hq.2 _) fun y => ?_)
    have : |sig k| ≤ |c| := by
      rw [abs_of_nonneg (sig_nonneg k), abs_of_nonneg (le_max_left _ _)]; exact hs
    simp only; gcongr
  have h := norm_wJ_sub_le hq hk (m := m) ((hmon hq).trans (le_max_left _ _))
    ((hmon (em_refl hq)).trans (le_max_right _ _))
  have hk0 : k ≠ 0 := norm_pos_iff.1 (by linarith)
  have h2 : cD q k - 1 = (wJ q k - 2 * I * k) / (2 * I * k) := by rw [cD]; field_simp
  rw [h2, norm_div, norm_mul, norm_mul, norm_I, norm_ofNat, div_le_div_iff₀ (by positivity)
    (by positivity)]
  nlinarith [norm_nonneg k]

/-- `kB(k)` is bounded on the real line. -/
theorem norm_cB_le (hq : EM q) :
    ∃ C : ℝ, ∀ u : ℝ, 1 ≤ |u| → ‖cB q u‖ ≤ C / |u| := by
  set m := ∫ y, ‖q y‖
  refine ⟨6 * cst q ^ 3 * ((1 + m) * (1 + m)), fun u hu => ?_⟩
  have hu' : 1 ≤ ‖(u : ℂ)‖ := by simpa using hu
  have h1 : sig (u : ℂ) = 0 := by simp [sig]
  have h2 : sig (-(u : ℂ)) = 0 := by simp [sig]
  have h := norm_bJ_le hq hu' (m := m) (m' := m) (by rw [h2]; exact wtail_zero_le hq 0) (by
    rw [h1, show m = ∫ y, ‖refl q y‖ from (integral_norm_refl q).symm]
    exact wtail_zero_le (em_refl hq) 0)
  rw [cB, norm_div, norm_neg, norm_mul, norm_mul, norm_I, norm_ofNat, norm_real, Real.norm_eq_abs,
    div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [abs_nonneg u]

end RapidDecay
