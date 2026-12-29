module

public import RapidDecay.SparseInt
public import RapidDecay.Gevrey

/-!
# The function with sparse blocks is not integrable on the lines with the required bounds
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Complex Set Topology Asymptotics
open scoped ComplexConjugate FourierTransform

namespace RapidDecay

variable {ψ : ℂ → ℂ} {B δ γ C : ℝ}

/-- Decay of the Fourier transform. -/
theorem LineL1.ft_le {F : ℂ → ℂ} (hδ : 0 < δ) (dF : Differentiable ℂ F) (hC : 0 ≤ C)
    (h : LineL1 F δ C) : ∃ A : ℝ, 1 ≤ A ∧ ∀ (M n : ℕ),
      (M : ℝ) ^ n * ‖∫ x : ℝ, F x * cexp (-I * M * x)‖ ≤
        A ^ (n + 1) * (n : ℝ) ^ ((n : ℝ) / (1 + δ)) := by
  obtain ⟨A, hA⟩ := h.deriv_bounds hδ dF hC
  refine ⟨max |A| 1, le_max_right _ _, fun M n => ?_⟩
  set f : ℝ → ℂ := fun x => F x with hf
  have cf : ContDiff ℝ (⊤ : ℕ∞) f :=
    (dF.contDiff.restrict_scalars ℝ).comp ofRealCLM.contDiff
  have h1 := congrFun (Real.fourier_iteratedDeriv (N := ⊤) cf (fun n _ => (hA n).1)
    (n := n) le_top) (M / (2 * Real.pi))
  have p := Real.pi_pos
  have e1 : (2 * Real.pi * I * ((M / (2 * Real.pi) : ℝ) : ℂ) : ℂ) = M * I := by
    push_cast; field_simp
  have e2 : 𝓕 f (M / (2 * Real.pi)) = ∫ x : ℝ, F x * cexp (-I * M * x) := by
    rw [Real.fourier_real_eq_integral_exp_smul]
    refine integral_congr_ae (.of_forall fun x => ?_)
    simp only [smul_eq_mul]
    rw [mul_comm]
    congr 2
    push_cast; field_simp
  have h2 : ‖𝓕 (iteratedDeriv n f) (M / (2 * Real.pi))‖ ≤ ∫ x, ‖iteratedDeriv n f x‖ := by
    rw [Real.fourier_real_eq_integral_exp_smul]
    refine (norm_integral_le_integral_norm _).trans (le_of_eq ?_)
    refine integral_congr_ae (.of_forall fun x => ?_)
    simp only
    rw [norm_smul, Complex.norm_exp_ofReal_mul_I, one_mul]
  rw [h1, e1, e2, norm_smul, norm_pow, norm_mul, norm_I, mul_one, norm_natCast] at h2
  refine h2.trans ((hA n).2.trans ?_)
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  calc A ^ (n + 1) ≤ |A ^ (n + 1)| := le_abs_self _
    _ = |A| ^ (n + 1) := abs_pow _ _
    _ ≤ _ := pow_le_pow_left₀ (abs_nonneg _) (le_max_left _ _) _

/-- The optimal derivative. -/
theorem LineL1.ft_exp {F : ℂ → ℂ} (hδ : 0 < δ) (dF : Differentiable ℂ F) (hC : 0 ≤ C)
    (h : LineL1 F δ C) : ∃ A c : ℝ, 0 < A ∧ 0 < c ∧ ∀ M : ℕ, 1 ≤ M →
      ‖∫ x : ℝ, F x * cexp (-I * M * x)‖ ≤ A * Real.exp (-(c * (M : ℝ) ^ (1 + δ))) := by
  obtain ⟨A, A1, hA⟩ := h.ft_le hδ dF hC
  have A0 : 0 < A := by linarith
  have e0 := Real.exp_pos 1
  set c := ((Real.exp 1 * A) ^ (1 + δ))⁻¹ with hc
  refine ⟨A * Real.exp 1, c, by positivity, by positivity, fun M hM => ?_⟩
  have M0 : (0 : ℝ) < M := by exact_mod_cast hM
  set T := c * (M : ℝ) ^ (1 + δ) with hT
  have T0 : 0 ≤ T := by positivity
  set n := ⌊T⌋₊ with hn
  have s0 : 0 < 1 + δ := by linarith
  have hT' : T = (M / (Real.exp 1 * A)) ^ (1 + δ) := by
    rw [hT, hc, Real.div_rpow M0.le (by positivity)]; field_simp
  have h1 : (n : ℝ) ^ ((n : ℝ) / (1 + δ)) ≤ (M / (Real.exp 1 * A)) ^ n := by
    have h2 : (n : ℝ) ≤ (M / (Real.exp 1 * A)) ^ (1 + δ) := by
      rw [← hT']; exact Nat.floor_le T0
    calc (n : ℝ) ^ ((n : ℝ) / (1 + δ)) ≤ ((M / (Real.exp 1 * A)) ^ (1 + δ)) ^ ((n : ℝ) / (1 + δ)) :=
          Real.rpow_le_rpow (Nat.cast_nonneg _) h2 (by positivity)
      _ = _ := by
        rw [← Real.rpow_mul (by positivity), mul_div_cancel₀ _ s0.ne', Real.rpow_natCast]
  have h3 := (hA M n).trans (mul_le_mul_of_nonneg_left h1 (by positivity))
  have h4 : A ^ (n + 1) * (M / (Real.exp 1 * A)) ^ n = (M : ℝ) ^ n * (A * Real.exp (-n)) := by
    rw [div_pow, mul_pow, Real.exp_neg, ← Real.exp_one_pow]; field_simp; ring
  rw [h4] at h3
  have h5 := le_of_mul_le_mul_left h3 (by positivity)
  refine h5.trans ?_
  rw [mul_assoc, ← Real.exp_add]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) A0.le
  linarith [Nat.lt_floor_add_one T]

theorem log_cen_le (hδ : 0 < δ) (M : ℕ) :
    Real.log (2 + |cenX δ M|) ≤ (M : ℝ) ^ (1 + δ) + 3 := by
  have _ := hδ
  rw [abs_of_nonneg (cenX_nonneg δ M), Real.log_le_iff_le_exp
    (by linarith [cenX_nonneg δ M]), Real.exp_add]
  set E := Real.exp ((M : ℝ) ^ (1 + δ)) with hE
  have E1 : 1 ≤ E := Real.one_le_exp (by positivity)
  have h1 := Nat.ceil_lt_add_one (show 0 ≤ E by linarith)
  have h2 := Real.pi_lt_d2
  have h3 := Real.pi_pos
  have h4 : (15 : ℝ) ≤ Real.exp 3 := by
    have := Real.exp_one_gt_d9
    rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) * 1 by norm_num, Real.exp_natCast_mul]
    calc (15 : ℝ) ≤ 2.7 ^ 3 := by norm_num
      _ ≤ _ := pow_le_pow_left₀ (by norm_num) (by linarith) 3
  rw [cenX]
  nlinarith

theorem eventually_small (hγ' : γ < 1) (hγ : 0 ≤ γ) {c : ℝ} (hc : 0 < c) (K : ℝ) :
    ∀ᶠ t : ℝ in atTop, K + 2 * Real.log t + (t + 3) ^ γ < c * t := by
  have o1 : (fun _ : ℝ => K + 3 ^ γ) =o[atTop] fun t : ℝ => t := isLittleO_const_id_atTop _
  have o2 : (fun t : ℝ => 2 * Real.log t) =o[atTop] fun t : ℝ => t :=
    Real.isLittleO_log_id_atTop.const_mul_left 2
  have o3 : (fun t : ℝ => t ^ γ) =o[atTop] fun t : ℝ => t := by
    refine isLittleO_of_tendsto' ((eventually_gt_atTop 0).mono fun t h1 h2 => absurd h2 h1.ne') ?_
    refine (tendsto_rpow_neg_atTop (show 0 < 1 - γ by linarith)).congr' ?_
    filter_upwards [eventually_gt_atTop 0] with t ht
    rw [neg_sub, Real.rpow_sub_one ht.ne']
  have := ((o1.add o2).add o3).def (half_pos hc)
  filter_upwards [this, eventually_gt_atTop 0] with t h1 h2
  rw [Real.norm_eq_abs, Real.norm_of_nonneg h2.le] at h1
  have h3 := (le_abs_self _).trans h1
  have h4 : (t + 3) ^ γ ≤ t ^ γ + 3 ^ γ := Real.rpow_add_le_add_rpow h2.le (by norm_num) hγ hγ'.le
  nlinarith

/-- **The main property of the example**. -/
theorem IsBlock.not_lineL1 (h : IsBlock ψ B) (hδ : 0 < δ) (hγ : 0 ≤ γ) (hγ' : γ < 1) (hC : 0 ≤ C) :
    ¬ LineL1 (sparseH ψ δ γ) δ C := fun hL => by
  obtain ⟨A, c, A0, hc, hA⟩ := hL.ft_exp hδ (h.sparseH_diff hδ γ) hC
  have T0 := h.blT_zero_pos
  set K := Real.log (A / ‖blT ψ 0‖) with hK
  have t1 : Tendsto (fun M : ℕ => (M : ℝ) ^ (1 + δ)) atTop atTop :=
    (tendsto_rpow_atTop (by linarith)).comp tendsto_natCast_atTop_atTop
  obtain ⟨M, h1, hM⟩ := ((t1.eventually (eventually_small hγ' hγ hc K)).and
    (eventually_ge_atTop 1)).exists
  have M1 : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have M0 : (0 : ℝ) < M := by linarith
  have h2 := hA M hM
  rw [h.sparse_ft hγ hγ'.le hM, norm_mul, norm_real, Real.norm_of_nonneg (coA_nonneg _ _ _), coA,
    omW] at h2
  set L := Real.log (2 + |cenX δ M|) ^ γ with hL'
  have h3 : L ≤ ((M : ℝ) ^ (1 + δ) + 3) ^ γ := Real.rpow_le_rpow
    (Real.log_nonneg (by linarith [abs_nonneg (cenX δ M)])) (log_cen_le hδ M) hγ
  have h4 : Real.log M ≤ Real.log ((M : ℝ) ^ (1 + δ)) := by
    rw [Real.log_rpow M0]
    nlinarith [Real.log_nonneg M1]
  have h5 : Real.exp (c * (M : ℝ) ^ (1 + δ)) ≤ A / ‖blT ψ 0‖ * ((M : ℝ) ^ 2 * Real.exp L) := by
    rw [Real.exp_neg, ← div_eq_mul_inv, le_div_iff₀ (Real.exp_pos _)] at h2
    rw [div_mul_eq_mul_div, le_div_iff₀ T0]
    have : 0 < (M : ℝ) ^ 2 * Real.exp L := by positivity
    calc _ = 1 / (M : ℝ) ^ 2 / Real.exp L * ‖blT ψ 0‖ * Real.exp (c * (M : ℝ) ^ (1 + δ)) *
          ((M : ℝ) ^ 2 * Real.exp L) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_right h2 this.le
  have h6 := Real.log_le_log (Real.exp_pos _) h5
  rw [Real.log_exp, Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity)
    (by positivity), Real.log_exp, Real.log_pow, ← hK] at h6
  push_cast at h6
  linarith

end RapidDecay
