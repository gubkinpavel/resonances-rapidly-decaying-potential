module

public import RapidDecay.SparseH

/-!
# The integral and the Fourier transform of the function with sparse blocks
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Complex Set Topology
open scoped ComplexConjugate ENNReal

namespace RapidDecay

variable {ψ : ℂ → ℂ} {B δ γ : ℝ}

theorem integrable_tsum_of {f : ℕ → ℝ → ℂ} (hf : ∀ n, Integrable (f n))
    (hs : Summable fun n => ∫ x, ‖f n x‖) (hp : ∀ x, Summable fun n => ‖f n x‖)
    (hm : AEStronglyMeasurable fun x => ∑' n, f n x) : Integrable fun x => ∑' n, f n x := by
  refine ⟨hm, ?_⟩
  calc ∫⁻ x, ‖∑' n, f n x‖ₑ ≤ ∫⁻ x, ∑' n, ‖f n x‖ₑ := by
        refine lintegral_mono fun x => ?_
        simp only [← ofReal_norm]
        rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => norm_nonneg _) (hp x)]
        exact ENNReal.ofReal_le_ofReal (norm_tsum_le_tsum_norm (hp x))
    _ = ∑' n, ∫⁻ x, ‖f n x‖ₑ := lintegral_tsum fun n => (hf n).1.eNorm
    _ = ∑' n, ENNReal.ofReal (∫ x, ‖f n x‖) :=
        tsum_congr fun n => (ofReal_integral_norm_eq_lintegral_eNorm (hf n)).symm
    _ < ⊤ := by
        rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => integral_nonneg fun _ => norm_nonneg _) hs]
        exact ENNReal.ofReal_lt_top

theorem omW_le (hγ : 0 ≤ γ) (hγ' : γ ≤ 1) (x X : ℝ) :
    omW γ x ≤ omW γ X * (Real.exp 1 * (1 + |x - X|)) := by
  have a0 := abs_nonneg X
  have t0 := abs_nonneg (x - X)
  have l1 : 0 ≤ Real.log (2 + |X|) := Real.log_nonneg (by linarith)
  have l2 : 0 ≤ Real.log (1 + |x - X|) := Real.log_nonneg (by linarith)
  have h1 : Real.log (2 + |x|) ≤ Real.log (2 + |X|) + Real.log (1 + |x - X|) := by
    rw [← Real.log_mul (by positivity) (by positivity)]
    refine Real.log_le_log (by positivity) ?_
    have : |x| ≤ |X| + |x - X| := by
      calc |x| = |X + (x - X)| := by congr 1; ring
        _ ≤ _ := abs_add_le _ _
    nlinarith
  have h2 : Real.log (2 + |x|) ^ γ ≤ Real.log (2 + |X|) ^ γ + Real.log (1 + |x - X|) ^ γ :=
    (Real.rpow_le_rpow (Real.log_nonneg (by linarith [abs_nonneg x])) h1 hγ).trans
      (Real.rpow_add_le_add_rpow l1 l2 hγ hγ')
  have h3 : Real.log (1 + |x - X|) ^ γ ≤ 1 + Real.log (1 + |x - X|) := by
    calc _ ≤ (1 + Real.log (1 + |x - X|)) ^ γ := Real.rpow_le_rpow l2 (by linarith) hγ
      _ ≤ (1 + Real.log (1 + |x - X|)) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by linarith) hγ'
      _ = _ := Real.rpow_one _
  rw [omW, omW]
  calc _ ≤ Real.exp (Real.log (2 + |X|) ^ γ + (1 + Real.log (1 + |x - X|))) :=
        Real.exp_le_exp.2 (by linarith)
    _ = _ := by rw [Real.exp_add, Real.exp_add, Real.exp_log (by positivity)]

theorem omW_continuous (hγ : 0 ≤ γ) : Continuous (omW γ) := by
  refine Real.continuous_exp.comp (Continuous.rpow_const ?_ fun x => .inr hγ)
  exact Continuous.log (by fun_prop) fun x => by positivity

/-- The Fourier transform of the block. -/
def blT (ψ : ℂ → ℂ) (ξ : ℝ) : ℂ := ∫ x : ℝ, ψ x * cexp (-I * ξ * x)

namespace IsBlock

variable (h : IsBlock ψ B)
include h

theorem modB_real_le (n : ℕ) (t : ℝ) : ‖modB ψ n t‖ ≤ 2 * B * ((1 + |t|) ^ 4)⁻¹ := by
  have := h.modB_le n t
  simpa using this

theorem inv_four_le (t : ℝ) : ((1 + |t|) ^ 4)⁻¹ ≤ (1 + t ^ 2)⁻¹ := by
  have _ := h
  refine inv_anti₀ (by positivity) ?_
  rw [← sq_abs]
  nlinarith [abs_nonneg t, pow_nonneg (abs_nonneg t) 3, pow_nonneg (abs_nonneg t) 4,
    pow_nonneg (abs_nonneg t) 2]

/-- The weighted bound of a block on the real line. -/
theorem weighted_le (hγ : 0 ≤ γ) (hγ' : γ ≤ 1) (n : ℕ) (x X : ℝ) :
    omW γ x * ‖modB ψ n ((x - X : ℝ) : ℂ)‖ ≤
      omW γ X * (2 * Real.exp 1 * B) * (1 + (x - X) ^ 2)⁻¹ := by
  have B0 := h.nonneg
  have w0 : 0 ≤ omW γ X := by linarith [one_le_omW γ X]
  have t0 := abs_nonneg (x - X)
  have h1 : (1 + |x - X|) * ((1 + |x - X|) ^ 4)⁻¹ ≤ (1 + (x - X) ^ 2)⁻¹ := by
    rw [show (1 + |x - X|) * ((1 + |x - X|) ^ 4)⁻¹ = ((1 + |x - X|) ^ 3)⁻¹ by field_simp]
    refine inv_anti₀ (by positivity) ?_
    rw [← sq_abs]
    nlinarith [pow_nonneg t0 3, pow_nonneg t0 2]
  calc _ ≤ omW γ X * (Real.exp 1 * (1 + |x - X|)) * (2 * B * ((1 + |x - X|) ^ 4)⁻¹) :=
        mul_le_mul (omW_le hγ hγ' x X) (h.modB_real_le n _) (norm_nonneg _) (by positivity)
    _ = omW γ X * (2 * Real.exp 1 * B) * ((1 + |x - X|) * ((1 + |x - X|) ^ 4)⁻¹) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left h1 (by positivity)

/-- The weighted integral of a pair of blocks. -/
theorem weighted_pair (hγ : 0 ≤ γ) (hγ' : γ ≤ 1) (n : ℕ) :
    Integrable (fun x : ℝ => (omW γ x : ℂ) * ((coA δ γ n : ℂ) * pairB ψ δ n x)) ∧
    ∫ x : ℝ, ‖(omW γ x : ℂ) * ((coA δ γ n : ℂ) * pairB ψ δ n x)‖ ≤
      1 / (n : ℝ) ^ 2 * (4 * Real.exp 1 * B * Real.pi) := by
  have B0 := h.nonneg
  set X := cenX δ n with hX
  have wX : 1 ≤ omW γ X := one_le_omW γ X
  have wn : omW γ (-X) = omW γ X := by rw [omW, omW, abs_neg]
  set G : ℝ → ℝ := fun x => 1 / (n : ℝ) ^ 2 * (2 * Real.exp 1 * B) *
    ((1 + (x - X) ^ 2)⁻¹ + (1 + (x + X) ^ 2)⁻¹) with hG
  have i1 : Integrable fun x : ℝ => (1 + (x - X) ^ 2)⁻¹ := integrable_inv_one_add_sq.comp_sub_right X
  have i2 : Integrable fun x : ℝ => (1 + (x + X) ^ 2)⁻¹ := integrable_inv_one_add_sq.comp_add_right X
  have iG : Integrable G := (i1.add i2).const_mul _
  have key : ∀ x : ℝ, ‖(omW γ x : ℂ) * ((coA δ γ n : ℂ) * pairB ψ δ n x)‖ ≤ G x := fun x => by
    have w0 : 0 ≤ omW γ x := by linarith [one_le_omW γ x]
    have c0 := coA_nonneg δ γ n
    rw [norm_mul, norm_mul, norm_real, norm_real, Real.norm_of_nonneg w0, Real.norm_of_nonneg c0]
    have e1 := h.weighted_le hγ hγ' n x X
    have e2 := h.weighted_le hγ hγ' n x (-X)
    rw [wn, sub_neg_eq_add] at e2
    have e3 : ‖pairB ψ δ n x‖ ≤ ‖modB ψ n ((x - X : ℝ) : ℂ)‖ + ‖modB ψ n ((x + X : ℝ) : ℂ)‖ := by
      rw [pairB]; push_cast; exact norm_add_le _ _
    calc omW γ x * (coA δ γ n * ‖pairB ψ δ n x‖) ≤ omW γ x * (coA δ γ n *
          (‖modB ψ n ((x - X : ℝ) : ℂ)‖ + ‖modB ψ n ((x + X : ℝ) : ℂ)‖)) := by gcongr
      _ = coA δ γ n * (omW γ x * ‖modB ψ n ((x - X : ℝ) : ℂ)‖ +
          omW γ x * ‖modB ψ n ((x + X : ℝ) : ℂ)‖) := by ring
      _ ≤ coA δ γ n * (omW γ X * (2 * Real.exp 1 * B) * (1 + (x - X) ^ 2)⁻¹ +
          omW γ X * (2 * Real.exp 1 * B) * (1 + (x + X) ^ 2)⁻¹) := by gcongr
      _ = G x := by rw [hG, coA, ← hX]; field_simp
  have cm : Continuous fun x : ℝ => (omW γ x : ℂ) * ((coA δ γ n : ℂ) * pairB ψ δ n x) := by
    have := (h.pairB_diff δ n).continuous
    have := omW_continuous hγ
    fun_prop
  have im := iG.mono' cm.aestronglyMeasurable (.of_forall key)
  refine ⟨im, (integral_mono im.norm iG key).trans (le_of_eq ?_)⟩
  rw [hG, integral_const_mul, integral_add i1 i2,
    integral_sub_right_eq_self (fun x : ℝ => (1 + x ^ 2)⁻¹) X,
    integral_add_right_eq_self (fun x : ℝ => (1 + x ^ 2)⁻¹) X, integral_univ_inv_one_add_sq]
  ring

theorem summable_weighted (hγ : 0 ≤ γ) (hγ' : γ ≤ 1) : Summable fun n =>
    ∫ x : ℝ, ‖(omW γ x : ℂ) * ((coA δ γ n : ℂ) * pairB ψ δ n x)‖ :=
  Summable.of_nonneg_of_le (fun _ => integral_nonneg fun _ => norm_nonneg _)
    (fun n => (h.weighted_pair hγ hγ' n).2) (summable_sq.mul_right _)

/-- The function is integrable with the weight. -/
theorem integrable_sparse (hδ : 0 < δ) (hγ : 0 ≤ γ) (hγ' : γ ≤ 1) :
    Integrable fun x : ℝ => (omW γ x : ℂ) * sparseH ψ δ γ x := by
  have e : (fun x : ℝ => (omW γ x : ℂ) * sparseH ψ δ γ x) =
      fun x : ℝ => ∑' n, (omW γ x : ℂ) * ((coA δ γ n : ℂ) * pairB ψ δ n x) := funext fun x => by
    rw [sparseH, tsum_mul_left]
  have hm : Continuous fun x : ℝ => (omW γ x : ℂ) * sparseH ψ δ γ x := by
    have := (h.sparseH_diff hδ γ).continuous
    have := omW_continuous hγ
    fun_prop
  rw [e] at hm ⊢
  refine integrable_tsum_of (fun n => (h.weighted_pair hγ hγ' n).1) (h.summable_weighted hγ hγ')
    (fun x => ?_) hm.aestronglyMeasurable
  exact ((summable_sq.mul_right _).of_nonneg_of_le (fun _ => norm_nonneg _) fun n =>
    h.term_le hδ γ n x).mul_left ‖(omW γ x : ℂ)‖ |>.congr fun n => (norm_mul _ _).symm

theorem integrable_psi (ξ : ℝ) : Integrable fun x : ℝ => ψ x * cexp (-I * ξ * x) := by
  have c := h.diff.continuous
  refine (integrable_inv_one_add_sq.const_mul B).mono'
    (Continuous.aestronglyMeasurable (by fun_prop)) (.of_forall fun x => ?_)
  rw [norm_mul, Complex.norm_exp, show (-I * ξ * x : ℂ).re = 0 by simp, Real.exp_zero, mul_one]
  have h1 := h.bound x
  simp only [ofReal_im, abs_zero, zero_div, Real.exp_zero, mul_one, norm_real, Real.norm_eq_abs] at h1
  exact h1.trans (mul_le_mul_of_nonneg_left (h.inv_four_le x) h.nonneg)

/-- The Fourier transform of a modulated block. -/
theorem modB_ft {M : ℕ} (hM : 1 ≤ M) (n : ℕ) :
    ∫ t : ℝ, modB ψ n t * cexp (-I * M * t) = if n = M then blT ψ 0 / 2 else 0 := by
  have M1 : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have z : ∀ ξ : ℝ, 1 ≤ |ξ| → blT ψ ξ = 0 := fun ξ hξ => block_ft_zero h.diff h.nonneg h.bound hξ
  have e : ∀ t : ℝ, modB ψ n t * cexp (-I * M * t) = ψ t * cexp (-I * (M : ℝ) * t) +
      (1 / 2 * (ψ t * cexp (-I * ((M : ℝ) - n : ℝ) * t)) +
        1 / 2 * (ψ t * cexp (-I * ((M : ℝ) + n : ℝ) * t))) := fun t => by
    rw [modB, Complex.cos]
    push_cast
    rw [show -I * ((M : ℂ) - n) * t = -I * M * t + t * n * I by ring,
      show -I * ((M : ℂ) + n) * t = -I * M * t + -(t * n) * I by ring, Complex.exp_add,
      Complex.exp_add]
    ring
  simp only [e]
  have i := h.integrable_psi
  have i3 : Integrable fun t : ℝ => 1 / 2 * (ψ t * cexp (-I * ((M : ℝ) - n : ℝ) * t)) +
      1 / 2 * (ψ t * cexp (-I * ((M : ℝ) + n : ℝ) * t)) :=
    ((i _).const_mul _).add ((i _).const_mul _)
  rw [integral_add (i _) i3,
    integral_add ((i _).const_mul _) ((i _).const_mul _), integral_const_mul, integral_const_mul]
  change blT ψ M + (1 / 2 * blT ψ (M - n) + 1 / 2 * blT ψ (M + n)) = _
  rw [z M (by rwa [Nat.abs_cast]), z (M + n) (by
    rw [abs_of_nonneg (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) n])]
  split_ifs with hn
  · rw [hn, sub_self]; ring
  · rw [z (M - n)]
    · ring
    · have : (1 : ℤ) ≤ |(M : ℤ) - n| := Int.one_le_abs (by omega)
      exact_mod_cast this

theorem exp_cen (M n : ℕ) : cexp (-I * M * cenX δ n) = 1 := by
  have _ := h
  rw [Complex.exp_eq_one_iff]
  refine ⟨-(M * ⌈Real.exp ((n : ℝ) ^ (1 + δ))⌉₊ : ℕ), ?_⟩
  rw [cenX]; push_cast; ring

/-- The Fourier transform of a pair of blocks. -/
theorem pairB_ft {M : ℕ} (hM : 1 ≤ M) (n : ℕ) :
    ∫ x : ℝ, pairB ψ δ n x * cexp (-I * M * x) = if n = M then blT ψ 0 else 0 := by
  set X := cenX δ n with hX
  have e0 : cexp (-I * M * X) = 1 := h.exp_cen M n
  have im : Integrable fun t : ℝ => modB ψ n t * cexp (-I * M * t) := by
    have c := (h.modB_diff n).continuous
    refine (integrable_inv_one_add_sq.const_mul (2 * B)).mono'
      (Continuous.aestronglyMeasurable (by fun_prop)) (.of_forall fun x => ?_)
    rw [norm_mul, Complex.norm_exp, show (-I * M * x : ℂ).re = 0 by simp, Real.exp_zero, mul_one]
    exact (h.modB_real_le n x).trans (mul_le_mul_of_nonneg_left (h.inv_four_le x)
      (by linarith [h.nonneg]))
  have e1 : ∀ x : ℝ, modB ψ n (x - X) * cexp (-I * M * x) =
      modB ψ n ((x - X : ℝ) : ℂ) * cexp (-I * M * (x - X : ℝ)) := fun x => by
    push_cast
    rw [show -I * M * (x : ℂ) = -I * M * (x - X) + -I * M * X by ring, Complex.exp_add, e0, mul_one]
  have e2 : ∀ x : ℝ, modB ψ n (x + X) * cexp (-I * M * x) =
      modB ψ n ((x + X : ℝ) : ℂ) * cexp (-I * M * (x + X : ℝ)) := fun x => by
    push_cast
    rw [show -I * M * ((x : ℂ) + X) = -I * M * x + -I * M * X by ring, Complex.exp_add, e0, mul_one]
  simp only [pairB, ← hX, add_mul, e1, e2]
  rw [integral_add (im.comp_sub_right X) (im.comp_add_right X),
    integral_sub_right_eq_self (fun t : ℝ => modB ψ n t * cexp (-I * M * t)) X,
    integral_add_right_eq_self (fun t : ℝ => modB ψ n t * cexp (-I * M * t)) X, h.modB_ft hM]
  split_ifs <;> ring

/-- The Fourier transform at the integer points. -/
theorem sparse_ft (hγ : 0 ≤ γ) (hγ' : γ ≤ 1) {M : ℕ} (hM : 1 ≤ M) :
    ∫ x : ℝ, sparseH ψ δ γ x * cexp (-I * M * x) = coA δ γ M * blT ψ 0 := by
  set F : ℕ → ℝ → ℂ := fun n x => (coA δ γ n : ℂ) * pairB ψ δ n x * cexp (-I * M * x) with hF
  have ne : ∀ x : ℝ, ‖cexp (-I * M * x)‖ = 1 := fun x => by
    rw [Complex.norm_exp, show (-I * M * x : ℂ).re = 0 by simp, Real.exp_zero]
  have le : ∀ n x, ‖F n x‖ ≤ ‖(omW γ x : ℂ) * ((coA δ γ n : ℂ) * pairB ψ δ n x)‖ := fun n x => by
    rw [hF]; simp only
    rw [norm_mul, ne, mul_one, norm_mul (omW γ x : ℂ), norm_real]
    exact le_mul_of_one_le_left (norm_nonneg _) ((one_le_omW γ x).trans (le_abs_self _))
  have iF : ∀ n, Integrable (F n) := fun n => by
    have c := (h.pairB_diff δ n).continuous
    exact (h.weighted_pair (δ := δ) hγ hγ' n).1.norm.mono'
      (Continuous.aestronglyMeasurable (by simp only [hF]; fun_prop)) (.of_forall (le n))
  have hs := hasSum_integral_of_summable_integral_norm iF
    (Summable.of_nonneg_of_le (fun _ => integral_nonneg fun _ => norm_nonneg _)
      (fun n => integral_mono (iF n).norm (h.weighted_pair (δ := δ) hγ hγ' n).1.norm (le n))
      (h.summable_weighted hγ hγ'))
  have e1 : ∀ x : ℝ, ∑' n, F n x = sparseH ψ δ γ x * cexp (-I * M * x) := fun x => by
    rw [sparseH, ← tsum_mul_right]
  have e2 : ∀ n, ∫ x, F n x = if n = M then (coA δ γ M : ℂ) * blT ψ 0 else 0 := fun n => by
    simp only [hF, mul_assoc]
    rw [integral_const_mul]
    have := h.pairB_ft (δ := δ) hM n
    simp only [mul_assoc] at this
    rw [this]
    split_ifs with h1
    · rw [h1]
    · rw [mul_zero]
  simp only [e1, e2] at hs
  rw [← hs.tsum_eq, tsum_ite_eq]

theorem blT_zero_pos : 0 < ‖blT ψ 0‖ := by
  have e : blT ψ 0 = ((∫ x : ℝ, (ψ x).re : ℝ) : ℂ) := by
    rw [blT, ← integral_complex_ofReal]
    congr 1
    funext x
    rw [ofReal_zero, mul_zero, zero_mul, Complex.exp_zero, mul_one]
    exact Complex.ext rfl (by simpa using (h.real x).1)
  have hi : Integrable fun x : ℝ => (ψ x).re := by
    have := (h.integrable_psi 0).re
    simpa using this
  rw [e, norm_real, Real.norm_eq_abs]
  refine abs_pos.2 (ne_of_gt ?_)
  have c : Continuous fun x : ℝ => (ψ x).re := continuous_re.comp (h.diff.continuous.comp continuous_ofReal)
  refine integral_pos_of_integrable_nonneg_ne_zero (x := 0) c hi (fun x => (h.real x).2) ?_
  simp [h.zero]

end IsBlock

end RapidDecay
