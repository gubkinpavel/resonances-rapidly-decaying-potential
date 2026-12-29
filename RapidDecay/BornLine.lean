module

public import RapidDecay.Growth
public import RapidDecay.Plancherel
public import RapidDecay.Flip
public import RapidDecay.OfPotential

/-!
# The first Born approximation on horizontal lines

`2ikB(k)` differs from the Fourier transform of `V` by a term of order `1/|k|` that is bounded by the
exponential moments. This gives the bounds on the lines in Lemma 9.2.
-/

@[expose] public section

noncomputable section

open scoped ComplexConjugate
open MeasureTheory Filter Topology Complex Set

namespace RapidDecay

variable {q : ℝ → ℂ} {V : ℝ → ℝ} {δ : ℝ}

theorem integrable_exp2_mul (hq : EM q) (k : ℂ) : Integrable fun t : ℝ => cexp (2 * I * k * t) * q t := by
  refine (hq.2 (2 * ‖k‖)).mono' ((by fun_prop : Continuous fun t : ℝ =>
    cexp (2 * I * k * t)).aestronglyMeasurable.mul hq.1) (Eventually.of_forall fun t => ?_)
  rw [norm_mul, norm_cexp_le, mul_comm]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (norm_nonneg _)
  calc -2 * k.im * t ≤ |-2 * k.im * t| := le_abs_self _
    _ = 2 * |k.im| * |t| := by rw [abs_mul, abs_mul]; norm_num
    _ ≤ _ := by gcongr; exact abs_im_le_norm k

theorem half_line_id (hq : EM q) {k : ℂ} (hk : k ≠ 0) :
    2 * I * k * (jostA q k 0 - 1) + jostJ q k 0 =
      ∫ t in Ioi (0 : ℝ), cexp (2 * I * k * t) * (q t * jostA q k t) := by
  have hA := em_jostA hq k
  have h2 : 2 * I * k ≠ 0 := by simp [hk]
  rw [jostA_eq hq k 0, add_sub_cancel_left, volt, ← integral_const_mul, jostJ, tail,
    ← integral_add]
  · refine integral_congr_ae (Eventually.of_forall fun t => ?_)
    simp only [sub_zero, kap_eq hk]
    field_simp
    ring
  · have h1 := ((integrable_exp2_mul hA k).sub hA.integrable).integrableOn (s := Ioi 0)
    refine h1.congr (Eventually.of_forall fun t => ?_)
    simp only [Pi.sub_apply, sub_zero, kap_eq hk]
    field_simp
  · exact hA.integrable.integrableOn

theorem half_line_born (hq : EM q) {k : ℂ} (hk : 1 ≤ ‖k‖) {m : ℝ} (hm : wtail q (sig k) 0 ≤ m) :
    ‖2 * I * k * (jostA q k 0 - 1) + jostJ q k 0 - ∫ t in Ioi (0 : ℝ), cexp (2 * I * k * t) * q t‖ ≤
      ‖k‖⁻¹ * (cst q ^ 2 * m) := by
  have hk0 : k ≠ 0 := norm_pos_iff.1 (by linarith)
  obtain ⟨h1, h2, h3, h4⟩ := cst_bounds q
  have hm0 := (wtail_nonneg q (sig k) 0).trans hm
  rw [half_line_id hq hk0, ← integral_sub (integrable_exp2_mul (em_jostA hq k) k).integrableOn
    (integrable_exp2_mul hq k).integrableOn]
  have hi : IntegrableOn (fun t => ‖k‖⁻¹ * (m * cst q) * ‖q t‖) (Ioi 0) :=
    (hq.integrable.norm.const_mul _).integrableOn
  refine (norm_integral_le_of_norm_le hi
    ((ae_restrict_mem measurableSet_Ioi).mono fun t ht => ?_)).trans ?_
  · have e : cexp (2 * I * k * t) * (q t * jostA q k t) - cexp (2 * I * k * t) * q t =
        cexp (2 * I * k * t) * (jostA q k t - 1) * q t := by ring
    rw [e, norm_mul, norm_mul, norm_cexp_le]
    have ht : 0 < t := ht
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    have h5 : Real.exp (-2 * k.im * t) ≤ Real.exp (sig k * t) :=
      Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (le_max_right _ _) ht.le)
    have h6 : wtail q (sig k) t ≤ m := (wtail_anti hq _ ht.le).trans hm
    calc _ ≤ Real.exp (sig k * t) * (‖k‖⁻¹ * (Real.exp (-sig k * t) * m * cst q)) := by
          refine mul_le_mul h5 ((norm_jostA_sub_one_le_sig hq hk t).trans ?_) (norm_nonneg _)
            (Real.exp_pos _).le
          gcongr
      _ = ‖k‖⁻¹ * (m * cst q) * (Real.exp (sig k * t) * Real.exp (-sig k * t)) := by ring
      _ = _ := by rw [← Real.exp_add, neg_mul, add_neg_cancel, Real.exp_zero, mul_one]
  · rw [integral_const_mul]
    have h7 : ∫ t in Ioi 0, ‖q t‖ ≤ cst q :=
      (setIntegral_le_integral hq.integrable.norm (Eventually.of_forall fun t => norm_nonneg _)).trans h2
    calc _ ≤ ‖k‖⁻¹ * (m * cst q) * cst q := by gcongr
      _ = _ := by ring

/-- The first Born approximation. -/
theorem bJ_born (hq : EM q) {k : ℂ} (hk : 1 ≤ ‖k‖) {m : ℝ} (hm : wtail q (sig (-k)) 0 ≤ m)
    (hm' : wtail (refl q) (sig k) 0 ≤ m) :
    ‖bJ q k + ∫ t : ℝ, cexp (2 * I * (-k) * t) * q t‖ ≤ ‖k‖⁻¹ * (6 * cst q ^ 3 * (1 + m) ^ 2) := by
  have hr := em_refl hq
  have hk' : 1 ≤ ‖-k‖ := by rwa [norm_neg]
  obtain ⟨c1, c2, c3, c4⟩ := cst_bounds q
  have hm0 := (wtail_nonneg q (sig (-k)) 0).trans hm
  have a1 := half_line_born hq hk' hm
  have a2 := half_line_born hr hk hm'
  obtain ⟨b1, b2⟩ := at_zero_bounds hq hk' hm
  obtain ⟨b3, b4⟩ := at_zero_bounds hr hk hm'
  rw [norm_neg] at a1 b1
  rw [cst_refl] at a2 b3 b4
  have e1 : ∫ t : ℝ, cexp (2 * I * (-k) * t) * q t = (∫ t in Ioi (0 : ℝ), cexp (2 * I * k * t) * refl q t) +
      ∫ t in Ioi (0 : ℝ), cexp (2 * I * (-k) * t) * q t := by
    rw [← intervalIntegral.integral_Iic_add_Ioi (b := 0) (integrable_exp2_mul hq (-k)).integrableOn
      (integrable_exp2_mul hq (-k)).integrableOn]
    congr 1
    have := integral_comp_neg_Ioi (0 : ℝ) fun t : ℝ => cexp (2 * I * (-k) * t) * q t
    rw [neg_zero] at this
    rw [← this]
    refine integral_congr_ae (Eventually.of_forall fun t => ?_)
    simp only [refl, ofReal_neg]
    ring_nf
  have e2 : bJ q k + ∫ t : ℝ, cexp (2 * I * (-k) * t) * q t =
      -(2 * I * (-k) * (jostA q (-k) 0 - 1) + jostJ q (-k) 0 -
        ∫ t in Ioi (0 : ℝ), cexp (2 * I * (-k) * t) * q t) -
      (2 * I * k * (jostA (refl q) k 0 - 1) + jostJ (refl q) k 0 -
        ∫ t in Ioi (0 : ℝ), cexp (2 * I * k * t) * refl q t) -
      (jostA (refl q) k 0 - 1) * jostJ q (-k) 0 - (jostA q (-k) 0 - 1) * jostJ (refl q) k 0 := by
    rw [bJ_eq', e1]; ring
  rw [e2]
  have p1 := norm_mul_le_of_le b3 b2
  have p2 := norm_mul_le_of_le b1 b4
  refine (norm_sub_le_of_le (norm_sub_le_of_le (norm_sub_le_of_le ((norm_neg _).trans_le a1) a2) p1)
    p2).trans ?_
  have hki : 0 ≤ ‖k‖⁻¹ := by positivity
  have : cst q ^ 2 * m ≤ cst q ^ 3 * (1 + m) ^ 2 := by
    have h1 : cst q ^ 2 ≤ cst q ^ 3 := pow_le_pow_right₀ c1 (by norm_num)
    have h2 : m ≤ (1 + m) ^ 2 := by nlinarith
    gcongr
  have := mul_le_mul_of_nonneg_left this hki
  nlinarith

end RapidDecay
