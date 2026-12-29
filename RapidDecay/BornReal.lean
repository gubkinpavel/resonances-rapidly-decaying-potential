module

public import RapidDecay.Smooth
public import RapidDecay.Bounds
public import RapidDecay.Plancherel
public import RapidDecay.Defs

/-!
# The second Born approximation on the real line

Formula (9.2) and the last assertion of Lemma 9.2: for `0 ≤ ε ≤ 1` the potential belongs to `H^ε(ℝ)`
if and only if `∫ (1+x²)^ε |2xB(x)|² dx < ∞`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology Complex Set

namespace RapidDecay

variable {q : ℝ → ℂ} {V : ℝ → ℝ} {ε : ℝ}

theorem primB_eq (hq : Integrable q) (s : ℝ) : primB q s = (∫ t, q t) - tail q s := by
  rw [primB, tail, ← intervalIntegral.integral_Iic_add_Ioi (b := s) hq.integrableOn hq.integrableOn,
    add_sub_cancel_right]

theorem isPrim_primB (hq : Integrable q) : IsPrim (primB q) q where
  loc := hq.locallyIntegrable
  eq a b := by
    have := (isPrim_tail hq).eq a b
    rw [intervalIntegral.integral_neg] at this
    rw [primB_eq hq, primB_eq hq]; linear_combination -this

theorem norm_primB_le (hq : Integrable q) (s : ℝ) : ‖primB q s‖ ≤ ∫ t, ‖q t‖ :=
  (norm_integral_le_integral_norm _).trans
    (setIntegral_le_integral hq.norm (Eventually.of_forall fun _ => norm_nonneg _))

theorem norm_tail_le (hq : Integrable q) (s : ℝ) : ‖tail q s‖ ≤ ∫ t, ‖q t‖ :=
  (norm_integral_le_integral_norm _).trans
    (setIntegral_le_integral hq.norm (Eventually.of_forall fun _ => norm_nonneg _))

/-- `G(t) = ∫_{-∞}^t q - ∫_t^∞ q`, the function `-G` in (9.2). -/
def bornG (q : ℝ → ℂ) (t : ℝ) : ℂ := primB q t - tail q t

/-- Integration by parts in the first iteration. -/
theorem osc_sub_one (hq : EM q) {v : ℝ} (hv : 1 ≤ |v|) :
    2 * I * v * ∫ t : ℝ, cexp (2 * I * v * t) * q t * (jostA q v t - 1) =
      (∫ t : ℝ, primB q t * (cexp (2 * I * v * t) * q t * jostA q v t)) -
        ∫ t : ℝ, cexp (2 * I * v * t) * q t * jostJ q v t := by
  obtain ⟨C, hC⟩ := oscA_bdd hq hv
  obtain ⟨M, hM, hb⟩ := jost_real_bdd hq
  have hi := hq.integrable
  have ho := integrable_osc hq hi hv
  have cP : Continuous (primB q) := (isPrim_primB hi).continuous
  have cO : Continuous (oscA q v) := (isPrim_oscA hq v).continuous
  have cJ : Continuous (jostJ q v) := (isPrim_jostJ hq v).continuous
  have i1 : Integrable fun t => q t * oscA q v t :=
    hi.mul_bdd (c := C) cO.aestronglyMeasurable (Eventually.of_forall hC)
  have i2 : Integrable fun t : ℝ => primB q t * (cexp (2 * I * v * t) * q t * jostA q v t) :=
    ho.bdd_mul (c := ∫ t, ‖q t‖) cP.aestronglyMeasurable (Eventually.of_forall (norm_primB_le hi))
  have i0 : Integrable fun t : ℝ => cexp (2 * I * v * t) * q t :=
    hi.bdd_mul (c := 1) (by fun_prop) (Eventually.of_forall fun t => (norm_exp2 v t).le)
  have i3 : Integrable fun t : ℝ => cexp (2 * I * v * t) * q t * jostJ q v t :=
    i0.mul_bdd (c := M) cJ.aestronglyMeasurable (Eventually.of_forall fun t => (hb v hv t).2)
  have h1 := ((isPrim_primB hi).mul (isPrim_oscA hq v)).integral_eq (i1.add i2) (m := 0) (n := 0)
    (tendsto_mul_bdd (tendsto_primB q) hC)
    ((tendsto_mul_bdd (tendsto_oscA hq v) (norm_primB_le hi)).congr fun t => mul_comm _ _)
  rw [integral_add i1 i2, sub_zero] at h1
  have h2 : 2 * I * v * ∫ t : ℝ, cexp (2 * I * v * t) * q t * (jostA q v t - 1) =
      -(∫ t, q t * oscA q v t) - ∫ t : ℝ, cexp (2 * I * v * t) * q t * jostJ q v t := by
    rw [← integral_const_mul, ← integral_neg]
    refine Eq.trans ?_ (integral_sub (f := fun t => -(q t * oscA q v t)) i1.neg i3)
    refine integral_congr_ae (Eventually.of_forall fun t => ?_)
    simp only [oscA]; ring
  rw [h2]; linear_combination -h1

theorem ft2_eq' (f : ℝ → ℂ) (v : ℝ) : ft2 f v = ∫ t : ℝ, cexp (2 * I * v * t) * f t := by
  rw [ft2]
  refine integral_congr_ae (Eventually.of_forall fun t => ?_)
  beta_reduce
  rw [mul_comm]; congr 2; ring

/-- (9.2). -/
theorem born_second (hq : EM q) : ∃ C : ℝ, 0 ≤ C ∧ ∀ v : ℝ, 1 ≤ |v| →
    ‖2 * I * v * (bJ q (-v : ℝ) + ft2 q v) + ft2 (fun t => q t * bornG q t) v‖ ≤ C / |v| := by
  have hi := hq.integrable
  set N := ∫ t, ‖q t‖
  have hN : 0 ≤ N := integral_nonneg fun _ => norm_nonneg _
  set K := N * Real.exp N
  have hK : 0 ≤ K := by positivity
  refine ⟨2 * (N * K * N), by positivity, fun v hv => ?_⟩
  have hv0 : 0 < |v| := by linarith
  have hvn : 1 ≤ ‖(v : ℂ)‖ := by rwa [norm_real, Real.norm_eq_abs]
  have hA : ∀ t : ℝ, ‖jostA q v t - 1‖ ≤ K / |v| := fun t => by
    refine (norm_jostA_sub_one_le_sig hq hvn t).trans ?_
    have hs : sig (v : ℂ) = 0 := by simp [sig]
    rw [hs, neg_zero, zero_mul, Real.exp_zero, one_mul, norm_real, Real.norm_eq_abs, inv_mul_eq_div]
    gcongr
    exact mul_le_mul_of_nonneg_right (wtail_zero_le hq t) (Real.exp_pos _).le
  have hJ : ∀ t : ℝ, ‖jostJ q v t - tail q t‖ ≤ N * (K / |v|) := fun t => by
    rw [jostJ, tail, tail, ← integral_sub (em_jostA hq v).integrable.integrableOn hi.integrableOn]
    refine (norm_integral_le_of_norm_le (g := fun y => ‖q y‖ * (K / |v|))
      (hi.norm.mul_const _).integrableOn (Eventually.of_forall fun y => ?_)).trans ?_
    · rw [show q y * jostA q v y - q y = q y * (jostA q v y - 1) by ring, norm_mul]
      gcongr; exact hA y
    · rw [integral_mul_const]
      gcongr
      exact setIntegral_le_integral hi.norm (Eventually.of_forall fun _ => norm_nonneg _)
  obtain ⟨M, hM, hb⟩ := jost_real_bdd hq
  have ho := integrable_osc hq hi hv
  have cP : Continuous (primB q) := (isPrim_primB hi).continuous
  have cT : Continuous (tail q) := (isPrim_tail hi).continuous
  have cJ : Continuous (jostJ q v) := (isPrim_jostJ hq v).continuous
  have i0 : Integrable fun t : ℝ => cexp (2 * I * v * t) * q t :=
    hi.bdd_mul (c := 1) (by fun_prop) (Eventually.of_forall fun t => (norm_exp2 v t).le)
  have i2 : Integrable fun t : ℝ => primB q t * (cexp (2 * I * v * t) * q t * jostA q v t) :=
    ho.bdd_mul (c := N) cP.aestronglyMeasurable (Eventually.of_forall (norm_primB_le hi))
  have i3 : Integrable fun t : ℝ => cexp (2 * I * v * t) * q t * jostJ q v t :=
    i0.mul_bdd (c := M) cJ.aestronglyMeasurable (Eventually.of_forall fun t => (hb v hv t).2)
  have i4 : Integrable fun t : ℝ => cexp (2 * I * v * t) * (q t * bornG q t) := by
    have : Integrable fun t : ℝ => cexp (2 * I * v * t) * q t * bornG q t :=
      i0.mul_bdd (c := N + N) (cP.sub cT).aestronglyMeasurable (Eventually.of_forall fun t =>
        norm_sub_le_of_le (norm_primB_le hi t) (norm_tail_le hi t))
    simpa only [mul_assoc] using this
  have e1 : 2 * I * v * (bJ q (-v : ℝ) + ft2 q v) + ft2 (fun t => q t * bornG q t) v =
      ∫ t : ℝ, cexp (2 * I * v * t) * q t * (-(primB q t * (jostA q v t - 1)) +
        (jostJ q v t - tail q t)) := by
    have e2 : bJ q (-v : ℝ) + ft2 q v =
        -∫ t : ℝ, cexp (2 * I * v * t) * q t * (jostA q v t - 1) := by
      rw [bJ_eq_osc hq (by rwa [abs_neg]), neg_neg, oscInt, ft2_eq']
      have : ∀ t : ℝ, cexp (2 * I * v * t) * q t * (jostA q v t - 1) =
          cexp (2 * I * v * t) * q t * jostA q v t - cexp (2 * I * v * t) * q t := fun t => by ring
      simp only [this]
      rw [integral_sub ho i0]; ring
    rw [e2, mul_neg, osc_sub_one hq hv, ft2_eq', neg_sub, ← integral_sub i3 i2]
    refine (integral_add (i3.sub i2) i4).symm.trans ?_
    refine integral_congr_ae (Eventually.of_forall fun t => ?_)
    simp only [Pi.sub_apply, bornG]; ring
  rw [e1]
  refine (norm_integral_le_of_norm_le (g := fun t => ‖q t‖ * (2 * (N * (K / |v|))))
    (hi.norm.mul_const _) (Eventually.of_forall fun t => ?_)).trans_eq ?_
  · rw [norm_mul, norm_mul, norm_exp2, one_mul]
    gcongr
    refine (norm_add_le _ _).trans ?_
    rw [norm_neg, norm_mul]
    have := mul_le_mul (norm_primB_le hi t) (hA t) (norm_nonneg _) hN
    linarith [hJ t]
  · rw [integral_mul_const]; simp only [N]; ring

end RapidDecay
