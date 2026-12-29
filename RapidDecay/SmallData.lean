module

public import RapidDecay.OfPotential
public import RapidDecay.ZeroType
public import RapidDecay.Basic
public import Mathlib.Analysis.Fourier.RiemannLebesgueLemma

/-!
# Fast decreasing potentials with finitely many resonances

The converse part of [PartI, Theorem 1.2].
-/

@[expose] public section

noncomputable section

open scoped ComplexConjugate FourierTransform
open MeasureTheory Filter Topology Complex Set

namespace RapidDecay

variable {q : ℝ → ℂ} {V : ℝ → ℝ}

/-- `2ik(a₊(0,k) - 1)` as a Fourier integral. -/
theorem jostA_fourier (hq : EM q) (k : ℂ) : 2 * I * k * (jostA q k 0 - 1) + jostJ q k 0 =
    ∫ y in Ioi (0 : ℝ), cexp (2 * I * k * y) * (q y * jostA q k y) := by
  have hkap : ∀ s : ℝ, 2 * I * k * kap k s = cexp (2 * I * k * s) - 1 := fun s => by
    have hd : ∀ v : ℝ, HasDerivAt (fun v : ℝ => cexp (2 * I * k * v))
        (2 * I * k * cexp (2 * I * k * v)) v := fun v => by
      have h1 : HasDerivAt (fun v : ℝ => 2 * I * k * (v : ℂ)) (2 * I * k * 1) v :=
        ofRealCLM.hasDerivAt.const_mul (2 * I * k)
      simpa [mul_comm] using h1.cexp
    have := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := s) (fun v _ => hd v)
      (Continuous.intervalIntegrable (by fun_prop) _ _)
    rw [intervalIntegral.integral_const_mul] at this
    rw [kap, this]; simp
  have hEM := em_jostA hq k
  have hi : Integrable fun y : ℝ => kap k y * (q y * jostA q k y) := by
    simpa only [mul_comm] using
      (hEM.mul_bdd (continuous_kap k).aestronglyMeasurable (C := 1) (by
        simpa using norm_kap_le k)).integrable
  rw [show jostA q k 0 - 1 = volt q k (jostA q k) 0 by rw [jostA_eq hq k 0]; ring, volt,
    ← integral_const_mul, jostJ, tail, ← integral_add]
  · congr 1; ext y
    rw [sub_zero, ← mul_assoc (2 * I * k), hkap]; ring
  · simp only [sub_zero]; exact (hi.const_mul (2 * I * k)).integrableOn
  · exact hEM.integrable.integrableOn

/-- Riemann–Lebesgue for the leading term. -/
theorem jostA_fourier_tendsto (hq : EM q) {s : ℝ} (hs : s ≠ 0) :
    Tendsto (fun u : ℝ => 2 * I * (s * u : ℝ) * (jostA q ((s * u : ℝ) : ℂ) 0 - 1) +
      jostJ q ((s * u : ℝ) : ℂ) 0) atTop (𝓝 0) := by
  set f : ℝ → ℂ := (Ioi (0 : ℝ)).indicator q
  have h1 := (Real.tendsto_integral_exp_smul_cocompact f).comp
    ((show Tendsto (fun u : ℝ => -(s / Real.pi) * u) atTop (cocompact ℝ) from by
      rw [← Metric.cobounded_eq_cocompact, ← tendsto_norm_atTop_iff_cobounded]
      have : 0 < |-(s / Real.pi)| := abs_pos.2 (by
        rw [neg_ne_zero]; exact div_ne_zero hs Real.pi_ne_zero)
      simp only [Real.norm_eq_abs, abs_mul]
      exact tendsto_abs_atTop_atTop.const_mul_atTop this))
  have e1 : ∀ u : ℝ, ∫ v : ℝ, 𝐞 (-(v * (-(s / Real.pi) * u))) • f v =
      ∫ y in Ioi (0 : ℝ), cexp (2 * I * (s * u : ℝ) * y) * q y := fun u => by
    rw [← integral_indicator measurableSet_Ioi]
    congr 1; ext v
    by_cases hv : v ∈ Ioi (0 : ℝ)
    · simp only [f, indicator_of_mem hv, Circle.smul_def, Real.fourierChar_apply, smul_eq_mul]
      congr 2; push_cast
      have : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
      field_simp
    · simp [f, indicator_of_notMem hv]
  -- the remainder
  set L := ∫ y, ‖q y‖
  have hL : 0 ≤ L := integral_nonneg fun _ => norm_nonneg _
  have h2 : ∀ᶠ u : ℝ in atTop, ‖(2 * I * (s * u : ℝ) * (jostA q ((s * u : ℝ) : ℂ) 0 - 1) +
      jostJ q ((s * u : ℝ) : ℂ) 0) - ∫ y in Ioi (0 : ℝ), cexp (2 * I * (s * u : ℝ) * y) * q y‖ ≤
      L * (L * Real.exp L) / |s| * u⁻¹ := by
    filter_upwards [eventually_ge_atTop (|s|⁻¹), eventually_gt_atTop 0] with u hu hu0
    have hs0 : 0 < |s| := abs_pos.2 hs
    have hsu : ‖((s * u : ℝ) : ℂ)‖ = |s| * u := by
      rw [norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos hu0]
    have h1 : 1 ≤ ‖((s * u : ℝ) : ℂ)‖ := by
      rw [hsu]
      calc 1 = |s| * |s|⁻¹ := (mul_inv_cancel₀ hs0.ne').symm
        _ ≤ _ := by gcongr
    have hsig : sig ((s * u : ℝ) : ℂ) = 0 := sig_eq_zero (by simp)
    have hex : ∀ y : ℝ, ‖cexp (2 * I * (s * u : ℝ) * y)‖ = 1 := fun y => by
      rw [Complex.norm_exp, Real.exp_eq_one_iff]; simp
    have hA := (em_jostA hq ((s * u : ℝ) : ℂ)).integrable
    have hbd : ∀ g : ℝ → ℂ, Integrable g →
        Integrable fun y : ℝ => cexp (2 * I * (s * u : ℝ) * y) * g y := fun g hg =>
      hg.bdd_mul (c := 1) (Continuous.aestronglyMeasurable (by fun_prop))
        (Eventually.of_forall fun y => (hex y).le)
    rw [jostA_fourier hq, ← integral_sub (hbd _ hA).integrableOn (hbd _ hq.integrable).integrableOn]
    have h3 : ∀ y : ℝ, y ∈ Ioi (0 : ℝ) →
        ‖cexp (2 * I * (s * u : ℝ) * y) * (q y * jostA q ((s * u : ℝ) : ℂ) y) -
          cexp (2 * I * (s * u : ℝ) * y) * q y‖ ≤ ‖q y‖ * ((|s| * u)⁻¹ * (L * Real.exp L)) := by
      intro y _
      have h4 := norm_jostA_sub_one_le_sig hq h1 y
      rw [hsig, hsu, neg_zero, zero_mul, Real.exp_zero, one_mul] at h4
      have h5 := wtail_zero_le hq y
      rw [show cexp (2 * I * (s * u : ℝ) * y) * (q y * jostA q ((s * u : ℝ) : ℂ) y) -
        cexp (2 * I * (s * u : ℝ) * y) * q y = cexp (2 * I * (s * u : ℝ) * y) *
          (q y * (jostA q ((s * u : ℝ) : ℂ) y - 1)) by ring, norm_mul, hex, one_mul, norm_mul]
      gcongr
      exact h4.trans (by gcongr)
    refine (norm_integral_le_of_norm_le (hq.integrable.norm.mul_const _).integrableOn
      ((ae_restrict_mem measurableSet_Ioi).mono h3)).trans ?_
    rw [integral_mul_const]
    calc _ ≤ L * ((|s| * u)⁻¹ * (L * Real.exp L)) := by
          gcongr
          exact setIntegral_le_integral hq.integrable.norm (Eventually.of_forall fun _ => norm_nonneg _)
      _ = _ := by rw [mul_inv]; field_simp
  have h3 := squeeze_zero_norm' h2 (by
    simpa using tendsto_inv_atTop_zero.const_mul (L * (L * Real.exp L) / |s|))
  have h4 := h3.add h1
  rw [add_zero] at h4
  refine h4.congr fun u => ?_
  simp only [Function.comp_apply]
  rw [e1]; ring

/-- `b(u) → 0` as `u → ∞`. -/
theorem bJ_tendsto (hq : EM q) : Tendsto (fun u : ℝ => bJ q u) atTop (𝓝 0) := by
  have h1 := jostA_fourier_tendsto hq (s := -1) (by norm_num)
  have h2 := jostA_fourier_tendsto (em_refl hq) (s := 1) one_ne_zero
  have key : ∀ (q : ℝ → ℂ) (_ : EM q) (s : ℝ) (_ : |s| = 1),
      Tendsto (fun u : ℝ => jostA q ((s * u : ℝ) : ℂ) 0 - 1) atTop (𝓝 0) ∧
      ∃ C : ℝ, ∀ᶠ u : ℝ in atTop, ‖jostJ q ((s * u : ℝ) : ℂ) 0‖ ≤ C := by
    intro q hq s hs
    have hn : ∀ᶠ u : ℝ in atTop, ‖((s * u : ℝ) : ℂ)‖ = u ∧ 1 ≤ ‖((s * u : ℝ) : ℂ)‖ := by
      filter_upwards [eventually_ge_atTop 1] with u hu
      have : ‖((s * u : ℝ) : ℂ)‖ = u := by
        rw [norm_real, Real.norm_eq_abs, abs_mul, hs, one_mul, abs_of_pos (by linarith)]
      exact ⟨this, by rw [this]; exact hu⟩
    constructor
    · refine squeeze_zero_norm' (a := fun u : ℝ => u⁻¹ * (Real.exp (-(0 : ℝ) * 0) *
        wtail q 0 0 * Real.exp (∫ y, ‖q y‖))) ?_ (by
        simpa using (tendsto_inv_atTop_zero (𝕜 := ℝ)).mul_const
          (Real.exp (-(0 : ℝ) * 0) * wtail q 0 0 * Real.exp (∫ y, ‖q y‖)))
      filter_upwards [hn] with u hu
      have := norm_jostA_sub_one_le_sig hq hu.2 0
      rwa [sig_eq_zero (by simp), hu.1] at this
    · refine ⟨(∫ y, ‖q y‖) * (1 + Real.exp (-(0 : ℝ) * 0) * wtail q 0 0 *
        Real.exp (∫ y, ‖q y‖)), hn.mono fun u hu => ?_⟩
      have := norm_jostJ_le_sig hq hu.2 0
      rwa [sig_eq_zero (by simp)] at this
  obtain ⟨a1, C1, j1⟩ := key q hq (-1) (by simp)
  obtain ⟨a2, C2, j2⟩ := key (refl q) (em_refl hq) 1 (by simp)
  have z1 : Tendsto (fun u : ℝ => (jostA (refl q) ((1 * u : ℝ) : ℂ) 0 - 1) *
      jostJ q ((-1 * u : ℝ) : ℂ) 0) atTop (𝓝 0) :=
    a2.zero_mul_isBoundedUnder_le (isBoundedUnder_of_eventually_le j1)
  have z2 : Tendsto (fun u : ℝ => (jostA q ((-1 * u : ℝ) : ℂ) 0 - 1) *
      jostJ (refl q) ((1 * u : ℝ) : ℂ) 0) atTop (𝓝 0) :=
    a1.zero_mul_isBoundedUnder_le (isBoundedUnder_of_eventually_le j2)
  have h3 := ((h1.neg.sub h2).sub z1).sub z2
  simp only [neg_zero, sub_zero] at h3
  refine h3.congr fun u => ?_
  rw [bJ_eq']
  have e1 : ((-1 * u : ℝ) : ℂ) = -(u : ℂ) := by push_cast; ring
  have e2 : ((1 * u : ℝ) : ℂ) = (u : ℂ) := by push_cast; ring
  rw [e1, e2]; ring

/-- If `w = 2ik + c`, then the potential vanishes. -/
theorem eq_zero_of_linear (hV : EM V) {c : ℂ} (h : ∀ k, wJ (cpx V) k = 2 * I * k + c) :
    ∀ᵐ x : ℝ, V x = 0 := by
  have hq : EM (cpx V) := hV.ofReal
  have hb : ∀ k, bJ (cpx V) k * bJ (cpx V) (-k) = c ^ 2 := fun k => by
    have := wJ_unit hq k
    rw [h, h] at this
    linear_combination -this - 4 * k ^ 2 * I_sq
  have hn : ∀ u : ℝ, ‖bJ (cpx V) u‖ ^ 2 = ‖c‖ ^ 2 := fun u => by
    have h1 := hb u
    have h2 := bJ_conj V u
    rw [conj_ofReal] at h2
    rw [h2, mul_conj, normSq_eq_norm_sq] at h1
    have := congrArg norm h1
    rwa [norm_real, Real.norm_of_nonneg (by positivity), norm_pow] at this
  have hc : ‖c‖ ^ 2 = 0 := by
    have h1 := ((bJ_tendsto hq).norm.pow 2)
    simp only [hn, norm_zero] at h1
    simpa using tendsto_nhds_unique tendsto_const_nhds h1
  have hc0 : c = 0 := by simpa using hc
  have hbz : ∀ u : ℝ, bJ (cpx V) u = 0 := fun u => by
    have := hn u; rw [hc] at this; simpa using this
  have hb0 : bJ (cpx V) = bJ (cpx 0) := by
    have h1 : AnalyticOnNhd ℂ (bJ (cpx V)) univ :=
      (differentiable_bJ hq).differentiableOn.analyticOnNhd isOpen_univ
    have h2 : bJ (cpx V) = 0 := by
      refine h1.eq_of_frequently_eq (g := 0) (fun _ _ => analyticAt_const) (z₀ := 0) ?_
      have ht : Tendsto (fun n : ℕ => (((1 / ((n : ℝ) + 1) : ℝ)) : ℂ)) atTop (𝓝[≠] 0) := by
        refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun n => ?_⟩
        · have := (continuous_ofReal.tendsto 0).comp (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
          simpa [Function.comp_def] using this
        · simp only [mem_compl_iff, mem_singleton_iff, ofReal_eq_zero]
          positivity
      exact ht.frequently (Frequently.of_forall fun n => hbz _)
    rw [h2]
    rw [bJ_cpx_zero]
  have hw0 : wJ (cpx V) = wJ (cpx 0) := by
    have hz : EM (0 : ℝ → ℝ) := superexpDecreasing_zero.em
    rw [← jostFunction_eq hz, jostFunction_zero]
    funext k; rw [h, hc0, add_zero]
  simpa using ae_eq_of_data hV superexpDecreasing_zero.em hw0 hb0

end RapidDecay
