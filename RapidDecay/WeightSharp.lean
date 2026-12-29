module

public import RapidDecay.SparseNot
public import RapidDecay.EvenU
public import RapidDecay.LogPotUnique
public import RapidDecay.FullDeriv
public import RapidDecay.DirectL2

/-!
# Sharpness of the weight in Theorem 1.6
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Complex Set Topology
open scoped ComplexConjugate

namespace RapidDecay

variable {δ γ : ℝ} {S : ℂ → ℕ} {q m : ℕ} {Q : Polynomial ℝ}

/-- Integrability of the logarithmic potential with a weight. -/
theorem integrable_logPot_of (hG : GenSum 2 q S) (hS : ∀ z, S z ≠ 0 → z.im ≠ 0) (hm : m ≤ 1)
    (hl : ∀ x : ℝ, 4 * x ^ 2 ≤ ‖calU S q m Q x‖) {W : ℝ → ℝ} (cW : Continuous W) (W0 : ∀ x, 0 ≤ W x)
    (hi : Integrable fun x : ℝ => W x * ‖calU S q m Q x - 4 * (x : ℂ) ^ 2‖) :
    (∀ x : ℝ, 0 < x → 0 ≤ logPot S q m Q x) ∧
      IntegrableOn (fun x => x ^ 2 * W x * logPot S q m Q x) (Ioi 1) := by
  have e : ∀ x : ℝ, 0 < x → logPot S q m Q x = Real.log (‖calU S q m Q x‖ / (4 * x ^ 2)) :=
      fun x hx => by
    rw [← exp_logPot hG hS hm Q hx, mul_div_cancel_left₀ _ (by positivity), Real.log_exp]
  have nn : ∀ x : ℝ, 0 < x → 0 ≤ logPot S q m Q x := fun x hx => by
    rw [e x hx]
    exact Real.log_nonneg ((one_le_div (by positivity)).2 (hl x))
  refine ⟨nn, ?_⟩
  have cU : Continuous fun x : ℝ => ‖calU S q m Q x‖ :=
    ((differentiable_calU hG m Q).continuous.comp continuous_ofReal).norm
  have cont : ContinuousOn (fun x => x ^ 2 * W x * Real.log (‖calU S q m Q x‖ / (4 * x ^ 2)))
      (Ioi 1) := by
    refine ((continuous_pow 2).mul cW).continuousOn.mul (ContinuousOn.log
      (cU.continuousOn.div (by fun_prop) fun x hx => ?_) fun x hx => ?_)
    · have : (0 : ℝ) < x := zero_lt_one.trans hx
      positivity
    · have x0 : (0 : ℝ) < x := zero_lt_one.trans hx
      have : 0 < ‖calU S q m Q x‖ := lt_of_lt_of_le (by positivity) (hl x)
      positivity
  have me : AEStronglyMeasurable (fun x => x ^ 2 * W x * logPot S q m Q x)
      (volume.restrict (Ioi 1)) := by
    refine (cont.aestronglyMeasurable measurableSet_Ioi).congr ?_
    filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with x hx
    rw [e x (zero_lt_one.trans hx)]
  refine hi.integrableOn.mono' me ?_
  filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with x hx
  have x0 : (0 : ℝ) < x := zero_lt_one.trans hx
  have w0 := W0 x
  have h1 := nn x x0
  have pU : 0 < ‖calU S q m Q x‖ := lt_of_lt_of_le (by positivity) (hl x)
  rw [Real.norm_of_nonneg (by positivity)]
  have h2 : logPot S q m Q x ≤ ‖calU S q m Q x‖ / (4 * x ^ 2) - 1 := by
    rw [e x x0]; exact Real.log_le_sub_one_of_pos (by positivity)
  have h3 : ‖calU S q m Q x‖ ≤ ‖calU S q m Q x - 4 * (x : ℂ) ^ 2‖ + 4 * x ^ 2 := by
    have n4 : ‖(4 * (x : ℂ) ^ 2)‖ = 4 * x ^ 2 := by
      rw [norm_mul, norm_pow, norm_real, Real.norm_of_nonneg x0.le, norm_ofNat]
    rw [← n4]
    calc _ = ‖calU S q m Q x - 4 * (x : ℂ) ^ 2 + 4 * (x : ℂ) ^ 2‖ := by congr 1; ring
      _ ≤ _ := norm_add_le _ _
  have h4 : x ^ 2 * logPot S q m Q x ≤ ‖calU S q m Q x - 4 * (x : ℂ) ^ 2‖ := by
    calc _ ≤ x ^ 2 * (‖calU S q m Q x‖ / (4 * x ^ 2) - 1) :=
          mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = (‖calU S q m Q x‖ - 4 * x ^ 2) / 4 := by field_simp
      _ ≤ _ := by linarith [norm_nonneg (calU S q m Q x - 4 * (x : ℂ) ^ 2)]
  calc _ = W x * (x ^ 2 * logPot S q m Q x) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left h4 w0

/-- **Theorem 1.6**, sharpness of the weight. -/
theorem weight_sharp' (hδ : 0 < δ) (hγ : 0 ≤ γ) (hγ' : γ < 1) :
    ∃ S : ℂ → ℕ, InLowerHalfPlane S ∧ IsSymmetric S ∧ RectGrowth S (rho δ) ∧
      (∃ m Q, Admissible S ⌊rho δ / 2⌋₊ m Q
        fun x => x ^ 2 * Real.exp (Real.log (2 + x) ^ γ)) ∧
      ¬ ∃ V : ℝ → ℝ, DecayClass δ V ∧ res V = S := by
  obtain ⟨ψ, B, h⟩ := exists_isBlock
  have hσ := one_lt_rho hδ
  set H := sparseH ψ δ γ with hH
  have dH : Differentiable ℂ H := h.sparseH_diff hδ γ
  obtain ⟨C, C0, hC⟩ := h.sparseH_le hδ γ
  set U : ℂ → ℂ := fun k => 4 * k ^ 2 + H k with hU
  have dU : Differentiable ℂ U := by simp only [hU]; fun_prop
  have eU : ∀ k, U (-k) = U k := fun k => by simp only [hU, neg_sq, hH, h.sparseH_neg]
  have sU : ∀ k, U (-conj k) = conj (U k) := fun k => by
    rw [eU]; simp only [hU, hH, h.sparseH_conj, map_add, map_mul, map_pow, map_ofNat]
  have rU : ∀ x : ℝ, U x = ((4 * x ^ 2 + (H x).re : ℝ) : ℂ) ∧ 0 ≤ (H x).re := fun x => by
    obtain ⟨h1, h2⟩ := h.sparseH_nonneg (δ := δ) γ x
    refine ⟨?_, h2⟩
    simp only [hU]
    push_cast
    congr 1
    exact Complex.ext rfl (by simpa using h1)
  have nU : ∀ x : ℝ, ‖U x‖ = 4 * x ^ 2 + (H x).re := fun x => by
    rw [(rU x).1, norm_real, Real.norm_of_nonneg (add_nonneg (by positivity) (rU x).2)]
  have hl : ∀ x : ℝ, 4 * x ^ 2 ≤ ‖U x‖ := fun x => by rw [nU]; linarith [(rU x).2]
  have hb : ∀ k : ℂ, ‖U k‖ ≤ (1 + |k.re|) ^ 2 *
      Real.exp ((C + 6) * (1 + |k.im|) ^ rho δ) := fun k => by
    have x0 := abs_nonneg k.re
    have y0 := abs_nonneg k.im
    set X := (1 + |k.im|) ^ rho δ
    have h1 : 1 + |k.im| ≤ X := Real.self_le_rpow_of_one_le (by linarith) hσ.le
    have h2 : (1 + |k.im|) ^ 2 ≤ Real.exp (2 * X) := by
      rw [show 2 * X = ((2 : ℕ) : ℝ) * X by norm_num, Real.exp_natCast_mul]
      exact pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp X]) 2
    have h3 : ‖4 * k ^ 2‖ ≤ 4 * ((1 + |k.re|) ^ 2 * (1 + |k.im|) ^ 2) := by
      rw [norm_mul, norm_pow, norm_ofNat, ← mul_pow]
      refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) ?_ 2) (by norm_num)
      refine (norm_le_abs_re_add_abs_im k).trans ?_
      nlinarith
    have h4 : 1 + |k.re| ≤ (1 + |k.re|) ^ 2 := by nlinarith
    have h5 : 4 + C ≤ Real.exp ((C + 4) * X) := by
      refine le_trans ?_ (Real.add_one_le_exp _); nlinarith
    calc ‖U k‖ ≤ ‖4 * k ^ 2‖ + ‖H k‖ := norm_add_le _ _
      _ ≤ 4 * ((1 + |k.re|) ^ 2 * Real.exp (2 * X)) +
          C * (1 + |k.re|) ^ 2 * Real.exp (2 * X) := by
          refine add_le_add (h3.trans (by gcongr)) ((hC k).trans (by gcongr))
      _ = (1 + |k.re|) ^ 2 * ((4 + C) * Real.exp (2 * X)) := by ring
      _ ≤ (1 + |k.re|) ^ 2 * (Real.exp ((C + 4) * X) * Real.exp (2 * X)) := by gcongr
      _ = _ := by rw [← Real.exp_add]; congr 2; ring
  obtain ⟨S, m, Q, S1, S2, R, hm, hQ, e⟩ := exists_zeros_of_even dU eU sU hσ.le
    (by positivity) hb (fun x => by rw [nU]; exact (rU x).1) hl
  have hG := genSum_of_discGrowth hδ R.disc
  have hi : ∀ z, S z ≠ 0 → z.im ≠ 0 := fun z hz => (S1 z hz).ne
  have eH : ∀ k, calU S ⌊rho δ / 2⌋₊ m Q k - 4 * k ^ 2 = H k := fun k => by
    rw [← e]; simp only [hU]; ring
  have iH := (h.integrable_sparse hδ hγ hγ'.le).norm
  have int := integrable_logPot_of hG hi hm (Q := Q) (by rw [← e]; exact hl)
    (omW_continuous hγ) (fun x => zero_le_one.trans (one_le_omW γ x)) (by
      simp only [eH]
      refine iH.congr (.of_forall fun x => ?_)
      simp only
      rw [norm_mul, norm_real, Real.norm_of_nonneg (zero_le_one.trans (one_le_omW γ x))])
  have int1 := integrable_logPot_of hG hi hm (Q := Q) (by rw [← e]; exact hl)
    (W := fun _ => 1) continuous_const (fun _ => zero_le_one) (by
      simp only [eH, one_mul]
      refine iH.mono' (dH.continuous.comp continuous_ofReal).norm.aestronglyMeasurable
        (.of_forall fun x => ?_)
      rw [norm_norm, norm_mul, norm_real]
      exact le_mul_of_one_le_left (norm_nonneg _) ((one_le_omW γ x).trans (le_abs_self _)))
  refine ⟨S, S1, S2, R, ⟨m, Q, hm, hQ, int.1, int.2.congr_fun (fun x hx => ?_) measurableSet_Ioi⟩, ?_⟩
  · have : (0 : ℝ) < x := zero_lt_one.trans hx
    simp only [omW, abs_of_pos this]
  · rintro ⟨V, dV, hr⟩
    have eV := dV.em hδ
    obtain ⟨C', hC', hL⟩ := dV.lineL1 hδ
    obtain ⟨Q', -, h2⟩ := wU_eq_calU eV (by linarith) (dV.expGrowth_wJ hδ)
    have int2 := integrable_logPot_of (Q := Q') (genSum_of_discGrowth hδ (discGrowth_of_decay hδ dV))
      (fun z => res_im_ne_zero eV) (ordZero_le_one eV) (by rw [← h2]; exact four_sq_le_norm_wU eV)
      (W := fun _ => 1) continuous_const (fun _ => zero_le_one) (by
        simp only [one_mul, ← h2]
        have := (hL 0).1.norm
        simpa only [ln_zero] using this)
    simp only [mul_one] at int1 int2
    rw [hr] at int2 h2
    obtain ⟨h3, h4⟩ := logPot_unique' int1.2 int2.2
    refine h.not_lineL1 hδ hγ hγ' hC' ?_
    have h5 : (fun k => wU V k - 4 * k ^ 2) = H := funext fun k => by
      rw [h2, ← h3, ← h4, eH]
    rwa [h5] at hL

end RapidDecay
