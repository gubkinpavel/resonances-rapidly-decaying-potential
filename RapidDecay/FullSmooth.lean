module

public import RapidDecay.FullDeriv
public import RapidDecay.RectCount
public import RapidDecay.SobolevCrit
public import RapidDecay.Vertical
public import RapidDecay.WeightLines

/-!
# Full resonance sets of potentials with some smoothness

The criterion of Theorem 1.6, with eigenvalues and without them.
-/

@[expose] public section

noncomputable section

open scoped ComplexConjugate
open MeasureTheory Filter Topology Complex Set Metric

namespace RapidDecay

variable {S : ℂ → ℕ} {V : ℝ → ℝ} {q m : ℕ} {Q : Polynomial ℝ} {δ C ε : ℝ} {K : Finset ℝ}

theorem RectGrowth.disc (h : RectGrowth S C) : DiscGrowth S C := by
  obtain ⟨c, hc⟩ := h
  refine ⟨c, fun r hr => le_trans ?_ (hc r hr 0)⟩
  have hsub : {z : ℂ | ‖z‖ ≤ r} ⊆ {z | |z.re - 0| ≤ r ∧ |z.im| ≤ r} := fun z hz =>
    ⟨by rw [sub_zero]; exact (abs_re_le_norm z).trans hz, (abs_im_le_norm z).trans hz⟩
  exact _root_.tsum_mono_subtype (fun z => (S z : ENNReal)) hsub

/-- `𝒰(x) - 4x² = 4x²(e^{g(x)} - 1)` for `x > 0`. -/
theorem norm_calU_sub (h : GenSum 2 q S) (hS : ∀ z, S z ≠ 0 → z.im ≠ 0) (hs : IsSymmetric S)
    (hm : m ≤ 1) (hg : ∀ x : ℝ, 0 < x → 0 ≤ logPot S q m Q x) {x : ℝ} (hx : 0 < x) :
    ‖calU S q m Q x - 4 * (x : ℂ) ^ 2‖ = 4 * x ^ 2 * (Real.exp (logPot S q m Q x) - 1) := by
  rw [calU_pos h hS hs m Q x, ← exp_logPot h hS hm Q hx]
  have : ((4 * x ^ 2 * Real.exp (logPot S q m Q x) : ℝ) : ℂ) - 4 * (x : ℂ) ^ 2 =
      ((4 * x ^ 2 * (Real.exp (logPot S q m Q x) - 1) : ℝ) : ℂ) := by push_cast; ring
  rw [this, norm_real, Real.norm_of_nonneg]
  have := Real.one_le_exp (hg x hx)
  exact mul_nonneg (by positivity) (by linarith)

theorem weight_le {x : ℝ} (hx : 1 < x) (hε : 0 ≤ ε) (hε' : ε ≤ 1) :
    (1 + x ^ 2) ^ ε ≤ 2 * x ^ (2 * ε) := by
  have hx0 : 0 < x := by linarith
  calc (1 + x ^ 2) ^ ε ≤ (2 * x ^ 2) ^ ε := by gcongr; nlinarith
    _ = 2 ^ ε * x ^ (2 * ε) := by
        rw [Real.mul_rpow two_pos.le (by positivity), Real.rpow_mul hx0.le, Real.rpow_two]
    _ ≤ _ := by
        gcongr
        simpa using Real.rpow_le_rpow_of_exponent_le one_le_two hε'

/-- Sufficiency: the bounds in the plane, and the weighted bound on the real line. -/
theorem admissible_bounds (hδ : 0 < δ) (hε : 0 ≤ ε) (hε' : ε ≤ 1)
    (hS : ∀ z, S z ≠ 0 → z.im ≠ 0) (hs : IsSymmetric S) (hN : RectGrowth S (rho δ))
    (hA : Admissible S ⌊rho δ / 2⌋₊ m Q fun x => x ^ (2 + 2 * ε)) :
    (Integrable fun x : ℝ => (1 + x ^ 2) ^ ε *
      ‖calU S ⌊rho δ / 2⌋₊ m Q x - 4 * (x : ℂ) ^ 2‖) ∧
    (∃ C : ℝ, 0 ≤ C ∧ ∀ k : ℂ, ‖calU S ⌊rho δ / 2⌋₊ m Q k - 4 * k ^ 2‖ ≤
      (1 + |k.re|) ^ 2 * Real.exp (C * (1 + |k.im|) ^ rho δ)) ∧
    ∃ M : ℝ, 0 ≤ M ∧ ∀ x : ℝ, 1 < x → Real.exp (logPot S ⌊rho δ / 2⌋₊ m Q x) ≤ M := by
  obtain ⟨hm, hQ, hg, hi⟩ := hA
  have hρ := one_le_rho hδ
  have hG := genSum_of_discGrowth hδ hN.disc
  set q := ⌊rho δ / 2⌋₊
  set g := logPot S q m Q
  have hq : 2 * q < ⌊rho δ⌋₊ + 1 := by
    have h1 : (q : ℝ) ≤ rho δ / 2 := Nat.floor_le (by positivity)
    have h2 := Nat.lt_floor_add_one (rho δ)
    have : (2 * q : ℝ) < ⌊rho δ⌋₊ + 1 := by linarith
    exact_mod_cast this
  have hgi : IntegrableOn g (Ioi 1) := by
    have hc : ContinuousOn (fun x : ℝ => x ^ (-(2 + 2 * ε))) (Ioi 1) := fun x hx =>
      (Real.continuousAt_rpow_const x _ (Or.inl (by
        have : (1 : ℝ) < x := hx
        positivity))).continuousWithinAt
    have e : ∀ x ∈ Ioi (1 : ℝ), x ^ (-(2 + 2 * ε)) * (x ^ (2 + 2 * ε) * g x) = g x := fun x hx => by
      have : 0 < x := one_pos.trans hx
      rw [← mul_assoc, ← Real.rpow_add this, neg_add_cancel, Real.rpow_zero, one_mul]
    refine hi.mono' (((hc.aestronglyMeasurable measurableSet_Ioi).mul
      hi.aestronglyMeasurable).congr ((ae_restrict_mem measurableSet_Ioi).mono e)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    have hx0 : 0 < x := one_pos.trans hx
    rw [Real.norm_of_nonneg (hg x hx0)]
    exact le_mul_of_one_le_left (hg x hx0) (Real.one_le_rpow hx.le (by positivity))
  obtain ⟨C, hC, hb⟩ := calU_vertical_bound hG hS hs hq
    (by exact_mod_cast Nat.lt_floor_add_one (rho δ)) hρ hN hQ hm hgi
  have dH : Differentiable ℂ fun k => calU S q m Q k - 4 * k ^ 2 :=
    (differentiable_calU hG m Q).sub (by fun_prop)
  have hexp : ∀ x : ℝ, 1 < x → Real.exp (g x) ≤ Real.exp C := fun x hx1 => by
    have hx0 : 0 < x := by linarith
    have h1 := hb x
    rw [← exp_logPot hG hS hm Q hx0, ofReal_re, ofReal_im, abs_zero, add_zero, Real.one_rpow, mul_one,
      abs_of_pos hx0] at h1
    refine le_of_mul_le_mul_left ?_ (by positivity : 0 < 4 * x ^ 2)
    refine h1.trans (mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le)
    nlinarith
  have hw : Integrable fun x : ℝ => (1 + x ^ 2) ^ ε * ‖calU S q m Q x - 4 * (x : ℂ) ^ 2‖ := by
    have hc : Continuous fun x : ℝ => (1 + x ^ 2) ^ ε * ‖calU S q m Q x - 4 * (x : ℂ) ^ 2‖ :=
      (continuous_weight ε).mul (dH.continuous.comp continuous_ofReal).norm
    refine integrable_of_even_tail hc (fun x => by rw [ofReal_neg, calU_neg, neg_sq, neg_sq]) ?_
    refine (hi.const_mul (8 * Real.exp C)).mono' hc.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    have hx1 : 1 < x := hx
    have hx0 : 0 < x := by linarith
    have h2 := hexp x hx1
    have hg0 := hg x hx0
    have h3 : Real.exp (g x) - 1 ≤ g x * Real.exp C := by
      have h4 := Real.add_one_le_exp (-g x)
      have h5 : Real.exp (g x) * Real.exp (-g x) = 1 := by rw [← Real.exp_add]; simp
      have h6 : Real.exp (g x) - 1 ≤ g x * Real.exp (g x) := by
        nlinarith [Real.exp_pos (g x)]
      exact h6.trans (mul_le_mul_of_nonneg_left h2 hg0)
    rw [Real.norm_of_nonneg (by positivity), norm_calU_sub hG hS hs hm hg hx0]
    calc _ ≤ (2 * x ^ (2 * ε)) * (4 * x ^ 2 * (g x * Real.exp C)) :=
          mul_le_mul (weight_le hx1 hε hε') (mul_le_mul_of_nonneg_left h3 (by positivity))
            (mul_nonneg (by positivity) (by linarith [Real.one_le_exp hg0])) (by positivity)
      _ = 8 * Real.exp C * (x ^ (2 + 2 * ε) * g x) := by
          rw [Real.rpow_add hx0, Real.rpow_two]; ring
  refine ⟨hw, ⟨4 + (C + 4), by positivity, fun k => ?_⟩, Real.exp C, (Real.exp_pos C).le, hexp⟩
  -- the bound in the plane
  set X := (1 + |k.im|) ^ rho δ
  have hX : 1 ≤ X := one_le_rpow_rho hδ k.im
  have hX' : 1 + |k.im| ≤ X := le_rpow_rho hδ k.im
  have hk : ‖k‖ ≤ (1 + |k.re|) * (1 + |k.im|) := by
    refine (norm_le_abs_re_add_abs_im k).trans ?_
    nlinarith [abs_nonneg k.re, abs_nonneg k.im, mul_nonneg (abs_nonneg k.re) (abs_nonneg k.im)]
  have h4 : (1 + |k.im|) ^ 2 ≤ Real.exp (2 * X) := by
    have : 1 + |k.im| ≤ Real.exp X := by linarith [Real.add_one_le_exp X]
    calc _ ≤ Real.exp X ^ 2 := by gcongr
      _ = _ := by rw [← Real.exp_natCast_mul]; norm_num
  calc ‖calU S q m Q k - 4 * k ^ 2‖ ≤ (1 + |k.re|) ^ 2 * Real.exp (C * X) +
        4 * ((1 + |k.re|) * (1 + |k.im|)) ^ 2 := by
        refine (norm_sub_le _ _).trans (add_le_add (hb k) ?_)
        rw [norm_mul, norm_pow, norm_ofNat]; gcongr
    _ = (1 + |k.re|) ^ 2 * (Real.exp (C * X) + 4 * (1 + |k.im|) ^ 2) := by ring
    _ ≤ (1 + |k.re|) ^ 2 * (4 * Real.exp ((C + 4) * X)) := by
        gcongr
        have e1 : Real.exp (C * X) ≤ Real.exp ((C + 4) * X) := by gcongr; linarith
        have e2 : Real.exp (C * X) + 4 * Real.exp (2 * X) ≤ 4 * Real.exp ((C + 4) * X) := by
          have h5 := Real.one_le_exp (by positivity : 0 ≤ C * X)
          have h6 : 2 ≤ Real.exp (2 * X) := by linarith [Real.add_one_le_exp (2 * X)]
          have e3 : Real.exp ((C + 4) * X) = Real.exp (C * X) * (Real.exp (2 * X) * Real.exp (2 * X)) := by
            rw [← Real.exp_add, ← Real.exp_add]; ring_nf
          rw [e3]
          set a := Real.exp (C * X)
          set b := Real.exp (2 * X)
          have h7 : 2 * b ≤ b * b := by nlinarith
          nlinarith [mul_nonneg (by linarith : 0 ≤ a - 1) (by nlinarith : 0 ≤ b * b)]
        linarith
    _ ≤ _ := by gcongr; exact mul_exp_le (by norm_num) hX

/-- Sufficiency: the bounds on the lines, and the weighted bound on the real line. -/
theorem lineL1_of_admissible (hδ : 0 < δ) (hε : 0 < ε) (hε' : ε ≤ 1)
    (hS : ∀ z, S z ≠ 0 → z.im ≠ 0) (hs : IsSymmetric S) (hN : RectGrowth S (rho δ))
    (hA : Admissible S ⌊rho δ / 2⌋₊ m Q fun x => x ^ (2 + 2 * ε)) :
    (Integrable fun x : ℝ => (1 + x ^ 2) ^ ε *
      ‖calU S ⌊rho δ / 2⌋₊ m Q x - 4 * (x : ℂ) ^ 2‖) ∧
    ∃ C : ℝ, 0 ≤ C ∧ LineL1 (fun k => calU S ⌊rho δ / 2⌋₊ m Q k - 4 * k ^ 2) δ C := by
  obtain ⟨hw, ⟨C, hC, hb⟩, -⟩ := admissible_bounds hδ hε.le hε' hS hs hN hA
  have hG := genSum_of_discGrowth hδ hN.disc
  exact ⟨hw, lineL1_of_weight hδ ((differentiable_calU hG m Q).sub (by fun_prop))
    (fun z => by simp only [calU_neg, neg_sq]) (calU_sub_real hG hS hs hA.1 hA.2.2.1) hC hε hε' hb hw⟩

/-- `𝒰 - 4x² = |Z|²` on the real line. -/
theorem norm_wU_sub (hV : EM V) (x : ℝ) : ‖wU V x - 4 * (x : ℂ) ^ 2‖ = ‖bJ (cpx V) x‖ ^ 2 := by
  have h := bJ_conj V x
  rw [conj_ofReal] at h
  have e : wU V x - 4 * (x : ℂ) ^ 2 = bJ (cpx V) x * bJ (cpx V) (-x) := by
    rw [← wJ_unit hV.ofReal x, wU]; ring
  rw [e, norm_mul, h, RCLike.norm_conj, sq]

/-- Necessity: the weighted integral of `g`. -/
theorem integrable_weight_of (hE : EM V) (hG : GenSum 2 q S) (hε : 0 ≤ ε)
    (hS : ∀ z, S z ≠ 0 → z.im ≠ 0) (hs : IsSymmetric S) (h2 : wU V = calU S q (ordZero V) Q)
    (h3 : ∀ x : ℝ, 0 < x → 0 ≤ logPot S q (ordZero V) Q x)
    (h5 : Integrable fun x : ℝ => (1 + x ^ 2) ^ ε * ‖bJ (cpx V) x‖ ^ 2) :
    IntegrableOn (fun x => x ^ (2 + 2 * ε) * logPot S q (ordZero V) Q x) (Ioi 1) := by
  set g := logPot S q (ordZero V) Q
  have eg : ∀ x ∈ Ioi (1 : ℝ), Real.log (‖wU V x‖ / (4 * x ^ 2)) = g x := fun x hx => by
    have hx0 : 0 < x := one_pos.trans hx
    rw [h2, ← exp_logPot hG hS (ordZero_le_one hE) Q hx0,
      mul_div_cancel_left₀ _ (by positivity), Real.log_exp]
  have hmeas : AEStronglyMeasurable (fun x : ℝ => x ^ (2 + 2 * ε) * g x)
      (volume.restrict (Ioi 1)) := by
    have m1 : Measurable fun x : ℝ => x ^ (2 + 2 * ε) * Real.log (‖wU V x‖ / (4 * x ^ 2)) := by
      have := (((differentiable_wU hE).continuous.comp continuous_ofReal).norm).measurable
      exact (by fun_prop : Measurable fun x : ℝ => x ^ (2 + 2 * ε)).mul
        (Real.measurable_log.comp (this.div (by fun_prop)))
    exact m1.aestronglyMeasurable.congr ((ae_restrict_mem measurableSet_Ioi).mono fun x hx => by
      simp only [eg x hx])
  refine h5.integrableOn.mono' hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  have hx0 : 0 < x := one_pos.trans hx
  have hg0 := h3 x hx0
  have h6 := norm_calU_sub hG hS hs
    (ordZero_le_one hE) h3 hx0
  rw [← h2, norm_wU_sub hE] at h6
  have h7 := Real.add_one_le_exp (g x)
  have h8 : 0 ≤ x ^ (2 + 2 * ε) * g x := mul_nonneg (by positivity) hg0
  rw [Real.norm_of_nonneg h8, h6, Real.rpow_add hx0, Real.rpow_two, Real.rpow_mul hx0.le,
    Real.rpow_two]
  calc _ = (x ^ 2) ^ ε * (x ^ 2 * g x) := by ring
    _ ≤ (1 + x ^ 2) ^ ε * (4 * x ^ 2 * (Real.exp (g x) - 1)) := by
      have h9 : x ^ 2 * g x ≤ 4 * x ^ 2 * (Real.exp (g x) - 1) := by
        have : x ^ 2 * g x ≤ x ^ 2 * (Real.exp (g x) - 1) := by gcongr; linarith
        have h10 := mul_nonneg (sq_nonneg x) hg0
        linarith
      have h11 : x ^ 2 ≤ 1 + x ^ 2 := by linarith
      exact mul_le_mul (Real.rpow_le_rpow (sq_nonneg x) h11 hε) h9
        (mul_nonneg (sq_nonneg x) hg0) (by positivity)

theorem integrable_weight_logPot (hδ : 0 < δ) (hV : DecayClass δ V) (hε : 0 ≤ ε)
    (hr : res V = S) (hS : ∀ z, S z ≠ 0 → z.im ≠ 0) (hs : IsSymmetric S)
    (h2 : wU V = calU S ⌊rho δ / 2⌋₊ (ordZero V) Q)
    (h3 : ∀ x : ℝ, 0 < x → 0 ≤ logPot S ⌊rho δ / 2⌋₊ (ordZero V) Q x)
    (h5 : Integrable fun x : ℝ => (1 + x ^ 2) ^ ε * ‖bJ (cpx V) x‖ ^ 2) :
    IntegrableOn (fun x => x ^ (2 + 2 * ε) * logPot S ⌊rho δ / 2⌋₊ (ordZero V) Q x) (Ioi 1) :=
  integrable_weight_of (hV.em hδ) (genSum_of_discGrowth hδ (hr ▸ discGrowth_of_decay hδ hV)) hε hS hs
    h2 h3 h5

/-- **Theorem 1.6** with eigenvalues. -/
theorem full_smooth_iff_eigen' (hδ : 0 < δ) (hε : 0 < ε) (hε' : ε ≤ 1) (hS : InLowerHalfPlane S)
    (hs : IsSymmetric S) (hK : ∀ κ ∈ K, 0 < κ) :
    (∃ V : ℝ → ℝ, DecayClass δ V ∧ InSobolev ε V ∧ res V = addEigen S K) ↔
      RectGrowth (addEigen S K) (rho δ) ∧
        ∃ m Q, Admissible (addEigen S K) ⌊rho δ / 2⌋₊ m Q (fun x => x ^ (2 + 2 * ε)) ∧
          GapCondition S K ⌊rho δ / 2⌋₊ m Q := by
  constructor
  · rintro ⟨V, hV, hE, hr⟩
    obtain ⟨Q, h1, h2, h3, h4⟩ := direct_set hδ hV hr hS hK
    have hR := hr ▸ rectGrowth_res hδ hV
    exact ⟨hR, _, Q, ⟨ordZero_le_one (hV.em hδ), h1, h3, integrable_weight_logPot hδ hV hε.le hr
      (addEigen_im_ne hS hK) (addEigen_symm hs K) h2 h3
      ((inSobolev_iff (hV.em hδ) hV.1 hε.le hε').1 hE)⟩, h4⟩
  · rintro ⟨hR, m, Q, hA, hgap⟩
    have hG := genSum_of_discGrowth hδ hR.disc
    obtain ⟨hw, C, hC, hL⟩ := lineL1_of_admissible hδ hε hε' (addEigen_im_ne hS hK)
      (addEigen_symm hs K) hR hA
    obtain ⟨V, hV, hr, hU⟩ := realize_set hδ hG (addEigen_im_ne hS hK) (addEigen_symm hs K)
      (addEigen_up hS K) hK hA.1 hA.2.2.1 hC hL hgap
    refine ⟨V, hV, (inSobolev_iff (hV.em hδ) hV.1 hε.le hε').2 ?_, hr⟩
    simpa only [← norm_wU_sub (hV.em hδ), hU] using hw

/-- **Theorem 1.6**, the criterion. -/
theorem full_smooth_iff' (hδ : 0 < δ) (hε : 0 < ε) (hε' : ε ≤ 1) (hS : InLowerHalfPlane S)
    (hs : IsSymmetric S) :
    (∃ V : ℝ → ℝ, DecayClass δ V ∧ InSobolev ε V ∧ NoEigenvalues V ∧ res V = S) ↔
      RectGrowth S (rho δ) ∧
        ∃ m Q, Admissible S ⌊rho δ / 2⌋₊ m Q fun x => x ^ (2 + 2 * ε) := by
  have h1 := exists_noEigen_iff (P := fun V => DecayClass δ V ∧ InSobolev ε V)
    (fun V h => h.1.em hδ) hS
  have h2 := full_smooth_iff_eigen' (K := ∅) hδ hε hε' hS hs (by simp)
  simp only [and_assoc] at h1
  rw [h1, h2, addEigen_empty]
  simp only [gapCondition_empty, and_true]

end RapidDecay
