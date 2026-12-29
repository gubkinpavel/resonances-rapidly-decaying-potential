module

public import RapidDecay.FiniteConverse
public import Mathlib.Analysis.Complex.PhragmenLindelof

/-!
# Compact support and exponential type

[PartI, Theorem 1.5]: a potential has compact support if and only if `b(k) = -2ik B(k)` has exponential type.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology Complex Set Asymptotics

namespace RapidDecay

variable {w b : ℂ → ℂ} {K : Finset ℝ} {q : ℝ → ℂ} {V : ℝ → ℝ}

/-- Phragmén–Lindelöf in the upper half-plane. -/
theorem halfPlane_bound {f : ℂ → ℂ} (hf : Differentiable ℂ f) {A B M : ℝ} (hA : 0 ≤ A)
    (hB : 0 ≤ B) (hg : ∀ k, ‖f k‖ ≤ B * Real.exp (A * ‖k‖)) (hr : ∀ u : ℝ, ‖f u‖ ≤ M) :
    ∀ k : ℂ, 0 ≤ k.im → ‖f k‖ ≤ max B M * Real.exp (A * k.im) := by
  set g : ℂ → ℂ := fun k => f k * cexp (I * A * k)
  have hn : ∀ k : ℂ, ‖g k‖ = ‖f k‖ * Real.exp (-(A * k.im)) := fun k => by
    simp only [g, norm_mul, Complex.norm_exp]; congr 2; simp
  have dg : Differentiable ℂ g := by simp only [g]; fun_prop
  have hO : ∀ l : Filter ℂ, (∀ᶠ k in l, 0 ≤ k.im) →
      g =O[l] fun z => Real.exp (A * ‖z‖ ^ (1 : ℝ)) := fun l hl => by
    refine IsBigO.of_bound B (hl.mono fun k hk => ?_)
    rw [hn, Real.rpow_one, Real.norm_of_nonneg (Real.exp_pos _).le]
    calc _ ≤ B * Real.exp (A * ‖k‖) * 1 := by
          gcongr
          · exact hg k
          · exact Real.exp_le_one_iff.2 (neg_nonpos.2 (mul_nonneg hA hk))
      _ = _ := mul_one _
  have hre : ∀ x : ℝ, ‖g x‖ ≤ max B M := fun x => by
    rw [hn]; simp only [ofReal_im, mul_zero, neg_zero, Real.exp_zero, mul_one]
    exact (hr x).trans (le_max_right _ _)
  have him : ∀ x : ℝ, 0 ≤ x → ‖g (x * I)‖ ≤ max B M := fun x hx => by
    have h1 := hg (x * I)
    have h2 : ‖(x : ℂ) * I‖ = x := by simp [abs_of_nonneg hx]
    rw [hn]
    rw [h2] at h1
    have h3 : ((x : ℂ) * I).im = x := by simp
    rw [h3]
    calc _ ≤ B * Real.exp (A * x) * Real.exp (-(A * x)) := by gcongr
      _ = B := by rw [mul_assoc, ← Real.exp_add]; simp
      _ ≤ _ := le_max_left _ _
  have key : ∀ k : ℂ, 0 ≤ k.im → ‖g k‖ ≤ max B M := fun k hk => by
    rcases le_total 0 k.re with h | h
    · refine PhragmenLindelof.quadrant_I dg.diffContOnCl ⟨1, by norm_num, A, hO _ ?_⟩
        (fun x _ => hre x) him h hk
      filter_upwards [mem_inf_of_right (mem_principal_self _)] with z hz
      exact (mem_reProdIm.1 hz).2.le
    · refine PhragmenLindelof.quadrant_II dg.diffContOnCl ⟨1, by norm_num, A, hO _ ?_⟩
        (fun x _ => hre x) him h hk
      filter_upwards [mem_inf_of_right (mem_principal_self _)] with z hz
      exact (mem_reProdIm.1 hz).2.le
  intro k hk
  have h1 := key k hk
  rw [hn, Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)] at h1
  exact h1

/-- If `b(k) e^{2ikx}` is bounded in the upper half-plane, then `α = 1`. -/
theorem FP.eq_one (h : ScatData w b K) {x : ℝ} {α γ : ℂ → ℂ} (h1 : FP w b x 1 α γ) {C : ℝ}
    (hb : ∀ k : ℂ, 0 ≤ k.im → ‖b k‖ ≤ C * Real.exp (2 * x * k.im)) (k : ℂ) : α k = 1 := by
  obtain ⟨R₁, C₁, b1⟩ := h1.bound
  obtain ⟨C₂, hw⟩ := h.asym
  obtain ⟨R₂, hR₂, hw'⟩ := h.norm_w_ge
  have hC : 0 ≤ C := by have := (norm_nonneg _).trans (hb 0 (by simp)); simpa using this
  -- the bound in the whole plane
  have main : ∃ R C' : ℝ, ∀ k : ℂ, R ≤ ‖k‖ → ‖α k - 1‖ ≤ C' / ‖k‖ := by
    refine ⟨max R₁ R₂, max C₁ (2 * C₁ + C₂ + C * (1 + C₁)), fun k hk => ?_⟩
    have hk1 : 1 ≤ ‖k‖ := hR₂.trans ((le_max_right _ _).trans hk)
    have hk0 : 0 < ‖k‖ := by linarith
    rcases le_total 0 k.im with h0 | h0
    · exact (b1 k h0 ((le_max_left _ _).trans hk)).1.trans (by gcongr; exact le_max_left _ _)
    have hm : 0 ≤ (-k).im := by simpa using h0
    have hR1 : R₁ ≤ ‖-k‖ := by rw [norm_neg]; exact (le_max_left _ _).trans hk
    obtain ⟨c1, c2⟩ := b1 (-k) hm hR1
    have c3 := hw (-k) hm
    have c4 := hw' (-k) hm (by rw [norm_neg]; exact (le_max_right _ _).trans hk)
    have c5 := h1.rel (-k)
    rw [neg_neg] at c5
    rw [norm_neg] at c1 c2 c4
    have e : w (-k) * (α k - 1) = 2 * I * -k * (γ (-k) - 1) - (w (-k) - 2 * I * -k) +
        b (-k) * cexp (2 * I * -k * x) * α (-k) := by linear_combination -c5
    have c6 : ‖α (-k)‖ ≤ 1 + C₁ := by
      have h2 : ‖α (-k)‖ ≤ ‖α (-k) - 1‖ + 1 := by simpa using norm_add_le (α (-k) - 1) 1
      have hC1 : 0 ≤ C₁ := by
        by_contra h3
        have := (norm_nonneg _).trans c1
        exact absurd this (not_le.2 (div_neg_of_neg_of_pos (not_le.1 h3) hk0))
      have : C₁ / ‖k‖ ≤ C₁ := div_le_self hC1 hk1
      linarith
    have c7 : ‖b (-k) * cexp (2 * I * -k * x)‖ ≤ C := by
      rw [norm_mul, norm_exp_ikx]
      calc _ ≤ C * Real.exp (2 * x * (-k).im) * Real.exp (-2 * (-k).im * x) := by
            gcongr; exact hb _ hm
        _ = C := by rw [mul_assoc, ← Real.exp_add]; ring_nf; simp
    have c8 : ‖2 * I * -k * (γ (-k) - 1)‖ ≤ 2 * C₁ := by
      rw [norm_mul, norm_mul, norm_mul, norm_neg, norm_ofNat, norm_I, mul_one]
      calc _ ≤ 2 * ‖k‖ * (C₁ / ‖k‖) := by gcongr
        _ = _ := by field_simp
    have c9 : ‖w (-k)‖ * ‖α k - 1‖ ≤ 2 * C₁ + C₂ + C * (1 + C₁) := by
      rw [← norm_mul, e]
      refine (norm_add_le _ _).trans (add_le_add ((norm_sub_le _ _).trans (add_le_add c8 c3)) ?_)
      rw [norm_mul]; gcongr
    rw [le_div_iff₀ hk0]
    refine le_trans ?_ (c9.trans (le_max_right _ _))
    rw [mul_comm]; gcongr
  obtain ⟨R, C', hC'⟩ := main
  have ht : Tendsto (fun k => α k - 1) (cocompact ℂ) (𝓝 0) := by
    refine squeeze_zero_norm' (a := fun k => C' / ‖k‖) ?_
      (tendsto_const_nhds.div_atTop (tendsto_norm_cocompact_atTop (E := ℂ)))
    filter_upwards [(tendsto_norm_cocompact_atTop (E := ℂ)).eventually_ge_atTop R] with k hk
    exact hC' k hk
  have := (h1.da.sub_const 1).apply_eq_of_tendsto_cocompact k ht
  linear_combination this

/-- The potential vanishes on `(X,∞)` if `b(k) e^{2ikX}` is bounded in the upper half-plane. -/
theorem ae_zero_right (hV : EM V) {X C : ℝ}
    (hb : ∀ k : ℂ, 0 ≤ k.im → ‖bJ (cpx V) k‖ ≤ C * Real.exp (2 * X * k.im)) :
    ∀ᵐ x : ℝ, X < x → V x = 0 := by
  obtain ⟨K, -, hS⟩ := exists_scatData hV
  have hz : EM (cpx 0) := (superexpDecreasing_zero.em).ofReal
  have hC : 0 ≤ C := by have := (norm_nonneg _).trans (hb 0 (by simp)); simpa using this
  have h1 : ∀ x, X ≤ x → ∀ k, jostA (cpx V) k x = 1 := fun x hx k =>
    FP.eq_one hS (fp_jostA hV.ofReal x) (C := C) (fun k hk => (hb k hk).trans (by gcongr)) k
  have h2 := ae_eq_of_jostA hV.ofReal hz (X := X) (k := 0) (fun x hx => by
    rw [h1 x hx, jostA_zero]) fun x hx => by rw [h1 x hx]; exact one_ne_zero
  filter_upwards [h2] with x hx hxX
  simpa [cpx] using hx hxX

theorem bJ_bounded (hV : EM V) : ∃ M : ℝ, ∀ u : ℝ, ‖bJ (cpx V) u‖ ≤ M := by
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_bound_of_continuousOn
    (differentiable_bJ hV.ofReal).continuous.continuousOn
  set m := max (wtail (cpx V) 0 0) (wtail (refl (cpx V)) 0 0)
  refine ⟨max M (12 * cst (cpx V) ^ 3 * ((1 + m) * (1 + m))), fun u => ?_⟩
  rcases le_total ‖(u : ℂ)‖ 1 with h | h
  · exact (hM u (by simpa using h)).trans (le_max_left _ _)
  · refine (norm_bJ_le hV.ofReal h ?_ ?_).trans (le_max_right _ _)
    · rw [sig_eq_zero (by simp)]; exact le_max_left _ _
    · rw [sig_eq_zero (by simp)]; exact le_max_right _ _

theorem bJ_refl (q : ℝ → ℂ) (k : ℂ) : bJ (refl q) k = bJ q (-k) := by
  have : refl (refl q) = q := by ext; simp [refl]
  simp only [bJ, wr, fM, fM', this, neg_zero, neg_neg]
  ring

/-- **[PartI, Theorem 1.5]**, sufficiency. -/
theorem compact_of_expType (hV : EM V) {B A : ℝ}
    (h : ∀ k, ‖bJ (cpx V) k‖ ≤ B * Real.exp (A * ‖k‖)) : EssCompactSupport V := by
  obtain ⟨M, hM⟩ := bJ_bounded hV
  have hB : 0 ≤ B := by have := (norm_nonneg _).trans (h 0); simpa using this
  set A' := |A|
  have h' : ∀ k, ‖bJ (cpx V) k‖ ≤ B * Real.exp (A' * ‖k‖) := fun k =>
    (h k).trans (by gcongr; exact le_abs_self A)
  have hq := hV.ofReal
  have h1 := halfPlane_bound (differentiable_bJ hq) (abs_nonneg A) hB h' hM
  have h2 := halfPlane_bound (f := fun k => bJ (cpx V) (-k)) ((differentiable_bJ hq).comp
    differentiable_neg) (abs_nonneg A) hB (fun k => by simpa using h' (-k))
    (fun u => by simpa using hM (-u))
  have hW : EM fun x => V (-x) := EM.neg_arg hV
  have hr : refl (cpx V) = cpx fun x => V (-x) := by ext; simp [refl, cpx]
  have a1 := ae_zero_right hV (X := A' / 2) (C := max B M) fun k hk =>
    (h1 k hk).trans (le_of_eq (by simp only [A']; ring_nf))
  have a2 := ae_zero_right hW (X := A' / 2) (C := max B M) fun k hk => by
    rw [← hr, bJ_refl]
    exact (h2 k hk).trans (le_of_eq (by simp only [A']; ring_nf))
  have a3 : ∀ᵐ x : ℝ, A' / 2 < -x → V x = 0 := by
    have := (Measure.measurePreserving_neg (volume : Measure ℝ)).quasiMeasurePreserving.ae a2
    simpa using this
  refine ⟨A' / 2 + 1, ?_⟩
  filter_upwards [a1, a3] with x x1 x2 hx
  rcases lt_abs.1 (show A' / 2 < |x| by linarith) with h3 | h3
  · exact x1 h3
  · exact x2 h3

/-- **[PartI, Theorem 1.5]**, necessity. -/
theorem expType_of_compact (hV : EM V) (h : EssCompactSupport V) : ∃ B A : ℝ, 0 ≤ B ∧ 0 ≤ A ∧
    ∀ k, ‖bJ (cpx V) k‖ ≤ B * Real.exp (A * ‖k‖) := by
  obtain ⟨R, hR⟩ := h
  have hq := hV.ofReal
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_bound_of_continuousOn
    (differentiable_bJ hq).continuous.continuousOn
  set L := ∫ y, ‖V y‖
  have hL : 0 ≤ L := integral_nonneg fun _ => norm_nonneg _
  have hc := (cst_bounds (cpx V)).1
  have key : ∀ (W : ℝ → ℝ), EM W → (∀ᵐ x : ℝ, R ≤ |x| → W x = 0) → (∫ y, ‖W y‖ = L) →
      ∀ s : ℝ, 0 ≤ s → wtail (cpx W) s 0 ≤ L * Real.exp (s * |R|) := by
    intro W hW hR hWL s hs
    calc _ ≤ ∫ y, ‖W y‖ * Real.exp (s * |R|) := by
          refine (setIntegral_mono_on_ae (hW.ofReal.mul_exp s).integrableOn
            (hW.integrable.norm.mul_const _).integrableOn measurableSet_Ioi ?_).trans
            (setIntegral_le_integral (hW.integrable.norm.mul_const _)
              (Eventually.of_forall fun y => by positivity))
          filter_upwards [hR] with y hy hy0
          have hy0' : 0 < y := hy0
          rcases le_or_gt R |y| with h | h
          · simp [hy h]
          · rw [abs_of_pos hy0'] at h
            have := le_abs_self R
            simp only [norm_real]
            gcongr
            linarith
      _ = _ := by rw [integral_mul_const, hWL]
  have k1 := key V hV hR rfl
  have k2 := key (fun x => V (-x)) (EM.neg_arg hV) (by
    have := (Measure.measurePreserving_neg (volume : Measure ℝ)).quasiMeasurePreserving.ae hR
    simpa using this) (integral_neg_eq_self (fun y => ‖V y‖) volume)
  refine ⟨|M| + 12 * cst (cpx V) ^ 3 * (1 + L) ^ 2, 4 * |R|, by positivity, by positivity,
    fun k => ?_⟩
  have hE : 1 ≤ Real.exp (4 * |R| * ‖k‖) := Real.one_le_exp (by positivity)
  have hpos : 0 ≤ 12 * cst (cpx V) ^ 3 * (1 + L) ^ 2 := by positivity
  rcases le_total ‖k‖ 1 with hk | hk
  · calc _ ≤ |M| := (hM k (by simpa using hk)).trans (le_abs_self M)
      _ ≤ _ := by nlinarith [abs_nonneg M]
  · have hs : ∀ k : ℂ, sig k ≤ 2 * ‖k‖ := fun k => by
      refine max_le (by positivity) ?_
      have := (abs_le.1 (abs_im_le_norm k)).1; linarith
    set E := Real.exp (2 * ‖k‖ * |R|)
    have hE1 : 1 ≤ E := Real.one_le_exp (by positivity)
    have b1 : wtail (cpx V) (sig (-k)) 0 ≤ L * E := (k1 _ (sig_nonneg _)).trans (by
      have := hs (-k); rw [norm_neg] at this
      simp only [E]; gcongr)
    have b2 : wtail (refl (cpx V)) (sig k) 0 ≤ L * E := (k2 _ (sig_nonneg _)).trans (by
      have := hs k
      simp only [E]; gcongr)
    calc _ ≤ 12 * cst (cpx V) ^ 3 * ((1 + L * E) * (1 + L * E)) := norm_bJ_le hq hk b1 b2
      _ ≤ 12 * cst (cpx V) ^ 3 * (((1 + L) * E) * ((1 + L) * E)) := by
          gcongr <;> nlinarith
      _ = 12 * cst (cpx V) ^ 3 * (1 + L) ^ 2 * (E * E) := by ring
      _ = 12 * cst (cpx V) ^ 3 * (1 + L) ^ 2 * Real.exp (4 * |R| * ‖k‖) := by
          rw [← Real.exp_add]; ring_nf
      _ ≤ _ := by gcongr; linarith [abs_nonneg M]

end RapidDecay
