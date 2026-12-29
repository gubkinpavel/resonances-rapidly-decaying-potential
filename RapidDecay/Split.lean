module

public import RapidDecay.LineEq

/-!
# Splitting of a function that is positive on the real line

An even entire function `G`, positive on `ℝ` and `1 + O(|k|^{-3})` in the strip `|Im k| ≤ 1`, is
`e^{g(k)} e^{g(-k)}` near `ℝ`, where `g` is analytic in a half-plane `Im k > -δ` and `O(1/|k|)`.
-/

@[expose] public section

noncomputable section

open scoped ComplexConjugate
open MeasureTheory Filter Topology Complex Set

namespace RapidDecay

/-- The decay `f = O((1+|k|)^{-3})` in the strip `|Im k| ≤ 1`. -/
def Dec3 (f : ℂ → ℂ) : Prop := ∃ C : ℝ, ∀ k : ℂ, |k.im| ≤ 1 → ‖f k‖ ≤ C * ((1 + ‖k‖) ^ 3)⁻¹

/-- Near the real line the values lie in the right half-plane. -/
theorem exists_strip_re_pos {G : ℂ → ℂ} (hG : DifferentiableOn ℂ G {k | |k.im| < 2})
    (hpos : ∀ u : ℝ, 0 < (G u).re) (hdec : Dec3 fun k => G k - 1) :
    ∃ δ R : ℝ, 0 < δ ∧ δ < 1 ∧ 0 < R ∧ (∀ k : ℂ, |k.im| ≤ δ → 0 < (G k).re) ∧
      ∀ k : ℂ, |k.im| ≤ 1 → R ≤ ‖k‖ → ‖G k - 1‖ ≤ 1 / 2 := by
  obtain ⟨C, hC⟩ := hdec
  have hC0 : 0 ≤ C := by simpa using (norm_nonneg _).trans (hC 0 (by simp))
  set R := 2 * C + 1
  have hR : 0 < R := by positivity
  have hbig : ∀ k : ℂ, |k.im| ≤ 1 → R ≤ ‖k‖ → ‖G k - 1‖ ≤ 1 / 2 := by
    intro k hk hR'
    refine (hC k hk).trans ?_
    rw [← div_eq_mul_inv, div_le_iff₀ (by positivity)]
    have h1 : 1 + ‖k‖ ≤ (1 + ‖k‖) ^ 3 := le_self_pow₀ (by linarith [norm_nonneg k]) (by norm_num)
    simp only [R] at hR'; linarith
  set s : Set ℂ := (fun u : ℝ => (u : ℂ)) '' Icc (-R) R
  have hs : IsCompact s := isCompact_Icc.image continuous_ofReal
  have hU : IsOpen ({k | |k.im| < 2} ∩ G ⁻¹' {z | 0 < z.re}) :=
    hG.continuousOn.isOpen_inter_preimage (isOpen_lt (by fun_prop) continuous_const)
      (isOpen_lt continuous_const continuous_re)
  obtain ⟨ε, hε, hsub⟩ := hs.exists_cthickening_subset_open hU (by
    rintro _ ⟨u, -, rfl⟩; exact ⟨by simp, hpos u⟩)
  refine ⟨min ε (1 / 2), R, by positivity, lt_of_le_of_lt (min_le_right _ _) (by norm_num), hR,
    fun k hk => ?_, hbig⟩
  rcases le_total R ‖k‖ with h | h
  · have h1 := hbig k (hk.trans ((min_le_right _ _).trans (by norm_num))) h
    have h2 := (abs_le.1 ((abs_re_le_norm _).trans h1)).1
    rw [sub_re, one_re] at h2; linarith
  · refine (hsub (Metric.mem_cthickening_of_dist_le k (k.re : ℂ) ε s
      ⟨k.re, abs_le.1 ((abs_re_le_norm k).trans h), rfl⟩ ?_)).2
    rw [dist_eq_norm]
    have : k - (k.re : ℂ) = k.im * I := by apply Complex.ext <;> simp
    rw [this, norm_mul, norm_I, mul_one, norm_real]
    exact hk.trans (min_le_left _ _)

theorem ln_neg (Y u : ℝ) : ln Y (-u) = -ln (-Y) u := by simp [ln, add_comm]

/-- Decay of the logarithm in a strip. -/
theorem log_decay {G : ℂ → ℂ} {δ R : ℝ} (hR : 0 < R) (hδ1 : δ < 1) (hdec : Dec3 fun k => G k - 1)
    (hLd : ∀ k : ℂ, |k.im| ≤ δ → DifferentiableAt ℂ (fun k => Complex.log (G k)) k)
    (hbig : ∀ k : ℂ, |k.im| ≤ 1 → R ≤ ‖k‖ → ‖G k - 1‖ ≤ 1 / 2) :
    ∃ C, ∀ k : ℂ, |k.im| ≤ δ → ‖Complex.log (G k)‖ ≤ C * ((1 + ‖k‖) ^ 3)⁻¹ := by
  obtain ⟨C, hC⟩ := hdec
  have hcomp : IsCompact (Metric.closedBall (0 : ℂ) R ∩ {k | |k.im| ≤ δ}) :=
    (isCompact_closedBall _ _).inter_right (isClosed_le (by fun_prop) continuous_const)
  obtain ⟨M, hM⟩ := hcomp.exists_bound_of_continuousOn (f := fun k => Complex.log (G k))
    fun k hk => (hLd k hk.2).continuousAt.continuousWithinAt
  refine ⟨max (3 / 2 * C) (M * (1 + R) ^ 3), fun k hk => ?_⟩
  rcases le_total R ‖k‖ with h | h
  · have h1 := hbig k (hk.trans hδ1.le) h
    have h2 := norm_log_one_add_half_le_self h1
    rw [add_sub_cancel] at h2
    calc ‖Complex.log (G k)‖ ≤ 3 / 2 * (C * ((1 + ‖k‖) ^ 3)⁻¹) :=
          h2.trans (by gcongr; exact hC k (hk.trans hδ1.le))
      _ = 3 / 2 * C * ((1 + ‖k‖) ^ 3)⁻¹ := by ring
      _ ≤ _ := by gcongr; exact le_max_left _ _
  · have h1 := hM k ⟨by simpa using h, hk⟩
    have h2 : 0 ≤ M := (norm_nonneg _).trans h1
    calc ‖Complex.log (G k)‖ ≤ M * (1 + R) ^ 3 * ((1 + R) ^ 3)⁻¹ := by
          rw [mul_inv_cancel_right₀ (by positivity)]; exact h1
      _ ≤ M * (1 + R) ^ 3 * ((1 + ‖k‖) ^ 3)⁻¹ := by gcongr
      _ ≤ _ := by gcongr; exact le_max_right _ _

/-- The multiplicative splitting. -/
theorem exists_split {G : ℂ → ℂ} (hG : DifferentiableOn ℂ G {k | |k.im| < 2}) (heven : ∀ k, G (-k) = G k)
    (hsym : ∀ k, G (-conj k) = conj (G k)) (hpos : ∀ u : ℝ, 0 < (G u).re)
    (hdec : Dec3 fun k => G k - 1) :
    ∃ (δ : ℝ) (g : ℂ → ℂ), 0 < δ ∧ δ < 1 ∧ DifferentiableOn ℂ g {k | -δ < k.im} ∧
      (∀ k : ℂ, |k.im| < δ → cexp (g k) * cexp (g (-k)) = G k) ∧
      (∀ k, g (-conj k) = conj (g k)) ∧
      ∃ C : ℝ, ∀ k : ℂ, 0 ≤ k.im → ‖g k‖ ≤ C ∧ ‖k‖ * ‖g k‖ ≤ C := by
  obtain ⟨δ, R, hδ, hδ1, hR, hre, hbig⟩ := exists_strip_re_pos hG hpos hdec
  set L : ℂ → ℂ := fun k => Complex.log (G k)
  have hLd : ∀ k : ℂ, |k.im| ≤ δ → DifferentiableAt ℂ L k := fun k hk =>
    (hG.differentiableAt ((isOpen_lt (by fun_prop) continuous_const).mem_nhds
      (show |k.im| < 2 by linarith))).clog (Or.inl (hre k hk))
  -- decay of the logarithm
  obtain ⟨C, hC⟩ := log_decay hR hδ1 hdec hLd hbig
  have hC0 : 0 ≤ C := by simpa using (norm_nonneg _).trans (hC 0 (by simp [hδ.le]))
  have him : ∀ u, |(ln δ u).im| ≤ δ := fun u => by rw [ln_im, abs_of_pos hδ]
  have hcont : Continuous fun u => L (ln δ u) := continuous_iff_continuousAt.2 fun u =>
    ContinuousAt.comp (f := ln δ) (g := L) (hLd _ (him u)).continuousAt
      (continuous_ln δ).continuousAt
  have hb : ∀ u, ‖L (ln δ u)‖ ≤ C * ((1 + ‖ln δ u‖) ^ 3)⁻¹ := fun u => hC _ (him u)
  have hLsym : ∀ k : ℂ, |k.im| ≤ δ → L (-conj k) = conj (L k) := fun k hk => by
    simp only [L]
    rw [hsym, log_conj _ (slitPlane_arg_ne_pi (Or.inl (hre k hk)))]
  have hpi := Real.pi_pos
  set c : ℂ := I / (2 * Real.pi)
  have hc : ‖c‖ ≤ 1 := by
    rw [norm_div, norm_I, norm_mul, norm_real, norm_ofNat, Real.norm_of_nonneg hpi.le,
      div_le_one (by positivity)]
    linarith [Real.pi_gt_three]
  refine ⟨δ, fun k => c * cT δ L k, hδ, hδ1, (differentiableOn_cT hcont hb).const_mul _,
    fun k hk => ?_, fun k => ?_, C * δ⁻¹ * Real.pi + C * (1 + δ⁻¹) * Real.pi, fun k hk => ?_⟩
  · rw [← Complex.exp_add]
    have h1 := cauchy_strip (F := L) (Y₁ := -δ) (Y₂ := δ) (C := C)
      (fun z hz => (hLd z (abs_le.2 hz)).differentiableWithinAt)
      (fun z hz => (hC z (abs_le.2 hz)).trans (by
        rw [div_eq_mul_inv]; exact mul_le_mul_of_nonneg_left (inv_cube_le (abs_re_le_norm z)) hC0))
      (abs_lt.1 hk).1 (abs_lt.1 hk).2
    have h2 : cT δ L k = -∫ u, L (ln (-δ) u) * (ln (-δ) u - k)⁻¹ := by
      rw [cT, ← integral_neg_eq_self, ← integral_neg]
      congr 1; ext u
      rw [ln_neg]
      have h3 : L (-ln (-δ) u) = L (ln (-δ) u) := by simp only [L, heven]
      rw [h3, ← mul_neg, ← inv_neg]; congr 2; ring
    have h3 : cT δ L (-k) = ∫ u, L (ln δ u) * (ln δ u - k)⁻¹ := by
      simp only [cT, sub_eq_add_neg]
    have h4 : c * cT δ L k + c * cT δ L (-k) = L k := by
      have h5 : c * cT δ L k + c * cT δ L (-k) = -c * (2 * Real.pi * I * L k) := by
        rw [h2, h3, ← h1]; ring
      have : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast hpi.ne'
      rw [h5]; simp only [c]; field_simp; rw [I_sq]; ring
    rw [h4]
    refine Complex.exp_log fun h0 => ?_
    have := hre k hk.le; rw [h0] at this; simp at this
  · have h1 : cT δ L (-conj k) = -conj (cT δ L k) := by
      rw [cT, ← integral_neg_eq_self, cT, ← integral_conj, ← integral_neg]
      congr 1; ext u
      have h2 : ln δ (-u) = -conj (ln δ u) := by simp [ln, add_comm]
      rw [h2, hLsym _ (him u), map_mul, map_inv₀, map_add, ← mul_neg, ← inv_neg]
      congr 2; ring
    simp only [map_mul]
    rw [h1]; simp only [c, map_div₀, conj_I, map_mul, conj_ofReal, map_ofNat]; ring
  · have h1 : ∀ u, ‖L (ln δ u) * (ln δ u + k)⁻¹‖ ≤ C * δ⁻¹ * (1 + u ^ 2)⁻¹ := fun u => by
      rw [norm_mul]
      calc _ ≤ C * (1 + u ^ 2)⁻¹ * δ⁻¹ := by
            gcongr
            · exact (hb u).trans (mul_le_mul_of_nonneg_left
                (inv_cube_le (abs_le_norm_ln δ u)) hC0)
            · exact norm_inv_ln_add_le hδ (by linarith) u
        _ = _ := by ring
    have h2 : ‖cT δ L k‖ ≤ C * δ⁻¹ * Real.pi := by
      refine (norm_integral_le_of_norm_le (integrable_inv_one_add_sq.const_mul _)
        (Eventually.of_forall h1)).trans (le_of_eq ?_)
      rw [integral_const_mul, integral_univ_inv_one_add_sq]
    have h3 : ‖k‖ * ‖cT δ L k‖ ≤ C * (1 + δ⁻¹) * Real.pi := by
      rcases eq_or_ne k 0 with rfl | h0
      · simp; positivity
      · have := norm_cT_le hδ hb (k := k) (by linarith) h0
        rwa [le_div_iff₀ (norm_pos_iff.2 h0), mul_comm] at this
    have h4 : ‖c * cT δ L k‖ ≤ ‖cT δ L k‖ := by
      rw [norm_mul]; exact mul_le_of_le_one_left (norm_nonneg _) hc
    have p1 : 0 ≤ C * δ⁻¹ * Real.pi := by positivity
    have p2 : 0 ≤ C * (1 + δ⁻¹) * Real.pi := by positivity
    exact ⟨by linarith, (mul_le_mul_of_nonneg_left h4 (norm_nonneg k)).trans (by linarith)⟩

/-- Gluing of two analytic functions that agree in a strip. -/
theorem differentiable_glue {δ : ℝ} (hδ : 0 < δ) {f₁ f₂ : ℂ → ℂ}
    (h₁ : DifferentiableOn ℂ f₁ {k | -δ < k.im}) (h₂ : DifferentiableOn ℂ f₂ {k | k.im < δ})
    (h : ∀ k : ℂ, |k.im| < δ → f₁ k = f₂ k) :
    ∃ f : ℂ → ℂ, Differentiable ℂ f ∧ (∀ k : ℂ, -δ < k.im → f k = f₁ k) ∧
      ∀ k : ℂ, k.im < δ → f k = f₂ k := by
  classical
  have o1 : IsOpen {k : ℂ | -δ < k.im} := isOpen_lt continuous_const Complex.continuous_im
  have o2 : IsOpen {k : ℂ | k.im < δ} := isOpen_lt Complex.continuous_im continuous_const
  set f : ℂ → ℂ := fun k => if -δ < k.im then f₁ k else f₂ k
  have e1 : ∀ k : ℂ, -δ < k.im → f k = f₁ k := fun k hk => by simp [f, hk]
  have e2 : ∀ k : ℂ, k.im < δ → f k = f₂ k := fun k hk => by
    by_cases h1 : -δ < k.im
    · rw [e1 k h1]; exact h k (abs_lt.2 ⟨h1, hk⟩)
    · simp [f, h1]
  refine ⟨f, fun k => ?_, e1, e2⟩
  rcases lt_or_ge (-δ) k.im with hk | hk
  · exact (h₁.differentiableAt (o1.mem_nhds hk)).congr_of_eventuallyEq
      (eventually_of_mem (o1.mem_nhds hk) e1)
  · have hk' : k.im < δ := by linarith
    exact (h₂.differentiableAt (o2.mem_nhds hk')).congr_of_eventuallyEq
      (eventually_of_mem (o2.mem_nhds hk') e2)

end RapidDecay
