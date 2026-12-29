module

public import RapidDecay.Outer

/-!
# Scattering data with prescribed numerator and eigenvalues: verification

The function `w` constructed in `RapidDecay.Outer` satisfies all conditions on scattering data if
`b(iκ) ∏_{κ' ≠ κ} (κ - κ') > 0` for `κ ∈ K` and `b(0) ∏ (-κ) < 0`.
-/

@[expose] public section

noncomputable section

open scoped ComplexConjugate
open MeasureTheory Filter Topology Complex Set

namespace RapidDecay

variable {b : ℂ → ℂ} {K : Finset ℝ}

/-- The sign conditions on the values of `b` at the points of `K` and at the origin. -/
structure SignK (b : ℂ → ℂ) (K : Finset ℝ) : Prop where
  pos : ∀ κ ∈ K, 0 < κ
  zero : ∀ κ ∈ K, Ub b (κ * I) = 0
  sign : ∀ κ ∈ K, 0 < (b (κ * I)).re * ∏ κ' ∈ K.erase κ, (κ - κ')
  orig : (b 0).re * ∏ κ ∈ K, (-κ) < 0

theorem real_at_im (sb : ∀ k, b (-conj k) = conj (b k)) (y : ℝ) :
    b (y * I) = ((b (y * I)).re : ℂ) := by
  have h := sb (y * I)
  have e : -conj ((y : ℂ) * I) = y * I := by simp
  rw [e] at h
  exact (conj_eq_iff_re.1 h.symm).symm

/-- The representation of `w` in the upper half-plane. -/
def OuterRep (w : ℂ → ℂ) (K : Finset ℝ) (g : ℂ → ℂ) : Prop :=
  ∃ δ C : ℝ, 0 < δ ∧ DifferentiableOn ℂ g {k | -δ < k.im} ∧ (∀ k, g (-conj k) = conj (g k)) ∧
    (∀ k : ℂ, 0 ≤ k.im → ‖g k‖ ≤ C ∧ ‖k‖ * ‖g k‖ ≤ C) ∧
    ∀ k : ℂ, -δ < k.im → w k = numK K k / denK K k * (W1 k * cexp (g k))

theorem outer_asym {w g : ℂ → ℂ} (hK : ∀ κ ∈ K, 0 < κ) (h : OuterRep w K g) :
    ∃ C : ℝ, ∀ k : ℂ, 0 ≤ k.im → ‖w k - 2 * I * k‖ ≤ C := by
  obtain ⟨δ, C, hδ, -, -, hC, hw⟩ := h
  obtain ⟨C₁, C₁0, hB⟩ := exists_blaschke_bound K hK
  have C0 : 0 ≤ C := (norm_nonneg _).trans (hC 0 le_rfl).1
  refine ⟨2 * C₁ + 10 + (2 * (C * Real.exp C) + 10 * (C * Real.exp C)), fun k hk => ?_⟩
  obtain ⟨h1, h2⟩ := hC k hk
  set β := numK K k / denK K k
  have hβ : ‖β‖ ≤ 1 := norm_numK_le hk hK
  have hW := norm_W1_sub_le hk
  have he : ‖cexp (g k) - 1‖ ≤ ‖g k‖ * Real.exp C := by
    have h3 : ‖cexp (g k) - 1‖ ≤ ‖g k‖ * Real.exp ‖g k‖ := by
      simpa using Complex.norm_exp_sub_sum_le_norm_mul_exp (g k) 1
    exact h3.trans (by gcongr)
  have e : w k - 2 * I * k = 2 * I * (k * (β - 1)) + β * (W1 k - 2 * I * k) +
      β * (2 * I * (k * (cexp (g k) - 1)) + (W1 k - 2 * I * k) * (cexp (g k) - 1)) := by
    rw [hw k (by linarith)]; ring
  have n1 : ‖2 * I * (k * (β - 1))‖ ≤ 2 * C₁ := by
    have := hB k hk
    rw [norm_mul, norm_mul k]; simpa using this
  have n2 : ‖β * (W1 k - 2 * I * k)‖ ≤ 10 := by
    rw [norm_mul]
    nlinarith [norm_nonneg β, norm_nonneg (W1 k - 2 * I * k)]
  have n3 : ‖2 * I * (k * (cexp (g k) - 1))‖ ≤ 2 * (C * Real.exp C) := by
    have : ‖k‖ * ‖cexp (g k) - 1‖ ≤ C * Real.exp C := by
      calc _ ≤ ‖k‖ * (‖g k‖ * Real.exp C) := by gcongr
        _ = (‖k‖ * ‖g k‖) * Real.exp C := by ring
        _ ≤ _ := by gcongr
    rw [norm_mul, norm_mul k]; simpa using this
  have n4 : ‖(W1 k - 2 * I * k) * (cexp (g k) - 1)‖ ≤ 10 * (C * Real.exp C) := by
    rw [norm_mul]
    gcongr
    exact he.trans (by gcongr)
  have n5 : ‖β * (2 * I * (k * (cexp (g k) - 1)) + (W1 k - 2 * I * k) * (cexp (g k) - 1))‖ ≤
      2 * (C * Real.exp C) + 10 * (C * Real.exp C) := by
    rw [norm_mul]
    calc _ ≤ 1 * (2 * (C * Real.exp C) + 10 * (C * Real.exp C)) := by
          gcongr
          exact (norm_add_le _ _).trans (add_le_add n3 n4)
      _ = _ := one_mul _
  rw [e]
  exact (norm_add₃_le).trans (add_le_add (add_le_add n1 n2) n5)

theorem outer_deriv {w g : ℂ → ℂ} (hK : ∀ κ ∈ K, 0 < κ) (h : OuterRep w K g) {κ : ℝ}
    (hκ : κ ∈ K) : w (κ * I) = 0 ∧ ∃ p : ℝ, 0 < p ∧
      deriv w (κ * I) = I * (p * ∏ κ' ∈ K.erase κ, (κ - κ') : ℝ) := by
  classical
  obtain ⟨δ, C, hδ, dg, sg, hC, hw⟩ := h
  have h0 := hK κ hκ
  set z : ℂ := κ * I
  have hz : z.im = κ := by simp [z]
  set f : ℂ → ℂ := fun k => numK (K.erase κ) k / denK K k * (W1 k * cexp (g k))
  have hf : ∀ k : ℂ, -δ < k.im → w k = (k - κ * I) * f k := fun k hk => by
    rw [hw k hk]
    simp only [f, numK]
    rw [← Finset.mul_prod_erase K _ hκ]; ring
  have o : IsOpen {k : ℂ | -δ < k.im} := isOpen_lt continuous_const continuous_im
  have hz' : z ∈ {k : ℂ | -δ < k.im} := by show -δ < z.im; rw [hz]; linarith
  have hd : denK K z ≠ 0 := denK_ne fun κ' h' => by rw [hz]; linarith [hK κ' h']
  have df : DifferentiableAt ℂ f z := by
    have d1 := dg.differentiableAt (o.mem_nhds hz')
    have d2 : DifferentiableAt ℂ W1 z := differentiableOn_W1.differentiableAt
      ((isOpen_lt continuous_const continuous_im).mem_nhds
        (show -3 < z.im by rw [hz]; linarith))
    exact (((differentiable_numK _) z).div ((differentiable_denK _) z) hd).mul (d2.mul d1.cexp)
  have hdw : HasDerivAt w (f z) z := by
    have h1 := ((hasDerivAt_id z).sub_const (κ * I : ℂ)).mul df.hasDerivAt
    have h2 : (1 : ℂ) * f z + (id z - κ * I) * deriv f z = f z := by simp [z]
    rw [h2] at h1
    exact h1.congr_of_eventuallyEq (eventually_of_mem (o.mem_nhds hz') fun k hk => by
      rw [hf k hk]; rfl)
  refine ⟨by rw [hf z hz']; simp [z], ?_⟩
  obtain ⟨p₁, hp₁, e₁⟩ := W1_im (y := κ) (by linarith)
  obtain ⟨p₂, hp₂, e₂⟩ := exp_im sg κ
  have hP : 0 < ∏ κ' ∈ K, (κ + κ') := Finset.prod_pos fun κ' h' => by linarith [hK κ' h']
  refine ⟨p₁ * p₂ / ∏ κ' ∈ K, (κ + κ'), by positivity, ?_⟩
  rw [hdw.deriv]
  simp only [f, z]
  rw [e₁, e₂, numK_im, denK_im, Finset.card_erase_of_mem hκ]
  have hP' : ((∏ κ' ∈ K, (κ + κ') : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hP.ne'
  obtain ⟨n, hn⟩ := Nat.exists_eq_add_one_of_ne_zero (Finset.card_pos.2 ⟨κ, hκ⟩).ne'
  rw [hn, Nat.add_sub_cancel, pow_succ]
  have hI : (I : ℂ) ^ n ≠ 0 := pow_ne_zero _ I_ne_zero
  generalize (∏ κ' ∈ K, (κ + κ') : ℝ) = P at *
  generalize (∏ κ' ∈ K.erase κ, (κ - κ') : ℝ) = P' at *
  push_cast
  field_simp
  linear_combination (-P' : ℂ) * I_sq

/-- Existence of the scattering data. -/
theorem exists_outerData (db : Differentiable ℂ b) (sb : ∀ k, b (-conj k) = conj (b k))
    (hb : StripDecay b) (hs : SignK b K) :
    ∃ w g : ℂ → ℂ, ScatData w b K ∧ OuterRep w K g := by
  have b0 : b 0 ≠ 0 := fun h => by have := hs.orig; rw [h] at this; simp at this
  obtain ⟨w, g, δ, C, hδ, hδK, dw, hw, sw, dg, sg, hC, hrep⟩ :=
    outer_entire db sb hb b0 hs.pos hs.zero
  have hR : OuterRep w K g := ⟨δ, C, hδ, dg, sg, hC, hrep⟩
  refine ⟨w, g, ⟨dw, db, fun k => ?_, sw, sb, ?_, hs.pos, fun k hk h0 => ?_, fun κ hκ => ?_,
    outer_asym hs.pos hR⟩, hR⟩
  · rw [hw, Ub]; ring
  · have e0 : (((0 : ℝ) : ℂ) * I) = 0 := by simp
    obtain ⟨p₁, hp₁, e₁⟩ := W1_im (y := 0) (by norm_num)
    obtain ⟨p₂, hp₂, e₂⟩ := exp_im sg 0
    have r := real_at_im sb 0
    have hw0 := hrep 0 (by simpa using hδ)
    have n1 := numK_im K 0
    have n2 := denK_im K 0
    simp only [e0] at e₁ e₂ n1 n2 r
    simp only [zero_sub, zero_add] at n1 n2
    have hP : 0 < ∏ κ ∈ K, κ := Finset.prod_pos hs.pos
    have hI : (I : ℂ) ^ K.card ≠ 0 := pow_ne_zero _ I_ne_zero
    have h1 := hw 0
    have h2 := hs.orig
    rw [n1, n2, e₁, e₂, mul_div_mul_right _ _ hI] at hw0
    set P := ∏ κ ∈ K, κ
    set P' := ∏ κ ∈ K, -κ
    have hw1 : w 0 = ((-(P' / P * (p₁ * p₂)) : ℝ) : ℂ) := by rw [hw0]; push_cast; ring
    rw [Ub, neg_zero, hw1, r] at h1
    rw [hw1, r]
    set β := (b 0).re
    have h3 : (-(P' / P * (p₁ * p₂))) * (-(P' / P * (p₁ * p₂))) = β * β := by
      have : ((((-(P' / P * (p₁ * p₂))) * (-(P' / P * (p₁ * p₂))) : ℝ)) : ℂ) = ((β * β : ℝ) : ℂ) := by
        push_cast at h1 ⊢; rw [h1]; ring
      exact_mod_cast this
    have h4 : 0 < β * (-(P' / P * (p₁ * p₂))) := by
      have : β * (-(P' / P * (p₁ * p₂))) = -(β * P') * (p₁ * p₂ / P) := by ring
      rw [this]
      exact mul_pos (by linarith) (by positivity)
    congr 1
    rcases mul_self_eq_mul_self_iff.1 h3 with h5 | h5
    · exact h5.symm
    · rw [h5] at h4; nlinarith [mul_self_nonneg β]
  · rw [hrep k (by linarith)] at h0
    have h1 : W1 k * cexp (g k) ≠ 0 := mul_ne_zero (W1_ne (by linarith)) (Complex.exp_ne_zero _)
    have h2 : denK K k ≠ 0 := denK_ne fun κ hκ => by linarith [hs.pos κ hκ]
    have h3 := (div_eq_zero_iff.1 ((mul_eq_zero.1 h0).resolve_right h1)).resolve_right h2
    obtain ⟨κ, hκ, h4⟩ := Finset.prod_eq_zero_iff.1 h3
    exact ⟨κ, hκ, sub_eq_zero.1 h4⟩
  · obtain ⟨h0, p, hp, h1⟩ := outer_deriv hs.pos hR hκ
    have h2 := hs.sign κ hκ
    set P := ∏ κ' ∈ K.erase κ, (κ - κ')
    set β := (b (κ * I)).re
    have hP : P ≠ 0 := fun h => by rw [h, mul_zero] at h2; exact lt_irrefl _ h2
    refine ⟨h0, β / (p * P), ?_, ?_⟩
    · have : β / (p * P) = (β * P) / (p * P ^ 2) := by field_simp
      rw [this]; positivity
    · rw [h1, real_at_im sb κ]
      change _ = I * (β : ℂ)
      have hP' : (P : ℂ) ≠ 0 := by exact_mod_cast hP
      have hp' : (p : ℂ) ≠ 0 := by exact_mod_cast hp.ne'
      push_cast; field_simp

end RapidDecay
