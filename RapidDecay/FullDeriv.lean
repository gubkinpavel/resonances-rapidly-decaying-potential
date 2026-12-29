module

public import RapidDecay.FullSet
public import RapidDecay.GapNecessity

/-!
# Full resonance sets: bounds on the derivatives

Proposition 9.4, with eigenvalues allowed as in Theorem A.2.
-/

@[expose] public section

noncomputable section

open scoped ComplexConjugate
open MeasureTheory Filter Topology Complex Set

namespace RapidDecay

variable {S : ℂ → ℕ} {V : ℝ → ℝ} {q m : ℕ} {Q : Polynomial ℝ} {δ C : ℝ} {K : Finset ℝ}

theorem addEigen_empty (S : ℂ → ℕ) : addEigen S ∅ = S := by funext z; simp [addEigen]

theorem addEigen_up (hS : InLowerHalfPlane S) (K : Finset ℝ) (z : ℂ) (hz : 0 < z.im) :
    addEigen S K z = if z.re = 0 ∧ z.im ∈ K then 1 else 0 := by
  have : S z = 0 := not_ne_iff.1 fun h => absurd (hS z h) (not_lt.2 hz.le)
  rw [addEigen, this, zero_add]

theorem addEigen_im_ne (hS : InLowerHalfPlane S) (hK : ∀ κ ∈ K, 0 < κ) (z : ℂ)
    (hz : addEigen S K z ≠ 0) : z.im ≠ 0 := fun h0 => hz (by
  have h1 : S z = 0 := not_ne_iff.1 fun h => absurd (hS z h) (by rw [h0]; exact lt_irrefl _)
  have h2 : ¬ (z.re = 0 ∧ z.im ∈ K) := fun h => absurd (hK _ h.2) (by rw [h0]; exact lt_irrefl _)
  rw [addEigen, h1, ite_eq_right h2])

theorem addEigen_symm (hs : IsSymmetric S) (K : Finset ℝ) : IsSymmetric (addEigen S K) := fun z => by
  simp [addEigen, hs z]

theorem genSum_of_discGrowth (hδ : 0 < δ) (h : DiscGrowth S (rho δ)) : GenSum 2 ⌊rho δ / 2⌋₊ S :=
  h.genSum (by linarith [one_le_rho hδ]) (by
    have := Nat.lt_floor_add_one (rho δ / 2); push_cast; linarith)

theorem mem_iff_of_res (hV : EM V) (hr : res V = addEigen S K) (hS : InLowerHalfPlane S)
    (hK : ∀ κ ∈ K, 0 < κ) (κ : ℝ) : κ ∈ K ↔ 0 < κ ∧ wJ (cpx V) (κ * I) = 0 := by
  have key : 0 < κ → (κ ∈ K ↔ wJ (cpx V) (κ * I) = 0) := fun h0 => by
    have h1 : (κ : ℂ) * I ≠ 0 := by simp [h0.ne']
    have h2 := res_eq_zero_iff hV h1
    rw [hr, addEigen_up hS K _ (by simpa using h0)] at h2
    simp only [mul_re, ofReal_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self, mul_im,
      add_zero, true_and] at h2
    by_cases hκ : κ ∈ K
    · simp only [hκ, ite_true, one_ne_zero, false_iff, not_not] at h2
      exact ⟨fun _ => h2, fun _ => hκ⟩
    · simp only [hκ, ite_false, true_iff] at h2
      exact ⟨fun h => absurd h hκ, fun h => absurd h h2⟩
  exact ⟨fun h => ⟨hK κ h, (key (hK κ h)).1 h⟩, fun h => (key h.1).2 h.2⟩

theorem logPot_res_nonneg (hV : EM V) {σ : ℝ} (hσ : 0 ≤ σ) (hg : ExpGrowth (wJ (cpx V)) σ)
    (h : wU V = calU (res V) ⌊σ / 2⌋₊ (ordZero V) Q) {x : ℝ} (hx : 0 < x) :
    0 ≤ logPot (res V) ⌊σ / 2⌋₊ (ordZero V) Q x := by
  have h1 := exp_logPot_res hV hσ hg h hx
  have h2 := four_sq_le_norm_wJ hV x
  rw [← Real.one_le_exp_iff, h1, le_div_iff₀ (by positivity)]
  linarith

/-- The direct problem in terms of the multiset. -/
theorem direct_set (hδ : 0 < δ) (hV : DecayClass δ V) (hr : res V = addEigen S K)
    (hS : InLowerHalfPlane S) (hK : ∀ κ ∈ K, 0 < κ) :
    ∃ Q : Polynomial ℝ, Q.natDegree ≤ ⌊rho δ / 2⌋₊ ∧
      wU V = calU (addEigen S K) ⌊rho δ / 2⌋₊ (ordZero V) Q ∧
      (∀ x : ℝ, 0 < x → 0 ≤ logPot (addEigen S K) ⌊rho δ / 2⌋₊ (ordZero V) Q x) ∧
      GapCondition S K ⌊rho δ / 2⌋₊ (ordZero V) Q := by
  have hE := hV.em hδ
  have h0 : 0 ≤ rho δ := by linarith [one_lt_rho hδ]
  obtain ⟨Q, h1, h2⟩ := wU_eq_calU hE h0 (hV.expGrowth_wJ hδ)
  have h3 := fun x hx => logPot_res_nonneg hE h0 (hV.expGrowth_wJ hδ) h2 (x := x) hx
  rw [hr] at h2 h3
  refine ⟨Q, h1, h2, h3, ?_⟩
  have h4 := interlaced_wU hE (mem_iff_of_res hE hr hS hK)
  rw [h2] at h4
  exact h4

theorem discGrowth_of_decay (hδ : 0 < δ) (hV : DecayClass δ V) : DiscGrowth (res V) (rho δ) :=
  discGrowth_res (hV.em hδ) (by linarith [one_lt_rho hδ]) (hV.expGrowth_wJ hδ)

/-- **Proposition 9.4** with eigenvalues. -/
theorem full_decay_iff_deriv_eigen' (hδ : 0 < δ) (hS : InLowerHalfPlane S) (hs : IsSymmetric S)
    (hK : ∀ κ ∈ K, 0 < κ) :
    (∃ V : ℝ → ℝ, DecayClass δ V ∧ res V = addEigen S K) ↔
      DiscGrowth (addEigen S K) (rho δ) ∧ ∃ m Q, m ≤ 1 ∧ Q.natDegree ≤ ⌊rho δ / 2⌋₊ ∧
        (∀ x : ℝ, 0 < x → 0 ≤ logPot (addEigen S K) ⌊rho δ / 2⌋₊ m Q x) ∧
        DerivBounds δ (addEigen S K) ⌊rho δ / 2⌋₊ m Q ∧
        GapCondition S K ⌊rho δ / 2⌋₊ m Q := by
  constructor
  · rintro ⟨V, hV, hr⟩
    obtain ⟨Q, h1, h2, h3, h4⟩ := direct_set hδ hV hr hS hK
    refine ⟨hr ▸ discGrowth_of_decay hδ hV, _, Q, ordZero_le_one (hV.em hδ), h1, h3, ?_, h4⟩
    obtain ⟨C, hC, hL⟩ := hV.lineL1 hδ
    rw [h2] at hL
    exact hL.deriv_bounds hδ ((h2 ▸ differentiable_wU (hV.em hδ)).sub (by fun_prop)) hC
  · rintro ⟨hD, m, Q, hm, -, hg, ⟨C, hB⟩, hgap⟩
    have hG := genSum_of_discGrowth hδ hD
    obtain ⟨C', hC', hL⟩ := lineL1_of_deriv (C := C)
      (F := fun k => calU (addEigen S K) ⌊rho δ / 2⌋₊ m Q k - 4 * k ^ 2) hδ
      ((differentiable_calU hG m Q).sub (by fun_prop)) hB
    obtain ⟨V, hV, hr, -⟩ := realize_set hδ hG (addEigen_im_ne hS hK) (addEigen_symm hs K)
      (addEigen_up hS K) hK hm hg hC' hL hgap
    exact ⟨V, hV, hr⟩

theorem noEigenvalues_iff_res (hV : EM V) : NoEigenvalues V ↔ InLowerHalfPlane (res V) := by
  rw [noEigenvalues_iff hV]
  constructor
  · intro h z hz
    rcases lt_trichotomy z.im 0 with h1 | h1 | h1
    · exact h1
    · exact absurd h1 (res_im_ne_zero hV hz)
    · have hz0 : z ≠ 0 := by rintro rfl; simp at h1
      exact absurd ((res_eq_zero_iff hV hz0).2 (h z h1)) hz
  · intro h z hz
    have hz0 : z ≠ 0 := by rintro rfl; simp at hz
    exact (res_eq_zero_iff hV hz0).1 (not_ne_iff.1 fun h1 => absurd (h z h1) (not_lt.2 hz.le))

/-- Removal of the condition on the eigenvalues. -/
theorem exists_noEigen_iff {P : (ℝ → ℝ) → Prop} (hP : ∀ V, P V → EM V) (hS : InLowerHalfPlane S) :
    (∃ V : ℝ → ℝ, P V ∧ NoEigenvalues V ∧ res V = S) ↔ ∃ V : ℝ → ℝ, P V ∧ res V = addEigen S ∅ := by
  rw [addEigen_empty]
  constructor
  · rintro ⟨V, h1, -, h3⟩; exact ⟨V, h1, h3⟩
  · rintro ⟨V, h1, h3⟩; exact ⟨V, h1, (noEigenvalues_iff_res (hP V h1)).2 (h3 ▸ hS), h3⟩

theorem gapCondition_empty (S : ℂ → ℕ) (q m : ℕ) (Q : Polynomial ℝ) : GapCondition S ∅ q m Q :=
  fun _ h => absurd h (Finset.notMem_empty _)

/-- **Proposition 9.4.** -/
theorem full_decay_iff_deriv' (hδ : 0 < δ) (hS : InLowerHalfPlane S) (hs : IsSymmetric S) :
    (∃ V : ℝ → ℝ, DecayClass δ V ∧ NoEigenvalues V ∧ res V = S) ↔
      DiscGrowth S (rho δ) ∧ ∃ m Q, m ≤ 1 ∧ Q.natDegree ≤ ⌊rho δ / 2⌋₊ ∧
        (∀ x : ℝ, 0 < x → 0 ≤ logPot S ⌊rho δ / 2⌋₊ m Q x) ∧
        DerivBounds δ S ⌊rho δ / 2⌋₊ m Q := by
  rw [exists_noEigen_iff (fun V h => h.em hδ) hS, full_decay_iff_deriv_eigen' hδ hS hs (by simp),
    addEigen_empty]
  simp only [gapCondition_empty, and_true]

end RapidDecay
