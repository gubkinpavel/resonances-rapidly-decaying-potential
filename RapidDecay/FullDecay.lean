module

public import RapidDecay.DerivSuff
public import RapidDecay.PowerNec

/-!
# Full resonance sets of the class `𝒲_δ`

Theorem 1.5, with eigenvalues and without them.
-/

@[expose] public section

noncomputable section

open scoped ComplexConjugate
open MeasureTheory Filter Topology Complex Set Metric

namespace RapidDecay

variable {S : ℂ → ℕ} {V : ℝ → ℝ} {q m : ℕ} {Q : Polynomial ℝ} {δ : ℝ} {K : Finset ℝ}

/-- `𝒰 - 4k²` is bounded in horizontal strips. -/
theorem DecayClass.H_bound (hδ : 0 < δ) (h : DecayClass δ V) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ k : ℂ, ‖wU V k - 4 * k ^ 2‖ ≤ Real.exp (C * (1 + |k.im|) ^ rho δ) := by
  obtain ⟨C, hC, hb⟩ := h.bJ_bound hδ
  refine ⟨2 * C, by positivity, fun k => ?_⟩
  have e : wU V k - 4 * k ^ 2 = bJ (cpx V) k * bJ (cpx V) (-k) := by
    rw [← wJ_unit (h.em hδ).ofReal k, wU]; ring
  have h1 := hb (-k)
  rw [neg_im, abs_neg] at h1
  rw [e, norm_mul]
  calc _ ≤ Real.exp (C * (1 + |k.im|) ^ rho δ) * Real.exp (C * (1 + |k.im|) ^ rho δ) := by
        gcongr; exact hb k
    _ = _ := by rw [← Real.exp_add]; ring_nf

/-- **Theorem 1.5** with eigenvalues. -/
theorem full_decay_iff_eigen' (hδ : 0 < δ) (hS : InLowerHalfPlane S) (hs : IsSymmetric S)
    (hK : ∀ κ ∈ K, 0 < κ) :
    (∃ V : ℝ → ℝ, DecayClass δ V ∧ res V = addEigen S K) ↔
      RectGrowth (addEigen S K) (rho δ) ∧
        (∃ m Q, Admissible (addEigen S K) ⌊rho δ / 2⌋₊ m Q (fun x => x ^ 2) ∧
          GapCondition S K ⌊rho δ / 2⌋₊ m Q) ∧
        PowerSumBounds δ (addEigen S K) := by
  constructor
  · rintro ⟨V, hV, hr⟩
    obtain ⟨Q, h1, h2, h3, h4⟩ := direct_set hδ hV hr hS hK
    have hE := hV.em hδ
    have hD : FullData (addEigen S K) δ (ordZero V) Q :=
      ⟨hδ, addEigen_im_ne hS hK, addEigen_symm hs K, hr ▸ discGrowth_of_decay hδ hV, ordZero_le_one hE, h1⟩
    have hL2 : Integrable fun x : ℝ => (1 + x ^ 2) ^ (0 : ℝ) * ‖bJ (cpx V) x‖ ^ 2 := by
      obtain ⟨C, -, hL⟩ := hV.lineL2 hδ
      simpa [ln] using (hL 0).1
    have hi := integrable_weight_logPot hδ hV le_rfl hr hD.im hD.symm h2 h3 hL2
    refine ⟨hr ▸ rectGrowth_res hδ hV, ⟨_, Q, ⟨hD.mle, h1, h3, by simpa using hi⟩, h4⟩,
      hD.powerSum_iff.2 ?_⟩
    obtain ⟨C1, hC1, hL⟩ := hV.lineL1 hδ
    obtain ⟨C2, hC2, hb⟩ := hV.H_bound hδ
    rw [h2] at hL hb
    refine hD.coeffBounds_of (C := max C1 C2) (le_max_of_le_left hC1) (fun y => ⟨(hL y).1, (hL y).2.trans
      (Real.exp_le_exp.2 ?_)⟩) fun k => (hb k).trans (Real.exp_le_exp.2 ?_)
    · gcongr; exact le_max_left _ _
    · gcongr; exact le_max_right _ _
  · rintro ⟨hR, ⟨m, Q, hA, hgap⟩, hP⟩
    have hD : FullData (addEigen S K) δ m Q :=
      ⟨hδ, addEigen_im_ne hS hK, addEigen_symm hs K, hR.disc, hA.1, hA.2.1⟩
    exact (full_decay_iff_deriv_eigen' hδ hS hs hK).2 ⟨hR.disc, m, Q, hA.1, hA.2.1, hA.2.2.1,
      hD.derivBounds hR hA (hD.powerSum_iff.1 hP), hgap⟩

/-- **Theorem 1.5.** -/
theorem full_decay_iff' (hδ : 0 < δ) (hS : InLowerHalfPlane S) (hs : IsSymmetric S) :
    (∃ V : ℝ → ℝ, DecayClass δ V ∧ NoEigenvalues V ∧ res V = S) ↔
      RectGrowth S (rho δ) ∧ (∃ m Q, Admissible S ⌊rho δ / 2⌋₊ m Q fun x => x ^ 2) ∧
        PowerSumBounds δ S := by
  rw [exists_noEigen_iff (fun V h => h.em hδ) hS, full_decay_iff_eigen' hδ hS hs (by simp),
    addEigen_empty]
  simp only [gapCondition_empty, and_true]

end RapidDecay
