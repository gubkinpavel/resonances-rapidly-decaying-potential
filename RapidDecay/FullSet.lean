module

public import RapidDecay.DirectL2
public import RapidDecay.Gevrey

/-!
# Potentials with a given function `𝒰`

The realization theorem in terms of multisets, the interlacing condition (10.1) for potentials, and
Proposition 9.4 with eigenvalues.
-/

@[expose] public section

noncomputable section

open scoped ComplexConjugate
open MeasureTheory Filter Topology Complex Set

namespace RapidDecay

variable {S : ℂ → ℕ} {V : ℝ → ℝ} {q m : ℕ} {Q : Polynomial ℝ} {δ C : ℝ} {K : Finset ℝ}

/-- The sign conditions on the real line. -/
theorem calU_sub_real (h : GenSum 2 q S) (hS : ∀ z, S z ≠ 0 → z.im ≠ 0) (hs : IsSymmetric S)
    (hm : m ≤ 1) (hg : ∀ x : ℝ, 0 < x → 0 ≤ logPot S q m Q x) (x : ℝ) :
    (calU S q m Q x - 4 * (x : ℂ) ^ 2).im = 0 ∧ 0 ≤ (calU S q m Q x - 4 * (x : ℂ) ^ 2).re := by
  have him : ∀ x : ℝ, (calU S q m Q x).im = 0 := fun x => by
    have := calU_conj hs q m Q x
    rw [conj_ofReal] at this
    exact conj_eq_iff_im.1 this.symm
  have e : ∀ x : ℝ, (4 * (x : ℂ) ^ 2) = ((4 * x ^ 2 : ℝ) : ℂ) := fun x => by push_cast; ring
  refine ⟨by rw [e, sub_im, ofReal_im, him, sub_zero], ?_⟩
  have hpos : ∀ x : ℝ, 0 < x → 0 ≤ (calU S q m Q x - 4 * (x : ℂ) ^ 2).re := fun x hx => by
    have h1 := exp_logPot h hS hm Q hx
    have h3 : ‖calU S q m Q x‖ = (calU S q m Q x).re := by
      conv_rhs => rw [calU_pos h hS hs m Q x]
      rw [ofReal_re]
    rw [e, sub_re, ofReal_re, ← h3, ← h1]
    nlinarith [Real.one_le_exp (hg x hx), sq_nonneg x]
  have hc : Continuous fun x : ℝ => (calU S q m Q x - 4 * (x : ℂ) ^ 2).re := by
    have := (differentiable_calU h m Q).continuous
    fun_prop
  have h0 : ∀ x : ℝ, 0 ≤ x → 0 ≤ (calU S q m Q x - 4 * (x : ℂ) ^ 2).re := fun x hx => by
    have hcl : IsClosed {x : ℝ | 0 ≤ (calU S q m Q x - 4 * (x : ℂ) ^ 2).re} :=
      isClosed_le continuous_const hc
    have : closure (Ioi (0 : ℝ)) ⊆ {x : ℝ | 0 ≤ (calU S q m Q x - 4 * (x : ℂ) ^ 2).re} :=
      hcl.closure_subset_iff.2 fun x hx => hpos x hx
    rw [closure_Ioi] at this
    exact this hx
  rcases le_total 0 x with hx | hx
  · exact h0 x hx
  · have := h0 (-x) (by linarith)
    rwa [ofReal_neg, calU_neg, neg_sq] at this

/-- The multiset is determined by `𝒰` and the points in the upper half-plane. -/
theorem res_eq_of_wU (hV : EM V) (h : GenSum 2 q S) (hS : ∀ z, S z ≠ 0 → z.im ≠ 0)
    (hup : ∀ z : ℂ, 0 < z.im → S z = if z.re = 0 ∧ z.im ∈ K then 1 else 0)
    (hU : ∀ k, wU V k = calU S q m Q k)
    (hw : ∀ k : ℂ, 0 < k.im → (wJ (cpx V) k = 0 ↔ ∃ κ ∈ K, k = κ * I)) : res V = S := by
  have up : ∀ z : ℂ, 0 < z.im → res V z = S z := fun z hz => by
    have hz0 : z ≠ 0 := by rintro rfl; simp at hz
    rw [hup z hz]
    split_ifs with hc
    · have e : z = (z.im : ℂ) * I := by apply Complex.ext <;> simp [hc.1]
      have h1 := analyticOrderAt_wJ_upper hV hz ((hw _ (by simpa using hz)).2 ⟨_, hc.2, rfl⟩)
      rw [← e] at h1
      rw [res_eq hV hz0, h1]; rfl
    · rw [res_eq_zero_iff hV hz0]
      intro h0
      obtain ⟨κ, hκ, rfl⟩ := (hw z hz).1 h0
      exact hc (by simpa using hκ)
  funext z
  rcases lt_trichotomy z.im 0 with hz | hz | hz
  · have hz0 : z ≠ 0 := by rintro rfl; simp at hz
    have h1 := wU_order hV z
    rw [show wU V = calU S q m Q from funext hU, calU_order h m Q hz0, ← res_eq hV hz0,
      ← res_eq hV (neg_ne_zero.2 hz0)] at h1
    have h2 := up (-z) (by simpa using hz)
    have h3 : S z + S (-z) = res V z + res V (-z) := by exact_mod_cast h1
    omega
  · rw [not_ne_iff.1 fun h1 => res_im_ne_zero hV h1 hz, not_ne_iff.1 fun h1 => hS z h1 hz]
  · exact up z hz

/-- **Realization of multisets.** -/
theorem realize_set (hδ : 0 < δ) (h : GenSum 2 q S) (hS : ∀ z, S z ≠ 0 → z.im ≠ 0)
    (hs : IsSymmetric S) (hup : ∀ z : ℂ, 0 < z.im → S z = if z.re = 0 ∧ z.im ∈ K then 1 else 0)
    (hpos : ∀ κ ∈ K, 0 < κ) (hm : m ≤ 1) (hg : ∀ x : ℝ, 0 < x → 0 ≤ logPot S q m Q x) (hC : 0 ≤ C)
    (hL : LineL1 (fun k => calU S q m Q k - 4 * k ^ 2) δ C)
    (hgap : Interlaced K fun y => calU S q m Q (y * I) + 4 * (y : ℂ) ^ 2 = 0) :
    ∃ V : ℝ → ℝ, DecayClass δ V ∧ res V = S ∧ ∀ k, wU V k = calU S q m Q k := by
  have e : ∀ y : ℝ, calU S q m Q (y * I) - 4 * ((y : ℂ) * I) ^ 2 =
      calU S q m Q (y * I) + 4 * (y : ℂ) ^ 2 := fun y => by rw [mul_pow, I_sq]; ring
  obtain ⟨V, hV, h1, h2⟩ := realize (K := K) (H := fun k => calU S q m Q k - 4 * k ^ 2) hδ
    ((differentiable_calU h m Q).sub (by fun_prop : Differentiable ℂ fun k : ℂ => 4 * k ^ 2))
    (fun z => by simp only [calU_neg, neg_sq]) (calU_sub_real h hS hs hm hg) hC hL hpos (fun κ hκ => by
      rw [add_sub_cancel]
      have hκ0 := hpos κ hκ
      have hk : (κ : ℂ) * I ≠ 0 := by simp [hκ0.ne']
      have h3 := hup (κ * I) (by simpa using hκ0)
      rw [ite_eq_left (by simpa using hκ)] at h3
      by_contra hne
      have h4 := ((differentiable_calU h m Q).analyticAt ((κ : ℂ) * I)).analyticOrderAt_eq_zero.2 hne
      rw [calU_order h m Q hk, h3] at h4
      norm_cast at h4
      omega) (fun a ha b hb hab hn => by simpa only [e] using hgap a ha b hb hab hn)
  have hU : ∀ k, wU V k = calU S q m Q k := fun k => by rw [h1]; ring
  exact ⟨V, hV, res_eq_of_wU (hV.em hδ) h hS hup hU h2, hU⟩

end RapidDecay
