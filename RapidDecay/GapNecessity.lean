module

public import RapidDecay.Norming
public import RapidDecay.OfPotential
public import RapidDecay.Transmission

/-!
# Necessity of the interlacing condition

Between two neighbouring zeros `iκ', iκ` of the Jost function there is a zero of
`w(iy) w(-iy) + 4y²`, since the norming constants are positive.
-/

@[expose] public section

noncomputable section

open scoped ComplexConjugate
open MeasureTheory Filter Topology Complex Set

namespace RapidDecay

variable {V : ℝ → ℝ} {K : Finset ℝ}

theorem exists_zero_between {f : ℝ → ℝ} {a b A B : ℝ} (hab : a < b) (hc : Continuous f)
    (ha : HasDerivAt f A a) (hb : HasDerivAt f B b) (fa : f a = 0) (fb : f b = 0) (hA : 0 < A)
    (hB : 0 < B) : ∃ c ∈ Ioo a b, f c = 0 := by
  have h1 : ∀ᶠ x in 𝓝[>] a, 0 < f x := by
    have := (hasDerivAt_iff_tendsto_slope.1 ha).eventually_const_lt hA
    have hs : Ioi a ⊆ {a}ᶜ := fun x hx => (mem_Ioi.1 hx).ne'
    filter_upwards [nhdsWithin_mono a hs this, self_mem_nhdsWithin]
      with x hx hx'
    have hx' : a < x := hx'
    rw [slope_def_field, fa, sub_zero] at hx
    exact (div_pos_iff_of_pos_right (by linarith)).1 hx
  have h2 : ∀ᶠ x in 𝓝[<] b, f x < 0 := by
    have := (hasDerivAt_iff_tendsto_slope.1 hb).eventually_const_lt hB
    have hs : Iio b ⊆ {b}ᶜ := fun x hx => (mem_Iio.1 hx).ne
    filter_upwards [nhdsWithin_mono b hs this, self_mem_nhdsWithin]
      with x hx hx'
    have hx' : x < b := hx'
    rw [slope_def_field, fb, sub_zero] at hx
    rcases div_pos_iff.1 hx with h | h
    · linarith [h.2]
    · exact h.1
  obtain ⟨x, hx, hx'⟩ := (h1.and (Ioo_mem_nhdsGT (show a < (a + b) / 2 by linarith))).exists
  obtain ⟨y, hy, hy'⟩ := (h2.and (Ioo_mem_nhdsLT (show (a + b) / 2 < b by linarith))).exists
  obtain ⟨c, hc1, hc2⟩ := intermediate_value_Icc' (show x ≤ y by linarith [hx'.2, hy'.1])
    hc.continuousOn ⟨hy.le, hx.le⟩
  exact ⟨c, ⟨hx'.1.trans_le hc1.1, hc1.2.trans_lt hy'.2⟩, hc2⟩

theorem real_on_axis {f : ℂ → ℂ} (h : ∀ k, f (-conj k) = conj (f k)) (y : ℝ) :
    f (y * I) = ((f (y * I)).re : ℂ) := by
  have := h (y * I)
  have e : -conj ((y : ℂ) * I) = y * I := by simp
  rw [e] at this
  exact (conj_eq_iff_re.1 this.symm).symm

theorem hasDerivAt_axis {f : ℂ → ℂ} (df : Differentiable ℂ f) (y : ℝ) :
    HasDerivAt (fun y : ℝ => (f (y * I)).re) (deriv f (y * I) * I).re y := by
  have h1 : HasDerivAt (fun y : ℝ => (y : ℂ) * I) I y := by
    simpa using (ofRealCLM.hasDerivAt (x := y)).mul_const I
  exact reCLM.hasFDerivAt.comp_hasDerivAt y ((df _).hasDerivAt.comp y h1)

/-- **Necessity of (10.1).** -/
theorem interlaced_wU (hV : EM V) (hK : ∀ κ : ℝ, κ ∈ K ↔ 0 < κ ∧ wJ (cpx V) (κ * I) = 0) :
    Interlaced K fun y => wU V (y * I) + 4 * (y : ℂ) ^ 2 = 0 := by
  intro a ha b hb hab hn
  have dw := differentiable_wJ hV.ofReal
  have db := differentiable_bJ hV.ofReal
  have rb := real_on_axis (bJ_conj V)
  have rw' := real_on_axis (wJ_conj V)
  set β : ℝ → ℝ := fun y => (bJ (cpx V) (y * I)).re
  have hax : Continuous fun y : ℝ => (y : ℂ) * I := by fun_prop
  have cβ : Continuous β := continuous_re.comp (db.continuous.comp hax)
  have key : ∀ y : ℝ, wU V (y * I) + 4 * (y : ℂ) ^ 2 =
      bJ (cpx V) (y * I) * bJ (cpx V) (-(y * I)) := fun y => by
    have := wJ_unit hV.ofReal ((y : ℂ) * I)
    rw [wU]
    linear_combination this + 4 * (y : ℂ) ^ 2 * I_sq
  -- the derivative of the Jost function at a zero
  have hder : ∀ κ ∈ K, β κ ≠ 0 ∧ ∃ t : ℝ, 0 < t ∧
      HasDerivAt (fun y : ℝ => (wJ (cpx V) (y * I)).re) (-t * β κ) κ := fun κ hκ => by
    obtain ⟨h0, h1⟩ := (hK κ).1 hκ
    constructor
    · intro h2
      have h3 := key κ
      rw [wU, h1, rb κ, show (bJ (cpx V) (κ * I)).re = 0 from h2] at h3
      simp [h0.ne'] at h3
    · obtain ⟨N, hN, h2⟩ := norming hV h0 h1
      refine ⟨N⁻¹, by positivity, (hasDerivAt_axis dw κ).congr_deriv ?_⟩
      have h3 : deriv (wJ (cpx V)) (κ * I) * I = ((-N⁻¹ * β κ : ℝ) : ℂ) := by
        have hN' : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
        refine mul_left_cancel₀ hN' ?_
        rw [← mul_assoc, h2, rb κ]
        simp only [β]
        generalize (bJ (cpx V) (κ * I)).re = r
        push_cast
        field_simp
        linear_combination (r : ℂ) * I_sq
      rw [h3, ofReal_re]
  obtain ⟨a0, s, hs, da⟩ := hder a ha
  obtain ⟨b0, t, ht, db'⟩ := hder b hb
  have hab0 := ((hK a).1 ha).1
  suffices h : ∃ y ∈ Ioo a b, β y = 0 by
    obtain ⟨y, hy, h0⟩ := h
    refine ⟨y, hy.1, hy.2, ?_⟩
    change wU V (y * I) + 4 * (y : ℂ) ^ 2 = 0
    rw [key, rb y, show (bJ (cpx V) (y * I)).re = 0 from h0]
    simp
  have fa : (wJ (cpx V) (a * I)).re = 0 := by rw [((hK a).1 ha).2]; rfl
  have fb : (wJ (cpx V) (b * I)).re = 0 := by rw [((hK b).1 hb).2]; rfl
  have cw : Continuous fun y : ℝ => (wJ (cpx V) (y * I)).re :=
    continuous_re.comp (dw.continuous.comp hax)
  have hno : ¬ ∃ c ∈ Ioo a b, (wJ (cpx V) (c * I)).re = 0 := by
    rintro ⟨c, hc, h0⟩
    refine hn c ((hK c).2 ⟨hab0.trans hc.1, ?_⟩) hc
    rw [rw' c, h0]; rfl
  rcases a0.lt_or_gt with h1 | h1 <;> rcases b0.lt_or_gt with h2 | h2
  · exact absurd (exists_zero_between hab cw da db' fa fb (by nlinarith) (by nlinarith)) hno
  · exact intermediate_value_Ioo hab.le cβ.continuousOn ⟨h1, h2⟩
  · exact intermediate_value_Ioo' hab.le cβ.continuousOn ⟨h2, h1⟩
  · refine absurd (exists_zero_between hab cw.neg da.neg db'.neg (by simp [fa]) (by simp [fb])
      (by nlinarith) (by nlinarith)) ?_
    rintro ⟨c, hc, h0⟩
    exact hno ⟨c, hc, neg_eq_zero.1 h0⟩

end RapidDecay
