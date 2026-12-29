module

public import RapidDecay.Moments

/-!
# The classes of potentials

Compactly supported potentials in `L²(ℝ)` belong to the class `𝒲_δ`, and potentials of the class
`𝒲_δ` have finite exponential moments (1.5).
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology Set

namespace RapidDecay

variable {V : ℝ → ℝ} {δ : ℝ}

/-- Condition (1.5) is the condition `EM` of the library. -/
theorem expMoments_iff : ExpMoments V ↔ EM V := by
  constructor
  · intro h
    have hm : AEStronglyMeasurable V := by
      have h1 : AEStronglyMeasurable (fun t : ℝ => V t * Real.exp (1 * |t|)) := (h 1 one_pos).1
      have h2 : Continuous fun t : ℝ => Real.exp (-|t|) := by fun_prop
      refine (h1.mul h2.aestronglyMeasurable).congr (Eventually.of_forall fun t => ?_)
      simp only [Pi.mul_apply, one_mul]
      rw [mul_assoc, ← Real.exp_add]; simp
    refine ⟨hm, fun b => ?_⟩
    have hc : Continuous fun t : ℝ => Real.exp (b * |t|) := by fun_prop
    refine (h (|b| + 1) (by positivity)).norm.mono' (hm.norm.mul hc.aestronglyMeasurable)
      (Eventually.of_forall fun t => ?_)
    simp only [norm_mul, Real.norm_eq_abs, abs_abs, Real.abs_exp]
    have := le_abs_self b
    gcongr
    linarith
  · intro h v _
    refine (integrable_norm_iff (h.1.mul (Continuous.aestronglyMeasurable (by fun_prop)))).1 ?_
    refine (h.2 v).congr (Eventually.of_forall fun t => ?_)
    simp

theorem sq_integrable (hV : MemLp V 2) : Integrable fun x => V x ^ 2 := by
  simpa using hV.integrable_sq

/-- `𝒦 ⊂ 𝒲_δ`. -/
theorem CompactClass.decayClass (hδ : 0 < δ) (h : CompactClass V) : DecayClass δ V := by
  obtain ⟨hV, R, hR⟩ := h
  refine ⟨hV, 1, one_pos, ?_⟩
  have hm : Measurable fun x : ℝ => Real.exp (1 * |x| ^ (1 + δ)) := by fun_prop
  refine ((sq_integrable hV).mul_const (Real.exp (|R| ^ (1 + δ)))).mono'
    ((sq_integrable hV).1.mul hm.aestronglyMeasurable) ?_
  filter_upwards [hR] with x hx
  rw [Real.norm_of_nonneg (by positivity), one_mul]
  rcases le_or_gt R |x| with h | h
  · simp [hx h]
  · have := h.le.trans (le_abs_self R)
    gcongr

/-- `a t ≤ c t^{1+δ} + C` for `t ≥ 0`. -/
theorem linear_le_rpow (hδ : 0 < δ) {a c : ℝ} (ha : 0 ≤ a) (hc : 0 < c) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, 0 ≤ t → a * t ≤ c * t ^ (1 + δ) + C := by
  set t₀ := (a / c) ^ (1 / δ)
  have h0 : 0 ≤ t₀ := by positivity
  refine ⟨a * t₀, by positivity, fun t ht => ?_⟩
  rcases le_total t t₀ with h | h
  · have : a * t ≤ a * t₀ := by gcongr
    have : 0 ≤ c * t ^ (1 + δ) := by positivity
    linarith
  · have h1 : a / c ≤ t ^ δ := by
      calc a / c = t₀ ^ δ := by
            rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hδ.ne', Real.rpow_one]
        _ ≤ _ := by gcongr
    have h2 : t ^ (1 + δ) = t * t ^ δ := by
      rw [Real.rpow_add_of_nonneg ht zero_le_one hδ.le, Real.rpow_one]
    rw [div_le_iff₀ hc] at h1
    have h3 := mul_le_mul_of_nonneg_left h1 ht
    rw [h2]
    have : 0 ≤ a * t₀ := by positivity
    linarith

/-- Potentials of the class `𝒲_δ` satisfy (1.5). -/
theorem DecayClass.expMoments (hδ : 0 < δ) (h : DecayClass δ V) : ExpMoments V := by
  obtain ⟨hV, c, hc, hi⟩ := h
  intro v hv
  obtain ⟨C, -, hC⟩ := linear_le_rpow hδ (a := 2 * v + 1) (by positivity) hc
  have hm : Continuous fun t : ℝ => Real.exp (v * |t|) := by fun_prop
  refine (hi.add (integrable_exp_neg_abs'.const_mul (Real.exp C))).mono'
    (hV.aestronglyMeasurable.mul hm.aestronglyMeasurable) (Eventually.of_forall fun t => ?_)
  simp only [norm_mul, Real.norm_eq_abs, Real.abs_exp, Pi.add_apply]
  set E := Real.exp (c * |t| ^ (1 + δ) / 2)
  have hE : 0 < E := Real.exp_pos _
  have e1 : Real.exp (c * |t| ^ (1 + δ)) = E ^ 2 := by
    rw [← Real.exp_natCast_mul]; push_cast; ring_nf
  have e2 : (Real.exp (v * |t|) / E) ^ 2 ≤ Real.exp C * Real.exp (-|t|) := by
    rw [div_pow, ← e1, ← Real.exp_natCast_mul, ← Real.exp_sub, ← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    have := hC |t| (abs_nonneg t)
    push_cast
    linarith
  have e3 : |V t| * Real.exp (v * |t|) = (|V t| * E) * (Real.exp (v * |t|) / E) := by
    field_simp
  have e4 := two_mul_le_add_sq (|V t| * E) (Real.exp (v * |t|) / E)
  have e5 : 0 ≤ (|V t| * E) * (Real.exp (v * |t|) / E) := by positivity
  rw [e1, e3]
  rw [mul_pow, sq_abs] at e4
  linarith

theorem DecayClass.em (hδ : 0 < δ) (h : DecayClass δ V) : EM V :=
  expMoments_iff.1 (h.expMoments hδ)

theorem CompactClass.em (h : CompactClass V) : EM V := (h.decayClass one_pos).em one_pos

theorem IsClass.em {𝒞 : (ℝ → ℝ) → Prop} (h𝒞 : IsClass 𝒞) (h : 𝒞 V) : EM V := by
  rcases h𝒞 with rfl | ⟨δ, hδ, rfl⟩
  · exact h.em
  · exact h.em hδ

end RapidDecay
