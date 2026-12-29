module

public import RapidDecay.InverseL2
public import RapidDecay.FullDeriv
public import RapidDecay.Transmission

/-!
# Potentials without eigenvalues for numerators that decay in strips
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Complex Set Topology
open scoped ComplexConjugate

namespace RapidDecay

variable {b : ℂ → ℂ} {S : ℂ → ℕ} {V : ℝ → ℝ}

/-- The potential of a numerator `b` with `b(0) < 0`, and its bound by the values of `b` on lines. -/
theorem exists_line_potential (db : Differentiable ℂ b) (sb : ∀ k, b (-conj k) = conj (b k))
    (hb : StripDecay b) (b0 : (b 0).re < 0) :
    ∃ V : ℝ → ℝ, Continuous V ∧ EM V ∧ NoEigenvalues V ∧ (∀ k, wU V k = Ub b k) ∧
      (∀ k : ℂ, 0 < k.im → wJ (cpx V) k ≠ 0) ∧ bJ (cpx V) = b ∧
      ∀ Y S : ℝ, 1 ≤ Y → 0 ≤ S → (∀ u, ‖b (ln Y u)‖ ≤ S * ((1 + ‖ln Y u‖) ^ 3)⁻¹) →
        (∀ u, ‖b (-ln Y u)‖ ≤ S * ((1 + ‖ln Y u‖) ^ 3)⁻¹) →
        ∀ x, S * Real.exp (-2 * Y * x) ≤ 1 / 4 →
          |V x| ≤ 16 * Real.pi * (S * Real.exp (-2 * Y * x)) ∧
          |V (-x)| ≤ 16 * Real.pi * (S * Real.exp (-2 * Y * x)) := by
  have hs : SignK b ∅ := ⟨by simp, by simp, by simp, by simpa using b0⟩
  obtain ⟨w, g, h, hR⟩ := exists_outerData db sb hb hs
  obtain ⟨V, hV, hVs, ew, eb, hr, hl⟩ := h.exists_potential hb
  have wne : ∀ k : ℂ, 0 < k.im → w k ≠ 0 := fun k hk h0 => by
    obtain ⟨κ, hκ, -⟩ := h.zeros k hk h0
    simp at hκ
  have hE := hVs.em
  refine ⟨V, hV, hE, (noEigenvalues_iff_res hE).2 fun z hz => ?_, fun k => ?_, by rwa [ew], eb,
    fun Y S hY hS h1 h2 x hx => ?_⟩
  · by_contra hn
    rcases (not_lt.1 hn).lt_or_eq with h1 | h1
    · have hz0 : z ≠ 0 := by rintro rfl; simp at h1
      rw [Ne, res_eq_zero_iff hE hz0, ew, not_not] at hz
      exact wne z h1 hz
    · exact res_im_ne_zero hE hz h1.symm
  · have := h.unit k
    rw [wU, ew, Ub]; linear_combination this
  · have lower : ∀ k : ℂ, 1 ≤ k.im → 1 + ‖k‖ ≤ ‖w k‖ := fun k hk => by
      have h3 := outer_lower h hR (k := k) (by linarith)
      obtain ⟨δ, C, hδ, -, -, -, hrep⟩ := hR
      rw [hrep k (by linarith), numK, denK]
      simp only [Finset.prod_empty, div_one, one_mul]
      have : 1 ≤ ‖k‖ := hk.trans ((le_abs_self _).trans (abs_im_le_norm k))
      linarith
    have hT : topY ∅ ≤ Y := by simpa [topY] using hY
    have lb : ∀ b' : ℂ → ℂ, (∀ u, ‖b' (ln Y u)‖ ≤ S * ((1 + ‖ln Y u‖) ^ 3)⁻¹) →
        LineBound w b' Y S := fun b' hb' u => by
      have h3 := lower (ln Y u) (by simpa using hY)
      have p : 0 < 1 + ‖ln Y u‖ := by positivity
      rw [norm_div, div_le_iff₀ (p.trans_le h3)]
      calc _ ≤ S * ((1 + ‖ln Y u‖) ^ 3)⁻¹ := hb' u
        _ = S * ((1 + ‖ln Y u‖) ^ 4)⁻¹ * (1 + ‖ln Y u‖) := by field_simp
        _ ≤ _ := mul_le_mul_of_nonneg_left h3 (by positivity)
    exact ⟨hr Y S hT (lb _ h1) x hx, hl Y S hT (lb _ h2) x hx⟩

/-- Zeros of `4k² + b(k) b(-k)` in the lower half-plane are resonances. -/
theorem le_res_of_order (hV : EM V) (hU : ∀ k, wU V k = Ub b k)
    (hne : ∀ k : ℂ, 0 < k.im → wJ (cpx V) k ≠ 0) (hS : InLowerHalfPlane S)
    (h : ∀ z, (S z : ℕ∞) ≤ analyticOrderAt (Ub b) z) : S ≤ res V := fun z => by
  by_cases hz : S z = 0
  · rw [hz]; exact Nat.zero_le _
  have h1 := hS z hz
  have hz0 : z ≠ 0 := by rintro rfl; simp at h1
  have h2 := h z
  rw [← show wU V = Ub b from funext hU, wU_order hV z, ← res_eq hV hz0,
    ← res_eq hV (neg_ne_zero.2 hz0)] at h2
  have h3 : res V (-z) = 0 := by
    rw [res_eq_zero_iff hV (neg_ne_zero.2 hz0)]
    exact hne _ (by simpa using h1)
  rw [h3, add_zero] at h2
  exact_mod_cast h2

end RapidDecay
