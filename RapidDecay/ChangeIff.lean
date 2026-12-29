module

public import RapidDecay.Change

/-!
# Theorem 1.8 and its version with eigenvalues: the criterion
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Complex Set Topology
open scoped ComplexConjugate

namespace RapidDecay

variable {V W : ℝ → ℝ} {A B : Multiset ℂ} {𝒞 : (ℝ → ℝ) → Prop}

/-- **Theorem 1.8**, necessity of (1.21) and (1.22). -/
theorem changeCondition_of (h𝒞 : IsClass 𝒞) (hV : 𝒞 V) (hW : 𝒞 W) (hB : 0 ∉ B)
    (hA : ∀ a ∈ A, a.im ≠ 0) (h : IsChange V W A B) : ChangeCondition V A B := by
  have h0 := h.zero_notMem hB
  have eV := h𝒞.em hV
  have eW := h𝒞.em hW
  refine ⟨?_, (rigid' eV eW (h𝒞.order hV) (h𝒞.order hW) h0 hB h).2.1, fun x hx => ?_⟩
  · have h1 := (quotient_formula eV eW (h𝒞.order hV) (h𝒞.order hW) h0 hB h).1
    have h2 := ordZero_le_one eW
    omega
  · have h1 := rho_change h𝒞 hV hW hB h (k := x) (by exact_mod_cast hx.ne')
      (fun h => hA _ h (by simp)) (fun h => hA _ h (by simp))
    rw [wU_real, wU_real] at h1
    have h2 := congrArg Complex.re h1
    rw [ofReal_re, re_mul_ofReal] at h2
    rw [jostFunction_eq eV, ← h2]
    exact four_sq_le_norm_wJ eW x

/-- **Theorem A.2**, necessity of (A.1). -/
theorem changeGap_of (h𝒞 : IsClass 𝒞) (hV : 𝒞 V) (hW : 𝒞 W) (hB : 0 ∉ B)
    (h : IsChange V W A B) : ChangeGap V A B := by
  have eV := h𝒞.em hV
  have eW := h𝒞.em hW
  obtain ⟨K, hK, s⟩ := exists_scatData eW
  refine ⟨K, s.pos, fun z hz => ?_, fun a ha b hb hab hn => ?_⟩
  · have hz0 : z ≠ 0 := by rintro rfl; simp at hz
    rw [← h z, add_comm]
    congr 1
    split_ifs with hc
    · have e : z = (z.im : ℂ) * I := by apply Complex.ext <;> simp [hc.1]
      have h1 : wJ (cpx W) z = 0 := by rw [e]; exact ((hK _).1 hc.2).2
      exact (res_upper_spec eW hz.le (by rwa [Ne, res_eq_zero_iff eW hz0, not_not])).2.2
    · by_contra h1
      have h2 := (res_upper_spec eW hz.le h1).2.1
      rw [← Ne, Ne, res_eq_zero_iff eW hz0, not_not] at h1
      obtain ⟨κ, hκ, rfl⟩ := s.zeros z hz h1
      exact hc (by simpa using hκ)
  · obtain ⟨y, y1, y2, y3⟩ := interlaced_wU eW hK a ha b hb hab hn
    refine ⟨y, y1, y2, ?_⟩
    have hc : Continuous fun t : ℝ => wU W (t * I) + 4 * (t : ℂ) ^ 2 := by
      have := (differentiable_wU eW).continuous
      fun_prop
    have h1 := (hc.tendsto y).mono_left (nhdsWithin_le_nhds (s := {y}ᶜ))
    rw [y3] at h1
    refine h1.congr' ?_
    filter_upwards [eventually_notMem A y] with t ht
    rw [rho_change h𝒞 hV hW hB h (by simp [ht.1]) ht.2.1 ht.2.2, jostFunction_eq eV, wU]

/-- **Theorem 1.8**, sufficiency in both classes. -/
theorem exists_change_class (h𝒞 : IsClass 𝒞) (hV : 𝒞 V) (hA : ∀ z, A.count z ≤ res V z)
    (hB : ∀ b ∈ B, b.im ≠ 0) (sA : SymmFin A) (sB : SymmFin B) (h : ChangeCondition V A B)
    (hg : ChangeGap V A B) : ∃ W : ℝ → ℝ, 𝒞 W ∧ IsChange V W A B := by
  rcases h𝒞 with rfl | ⟨δ, hδ, rfl⟩
  · obtain ⟨W, hW, h1⟩ := exists_change one_pos (hV.decayClass one_pos) hA hB sA sB h hg
    obtain ⟨Q, -, -, hD, -⟩ := hV.direct
    exact ⟨W, ⟨hW.1, ((compactSupport_tfae' one_pos hW).out 3 4).2
      ((h1.discGrowth hD).mono (resLow_le W))⟩, h1⟩
  · exact exists_change hδ hV hA hB sA sB h hg

/-- **Theorem A.2** for Theorem 1.8. -/
theorem change_iff_gap (h𝒞 : IsClass 𝒞) (hV : 𝒞 V) (hA : ∀ z, A.count z ≤ res V z)
    (hB : ∀ b ∈ B, b.im ≠ 0) (sA : SymmFin A) (sB : SymmFin B) :
    (∃ W : ℝ → ℝ, 𝒞 W ∧ IsChange V W A B) ↔ ChangeCondition V A B ∧ ChangeGap V A B := by
  have hB0 : 0 ∉ B := fun h => hB 0 h rfl
  constructor
  · rintro ⟨W, hW, h⟩
    exact ⟨changeCondition_of h𝒞 hV hW hB0 (fun a ha => res_im_ne_of_mem (h𝒞.em hV) hA ha) h,
      changeGap_of h𝒞 hV hW hB0 h⟩
  · rintro ⟨h1, h2⟩
    exact exists_change_class h𝒞 hV hA hB sA sB h1 h2

/-- Without eigenvalues condition (A.1) is empty. -/
theorem changeGap_of_noEigen (hE : EM V) (eV : NoEigenvalues V) (hA : ∀ z, A.count z ≤ res V z)
    (hB : ∀ b ∈ B, b.im < 0) : ChangeGap V A B := by
  refine ⟨∅, by simp, fun z hz => ?_, fun a ha => by simp at ha⟩
  have h1 : res V z = 0 := by
    by_contra h
    exact absurd ((noEigenvalues_iff_res hE).1 eV z h) (by linarith)
  have h2 := hA z
  have h3 : B.count z = 0 := Multiset.count_eq_zero_of_notMem fun h => by linarith [hB z h]
  simp [h1, h3]; omega

/-- **Theorem 1.8.** -/
theorem change_iff' (h𝒞 : IsClass 𝒞) (hV : 𝒞 V) (eV : NoEigenvalues V)
    (hA : ∀ z, A.count z ≤ res V z) (hB : ∀ b ∈ B, b.im < 0) (sA : SymmFin A) (sB : SymmFin B) :
    (∃ W : ℝ → ℝ, 𝒞 W ∧ IsChange V W A B) ↔ ChangeCondition V A B := by
  rw [change_iff_gap h𝒞 hV hA (fun b hb => (hB b hb).ne) sA sB]
  exact and_iff_left (changeGap_of_noEigen (h𝒞.em hV) eV hA hB)

end RapidDecay
