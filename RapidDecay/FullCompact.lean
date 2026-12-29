module

public import RapidDecay.CompactPlane
public import RapidDecay.CompactSupport
public import RapidDecay.ExpTypeL1

/-!
# Full resonance sets of compactly supported potentials

Theorem 1.2, with eigenvalues and without them. The sufficiency is obtained from the class `𝒲₁`: by
the bound of `𝒰` in the plane, `𝒰(k) - 4k²` is integrable on the horizontal lines, so the multiset is
the resonance set of a potential of this class. Its support is compact since the number of the
resonances in the disc of radius `r` is `O(r)`.
-/

@[expose] public section

noncomputable section

open scoped ComplexConjugate
open MeasureTheory Filter Topology Complex Set Metric

namespace RapidDecay

variable {S : ℂ → ℕ} {V : ℝ → ℝ} {m : ℕ} {Q : Polynomial ℝ} {K : Finset ℝ}

/-- The function `𝒰` of a potential with compact support. -/
theorem CompactClass.direct (hV : CompactClass V) :
    ∃ Q : Polynomial ℝ, Q.natDegree ≤ 0 ∧ wU V = calU (res V) 0 (ordZero V) Q ∧
      DiscGrowth (res V) 1 ∧ (∀ x : ℝ, 0 < x → 0 ≤ logPot (res V) 0 (ordZero V) Q x) ∧
      ∀ x : ℝ, 0 < x →
        Real.exp (logPot (res V) 0 (ordZero V) Q x) = ‖wJ (cpx V) x‖ ^ 2 / (4 * x ^ 2) := by
  have hE := hV.em
  have hg := expGrowth_of_compact hE hV.2
  have e : ⌊(1 : ℝ) / 2⌋₊ = 0 := by rw [Nat.floor_eq_zero]; norm_num
  obtain ⟨Q, h1, h2⟩ := wU_eq_calU hE zero_le_one hg
  have h3 := fun x hx => logPot_res_nonneg hE zero_le_one hg h2 (x := x) hx
  have h4 := fun x hx => exp_logPot_res hE zero_le_one hg h2 (x := x) hx
  rw [e] at h1 h2 h3 h4
  exact ⟨Q, h1, h2, discGrowth_res hE zero_le_one hg, h3, h4⟩

/-- The admissible pair of a potential with compact support. -/
theorem CompactClass.admissible (hV : CompactClass V) {ε : ℝ} (hε : 0 ≤ ε) (hε' : ε ≤ 1)
    (hs : InSobolev ε V) (hQ : Q.natDegree ≤ 0) (h2 : wU V = calU (res V) 0 (ordZero V) Q)
    (h3 : ∀ x : ℝ, 0 < x → 0 ≤ logPot (res V) 0 (ordZero V) Q x) :
    Admissible (res V) 0 (ordZero V) Q fun x => x ^ (2 + 2 * ε) := by
  have hE := hV.em
  have hD := discGrowth_res hE zero_le_one (expGrowth_of_compact hE hV.2)
  exact ⟨ordZero_le_one hE, hQ, h3, integrable_weight_of hE (hD.genSum zero_le_one (by norm_num)) hε
    (fun z => res_im_ne_zero hE) (res_symm hE) h2 h3 ((inSobolev_iff hE hV.1 hε hε').1 hs)⟩

theorem CompactClass.sobolev_zero (hV : CompactClass V) : InSobolev 0 V := by
  refine (inSobolev_iff hV.em hV.1 le_rfl zero_le_one).2 ?_
  obtain ⟨C, -, hL⟩ := (hV.decayClass one_pos).lineL2 one_pos
  simpa [ln] using (hL 0).1

/-- **Theorem 1.2** with eigenvalues. -/
theorem full_compact_iff_eigen' (hS : InLowerHalfPlane S) (hs : IsSymmetric S)
    (hK : ∀ κ ∈ K, 0 < κ) :
    (∃ V : ℝ → ℝ, CompactClass V ∧ res V = addEigen S K) ↔
      DiscGrowth (addEigen S K) 1 ∧
        ∃ m Q, Admissible (addEigen S K) 0 m Q (fun x => x ^ 2) ∧ GapCondition S K 0 m Q := by
  constructor
  · rintro ⟨V, hV, hr⟩
    have hE := hV.em
    obtain ⟨Q, h1, h2, hD, h3, -⟩ := hV.direct
    have hA := hV.admissible le_rfl zero_le_one hV.sobolev_zero h1 h2 h3
    have h4 := interlaced_wU hE (mem_iff_of_res hE hr hS hK)
    rw [h2, hr] at h4
    rw [hr] at hA hD
    exact ⟨hD, _, Q, by simpa using hA, h4⟩
  · rintro ⟨hD, m, Q, hA, hgap⟩
    have hSi := addEigen_im_ne hS hK
    have hSs := addEigen_symm hs K
    have hG : GenSum 2 0 (addEigen S K) := hD.genSum zero_le_one (by norm_num)
    obtain ⟨⟨C, hC, hb⟩, hi⟩ := compact_bounds hSi hSs hD hA
    obtain ⟨C', hC', hL⟩ := lineL1_of_expType one_pos (A := 2 + C) (B := Real.exp (2 + C))
      (H := fun k => calU (addEigen S K) 0 m Q k - 4 * k ^ 2)
      ((differentiable_calU hG m Q).sub (by fun_prop)) (by positivity) (Real.exp_pos _).le
      (fun k => by
        refine (hb k).trans ?_
        have h1 := abs_re_le_norm k
        have h2 := abs_im_le_norm k
        have h3 : (1 + |k.re|) ^ 2 ≤ Real.exp (2 * (1 + ‖k‖)) := by
          calc _ ≤ Real.exp (1 + ‖k‖) ^ 2 := by
                gcongr; linarith [Real.add_one_le_exp (1 + ‖k‖)]
            _ = _ := by rw [← Real.exp_natCast_mul]; norm_num
        calc _ ≤ Real.exp (2 * (1 + ‖k‖)) * Real.exp (C * (1 + ‖k‖)) := by gcongr
          _ = _ := by rw [← Real.exp_add, ← Real.exp_add]; ring_nf) hi
    obtain ⟨V, hV, hr, -⟩ := realize_set one_pos hG hSi hSs (addEigen_up hS K) hK hA.1 hA.2.2.1
      hC' hL hgap
    refine ⟨V, ⟨hV.1, ((compactSupport_tfae' one_pos hV).out 3 4).2 ?_⟩, hr⟩
    exact (hr ▸ hD : DiscGrowth (res V) 1).mono (resLow_le V)

/-- **Theorem 1.2.** -/
theorem full_compact_iff' (hS : InLowerHalfPlane S) (hs : IsSymmetric S) :
    (∃ V : ℝ → ℝ, CompactClass V ∧ NoEigenvalues V ∧ res V = S) ↔
      DiscGrowth S 1 ∧ ∃ m Q, Admissible S 0 m Q fun x => x ^ 2 := by
  have h2 := full_compact_iff_eigen' (K := ∅) hS hs (by simp)
  rw [exists_noEigen_iff (fun V h => h.em) hS, h2, addEigen_empty]
  simp only [gapCondition_empty, and_true]

end RapidDecay
