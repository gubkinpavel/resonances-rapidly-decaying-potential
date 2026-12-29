module

public import RapidDecay.Rigid
public import RapidDecay.Smooth

/-!
# Finite changes for smooth potentials

The last assertion of Theorem 1.7 and its version with eigenvalues from Theorem A.1.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology Complex Set

namespace RapidDecay

variable {V W : ℝ → ℝ} {A B : Multiset ℂ}

/-- The multisets of squares are determined by the polynomial `∏ (1 - a² X)`. -/
theorem squares_eq (hA : 0 ∉ A) (hB : 0 ∉ B) (h : sqPoly A = sqPoly B) :
    A.map (· ^ 2) = B.map (· ^ 2) := by
  have hr : ∀ A : Multiset ℂ, 0 ∉ A → ∃ c : ℂ, c ≠ 0 ∧ sqPoly A = Polynomial.C c *
      ((A.map fun a => (a ^ 2)⁻¹).map fun a => Polynomial.X - Polynomial.C a).prod := by
    intro A hA
    induction A using Multiset.induction_on with
    | empty => exact ⟨1, one_ne_zero, by simp [sqPoly]⟩
    | cons a A ih =>
      have ha : a ≠ 0 := fun h => hA (by simp [h])
      obtain ⟨c, hc, h1⟩ := ih fun h => hA (Multiset.mem_cons_of_mem h)
      refine ⟨-(a ^ 2) * c, mul_ne_zero (neg_ne_zero.2 (pow_ne_zero 2 ha)) hc, ?_⟩
      have h2 : (Polynomial.C (a ^ 2) * Polynomial.C ((a ^ 2)⁻¹) : Polynomial ℂ) = 1 := by
        rw [← Polynomial.C_mul, mul_inv_cancel₀ (pow_ne_zero 2 ha), Polynomial.C_1]
      rw [sqPoly_cons, h1]
      simp only [Multiset.map_cons, Multiset.prod_cons, Polynomial.C_mul, Polynomial.C_neg]
      linear_combination (-Polynomial.C c * (Multiset.map (fun a => Polynomial.X - Polynomial.C a)
        (Multiset.map (fun a => (a ^ 2)⁻¹) A)).prod) * h2
  obtain ⟨c, hc, h1⟩ := hr A hA
  obtain ⟨d, hd, h2⟩ := hr B hB
  rw [h1, h2] at h
  have h3 := congrArg Polynomial.roots h
  rw [Polynomial.roots_C_mul _ hc, Polynomial.roots_C_mul _ hd,
    Polynomial.roots_multiset_prod_X_sub_C, Polynomial.roots_multiset_prod_X_sub_C] at h3
  have h4 := congrArg (Multiset.map (·⁻¹)) h3
  simpa [Multiset.map_map, Function.comp_def] using h4

/-- For smooth potentials the squares are the same. -/
theorem squares_eq_of_smooth (hV : EM V) (hW : EM W) (oV : entireOrder (jostFunction V) < ⊤)
    (oW : entireOrder (jostFunction W) < ⊤) (sV : SmoothInt (cpx V)) (sW : SmoothInt (cpx W))
    (hA : 0 ∉ A) (hB : 0 ∉ B) (h : IsChange V W A B) : A.map (· ^ 2) = B.map (· ^ 2) := by
  obtain ⟨-, h2⟩ := quotient_formula hV hW oV oW hA hB h
  refine squares_eq hA hB (sub_eq_zero.1 ?_)
  by_contra hne
  have h3 := sqPoly_dvd hV hW h2 (bJ_smooth_tendsto hV.ofReal sV _)
    (bJ_smooth_tendsto hW.ofReal sW (sqPoly A - sqPoly B).natDegree)
  have h4 := Polynomial.natDegree_le_of_dvd h3 hne
  rw [Polynomial.natDegree_X_pow] at h4
  omega

/-- No nonzero real points, simple points of the imaginary axis above. -/
theorem res_upper_spec (hV : EM V) {z : ℂ} (hz : 0 ≤ z.im) (h : res V z ≠ 0) :
    0 < z.im ∧ z.re = 0 ∧ res V z = 1 := by
  obtain ⟨K, hK, -, h1⟩ := res_upper' hV
  have h2 : resLow V z = 0 := by rw [resLow, ite_eq_right (not_lt.2 hz)]
  rw [h1, addEigen, h2, zero_add] at h ⊢
  split_ifs at h ⊢ with h3
  · exact ⟨hK _ h3.2, h3.1, rfl⟩
  · exact absurd rfl h

/-- **Theorem A.1**, smooth potentials. -/
theorem rigid_smooth_eigen' (hV : EM V) (hW : EM W) (oV : entireOrder (jostFunction V) < ⊤)
    (oW : entireOrder (jostFunction W) < ⊤) (sV : SmoothInt (cpx V)) (sW : SmoothInt (cpx W))
    (hA : 0 ∉ A) (hB : 0 ∉ B) (hAB : Disjoint A B) (h : IsChange V W A B) :
    (∀ a ∈ A, a.re = 0) ∧ B = A.map (fun a => -a) ∧ A.Nodup := by
  have hsq := squares_eq_of_smooth hV hW oV oW sV sW hA hB h
  have dis : ∀ {z}, z ∈ A → z ∉ B := fun h1 h2 => Multiset.disjoint_left.1 hAB h1 h2
  -- the opposite point of the other multiset
  have op : ∀ {A B : Multiset ℂ}, A.map (· ^ 2) = B.map (· ^ 2) → (∀ {z}, z ∈ A → z ∉ B) →
      ∀ z ∈ A, -z ∈ B := by
    intro A B hsq dis z hz
    have h1 : z ^ 2 ∈ B.map (· ^ 2) := by rw [← hsq]; exact Multiset.mem_map_of_mem _ hz
    obtain ⟨b, hb, h2⟩ := Multiset.mem_map.1 h1
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 h2 with rfl | rfl
    · exact absurd hb (dis hz)
    · exact hb
  have opA := op hsq dis
  have opB := op hsq.symm fun h1 h2 => dis h2 h1
  -- multiplicities
  have cA : ∀ z ∈ A, A.count z ≤ res V z := fun z hz => by
    have := h z; rw [Multiset.count_eq_zero_of_notMem (dis hz)] at this; omega
  have cB : ∀ z ∈ B, B.count z ≤ res W z := fun z hz => by
    have := h z; rw [Multiset.count_eq_zero_of_notMem fun h1 => dis h1 hz] at this; omega
  have cnt : ∀ z ∈ A, B.count (-z) = A.count z := fun z hz => by
    have e : ∀ C : Multiset ℂ, z ≠ 0 → (C.map (· ^ 2)).count (z ^ 2) = C.count z + C.count (-z) := by
      intro C hz0
      induction C using Multiset.induction_on with
      | empty => simp
      | cons c C ih =>
        rw [Multiset.map_cons, Multiset.count_cons, ih, Multiset.count_cons, Multiset.count_cons]
        have hne : z ≠ -z := fun h1 => hz0 (self_eq_neg.1 h1)
        rcases eq_or_ne z c with rfl | h1
        · simp [hne.symm]; ring
        · rcases eq_or_ne (-z) c with rfl | h2
          · simp [hne]; ring
          · have : z ^ 2 ≠ c ^ 2 := fun h3 => by
              rcases sq_eq_sq_iff_eq_or_eq_neg.1 h3 with h4 | h4
              · exact h1 h4
              · exact h2 (by rw [h4, neg_neg])
            simp [h1, h2, this]
    have hz0 : z ≠ 0 := fun h1 => hA (h1 ▸ hz)
    have h1 := e A hz0
    rw [hsq, e B hz0, Multiset.count_eq_zero_of_notMem (dis hz),
      Multiset.count_eq_zero_of_notMem fun h2 => dis h2 (opA z hz)] at h1
    omega
  -- the two opposite points
  have key : ∀ z ∈ A, z.re = 0 ∧ A.count z = 1 := fun z hz => by
    have h1 : 1 ≤ A.count z := Multiset.one_le_count_iff_mem.2 hz
    have h2 := cA z hz
    have h3 := cB (-z) (opA z hz)
    rw [cnt z hz] at h3
    rcases le_total 0 z.im with h4 | h4
    · obtain ⟨-, h5, h6⟩ := res_upper_spec hV h4 (by omega)
      exact ⟨h5, by omega⟩
    · obtain ⟨-, h5, h6⟩ := res_upper_spec hW (z := -z) (by simpa using h4) (by omega)
      exact ⟨by simpa using h5, by omega⟩
  refine ⟨fun a ha => (key a ha).1, ?_, Multiset.nodup_iff_count_le_one.2 fun z => ?_⟩
  · refine Multiset.ext.2 fun z => ?_
    have h1 : (A.map fun a => -a).count z = A.count (-z) := by
      have := Multiset.count_map_eq_count' (fun a : ℂ => -a) A neg_injective (-z)
      rwa [neg_neg] at this
    rw [h1]
    by_cases hz : -z ∈ A
    · rw [← cnt _ hz, neg_neg]
    · rw [Multiset.count_eq_zero_of_notMem hz, Multiset.count_eq_zero_of_notMem fun h2 =>
        hz (opB z h2)]
  · by_cases hz : z ∈ A
    · exact (key z hz).2.le
    · rw [Multiset.count_eq_zero_of_notMem hz]; exact zero_le_one

theorem im_neg_of_noEigen (hV : EM V) (eV : NoEigenvalues V) {z : ℂ} (h : res V z ≠ 0) :
    z.im < 0 := by
  by_contra! hz
  obtain ⟨h1, h2, -⟩ := res_upper_spec hV hz h
  obtain ⟨K, -, h3, h4⟩ := res_upper' hV
  rw [h4, addEigen, resLow, ite_eq_right (not_lt.2 hz), zero_add] at h
  split_ifs at h with h5
  · exact eV _ ((h3 _).2 ⟨_, h5.2, rfl⟩)
  · exact h rfl

theorem isChange_sub (h : IsChange V W A B) : IsChange V W (A - B) (B - A) := fun z => by
  have := h z
  rw [Multiset.count_sub, Multiset.count_sub]
  omega

/-- **Theorem 1.7**, smooth potentials. -/
theorem rigid_smooth' (hV : EM V) (hW : EM W) (oV : entireOrder (jostFunction V) < ⊤)
    (oW : entireOrder (jostFunction W) < ⊤) (sV : SmoothInt (cpx V)) (sW : SmoothInt (cpx W))
    (eV : NoEigenvalues V) (eW : NoEigenvalues W)
    (hA : 0 ∉ A) (hB : 0 ∉ B) (h : IsChange V W A B) : A = B := by
  have hd : Disjoint (A - B) (B - A) := by
    refine Multiset.disjoint_left.2 fun {z} h1 h2 => ?_
    have h3 := Multiset.count_pos.2 h1
    have h4 := Multiset.count_pos.2 h2
    rw [Multiset.count_sub] at h3 h4
    omega
  obtain ⟨-, h2, -⟩ := rigid_smooth_eigen' hV hW oV oW sV sW
    (fun h0 => hA (Multiset.mem_of_le (Multiset.sub_le_self _ _) h0))
    (fun h0 => hB (Multiset.mem_of_le (Multiset.sub_le_self _ _) h0)) hd (isChange_sub h)
  have h3 : A - B = 0 := by
    refine Multiset.eq_zero_of_forall_notMem fun z hz => ?_
    have h4 : -z ∈ B - A := by rw [h2]; exact Multiset.mem_map_of_mem _ hz
    have c := isChange_sub h
    have h5 : z ∉ B - A := Multiset.disjoint_left.1 hd hz
    have h6 : -z ∉ A - B := fun h0 => Multiset.disjoint_left.1 hd h0 h4
    have c1 := c z
    have c2 := c (-z)
    rw [Multiset.count_eq_zero_of_notMem h5] at c1
    rw [Multiset.count_eq_zero_of_notMem h6] at c2
    have p1 := Multiset.count_pos.2 hz
    have p2 := Multiset.count_pos.2 h4
    have i1 := im_neg_of_noEigen hV eV (z := z) (by omega)
    have i2 := im_neg_of_noEigen hW eW (z := -z) (by omega)
    rw [neg_im] at i2
    linarith
  rw [h3, Multiset.map_zero] at h2
  exact le_antisymm (tsub_eq_zero_iff_le.1 h3) (tsub_eq_zero_iff_le.1 h2)

end RapidDecay
