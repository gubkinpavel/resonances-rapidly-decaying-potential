module

public import RapidDecay.Approx

/-!
# Moving zeros of the numerator

A zero `ic` of a symmetric function `Z` on the imaginary axis can be replaced by `-ic`. This does not
change the product `Z(k) Z(-k)` and the bounds on the lines, and it changes the sign of `Z` on a
segment. This is used to satisfy the sign conditions at the eigenvalues, as in Appendix A.
-/

@[expose] public section

noncomputable section

open scoped ComplexConjugate
open MeasureTheory Filter Topology Complex Set

namespace RapidDecay

variable {b b' H Z : ℂ → ℂ} {δ C : ℝ} {K : Finset ℝ}

theorem one_le_rpow_rho (hδ : 0 < δ) (y : ℝ) : 1 ≤ (1 + |y|) ^ rho δ :=
  Real.one_le_rpow (by linarith [abs_nonneg y]) (by linarith [one_le_rho hδ])

theorem mul_exp_le {A C X : ℝ} (hA : 0 ≤ A) (hX : 1 ≤ X) :
    A * Real.exp (C * X) ≤ Real.exp ((A + C) * X) := by
  rw [add_mul, Real.exp_add]
  gcongr
  calc A ≤ A * X := le_mul_of_one_le_right hA hX
    _ ≤ _ := by linarith [Real.add_one_le_exp (A * X)]

/-- Comparison of the bounds on the lines. -/
theorem LineL2.of_le (h : LineL2 b δ C) (hδ : 0 < δ) (hC : 0 ≤ C) (hb' : Continuous b') {A M : ℝ}
    (hA : 0 ≤ A) (hM : 0 ≤ M)
    (hb : ∀ k : ℂ, ‖b' k‖ ^ 2 ≤ A * ‖b k‖ ^ 2 + M * (1 + k.re ^ 2)⁻¹) :
    ∃ C' : ℝ, 0 ≤ C' ∧ LineL2 b' δ C' := by
  refine ⟨A + M * Real.pi + C, by positivity, fun y => ?_⟩
  obtain ⟨h1, h2⟩ := h y
  have hi := (h1.const_mul A).add (integrable_inv_one_add_sq.const_mul M)
  have hle : ∀ u, ‖b' (ln y u)‖ ^ 2 ≤ A * ‖b (ln y u)‖ ^ 2 + M * (1 + u ^ 2)⁻¹ := fun u => by
    simpa using hb (ln y u)
  have i1 : Integrable fun u => ‖b' (ln y u)‖ ^ 2 :=
    hi.mono' ((hb'.comp (continuous_ln y)).norm.pow 2).aestronglyMeasurable
      (Eventually.of_forall fun u => by rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hle u)
  refine ⟨i1, (integral_mono i1 hi hle).trans ?_⟩
  have hX := one_le_rpow_rho hδ y
  rw [integral_add' (h1.const_mul A) (integrable_inv_one_add_sq.const_mul M), integral_const_mul,
    integral_const_mul, integral_univ_inv_one_add_sq]
  refine le_trans ?_ (mul_exp_le (by positivity) hX)
  have h3 : 1 ≤ Real.exp (C * (1 + |y|) ^ rho δ) := Real.one_le_exp (by positivity)
  rw [add_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left h2 hA) (le_mul_of_one_le_right (by positivity) h3)

/-- `Z` is a symmetric factor of `H` with bounds on the lines. -/
structure Fac (H : ℂ → ℂ) (δ : ℝ) (Z : ℂ → ℂ) : Prop where
  d : Differentiable ℂ Z
  sym : ∀ k, Z (-conj k) = conj (Z k)
  mul : ∀ k, Z k * Z (-k) = H k
  bd : ∃ C : ℝ, 0 ≤ C ∧ LineL2 Z δ C

theorem Fac.neg (h : Fac H δ Z) : Fac H δ fun k => -Z k where
  d := h.d.neg
  sym k := by rw [h.sym, map_neg]
  mul k := by rw [neg_mul_neg, h.mul]
  bd := by simpa [LineL2] using h.bd

theorem Fac.real (h : Fac H δ Z) (y : ℝ) : Z (y * I) = ((Z (y * I)).re : ℂ) := by
  have := h.sym (y * I)
  have e : -conj ((y : ℂ) * I) = y * I := by simp
  rw [e] at this
  exact (conj_eq_iff_re.1 this.symm).symm

/-- A zero `ic` is replaced by `-ic`. -/
theorem Fac.move (h : Fac H δ Z) (hδ : 0 < δ) (c : ℝ) (hc : Z (c * I) = 0) :
    ∃ Z' : ℂ → ℂ, Fac H δ Z' ∧ ∀ k, Z' k * (k - c * I) = Z k * (k + c * I) := by
  set a : ℂ := c * I
  set g := dslope Z a
  have ca : conj a = -a := by simp [a]
  have dg : Differentiable ℂ g := by
    rw [← differentiableOn_univ, Complex.differentiableOn_dslope univ_mem, differentiableOn_univ]
    exact h.d
  have hg : ∀ k, Z k = (k - a) * g k := fun k => by
    have := sub_smul_dslope Z a k
    rw [hc, sub_zero, smul_eq_mul] at this
    exact this.symm
  have hZ' : ∀ k, (k + a) * g k * (k - a) = Z k * (k + a) := fun k => by rw [hg]; ring
  have dZ' : Differentiable ℂ fun k => (k + a) * g k := (differentiable_id.add_const a).mul dg
  refine ⟨fun k => (k + a) * g k, ⟨dZ', fun k => ?_, fun k => ?_, ?_⟩, hZ'⟩
  · refine congrFun (Continuous.ext_on (dense_compl_singleton a)
      (f := fun k => (-conj k + a) * g (-conj k)) (g := fun k => conj ((k + a) * g k))
      (dZ'.continuous.comp (by fun_prop)) (by have := dg.continuous; fun_prop) fun k hk => ?_) k
    have hk : k - a ≠ 0 := sub_ne_zero.2 hk
    have h1 : -conj k - a ≠ 0 := fun h0 => hk (by
      have := congrArg conj h0
      simp only [map_sub, map_neg, conj_conj, ca, map_zero] at this
      linear_combination -this)
    have h2 := hZ' (-conj k)
    rw [h.sym] at h2
    have h3 := congrArg conj (hZ' k)
    simp only [map_mul, map_add, map_sub, ca] at h3
    refine mul_right_cancel₀ h1 ?_
    simp only [map_mul, map_add, ca]
    linear_combination h2 + h3
  · have h1 := h.mul k
    rw [hg k, hg (-k)] at h1
    rw [← h1]; ring
  · obtain ⟨C, C0, hC⟩ := h.bd
    obtain ⟨M, hM⟩ := (isCompact_closedBall a 1).exists_bound_of_continuousOn
      dZ'.continuous.continuousOn
    refine hC.of_le hδ C0 dZ'.continuous (A := (1 + 2 * |c|) ^ 2) (M := 2 * M ^ 2) (by positivity)
      (by positivity) fun k => ?_
    by_cases hk : ‖k - a‖ ≤ 1
    · have h1 := hM k (mem_closedBall_iff_norm.2 hk)
      have h2 : k.re ^ 2 ≤ 1 := by
        have := (abs_re_le_norm (k - a)).trans hk
        simpa [a] using (sq_le_one_iff_abs_le_one _).2 this
      have h3 : (1 / 2 : ℝ) ≤ (1 + k.re ^ 2)⁻¹ := by
        rw [one_div]; gcongr; linarith
      have h4 : ‖(k + a) * g k‖ ^ 2 ≤ M ^ 2 := by gcongr
      nlinarith [sq_nonneg M, mul_nonneg (sq_nonneg (1 + 2 * |c|)) (sq_nonneg ‖Z k‖)]
    · push Not at hk
      have na : ‖a‖ = |c| := by simp [a]
      have h1 : ‖k + a‖ ≤ (1 + 2 * |c|) * ‖k - a‖ := by
        have : k + a = (k - a) + 2 * a := by ring
        have h2 : ‖k + a‖ ≤ ‖k - a‖ + 2 * |c| := by
          rw [this]; refine (norm_add_le _ _).trans ?_; rw [norm_mul, na]; norm_num
        nlinarith [abs_nonneg c]
      have h2 : ‖(k + a) * g k‖ ≤ (1 + 2 * |c|) * ‖Z k‖ := by
        rw [hg, norm_mul, norm_mul, ← mul_assoc]; gcongr
      have h3 : ‖(k + a) * g k‖ ^ 2 ≤ (1 + 2 * |c|) ^ 2 * ‖Z k‖ ^ 2 := by
        rw [← mul_pow]; gcongr
      have : 0 ≤ 2 * M ^ 2 * (1 + k.re ^ 2)⁻¹ := by positivity
      linarith

/-- The change of the signs. -/
theorem Fac.flip (h : Fac H δ Z) (hδ : 0 < δ) {a : ℝ} (ha : 0 < a) (hH : H (a * I) = 0) :
    ∃ Z' : ℂ → ℂ, Fac H δ Z' ∧
      (∀ y : ℝ, 0 ≤ y → y < a → ∃ t : ℝ, t < 0 ∧ (Z' (y * I)).re = t * (Z (y * I)).re) ∧
      ∀ y : ℝ, a < y → ∃ t : ℝ, 0 < t ∧ (Z' (y * I)).re = t * (Z (y * I)).re := by
  have key : ∀ (Z' : ℂ → ℂ) (c y : ℝ), y - c ≠ 0 →
      Z' (y * I) * (y * I - c * I) = Z (y * I) * (y * I + c * I) →
      (Z' (y * I)).re = (y + c) / (y - c) * (Z (y * I)).re := fun Z' c y hy h1 => by
    have hy' : (y - c : ℂ) ≠ 0 := by exact_mod_cast hy
    have h2 : Z' (y * I) = ((y + c) / (y - c) : ℝ) * Z (y * I) := by
      push_cast
      field_simp
      refine mul_right_cancel₀ I_ne_zero ?_
      linear_combination h1
    rw [h2, re_ofReal_mul]
  rw [← h.mul, mul_eq_zero] at hH
  rcases hH with h0 | h0
  · obtain ⟨Z', hZ, he⟩ := h.move hδ a h0
    refine ⟨Z', hZ, fun y h1 h2 => ⟨(y + a) / (y - a), div_neg_of_pos_of_neg (by linarith)
      (by linarith), key Z' a y (by linarith) (he _)⟩, fun y h1 => ⟨(y + a) / (y - a),
      div_pos (by linarith) (by linarith), key Z' a y (by linarith) (he _)⟩⟩
  · obtain ⟨Z', hZ, he⟩ := h.move hδ (-a) (by rw [← h0]; push_cast; ring_nf)
    refine ⟨Z', hZ, fun y h1 h2 => ⟨(y + -a) / (y - -a), div_neg_of_neg_of_pos (by linarith)
      (by linarith), key Z' (-a) y (by linarith) (he _)⟩, fun y h1 => ⟨(y + -a) / (y - -a),
      div_pos (by linarith) (by linarith), key Z' (-a) y (by linarith) (he _)⟩⟩

theorem Fac.re_ne (h : Fac H δ Z) {y : ℝ} (hy : H (y * I) ≠ 0) : (Z (y * I)).re ≠ 0 := fun h0 => by
  rw [← h.mul, h.real, h0] at hy
  simp at hy

/-- The signs at the points of `K`. -/
theorem Fac.signs (hδ : 0 < δ) (h : Fac H δ Z) (K : Finset ℝ) : (∀ κ ∈ K, 0 < κ) →
    (∀ κ ∈ K, H (κ * I) ≠ 0) → Interlaced K (fun y => H (y * I) = 0) →
    ∃ Z' : ℂ → ℂ, Fac H δ Z' ∧ ∀ κ ∈ K, 0 < (Z' (κ * I)).re * ∏ κ' ∈ K.erase κ, (κ - κ') := by
  induction K using Finset.induction_on_min with
  | empty => exact fun _ _ _ => ⟨Z, h, by simp⟩
  | insert a s hs ih =>
    intro hpos hne hgap
    have ha : a ∉ s := fun h => lt_irrefl _ (hs a h)
    have hs0 : ∏ κ' ∈ s, (a - κ') ≠ 0 :=
      Finset.prod_ne_zero_iff.2 fun κ hκ => by linarith [hs κ hκ]
    have e1 : ∀ κ ∈ s, ∏ κ' ∈ (insert a s).erase κ, (κ - κ') =
        (κ - a) * ∏ κ' ∈ s.erase κ, (κ - κ') := fun κ hκ => by
      rw [Finset.erase_insert_of_ne (hs κ hκ).ne, Finset.prod_insert fun h =>
        ha (Finset.mem_of_mem_erase h)]
    obtain ⟨Z1, h1, s1⟩ := ih (fun κ hκ => hpos κ (Finset.mem_insert_of_mem hκ))
      (fun κ hκ => hne κ (Finset.mem_insert_of_mem hκ)) (fun κ' hκ' κ hκ hlt hn =>
        hgap κ' (Finset.mem_insert_of_mem hκ') κ (Finset.mem_insert_of_mem hκ) hlt fun t ht => by
          rcases Finset.mem_insert.1 ht with rfl | ht
          · exact fun h => lt_asymm h.1 (hs κ' hκ')
          · exact hn t ht)
    -- it suffices to have the correct sign at `a`
    have fin : ∀ Z2 : ℂ → ℂ, Fac H δ Z2 →
        (∀ κ ∈ s, 0 < (Z2 (κ * I)).re * ∏ κ' ∈ s.erase κ, (κ - κ')) →
        0 < (Z2 (a * I)).re * ∏ κ' ∈ s, (a - κ') →
        ∃ Z' : ℂ → ℂ, Fac H δ Z' ∧ ∀ κ ∈ insert a s,
          0 < (Z' (κ * I)).re * ∏ κ' ∈ (insert a s).erase κ, (κ - κ') := fun Z2 h2 s2 s3 => by
      refine ⟨Z2, h2, fun κ hκ => ?_⟩
      rcases Finset.mem_insert.1 hκ with rfl | hκ
      · rwa [Finset.erase_insert ha]
      · rw [e1 κ hκ, mul_left_comm]
        exact mul_pos (by linarith [hs κ hκ]) (s2 κ hκ)
    rcases (mul_ne_zero (h1.re_ne (hne a (Finset.mem_insert_self _ _))) hs0).lt_or_gt with h2 | h2
    swap
    · exact fin Z1 h1 s1 h2
    rcases s.eq_empty_or_nonempty with rfl | hne'
    · refine fin _ h1.neg (by simp) ?_
      rw [neg_re, neg_mul]; linarith
    · have hm := s.min'_mem hne'
      obtain ⟨c, hc1, hc2, hc⟩ := hgap a (Finset.mem_insert_self _ _) _
        (Finset.mem_insert_of_mem hm) (hs _ hm) fun t ht h => by
          rcases Finset.mem_insert.1 ht with rfl | ht
          · exact lt_irrefl _ h.1
          · exact absurd (s.min'_le t ht) (not_le.2 h.2)
      have ha0 := hpos a (Finset.mem_insert_self _ _)
      obtain ⟨Z2, h3, f1, f2⟩ := h1.flip hδ (by linarith) hc
      refine fin Z2 h3 (fun κ hκ => ?_) ?_
      · obtain ⟨t, ht, e⟩ := f2 κ (hc2.trans_le (s.min'_le κ hκ))
        rw [e, mul_assoc]; exact mul_pos ht (s1 κ hκ)
      · obtain ⟨t, ht, e⟩ := f1 a ha0.le hc1
        rw [e, mul_assoc]; exact mul_pos_of_neg_of_neg ht h2

/-- All the sign conditions of the inverse problem. -/
theorem Fac.signs' (hδ : 0 < δ) (h : Fac H δ Z) (hpos : ∀ κ ∈ K, 0 < κ)
    (hne : ∀ κ ∈ K, H (κ * I) ≠ 0) (hgap : Interlaced K fun y => H (y * I) = 0) :
    ∃ Z' : ℂ → ℂ, Fac H δ Z' ∧ (∀ κ ∈ K, 0 < (Z' (κ * I)).re * ∏ κ' ∈ K.erase κ, (κ - κ')) ∧
      (Z' 0).re * ∏ κ ∈ K, (-κ) ≤ 0 := by
  obtain ⟨Z1, h1, s1⟩ := h.signs hδ K hpos hne hgap
  rcases le_or_gt ((Z1 0).re * ∏ κ ∈ K, (-κ)) 0 with h0 | h0
  · exact ⟨Z1, h1, s1, h0⟩
  rcases K.eq_empty_or_nonempty with rfl | hK
  · exact ⟨_, h1.neg, by simp, by rw [neg_re, neg_mul]; linarith⟩
  set κ := K.min' hK
  have hm : κ ∈ K := K.min'_mem hK
  have hκ := hpos κ hm
  -- the signs at `0` and at the smallest point are opposite
  have hopp : (Z1 0).re * (Z1 (κ * I)).re < 0 := by
    have h2 := s1 κ hm
    rw [← Finset.mul_prod_erase K _ hm] at h0
    have h3 : 0 < (∏ κ' ∈ K.erase κ, (-κ')) * ∏ κ' ∈ K.erase κ, (κ - κ') := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_pos fun κ' h' => ?_
      have h4 := hpos κ' (Finset.mem_of_mem_erase h')
      have h5 : κ < κ' := lt_of_le_of_ne (K.min'_le κ' (Finset.mem_of_mem_erase h'))
        (Finset.ne_of_mem_erase h').symm
      nlinarith
    have h4 := mul_pos h0 h2
    by_contra hcon
    push Not at hcon
    have h5 := mul_nonneg hcon (mul_pos hκ h3).le
    nlinarith
  have hcont : Continuous fun y : ℝ => (Z1 (y * I)).re :=
    continuous_re.comp (h1.d.continuous.comp (by fun_prop))
  obtain ⟨c, hc, hc0⟩ : ∃ c ∈ Ioo 0 κ, (Z1 (c * I)).re = 0 := by
    rcases mul_neg_iff.1 hopp with ⟨p, q⟩ | ⟨p, q⟩
    · exact intermediate_value_Ioo' hκ.le hcont.continuousOn ⟨q, by simpa using p⟩
    · exact intermediate_value_Ioo hκ.le hcont.continuousOn ⟨by simpa using p, q⟩
  obtain ⟨Z2, h3, f1, f2⟩ := h1.flip hδ hc.1 (by rw [← h1.mul, h1.real, hc0]; simp)
  refine ⟨Z2, h3, fun κ' hκ' => ?_, ?_⟩
  · obtain ⟨t, ht, e⟩ := f2 κ' (hc.2.trans_le (K.min'_le κ' hκ'))
    rw [e, mul_assoc]; exact mul_pos ht (s1 κ' hκ')
  · obtain ⟨t, ht, e⟩ := f1 0 le_rfl hc.1
    simp only [ofReal_zero, zero_mul] at e
    rw [e, mul_assoc]; exact (mul_neg_of_neg_of_pos ht h0).le

end RapidDecay
