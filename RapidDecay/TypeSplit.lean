module

public import RapidDecay.HadamardAxis

/-!
# The types of a function in the two half-planes

Let `F` be an entire function of exponential type with `F(-conj k) = conj F(k)` such that
`F(k) F(-k)` is bounded on the real line and `|F(k) F(-k)| ≤ B e^{A|k|}`. Then for some real `κ`
the functions `F(k)` and `F(-k)` are bounded in the upper half-plane by `C e^{(A/2 - κ) Im k}` and
`C e^{(A/2 + κ) Im k}`. In terms of supports this is the Titchmarsh convolution theorem for a
function and its reflection.
-/

@[expose] public section

noncomputable section

open Filter Topology Complex Set
open scoped ComplexConjugate

namespace RapidDecay

variable {F : ℂ → ℂ} {A B M : ℝ}

theorem norm_sub_conj_ge {k z : ℂ} (hk : 0 < k.im) (hz : 0 < z.im) : ‖k - z‖ ≤ ‖k - conj z‖ := by
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), ← normSq_eq_norm_sq, ← normSq_eq_norm_sq,
    normSq_apply, normSq_apply]
  simp only [sub_re, sub_im, conj_re, conj_im]
  nlinarith [mul_pos hk hz]

namespace SqType

/-- The Blaschke sum over a finite set of zeros. -/
theorem blaschke_sum (h : SqType F) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hg : ∀ k, ‖F k * F (-k)‖ ≤ B * Real.exp (A * ‖k‖)) (hM : ∀ u : ℝ, ‖F u * F (-u)‖ ≤ M) {k : ℂ}
    (hk : 0 < k.im) (h1 : F k ≠ 0) (h2 : F (-k) ≠ 0) (T : Finset ℂ) (hT : ∀ z ∈ T, 0 < z.im) :
    0 < M ∧ Real.log ‖F k‖ + Real.log ‖F (-k)‖ + ∑ z ∈ T, ((zer F z + zer F (-z) : ℕ) : ℝ) *
      (Real.log ‖k - conj z‖ - Real.log ‖k - z‖) ≤ Real.log M + A * k.im := by
  classical
  set H : ℂ → ℂ := fun k => F k * F (-k)
  set n : ℂ → ℕ := fun z => zer F z + zer F (-z)
  have hn : ∀ z ∈ T, (analyticOrderAt H z).toNat = n z := fun z hz => by
    have hz0 : z ≠ 0 := by rintro rfl; simpa using hT 0 hz
    rw [show analyticOrderAt H z = _ from h.ordH z, ENat.toNat_natCast]
    simp [n, zer, hz0]
  set T' := T.filter fun z => n z ≠ 0
  have hHk : H k ≠ 0 := mul_ne_zero h1 h2
  have hne : ∀ z ∈ T', k - z ≠ 0 := fun z hz h3 => by
    obtain ⟨hz1, hz2⟩ := Finset.mem_filter.1 hz
    rw [← sub_eq_zero.1 h3, ← hn _ (sub_eq_zero.1 h3 ▸ hz1),
      (h.dH.analyticAt k).analyticOrderAt_eq_zero.2 hHk] at hz2
    exact hz2 rfl
  have hne' : ∀ z ∈ T', k - conj z ≠ 0 := fun z hz h3 => by
    have h4 := congrArg im h3
    have := hT z (Finset.mem_filter.1 hz).1
    simp at h4; linarith
  have key := blaschke_div h.dH (fun z => by rw [h.ordH]; exact ENat.natCast_ne_top _) hA hB
    (fun k _ => hg k) hM T' hk.le
  have e : ∀ f : ℂ → ℂ, (∀ z ∈ T', f z ≠ 0) →
      0 < ∏ z ∈ T', ‖f z‖ ^ (analyticOrderAt H z).toNat ∧
      Real.log (∏ z ∈ T', ‖f z‖ ^ (analyticOrderAt H z).toNat) =
        ∑ z ∈ T, (n z : ℝ) * Real.log ‖f z‖ := fun f hf => by
    have h3 : ∀ z ∈ T', 0 < ‖f z‖ ^ (analyticOrderAt H z).toNat := fun z hz =>
      pow_pos (norm_pos_iff.2 (hf z hz)) _
    refine ⟨Finset.prod_pos h3, ?_⟩
    rw [Real.log_prod fun z hz => (h3 z hz).ne', Finset.sum_filter]
    refine Finset.sum_congr rfl fun z hz => ?_
    split_ifs with h4
    · rw [Real.log_pow, hn z hz]
    · rw [not_not.1 h4]; simp
  obtain ⟨p1, l1⟩ := e _ hne'
  obtain ⟨p2, l2⟩ := e _ hne
  have hH0 : 0 < ‖F k * F (-k)‖ := norm_pos_iff.2 hHk
  have hpos := (mul_pos hH0 p1).trans_le key
  have hM0 : 0 < M := by
    have h3 := pos_of_mul_pos_left hpos p2.le
    exact pos_of_mul_pos_left h3 (Real.exp_pos _).le
  refine ⟨hM0, ?_⟩
  have h3 := Real.log_le_log (mul_pos hH0 p1) key
  rw [Real.log_mul hH0.ne' p1.ne', Real.log_mul (by positivity) p2.ne', Real.log_mul hM0.ne'
    (Real.exp_pos _).ne', Real.log_exp, l1, l2, norm_mul, Real.log_mul (norm_ne_zero_iff.2 h1)
    (norm_ne_zero_iff.2 h2)] at h3
  simp only [mul_sub, Finset.sum_sub_distrib]
  linarith

theorem log_diff_nonneg {k z : ℂ} (hk : 0 < k.im) (hz : 0 < z.im) (hkz : k ≠ z) :
    0 ≤ Real.log ‖k - conj z‖ - Real.log ‖k - z‖ :=
  sub_nonneg.2 (Real.log_le_log (norm_pos_iff.2 (sub_ne_zero.2 hkz)) (norm_sub_conj_ge hk hz))

/-- The bounds at a point where the functions do not vanish. -/
theorem split_aux (h : SqType F) (he : ExpGrowth F 1) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hg : ∀ k, ‖F k * F (-k)‖ ≤ B * Real.exp (A * ‖k‖)) (hM : ∀ u : ℝ, ‖F u * F (-u)‖ ≤ M) :
    ∃ κ : ℝ, ∀ k : ℂ, 0 < k.im → F k ≠ 0 → F (-k) ≠ 0 → 0 < M ∧
      2 * Real.log ‖F k‖ ≤ Real.log M + (A - 2 * κ) * k.im ∧
      2 * Real.log ‖F (-k)‖ ≤ Real.log M + (A + 2 * κ) * k.im := by
  classical
  obtain ⟨κ, h1, -⟩ := hadamard_axis (S := zer F) (fun z hz => by simp [zer, hz]) (zer_zero F) h.dF
    h.ord he h.symm h.blaschke
  refine ⟨κ, fun k hk hk1 hk2 => ?_⟩
  have h2 := h1 k hk1 hk2
  have hb := h.blaschke_sum hA hB hg hM hk hk1 hk2
  set S := zer F
  set L : ℂ → ℝ := fun z => Real.log ‖k - conj z‖ - Real.log ‖k - z‖
  set R := Real.log M + A * k.im - (Real.log ‖F k‖ + Real.log ‖F (-k)‖)
  have hzero : ∀ z, S z ≠ 0 → F z = 0 := fun z hz => by
    by_contra h3
    refine hz ?_
    simp [S, zer, (h.dF.analyticAt z).analyticOrderAt_eq_zero.2 h3]
  have hck : F (conj k) ≠ 0 := fun h3 => hk2 (by
    have := h.symm (conj k)
    rwa [h3, map_zero, conj_conj] at this)
  have ha : ∀ z, (S z : ℝ) * (Real.log ‖1 - conj k / z‖ - Real.log ‖1 - k / z‖) = S z * L z :=
    fun z => by
      by_cases hz : S z = 0
      · simp [hz]
      have hz0 : z ≠ 0 := by rintro rfl; exact hz (zer_zero F)
      have e1 : 1 - conj k / z = -conj (k - conj z) / z := by
        simp only [map_sub, conj_conj]; field_simp; ring
      have e2 : 1 - k / z = -(k - z) / z := by field_simp; ring
      have n1 : ‖k - conj z‖ ≠ 0 := norm_ne_zero_iff.2 fun h3 => hck (by
        rw [sub_eq_zero.1 h3, conj_conj]; exact hzero z hz)
      have n2 : ‖k - z‖ ≠ 0 := norm_ne_zero_iff.2 fun h3 => hk1 (by
        rw [sub_eq_zero.1 h3]; exact hzero z hz)
      have n3 : ‖z‖ ≠ 0 := norm_ne_zero_iff.2 hz0
      rw [e1, e2, norm_div, norm_div, norm_neg, norm_neg, RCLike.norm_conj, Real.log_div n1 n3,
        Real.log_div n2 n3]
      simp only [L]; ring
  have hL0 : ∀ z : ℂ, z.im = 0 → L z = 0 := fun z hz => by
    simp only [L]; rw [conj_eq_iff_im.2 hz, sub_self]
  have hLc : ∀ z : ℂ, L (conj z) = -L z := fun z => by simp only [L, conj_conj]; ring
  have hLp : ∀ z : ℂ, 0 < z.im → S z ≠ 0 → 0 ≤ L z := fun z hz h3 =>
    log_diff_nonneg hk hz fun h4 => hk1 (h4 ▸ hzero z h3)
  have hsc : ∀ z, S (-conj z) = S z := h.zer_symm
  have up : ∀ T : Finset ℂ, ∑ z ∈ T, (S z : ℝ) * L z ≤ R := fun T => by
    have h3 := (hb (T.filter fun z => 0 < z.im) fun z hz => (Finset.mem_filter.1 hz).2).2
    refine le_trans ?_ (le_sub_iff_add_le'.2 h3)
    rw [Finset.sum_filter]
    refine Finset.sum_le_sum fun z _ => ?_
    split_ifs with hz
    · by_cases h4 : S z = 0
      · rw [h4, Nat.cast_zero, zero_mul]
        by_cases h5 : S (-z) = 0
        · simp [S, h5]
        · refine mul_nonneg (Nat.cast_nonneg _) (log_diff_nonneg hk hz fun h6 => ?_)
          exact hk2 (h6 ▸ hzero _ h5)
      · push_cast
        nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) (S (-z))) (hLp z hz h4)]
    · rcases (not_lt.1 hz).lt_or_eq with h5 | h5
      · by_cases h4 : S z = 0
        · simp [h4]
        · have h6 : 0 ≤ L (conj z) := log_diff_nonneg hk (by simpa using h5) fun h7 => hck (by
            rw [h7, conj_conj]; exact hzero z h4)
          rw [hLc] at h6
          exact mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) (by linarith)
      · rw [hL0 z h5, mul_zero]
  have down : ∀ T : Finset ℂ, ∑ z ∈ T, -((S z : ℝ) * L z) ≤ R := fun T => by
    have h3 := (hb ((T.filter fun z => z.im < 0).image fun z => conj z) fun z hz => by
      obtain ⟨w, hw, rfl⟩ := Finset.mem_image.1 hz
      simpa using (Finset.mem_filter.1 hw).2).2
    refine le_trans ?_ (le_sub_iff_add_le'.2 h3)
    rw [Finset.sum_image fun z _ w _ hzw => by simpa using congrArg conj hzw, Finset.sum_filter]
    refine Finset.sum_le_sum fun z _ => ?_
    split_ifs with hz
    · have e1 : S (-conj z) = S z := hsc z
      have hLz : Real.log ‖k - conj (conj z)‖ - Real.log ‖k - conj z‖ = -L z := by
        simp only [L, conj_conj]; ring
      rw [e1, hLz]
      by_cases h4 : S z + S (conj z) = 0
      · have h5 : S z = 0 := by omega
        have h6 : S (conj z) = 0 := by omega
        simp [h5, h6]
      · have h5 : 0 ≤ -L z := by
          rw [← hLc]
          refine log_diff_nonneg hk (by simpa using hz) fun h7 => ?_
          by_cases h8 : S (conj z) = 0
          · exact hck (by rw [h7, conj_conj]; exact hzero z (by omega))
          · exact hk1 (h7 ▸ hzero _ h8)
        push_cast
        nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) (S (conj z))) h5]
    · rcases (not_lt.1 hz).lt_or_eq with h5 | h5
      · by_cases h4 : S z = 0
        · simp [h4]
        · exact neg_nonpos.2 (mul_nonneg (Nat.cast_nonneg _) (hLp z h5 h4))
      · rw [hL0 z h5.symm, mul_zero, neg_zero]
  have h3 := h2.congr_fun fun z => (ha z).symm
  have h4 := hasSum_le_of_sum_le h3 up
  have h5 := hasSum_le_of_sum_le h3.neg down
  refine ⟨(hb ∅ (by simp)).1, ?_, ?_⟩ <;> simp only [R] at h4 h5 <;> linarith

/-- **The types in the two half-planes.** -/
theorem split (h : SqType F) (he : ExpGrowth F 1) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hg : ∀ k, ‖F k * F (-k)‖ ≤ B * Real.exp (A * ‖k‖)) :
    ∃ κ C : ℝ, ∀ k : ℂ, 0 ≤ k.im → ‖F k‖ ≤ C * Real.exp ((A / 2 - κ) * k.im) ∧
      ‖F (-k)‖ ≤ C * Real.exp ((A / 2 + κ) * k.im) := by
  obtain ⟨M, hM⟩ := h.bdd
  obtain ⟨κ, hκ⟩ := h.split_aux he hA hB hg hM
  refine ⟨κ, √M, fun k hk => ?_⟩
  -- the bound along a vertical ray over `k`
  have hc : Tendsto (fun t : ℝ => k + t * I) (𝓝[>] 0) (𝓝 k) := by
    have : ContinuousAt (fun t : ℝ => k + t * I) 0 := by fun_prop
    simpa using this.tendsto.mono_left nhdsWithin_le_nhds
  have hne : ∀ᶠ t : ℝ in 𝓝[>] 0, F (k + t * I) * F (-(k + t * I)) ≠ 0 := by
    have h1 : ∀ᶠ z in 𝓝[≠] k, F z * F (-z) ≠ 0 :=
      ((h.dH.analyticAt k).eventually_eq_zero_or_eventually_ne_zero).resolve_left fun h2 =>
        (by rw [h.ordH]; exact ENat.natCast_ne_top _ :
          analyticOrderAt (fun k => F k * F (-k)) k ≠ ⊤) (analyticOrderAt_eq_top.2 h2)
    refine (tendsto_nhdsWithin_iff.2 ⟨hc, ?_⟩).eventually h1
    filter_upwards [self_mem_nhdsWithin] with t ht
    simpa using (ne_of_gt ht : t ≠ 0)
  have hb : ∀ᶠ t : ℝ in 𝓝[>] 0, ‖F (k + t * I)‖ ≤ √M * Real.exp ((A / 2 - κ) * (k + t * I).im) ∧
      ‖F (-(k + t * I))‖ ≤ √M * Real.exp ((A / 2 + κ) * (k + t * I).im) := by
    filter_upwards [hne, self_mem_nhdsWithin] with t ht ht0
    have ht0' : 0 < t := ht0
    obtain ⟨hM0, h1, h2⟩ := hκ (k + t * I) (by simp; linarith) (left_ne_zero_of_mul ht)
      (right_ne_zero_of_mul ht)
    have e : ∀ (x s : ℝ), 0 < x → 2 * Real.log x ≤ Real.log M + 2 * s → x ≤ √M * Real.exp s :=
      fun x s hx hs => by
        rw [← Real.log_le_log_iff hx (by positivity), Real.log_mul (by positivity)
          (Real.exp_pos _).ne', Real.log_sqrt hM0.le, Real.log_exp]
        linarith
    exact ⟨e _ _ (norm_pos_iff.2 (left_ne_zero_of_mul ht)) (h1.trans (le_of_eq (by ring))),
      e _ _ (norm_pos_iff.2 (right_ne_zero_of_mul ht)) (h2.trans (le_of_eq (by ring)))⟩
  have c1 := h.dF.continuous
  constructor
  · refine le_of_tendsto_of_tendsto ((c1.norm.tendsto k).comp hc) ?_ (hb.mono fun t ht => ht.1)
    exact ((by fun_prop : Continuous fun k : ℂ => √M * Real.exp ((A / 2 - κ) * k.im)).tendsto
      k).comp hc
  · refine le_of_tendsto_of_tendsto (((c1.comp continuous_neg).norm.tendsto k).comp hc) ?_
      (hb.mono fun t ht => ht.2)
    exact ((by fun_prop : Continuous fun k : ℂ => √M * Real.exp ((A / 2 + κ) * k.im)).tendsto
      k).comp hc

end SqType

end RapidDecay
