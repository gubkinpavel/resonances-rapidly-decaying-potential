module

public import RapidDecay.BlaschkeType
public import RapidDecay.ZeroType
public import RapidDecay.Basic
public import RapidDecay.SmallData
public import RapidDecay.RigidQuotient

/-!
# The convergence exponent of the resonances

If the Jost function has finite order and `V ≠ 0`, then `limsup n(r)/r > 0`, and the convergence exponent
of the resonances is the order of the Jost function.
-/

@[expose] public section

noncomputable section

open Filter Topology Complex Set MeasureTheory
open scoped ComplexConjugate ENNReal

namespace RapidDecay

variable {S : ℂ → ℕ} {V : ℝ → ℝ} {a : ℝ}

/-- A Jost function `w = 2ik + c` belongs to the zero potential. -/
theorem ae_zero_of_linear (hV : EM V) {c : ℂ} (h : ∀ k, wJ (cpx V) k = 2 * I * k + c) :
    ∀ᵐ x : ℝ, V x = 0 := by
  have hb : ∀ k, bJ (cpx V) k * bJ (cpx V) (-k) = c ^ 2 := fun k => by
    have h1 := wJ_unit hV.ofReal k
    rw [h, h] at h1
    linear_combination -h1 - 4 * k ^ 2 * I_sq
  have hbn : ∀ u : ℝ, ‖bJ (cpx V) u‖ ^ 2 = ‖c‖ ^ 2 := fun u => by
    have h2 := bJ_conj V u
    rw [conj_ofReal] at h2
    have h1 := congrArg norm (hb u)
    rw [norm_mul, h2, norm_conj, norm_pow] at h1
    rw [← h1, sq]
  have hc : c = 0 := by
    have h1 := ((bJ_tendsto hV.ofReal).norm.pow 2).congr hbn
    have h2 := tendsto_nhds_unique h1 tendsto_const_nhds
    simpa using h2.symm
  have h0 : bJ (cpx V) = bJ (cpx 0) := by
    rw [bJ_cpx_zero]
    refine eq_of_eq_real (differentiable_bJ hV.ofReal) (differentiable_const 0) fun u _ => ?_
    have := hbn u
    rw [hc] at this
    simpa using this
  have hw : wJ (cpx V) = wJ (cpx 0) := by
    rw [← jostFunction_eq (superexpDecreasing_zero.em), jostFunction_zero]
    funext k; rw [h, hc, add_zero]
  simpa using ae_eq_of_data hV superexpDecreasing_zero.em hw h0

theorem log_small {η : ℝ} (hη : 0 < η) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ r : ℝ, 0 < r → Real.log (1 + r) ≤ C + η * r := by
  refine ⟨max 0 (-Real.log η), le_max_left _ _, fun r hr => ?_⟩
  have h1 := Real.log_le_sub_one_of_pos (show 0 < η * (1 + r) by positivity)
  rw [Real.log_mul hη.ne' (by positivity)] at h1
  rcases le_total η 1 with h2 | h2
  · linarith [le_max_right 0 (-Real.log η)]
  · have := log_le_self hr.le
    nlinarith [le_max_left 0 (-Real.log η)]

/-- If `n(r) = o(r)`, then the potential is zero. -/
theorem ae_zero_of_small (hV : EM V) (oV : entireOrder (jostFunction V) < ⊤)
    (h : ∀ ε : ℝ, 0 < ε → ∃ R : ℝ, ∀ r, R ≤ r →
      countIn (resLow V) {z | ‖z‖ ≤ r} ≤ ENNReal.ofReal (ε * r)) : ∀ᵐ x : ℝ, V x = 0 := by
  have hD : DiscGrowth (resLow V) 1 := by
    obtain ⟨R, hR⟩ := h 1 one_pos
    refine ⟨1 + |R|, fun r hr => ?_⟩
    have h1 : r ≤ r * (1 + |R|) := by nlinarith [abs_nonneg R]
    refine ((countIn_mono _ (ofPred_subset_ofPred.2 fun z (hz : ‖z‖ ≤ r) => hz.trans h1)).trans
      (hR _ ?_)).trans (ENNReal.ofReal_le_ofReal (by rw [Real.rpow_one]; linarith))
    nlinarith [abs_nonneg R, le_abs_self R]
  obtain ⟨C, n, τ, R, hC, hn, hR, -, hw⟩ := jost_type hV oV hD
  obtain ⟨C', hC', h'⟩ := expGrowth_upper hV
  have dw : Differentiable ℂ (wJ (cpx V)) := differentiable_wJ hV.ofReal
  -- zero exponential type
  have hz : ∀ η : ℝ, 0 < η → ∃ C : ℝ, ∀ k, ‖wJ (cpx V) k‖ ≤ C * Real.exp (η * ‖k‖) := fun η hη => by
    obtain ⟨C₁, hC₁, h1⟩ := log_small (show 0 < η / (4 * (n + 1)) by positivity)
    obtain ⟨C₂, hC₂, h2⟩ := logSum_small h (show 0 < η / 16 by positivity)
    obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : ℂ) R).exists_bound_of_continuousOn
      dw.continuous.continuousOn
    have hl : ∀ r : ℝ, 0 < r → (n + 1) * Real.log (1 + r) ≤ (n + 1) * C₁ + η / 4 * r := fun r hr => by
      have := mul_le_mul_of_nonneg_left (h1 r hr) (show 0 ≤ n + 1 by linarith)
      refine this.trans (le_of_eq ?_)
      field_simp
    refine ⟨Real.exp (|M| + 2 * (C + (n + 1) * C₁ + 4 * C₂) + C'), fun k => ?_⟩
    rw [← Real.exp_add]
    have hp : 0 ≤ (n + 1) * C₁ := by positivity
    have hk0 := mul_nonneg hη.le (norm_nonneg k)
    rcases le_total ‖k‖ R with hk | hk
    · refine (hM k (by simpa using hk)).trans ((le_abs_self M).trans ?_)
      linarith [Real.add_one_le_exp (|M| + 2 * (C + (n + 1) * C₁ + 4 * C₂) + C' + η * ‖k‖)]
    have hk1 : 0 < ‖k‖ := by linarith
    have hl1 := Real.log_nonneg (show 1 ≤ 1 + ‖k‖ by linarith)
    have hl2 := hl ‖k‖ hk1
    have hl3 := mul_nonneg hn hl1
    rcases le_total k.im 0 with him | him
    · refine (hw k hk him).trans (Real.exp_le_exp.2 ?_)
      have := h2 ‖k‖ hk1
      nlinarith [abs_nonneg M]
    · refine (h' k him).trans (Real.exp_le_exp.2 ?_)
      nlinarith [abs_nonneg M]
  obtain ⟨M, hM⟩ := wJ_asym hV.ofReal
  have hψ : Differentiable ℂ fun k => wJ (cpx V) k - 2 * I * k := dw.sub (by fun_prop)
  have h3 := bounded_of_zero_type hψ (fun η hη => by
    obtain ⟨C, hC⟩ := hz η hη
    refine ⟨C + 2 / η, fun k => ?_⟩
    have h4 : 2 * ‖k‖ ≤ 2 / η * Real.exp (η * ‖k‖) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hη]
      linarith [Real.add_one_le_exp (η * ‖k‖)]
    calc _ ≤ ‖wJ (cpx V) k‖ + ‖2 * I * k‖ := norm_sub_le _ _
      _ ≤ C * Real.exp (η * ‖k‖) + 2 / η * Real.exp (η * ‖k‖) := by
        gcongr
        · exact hC k
        · rw [norm_mul, norm_mul, norm_I, norm_ofNat, mul_one]; exact h4
      _ = _ := by ring) (Y := 0) hM
  obtain ⟨c, hc⟩ := hψ.exists_const_forall_eq_of_bounded (isBounded_iff_forall_norm_le.2
    ⟨M, by rintro _ ⟨k, rfl⟩; exact h3 k⟩)
  exact ae_zero_of_linear hV (c := c) fun k => by linear_combination hc k

theorem small_of_summable (ha : 0 < a) (ha1 : a ≤ 1)
    (h : Summable fun z : ℂ => (S z : ℝ) * ‖z‖ ^ (-a)) (h0 : S 0 = 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ R : ℝ, ∀ r, R ≤ r → countIn S {z | ‖z‖ ≤ r} ≤ ENNReal.ofReal (ε * r) := by
  classical
  have hn : ∀ z : ℂ, 0 ≤ (S z : ℝ) * ‖z‖ ^ (-a) := fun z => by positivity
  obtain ⟨F, hF⟩ := summable_iff_vanishing_norm.1 h (ε / 2) (by positivity)
  set N := ∑ z ∈ F, (S z : ℝ)
  refine ⟨max 1 (2 * N / ε), fun r hr => ?_⟩
  have hr1 : 1 ≤ r := (le_max_left _ _).trans hr
  have hr2 : N ≤ ε / 2 * r := by
    have := (le_max_right _ _).trans hr
    rw [div_le_iff₀ hε] at this; linarith
  refine (countIn_le_iff (by positivity)).2 fun G hG => ?_
  have h1 : ∑ z ∈ G \ F, (S z : ℝ) ≤ r * ∑ z ∈ G \ F, (S z : ℝ) * ‖z‖ ^ (-a) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun z hz => ?_
    rcases eq_or_ne z 0 with rfl | hz0
    · simp [h0]
    have h2 : 0 < ‖z‖ := norm_pos_iff.2 hz0
    have h3 : ‖z‖ ^ a ≤ r := by
      calc ‖z‖ ^ a ≤ r ^ a := by gcongr; exact hG z (Finset.mem_sdiff.1 hz).1
        _ ≤ r ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hr1 ha1
        _ = r := Real.rpow_one r
    rw [mul_left_comm, Real.rpow_neg h2.le]
    refine le_mul_of_one_le_right (Nat.cast_nonneg _) ?_
    rwa [← div_eq_mul_inv, le_div_iff₀ (by positivity), one_mul]
  have h2 := hF (G \ F) Finset.sdiff_disjoint
  rw [Real.norm_of_nonneg (Finset.sum_nonneg fun z _ => hn z)] at h2
  calc ∑ z ∈ G, (S z : ℝ) ≤ ∑ z ∈ G \ F ∪ F, (S z : ℝ) :=
        Finset.sum_le_sum_of_subset_of_nonneg (fun z hz => by by_cases hzF : z ∈ F <;> simp [hz, hzF])
          fun _ _ _ => Nat.cast_nonneg _
    _ = ∑ z ∈ G \ F, (S z : ℝ) + N := Finset.sum_union Finset.sdiff_disjoint
    _ ≤ r * (ε / 2) + ε / 2 * r := by gcongr; exact h1.trans (by gcongr)
    _ = _ := by ring

theorem genSum_of_summable (ha : 0 < a) (h : Summable fun z : ℂ => (S z : ℝ) * ‖z‖ ^ (-a)) :
    GenSum 1 ⌊a⌋₊ S := by
  refine Summable.of_norm_bounded_eventually h ?_
  filter_upwards [h.tendsto_cofinite_zero.eventually_lt_const one_pos] with z hz
  rw [Real.norm_of_nonneg (by positivity), one_mul]
  rcases eq_or_ne (S z) 0 with h1 | h1
  · simp [h1]
  rcases eq_or_ne z 0 with rfl | hz0
  · simp; positivity
  have h2 : 0 < ‖z‖ := norm_pos_iff.2 hz0
  have h3 : (1 : ℝ) ≤ S z := by exact_mod_cast Nat.one_le_iff_ne_zero.2 h1
  have h4 : 1 ≤ ‖z‖ := by
    by_contra! h5
    have h6 : 1 ≤ ‖z‖ ^ (-a) := Real.one_le_rpow_of_pos_of_le_one_of_nonpos h2 h5.le (by linarith)
    nlinarith
  gcongr
  rw [← Real.rpow_natCast, ← Real.rpow_neg h2.le]
  refine Real.rpow_le_rpow_of_exponent_le h4 ?_
  push_cast; linarith [Nat.lt_floor_add_one a]

theorem expGrowth_exp_poly (P : Polynomial ℂ) (h : (P.natDegree : ℝ) ≤ a) :
    ExpGrowth (fun k => cexp (P.eval k)) a := by
  refine ⟨∑ i ∈ Finset.range (P.natDegree + 1), ‖P.coeff i‖, by positivity, fun k => ?_⟩
  refine (Complex.norm_exp_le_exp_norm _).trans (Real.exp_le_exp.2 ?_)
  have h1 : 1 ≤ 1 + ‖k‖ := by linarith [norm_nonneg k]
  rw [Polynomial.eval_eq_sum_range, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i hi => ?_)
  rw [norm_mul, norm_pow]
  gcongr
  calc ‖k‖ ^ i ≤ (1 + ‖k‖) ^ i := by gcongr; linarith
    _ = (1 + ‖k‖) ^ (i : ℝ) := (Real.rpow_natCast _ _).symm
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le h1 (le_trans (by
      exact_mod_cast Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)) h)

theorem expGrowth_of_summable (hV : EM V) (oV : entireOrder (jostFunction V) < ⊤) (ha : 1 ≤ a)
    (h : Summable fun z : ℂ => (resLow V z : ℝ) * ‖z‖ ^ (-a)) : ExpGrowth (wJ (cpx V)) a := by
  have ha0 : 0 < a := by linarith
  have hs := genSum_of_summable ha0 h
  have hg := hs.expGrowth ha0 (Nat.floor_le ha0.le) (Nat.lt_floor_add_one a).le h
  obtain ⟨A, P, hA, hw⟩ := low_factor hV oV hs hg
  have hP : (P.natDegree : ℝ) ≤ a := by
    have h1 : (P.natDegree : ℝ) ≤ (max 1 ⌊a⌋₊ : ℕ) := by exact_mod_cast low_factor_degree hV hg hw
    refine h1.trans ?_
    push_cast
    exact max_le ha (Nat.floor_le ha0.le)
  have h1 := (((expGrowth_msProd A).mono ha).mul (expGrowth_exp_poly P hP)).mul hg
  obtain ⟨C, hC, h2⟩ := h1
  exact ⟨C, hC, fun k => by rw [hw]; exact h2 k⟩

theorem convExponent_eq_order' (hV : EM V) (h0 : ¬ ∀ᵐ x : ℝ, V x = 0)
    (oV : entireOrder (jostFunction V) < ⊤) :
    convExponent (resLow V) = entireOrder (jostFunction V) ∧
      1 ≤ entireOrder (jostFunction V) ∧
      0 < limsup (fun r : ℝ => countIn (resLow V) {z | ‖z‖ ≤ r} / ENNReal.ofReal r) atTop := by
  have dw : Differentiable ℂ (wJ (cpx V)) := differentiable_wJ hV.ofReal
  have key : ∀ a : ℝ, 0 < a → (Summable fun z : ℂ => (resLow V z : ℝ) * ‖z‖ ^ (-a)) → 1 ≤ a :=
    fun a ha hs => by
      by_contra! h1
      exact h0 (ae_zero_of_small hV oV fun ε hε => small_of_summable ha h1.le hs (resLow_zero V) hε)
  have h1 : (1 : EReal) ≤ convExponent (resLow V) := by
    refine le_sInf ?_
    rintro _ ⟨a, ⟨ha, hs⟩, rfl⟩
    exact EReal.coe_le_coe_iff.2 (key a ha hs)
  have h2 : convExponent (resLow V) = entireOrder (jostFunction V) := by
    refine le_antisymm (le_of_forall_gt fun c hc => ?_) (le_sInf ?_)
    · obtain ⟨a, h3, h4⟩ := EReal.lt_iff_exists_real_btwn.1 hc
      obtain ⟨b, h5, h6⟩ := EReal.lt_iff_exists_real_btwn.1 h3
      have hb : 0 ≤ b := by exact_mod_cast (entireOrder_nonneg _).trans h5.le
      have hab : b < a := by exact_mod_cast h6
      rw [jostFunction_eq hV] at h5
      have h7 := (discGrowth_low hV hb (expGrowth_of_order dw.continuous h5)).summable hb hab
      have h8 : convExponent (resLow V) ≤ (a : EReal) :=
        sInf_le (mem_image_of_mem _ ⟨by linarith, h7⟩)
      exact h8.trans_lt h4
    · rintro _ ⟨a, ⟨ha, hs⟩, rfl⟩
      rw [jostFunction_eq hV]
      exact order_le_of_expGrowth ha.le (expGrowth_of_summable hV oV (key a ha hs) hs)
  refine ⟨h2, h2 ▸ h1, pos_iff_ne_zero.2 fun h3 => h0 (ae_zero_of_small hV oV fun ε hε => ?_)⟩
  have h4 := eventually_lt_of_limsup_lt (h3.trans_lt (ENNReal.ofReal_pos.2 hε))
  obtain ⟨R, hR⟩ := eventually_atTop.1 h4
  refine ⟨max R 1, fun r hr => ?_⟩
  have hr0 : 0 < r := by linarith [(le_max_right _ _).trans hr]
  have h5 := (hR r ((le_max_left _ _).trans hr)).le
  rw [ENNReal.div_le_iff (ENNReal.ofReal_pos.2 hr0).ne' ENNReal.ofReal_ne_top,
    ← ENNReal.ofReal_mul hε.le] at h5
  exact h5

end RapidDecay
