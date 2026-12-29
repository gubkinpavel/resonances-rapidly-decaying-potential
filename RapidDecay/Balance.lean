module

public import RapidDecay.BalanceFactor
public import RapidDecay.MontelEntire

/-!
# The symmetric factorization (Lemma 8.2)
-/

@[expose] public section

noncomputable section

open scoped ComplexConjugate
open Set Metric Filter Topology Complex

namespace RapidDecay

/-- Entire functions with equal fourth powers differ by a constant factor. -/
theorem eq_const_mul_of_pow_four {f g : ℂ → ℂ} (df : Differentiable ℂ f) (dg : Differentiable ℂ g)
    (h : ∀ z, f z ^ 4 = g z ^ 4) : ∃ c : ℂ, ‖c‖ = 1 ∧ ∀ z, f z = c * g z := by
  have af : ∀ {u : ℂ → ℂ}, Differentiable ℂ u → AnalyticOnNhd ℂ u univ := fun hu =>
    hu.differentiableOn.analyticOnNhd isOpen_univ
  have two : ∀ {u v : ℂ → ℂ}, Differentiable ℂ u → Differentiable ℂ v → (∀ z, u z * v z = 0) →
      (∀ z, u z = 0) ∨ ∀ z, v z = 0 := fun {u v} hu hv huv => by
    by_contra hcon
    push Not at hcon
    obtain ⟨⟨z, hz⟩, hv0⟩ := hcon
    have h1 : v =ᶠ[𝓝 z] 0 := by
      filter_upwards [hu.continuous.continuousAt.eventually_ne hz] with w hw
      exact (mul_eq_zero.1 (huv w)).resolve_left hw
    obtain ⟨w, hw⟩ := hv0
    exact hw ((af hv).eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ
      (mem_univ z) h1 (mem_univ w))
  have h1 := two (u := fun z => (f z - g z) * (f z + g z)) (v := fun z => (f z - I * g z) *
    (f z + I * g z)) (by fun_prop) (by fun_prop) fun z => by
      linear_combination h z - (f z ^ 2 * g z ^ 2 - g z ^ 4) * I_sq
  rcases h1 with h1 | h1
  · rcases two (df.sub dg) (df.add dg) h1 with h2 | h2
    · exact ⟨1, by simp, fun z => by have := h2 z; simp only [Pi.sub_apply] at this; linear_combination this⟩
    · exact ⟨-1, by simp, fun z => by have := h2 z; simp only [Pi.add_apply] at this; linear_combination this⟩
  · rcases two (df.sub (dg.const_mul I)) (df.add (dg.const_mul I)) h1 with h2 | h2
    · exact ⟨I, by simp, fun z => by have := h2 z; simp only [Pi.sub_apply] at this; linear_combination this⟩
    · exact ⟨-I, by simp, fun z => by have := h2 z; simp only [Pi.add_apply] at this; linear_combination this⟩

/-- The final normalization by a unimodular constant. -/
theorem normalize_factor {H Z : ℂ → ℂ} (h : EvenPos H) (dZ : Differentiable ℂ Z)
    (h1 : ∀ z, (Z z * Z (-z)) ^ 4 = H z ^ 4) (h2 : ∀ z, conj (Z (-conj z)) ^ 4 = Z z ^ 4) :
    ∃ c : ℂ, ‖c‖ = 1 ∧ (∀ z, c * Z (-conj z) = conj (c * Z z)) ∧
      ∀ z, (c * Z z) * (c * Z (-z)) = H z := by
  have d1 : Differentiable ℂ fun z => Z z * Z (-z) := dZ.mul (dZ.comp differentiable_neg)
  have d2 : Differentiable ℂ fun z => conj (Z (-conj z)) := fun z => by
    have h1 : DifferentiableAt ℂ (fun w => Z (-w)) (conj z) :=
      (dZ.comp differentiable_neg) (conj z)
    simpa [Function.comp_def] using h1.hasDerivAt.conj_conj.differentiableAt
  obtain ⟨c1, n1, e1⟩ := eq_const_mul_of_pow_four d1 h.d h1
  obtain ⟨c2, n2, e2⟩ := eq_const_mul_of_pow_four d2 dZ h2
  -- the two constants are related
  have hc : conj c2 = c1 := by
    obtain ⟨x, hx⟩ : ∃ x : ℝ, H x ≠ 0 := by
      by_contra hcon
      push Not at hcon
      obtain ⟨w, hw⟩ := h.ne
      exact hw (congrFun (eq_of_eq_real h.d (differentiable_const 0) fun u _ => hcon u) w)
    have a1 := e1 x
    have a2 := congrArg conj (e2 x)
    rw [conj_conj, conj_ofReal, map_mul] at a2
    rw [a2] at a1
    have hr : H x = ((H x).re : ℂ) := Complex.ext rfl (by simp [(h.real x).1])
    have hp : 0 < (H x).re := lt_of_le_of_ne (h.real x).2 fun h0 => hx (by rw [hr, ← h0]; simp)
    set a := (H x).re
    have a3 : conj c2 * ((normSq (Z x) : ℝ) : ℂ) = c1 * (a : ℂ) := by
      rw [← hr, ← a1, ← mul_conj]; ring
    have a4 := congrArg norm a3
    rw [norm_mul, norm_mul, RCLike.norm_conj, n1, n2, one_mul, one_mul, norm_real, norm_real,
      Real.norm_of_nonneg (normSq_nonneg _), Real.norm_of_nonneg hp.le] at a4
    rw [a4] at a3
    exact mul_right_cancel₀ (ofReal_ne_zero.2 hp.ne') a3
  obtain ⟨c, hc2⟩ := IsAlgClosed.exists_pow_nat_eq (conj c1) (n := 2) two_pos
  have nc : ‖c‖ = 1 := by
    have := congrArg norm hc2
    rw [norm_pow, RCLike.norm_conj, n1] at this
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 this
  have cc : c * conj c = 1 := by rw [mul_conj, normSq_eq_norm_sq, nc]; simp
  have c11 : conj c1 * c1 = 1 := by rw [mul_comm, mul_conj, normSq_eq_norm_sq, n1]; simp
  refine ⟨c, nc, fun z => ?_, fun z => ?_⟩
  · have a2 := congrArg conj (e2 z)
    rw [conj_conj, map_mul, hc] at a2
    rw [a2, map_mul]
    linear_combination (conj (Z z) * conj c) * c11 + conj (Z z) * conj c * c1 * hc2
      - (conj (Z z) * c1 * c) * cc
  · have := e1 z
    calc _ = c ^ 2 * (Z z * Z (-z)) := by ring
      _ = conj c1 * c1 * H z := by rw [this, hc2]; ring
      _ = _ := by rw [c11, one_mul]

theorem symmetric_factorization' :
    ∃ C : ℝ, 0 < C ∧ ∀ H : ℂ → ℂ, Differentiable ℂ H → (∀ z, H (-z) = H z) →
      (∀ x : ℝ, (H x).im = 0 ∧ 0 ≤ (H x).re) →
      ∃ Z : ℂ → ℂ, Differentiable ℂ Z ∧ (∀ z, Z (-conj z) = conj (Z z)) ∧
        (∀ z, Z z * Z (-z) = H z) ∧
        ∀ z : ℂ, ‖Z z‖ ^ 2 ≤ C * (2 + |z.im|) ^ C *
          sSup ((fun ζ => ‖H ζ‖) '' Metric.closedBall z 1) := by
  obtain ⟨C, C0, hC⟩ := exists_disc_factor
  refine ⟨Real.exp C, Real.exp_pos _, fun H dH hev hre => ?_⟩
  by_cases hne : ∃ w, H w ≠ 0
  swap
  · push Not at hne
    refine ⟨0, differentiable_const _, by simp, by simp [hne], fun z => ?_⟩
    simp only [Pi.zero_apply, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
    have : 0 ≤ sSup ((fun ζ => ‖H ζ‖) '' closedBall z 1) := Real.sSup_nonneg fun x ⟨w, _, hw⟩ =>
      hw ▸ norm_nonneg _
    positivity
  have h : EvenPos H := ⟨dH, hev, hre, hne⟩
  choose Zn dZ hZ bZ using fun n : ℕ => hC H h (n + 1) (by positivity)
  set S : ℂ → ℝ := fun z => sSup ((fun ζ => ‖H ζ‖) '' closedBall z 1)
  have hS : ∀ z, ∀ w ∈ closedBall z 1, ‖H w‖ ≤ S z := fun z w hw =>
    le_csSup ((isCompact_closedBall z 1).image dH.continuous.norm).bddAbove (mem_image_of_mem _ hw)
  have S0 : ∀ z, 0 < S z := fun z => by
    by_contra hcon
    have h1 : ∀ w ∈ closedBall z 1, H w = 0 := fun w hw =>
      norm_le_zero_iff.1 ((hS z w hw).trans (not_lt.1 hcon))
    have h2 : (closedBall z 1).Finite := (h.finite_zeros (isCompact_closedBall z 1)).subset
      fun w hw => ⟨hw, h1 w hw⟩
    exact (infinite_of_mem_nhds z (closedBall_mem_nhds z one_pos)) h2
  -- the local bounds
  have hbd : ∀ n : ℕ, ∀ z : ℂ, ‖z‖ < n → ‖Zn n z‖ ^ 2 ≤
      S z * Real.exp (C * (1 + Real.log (2 + |z.im|))) := fun n z hz =>
    bZ n z (by linarith) (S z) (S0 z) (hS z)
  obtain ⟨φ, Z, hφ, dZl, hlim⟩ := montel_entire Zn fun m => by
    obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : ℂ) (m + 1)).exists_bound_of_continuousOn
      dH.continuous.continuousOn
    set E := Real.exp (C * (1 + Real.log (2 + (m : ℝ))))
    refine ⟨√(M * E), ?_⟩
    filter_upwards [eventually_gt_atTop m] with n hn
    have hnm : (m : ℝ) + 1 ≤ n := by exact_mod_cast hn
    refine ⟨(dZ n).mono (ball_subset_ball (by linarith)), fun z hz => Real.le_sqrt_of_sq_le ?_⟩
    refine (hbd n z (by linarith)).trans ?_
    have h1 : S z ≤ M := csSup_le ((nonempty_closedBall.2 zero_le_one).image _) (by
      rintro _ ⟨w, hw, rfl⟩
      refine hM w ?_
      rw [mem_closedBall_zero_iff]
      rw [mem_closedBall, dist_eq_norm] at hw
      linarith [norm_le_norm_add_norm_sub' w z])
    have h2 : |z.im| ≤ m := (abs_im_le_norm z).trans hz
    have h3 := (S0 z).le.trans h1
    have h4 : Real.log (2 + |z.im|) ≤ Real.log (2 + (m : ℝ)) :=
      Real.log_le_log (by positivity) (by linarith)
    gcongr
    simp only [E]
    gcongr
  -- the limit
  have dense : Dense {z | H z ≠ 0} := by
    refine dense_iff_inter_open.2 fun U hU ⟨z, hz⟩ => ?_
    obtain ⟨r, hr, hrU⟩ := Metric.isOpen_iff.1 hU z hz
    by_contra hcon
    have h2 : (closedBall z (r / 2)).Finite :=
      (h.finite_zeros (isCompact_closedBall z (r / 2))).subset fun w hw => ⟨hw, by
        by_contra hw0
        exact hcon ⟨w, hrU (closedBall_subset_ball (by linarith) hw), hw0⟩⟩
    exact (infinite_of_mem_nhds z (closedBall_mem_nhds z (by linarith))) h2
  have inb : ∀ z : ℂ, ∀ᶠ n in atTop, z ∈ ball (0 : ℂ) ((φ n : ℝ) + 1) := fun z => by
    have := (tendsto_natCast_atTop_atTop (R := ℝ)).comp hφ.tendsto_atTop
    filter_upwards [this.eventually_gt_atTop ‖z‖] with n hn
    rw [mem_ball_zero_iff]
    have hn' : ‖z‖ < (φ n : ℝ) := hn
    linarith
  have hZneg : Continuous fun z => Z (-z) := dZl.continuous.comp continuous_neg
  have e1 : (fun z => (Z z * Z (-z)) ^ 4) = fun z => H z ^ 4 := by
    refine Continuous.ext_on dense ((dZl.continuous.mul hZneg).pow 4) (dH.continuous.pow 4)
      fun z hz => tendsto_nhds_unique (((hlim z).mul (hlim (-z))).pow 4) ?_
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [inb z] with n hn using ((hZ _ z hn hz).1).symm
  have e2 : (fun z => conj (Z (-conj z)) ^ 4) = fun z => Z z ^ 4 := by
    refine Continuous.ext_on dense ((continuous_conj.comp (dZl.continuous.comp
      continuous_conj.neg)).pow 4) (dZl.continuous.pow 4) fun z hz => ?_
    refine tendsto_nhds_unique (((continuous_conj.tendsto _).comp (hlim (-conj z))).pow 4) ?_
    refine ((hlim z).pow 4).congr' ?_
    filter_upwards [inb z] with n hn using ((hZ _ z hn hz).2).symm
  obtain ⟨c, nc, h1, h2⟩ := normalize_factor h dZl (congrFun e1) (congrFun e2)
  refine ⟨fun z => c * Z z, dZl.const_mul c, h1, h2, fun z => ?_⟩
  have hb : ‖Z z‖ ^ 2 ≤ S z * Real.exp (C * (1 + Real.log (2 + |z.im|))) := by
    refine le_of_tendsto ((hlim z).norm.pow 2) ?_
    have := (tendsto_natCast_atTop_atTop (R := ℝ)).comp hφ.tendsto_atTop
    filter_upwards [this.eventually_gt_atTop ‖z‖] with n hn using hbd (φ n) z hn
  rw [norm_mul, nc, one_mul]
  have hy : 1 ≤ 2 + |z.im| := by linarith [abs_nonneg z.im]
  refine hb.trans ?_
  rw [mul_comm]
  refine mul_le_mul_of_nonneg_right ?_ (S0 z).le
  rw [mul_add, mul_one, Real.exp_add, mul_comm C (Real.log _), ← Real.rpow_def_of_pos (by linarith)]
  gcongr
  linarith [Real.add_one_le_exp C]

end RapidDecay
