module

public import RapidDecay.Divide
public import RapidDecay.Pairing
public import Mathlib.Analysis.Complex.PhragmenLindelof
public import Mathlib.Analysis.Complex.BorelCaratheodory
public import Mathlib.Analysis.Complex.Liouville
public import Mathlib.Analysis.Calculus.LogDeriv
public import Mathlib.Topology.Algebra.Polynomial

/-!
# Jost functions with finitely many zeros

If `log⁺|w|` is `O(e^{η|k|})` for every `η > 0` and `w` has finitely many zeros, then `w = 2ik + c`.
-/

@[expose] public section

noncomputable section

open Filter Topology Complex Set Asymptotics

namespace RapidDecay

/-- An entire function of zero exponential type that is bounded in a half-plane is bounded. -/
theorem bounded_of_zero_type {ψ : ℂ → ℂ} (hψ : Differentiable ℂ ψ)
    (hg : ∀ η : ℝ, 0 < η → ∃ C : ℝ, ∀ k, ‖ψ k‖ ≤ C * Real.exp (η * ‖k‖)) {M Y : ℝ}
    (hM : ∀ k : ℂ, Y ≤ k.im → ‖ψ k‖ ≤ M) (k : ℂ) : ‖ψ k‖ ≤ M := by
  rcases le_total Y k.im with hk | hk
  · exact hM k hk
  set f : ℂ → ℂ := fun z => ψ (I * (Y - z))
  have hf : Differentiable ℂ f := hψ.comp (by fun_prop)
  have hn : ∀ z : ℂ, ‖I * ((Y : ℂ) - z)‖ ≤ |Y| + ‖z‖ := fun z => by
    rw [norm_mul, norm_I, one_mul]; exact (norm_sub_le _ _).trans (by simp)
  have key : ∀ ε : ℝ, 0 < ε → ∀ z : ℂ, 0 ≤ z.re → ‖cexp (-ε * z) * f z‖ ≤ M := by
    intro ε hε z hz
    obtain ⟨C, hC⟩ := hg (ε / 2) (by positivity)
    have hC' : ∀ z : ℂ, ‖f z‖ ≤ |C| * Real.exp (ε / 2 * |Y|) * Real.exp (ε / 2 * ‖z‖) := fun z => by
      refine (hC _).trans ?_
      rw [mul_assoc, ← Real.exp_add, ← mul_add]
      gcongr
      · exact le_abs_self C
      · exact hn z
    refine PhragmenLindelof.right_half_plane_of_tendsto_zero_on_real
      (f := fun z => cexp (-ε * z) * f z) (Differentiable.diffContOnCl (by fun_prop))
      ⟨1, by norm_num, ε / 2, ?_⟩ ?_ (fun x => ?_) hz
    · refine IsBigO.of_bound (|C| * Real.exp (ε / 2 * |Y|)) ?_
      filter_upwards [mem_inf_of_right (mem_principal_self _)] with z hz
      have hz' : 0 < z.re := hz
      rw [norm_mul, Complex.norm_exp, Real.norm_of_nonneg (Real.exp_pos _).le, Real.rpow_one]
      have h1 : Real.exp (-(ε : ℂ) * z).re ≤ 1 := by
        rw [Real.exp_le_one_iff]; simp; positivity
      calc _ ≤ 1 * ‖f z‖ := by gcongr
        _ ≤ _ := by rw [one_mul]; exact hC' z
    · have h1 : Tendsto (fun x : ℝ => |C| * Real.exp (ε / 2 * |Y|) * Real.exp (-(ε / 2) * x)) atTop
          (𝓝 0) := by
        have := (Real.tendsto_exp_atBot.comp ((tendsto_id (α := ℝ)).const_mul_atTop_of_neg
          (show -(ε / 2) < 0 by linarith))).const_mul (|C| * Real.exp (ε / 2 * |Y|))
        simpa using this
      refine squeeze_zero_norm' ?_ h1
      filter_upwards [eventually_ge_atTop 0] with x hx
      have h2 := hC' x
      rw [norm_real, Real.norm_of_nonneg hx] at h2
      have h3 : ‖cexp (-ε * x)‖ = Real.exp (-ε * x) := by
        rw [Complex.norm_exp]; congr 1; simp
      rw [norm_mul, h3]
      calc _ ≤ Real.exp (-ε * x) *
            (|C| * Real.exp (ε / 2 * |Y|) * Real.exp (ε / 2 * x)) := by gcongr
        _ = |C| * Real.exp (ε / 2 * |Y|) * (Real.exp (-ε * x) * Real.exp (ε / 2 * x)) := by ring
        _ = _ := by rw [← Real.exp_add]; congr 2; ring
    · have h3 : ‖cexp (-ε * (x * I))‖ = 1 := by
        rw [Complex.norm_exp, Real.exp_eq_one_iff]; simp
      rw [norm_mul, h3, one_mul]
      refine hM _ (le_of_eq ?_)
      simp
  set z : ℂ := Y + I * k
  have hz : 0 ≤ z.re := by simp [z]; linarith
  have e : f z = ψ k := by
    simp only [f, z]; congr 1; linear_combination -k * I_sq
  have h1 : Tendsto (fun ε : ℝ => ‖cexp (-ε * z) * f z‖) (𝓝[>] 0) (𝓝 ‖f z‖) := by
    have : Continuous fun ε : ℝ => ‖cexp (-ε * z) * f z‖ := by fun_prop
    simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
  rw [← e]
  refine le_of_tendsto h1 ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε using key ε hε z hz

/-- Borel–Carathéodory for the derivative of an entire function. -/
theorem deriv_growth {g : ℂ → ℂ} (hg : Differentiable ℂ g)
    (h : ∀ η : ℝ, 0 < η → ∃ C : ℝ, ∀ k, (g k).re ≤ C * Real.exp (η * ‖k‖)) {η : ℝ} (hη : 0 < η) :
    ∃ C : ℝ, ∀ k, ‖deriv g k‖ ≤ C * Real.exp (η * ‖k‖) := by
  obtain ⟨C, hC⟩ := h (η / 2) (by positivity)
  -- a bound for `g`
  have h1 : ∀ z, ‖g z‖ ≤ (2 * (|C| * Real.exp η + 1) + 3 * ‖g 0‖) * Real.exp (η * ‖z‖) := by
    intro z
    set R := 2 * ‖z‖ + 2
    have hR : 0 < R := by positivity
    set M := |C| * Real.exp (η / 2 * R) + 1
    have hz : z ∈ Metric.ball (0 : ℂ) R := by
      rw [mem_ball_zero_iff]; simp only [R]; linarith [norm_nonneg z]
    have h2 := Complex.borelCaratheodory (M := M) (f := g) (by positivity) hg.differentiableOn
      (fun k hk => by
        rw [mem_ball_zero_iff] at hk
        calc (g k).re ≤ C * Real.exp (η / 2 * ‖k‖) := hC k
          _ ≤ |C| * Real.exp (η / 2 * R) := by gcongr; exact le_abs_self C
          _ ≤ M := by simp only [M]; linarith) hR hz
    have hz0 := norm_nonneg z
    have h3 : 0 < R - ‖z‖ := by simp only [R]; linarith
    have h4 : 2 * M * ‖z‖ / (R - ‖z‖) ≤ 2 * M := by
      rw [div_le_iff₀ h3]
      have : 0 < M := by positivity
      gcongr; simp only [R]; linarith
    have h5 : ‖g 0‖ * (R + ‖z‖) / (R - ‖z‖) ≤ 3 * ‖g 0‖ := by
      rw [div_le_iff₀ h3]
      calc _ ≤ ‖g 0‖ * (3 * (R - ‖z‖)) := by gcongr; simp only [R]; linarith
        _ = _ := by ring
    have h6 : Real.exp (η / 2 * R) = Real.exp η * Real.exp (η * ‖z‖) := by
      rw [← Real.exp_add]; congr 1; simp only [R]; ring
    have h7 : 1 ≤ Real.exp (η * ‖z‖) := Real.one_le_exp (by positivity)
    calc ‖g z‖ ≤ 2 * M + 3 * ‖g 0‖ := h2.trans (add_le_add h4 h5)
      _ = 2 * (|C| * Real.exp η * Real.exp (η * ‖z‖)) + (2 + 3 * ‖g 0‖) * 1 := by
          simp only [M]; rw [h6]; ring
      _ ≤ 2 * (|C| * Real.exp η * Real.exp (η * ‖z‖)) +
          (2 + 3 * ‖g 0‖) * Real.exp (η * ‖z‖) := by gcongr
      _ = _ := by ring
  refine ⟨(2 * (|C| * Real.exp η + 1) + 3 * ‖g 0‖) * Real.exp η, fun k => ?_⟩
  have h2 := norm_deriv_le_of_forall_mem_sphere_norm_le (c := k) (f := g) one_pos
    hg.diffContOnCl (C := (2 * (|C| * Real.exp η + 1) + 3 * ‖g 0‖) * Real.exp (η * (‖k‖ + 1)))
    fun z hz => (h1 z).trans (by
      have : ‖z‖ ≤ ‖k‖ + 1 := by
        have := norm_sub_norm_le z k
        rw [mem_sphere_iff_norm.1 hz] at this; linarith
      gcongr)
  rw [div_one] at h2
  refine h2.trans (le_of_eq ?_)
  rw [mul_assoc _ (Real.exp η), ← Real.exp_add]; congr 2; ring

variable {w b : ℂ → ℂ} {K : Finset ℝ}

/-- `log⁺|w|` is `O(e^{η|k|})` for every `η > 0`. -/
def SmallGrowth (w : ℂ → ℂ) : Prop :=
  ∀ η : ℝ, 0 < η → ∃ C : ℝ, 0 ≤ C ∧ ∀ k, ‖w k‖ ≤ Real.exp (C * Real.exp (η * ‖k‖))

/-- The logarithmic derivative of `w` decays in the upper half-plane. -/
theorem ScatData.logDeriv_bound (h : ScatData w b K) :
    ∃ C R : ℝ, 0 ≤ C ∧ ∀ k : ℂ, 1 ≤ k.im → R ≤ ‖k‖ → ‖logDeriv w k‖ ≤ C / ‖k‖ := by
  obtain ⟨C, hC⟩ := h.asym
  obtain ⟨R, hR, hw⟩ := h.norm_w_ge
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0 (by simp))
  refine ⟨C + 2, max R 1, by positivity, fun k hk hkR => ?_⟩
  have h1 := norm_deriv_le_of_forall_mem_sphere_norm_le (c := k) (f := fun k => w k - 2 * I * k)
    one_pos (h.dw.sub (by fun_prop)).diffContOnCl (C := C) fun z hz => hC z (by
      have h2 := (abs_im_le_norm (z - k)).trans (mem_sphere_iff_norm.1 hz).le
      rw [sub_im] at h2; linarith [(abs_le.1 h2).1])
  have h2 : deriv (fun k => w k - 2 * I * k) k = deriv w k - 2 * I := by
    rw [deriv_fun_sub (h.dw k) (by fun_prop)]
    congr 1
    simp
  rw [h2, div_one] at h1
  have h3 : ‖deriv w k‖ ≤ C + 2 := by
    calc _ = ‖(deriv w k - 2 * I) + 2 * I‖ := by ring_nf
      _ ≤ _ := (norm_add_le _ _).trans (by gcongr; simp)
  have hk0 : 0 < ‖k‖ := by linarith [le_max_right R 1]
  have h4 := hw k (by linarith) ((le_max_left _ _).trans hkR)
  rw [logDeriv_apply, norm_div]
  gcongr

/-- The logarithmic derivative of a polynomial outside a large disc. -/
theorem logDeriv_prod_bound {Z : Finset ℂ} (n : ℂ → ℕ) {ρ : ℝ} (hρ0 : 0 ≤ ρ)
    (hρ : ∀ z ∈ Z, ‖z‖ ≤ ρ) {k : ℂ} (hkR : 2 * ρ + 1 ≤ ‖k‖) :
    ∏ z ∈ Z, (k - z) ^ n z ≠ 0 ∧
      ‖logDeriv (fun k => ∏ z ∈ Z, (k - z) ^ n z) k‖ ≤ (2 * ∑ z ∈ Z, (n z : ℝ)) / ‖k‖ := by
  set P : ℂ → ℂ := fun k => ∏ z ∈ Z, (k - z) ^ n z
  have hk0 : 0 < ‖k‖ := by linarith
  have hkz : ∀ z ∈ Z, ‖k‖ / 2 ≤ ‖k - z‖ := fun z hz => by
    have := norm_sub_norm_le k z
    linarith [hρ z hz]
  have hne : ∀ z ∈ Z, k - z ≠ 0 := fun z hz h0 => by
    have := hkz z hz; rw [h0, norm_zero] at this; linarith
  refine ⟨ Finset.prod_ne_zero_iff.2 fun z hz => pow_ne_zero _ (hne z hz), ?_⟩
  have e2 : logDeriv P k = ∑ z ∈ Z, (n z : ℂ) / (k - z) := by
    simp only [P]
    rw [logDeriv_fun_prod (f := fun z k => (k - z) ^ n z)
      (fun z hz => pow_ne_zero _ (hne z hz)) fun z _ => by fun_prop]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [logDeriv_fun_pow (f := fun k : ℂ => k - z) (by fun_prop), logDeriv_apply]
    simp [div_eq_mul_inv]
  rw [e2, Finset.mul_sum, Finset.sum_div]
  refine norm_sum_le_of_le _ fun z hz => ?_
  rw [norm_div, Complex.norm_natCast]
  calc _ ≤ (n z : ℝ) / (‖k‖ / 2) := by have := hkz z hz; gcongr
    _ = _ := by field_simp

/-- The real part of `g` in `w = P e^g`, where `P` is a polynomial. -/
theorem re_log_bound {w g : ℂ → ℂ} {Z : Finset ℂ} {n : ℂ → ℕ} (dg : Differentiable ℂ g)
    (hwP : ∀ k, w k = (∏ z ∈ Z, (k - z) ^ n z) * cexp (g k)) {ρ : ℝ} (hρ : ∀ z ∈ Z, ‖z‖ ≤ ρ)
    (hgr : SmallGrowth w) :
    ∀ η : ℝ, 0 < η → ∃ C : ℝ, ∀ k, (g k).re ≤ C * Real.exp (η * ‖k‖) := by
  intro η hη
  obtain ⟨C, hC0, hC⟩ := hgr η hη
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : ℂ) (ρ + 1)).exists_bound_of_continuousOn
    dg.continuous.continuousOn
  refine ⟨max C |M|, fun k => ?_⟩
  rcases le_total ‖k‖ (ρ + 1) with hk | hk
  · calc (g k).re ≤ |M| * 1 := by
          rw [mul_one]
          exact (re_le_norm _).trans ((hM k (by simpa using hk)).trans (le_abs_self M))
      _ ≤ _ := by
          gcongr
          · exact le_max_right _ _
          · exact Real.one_le_exp (by positivity)
  · have hP1 : 1 ≤ ‖∏ z ∈ Z, (k - z) ^ n z‖ := by
      rw [norm_prod]
      refine Finset.one_le_prod₀ fun z hz => ?_
      rw [norm_pow]
      refine one_le_pow₀ ?_
      have := norm_sub_norm_le k z
      linarith [hρ z hz]
    have h4 := hC k
    rw [hwP, norm_mul, Complex.norm_exp] at h4
    have h5 : Real.exp (g k).re ≤ Real.exp (C * Real.exp (η * ‖k‖)) :=
      (le_mul_of_one_le_left (Real.exp_pos _).le hP1).trans h4
    refine (Real.exp_le_exp.1 h5).trans ?_
    gcongr; exact le_max_left _ _

/-- If `w - 2ik` is a polynomial, then it is constant. -/
theorem ScatData.linear_of_poly (h : ScatData w b K) (p : Polynomial ℂ)
    (hp : ∀ k, p.eval k = w k - 2 * I * k) : ∃ c : ℂ, ∀ k, w k = 2 * I * k + c := by
  have hdeg : p.degree ≤ 0 := by
    by_contra h4
    have h5 := p.tendsto_norm_atTop (not_le.1 h4) (z := fun y : ℝ => (y : ℂ) * I) (l := atTop)
      (by simpa using tendsto_abs_atTop_atTop)
    obtain ⟨C, hC⟩ := h.asym
    obtain ⟨y, hy1, hy2⟩ := ((h5.eventually_gt_atTop C).and (eventually_ge_atTop 0)).exists
    have := hC (y * I) (by simpa using hy2)
    rw [← hp] at this
    linarith
  rw [Polynomial.degree_le_zero_iff] at hdeg
  refine ⟨p.coeff 0, fun k => ?_⟩
  have h4 := hp k
  rw [hdeg, Polynomial.eval_C] at h4
  rw [h4]; ring

/-- **Finitely many zeros.** -/
theorem ScatData.linear_of_finite (h : ScatData w b K) (hfin : {k | w k = 0}.Finite)
    (hgr : SmallGrowth w) : ∃ c : ℂ, ∀ k, w k = 2 * I * k + c := by
  classical
  have hord : ∀ z, analyticOrderAt w z ≠ ⊤ := fun z hz => by
    have h1 : AnalyticOnNhd ℂ w univ := h.dw.differentiableOn.analyticOnNhd isOpen_univ
    have h2 := h1.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ (mem_univ z)
      (analyticOrderAt_eq_top.1 hz)
    exact h.real_ne one_ne_zero (h2 (mem_univ _))
  obtain ⟨g₁, d1, h1, h2⟩ := exists_divide h.dw hfin.toFinset hord
  set Z := hfin.toFinset
  set n : ℂ → ℕ := fun z => (analyticOrderAt w z).toNat
  have h3 : ∀ k, g₁ k ≠ 0 := fun k h0 => by
    have : w k = 0 := by rw [h2, h0, mul_zero]
    exact h1 k (by simpa [Z] using this) h0
  obtain ⟨g, dg, hg⟩ := exists_entire_log d1 h3
  set P : ℂ → ℂ := fun k => ∏ z ∈ Z, (k - z) ^ n z
  have dP : Differentiable ℂ P := Differentiable.fun_finsetProd fun z _ => by fun_prop
  have hwP : ∀ k, w k = P k * cexp (g k) := fun k => by rw [h2, hg]
  -- the zeros lie in a disc
  obtain ⟨ρ, hρ0, hρ⟩ : ∃ ρ : ℝ, 0 ≤ ρ ∧ ∀ z ∈ Z, ‖z‖ ≤ ρ :=
    ⟨∑ z ∈ Z, ‖z‖, by positivity, fun z hz =>
      Finset.single_le_sum (f := fun z : ℂ => ‖z‖) (fun _ _ => norm_nonneg _) hz⟩
  -- the real part of `g`
  have hre := re_log_bound dg hwP hρ hgr
  -- `g'` in the upper half-plane
  obtain ⟨C, R, hC0, hC⟩ := h.logDeriv_bound
  obtain ⟨R', hR', hw⟩ := h.norm_w_ge
  have hψ : ∀ k : ℂ, 1 ≤ k.im → max (max R R') (2 * ρ + 1) ≤ ‖k‖ →
      ‖deriv g k‖ ≤ (C + 2 * ∑ z ∈ Z, (n z : ℝ)) / ‖k‖ := by
    intro k hk hkR
    obtain ⟨hPk, h5⟩ := logDeriv_prod_bound n hρ0 hρ ((le_max_right _ _).trans hkR)
    have e1 : logDeriv w k = logDeriv P k + deriv g k := by
      rw [funext hwP, logDeriv_fun_mul (f := P) (g := fun k => cexp (g k)) k hPk (Complex.exp_ne_zero _) (dP k)
        (by fun_prop)]
      congr 1
      rw [logDeriv_apply, (dg k).hasDerivAt.cexp.deriv, mul_div_cancel_left₀ _
        (Complex.exp_ne_zero _)]
    have h6 := hC k hk ((le_max_left _ _).trans ((le_max_left _ _).trans hkR))
    have h7 : deriv g k = logDeriv w k - logDeriv P k := by rw [e1]; ring
    rw [h7, add_div]
    exact (norm_sub_le _ _).trans (add_le_add h6 h5)
  set N := C + 2 * ∑ z ∈ Z, (n z : ℝ)
  have hN : 0 ≤ N := by positivity
  set R₀ := max (max R R') (2 * ρ + 1)
  have hR₀ : 1 ≤ R₀ := le_max_of_le_right (by linarith)
  have dg' : Differentiable ℂ (deriv g) := dg.deriv
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : ℂ) R₀).exists_bound_of_continuousOn
    dg'.continuous.continuousOn
  have hb := bounded_of_zero_type dg' (fun η hη => deriv_growth dg hre hη) (M := max M N) (Y := 1)
    fun k hk => by
      rcases le_total ‖k‖ R₀ with h4 | h4
      · exact (hM k (by simpa using h4)).trans (le_max_left _ _)
      · refine (hψ k hk h4).trans (le_max_of_le_right (div_le_self hN (hR₀.trans h4)))
  -- by Liouville `g' = 0`
  have hconst : ∀ k, deriv g k = 0 := by
    have h4 : ∀ k, deriv g k = deriv g 0 := fun k =>
      dg'.apply_eq_apply_of_bounded (isBounded_iff_forall_norm_le.2
        ⟨max M N, by rintro _ ⟨k, rfl⟩; exact hb k⟩) k 0
    have h5 : ‖deriv g 0‖ ≤ 0 := by
      refine le_of_tendsto' (f := fun _ : ℕ => ‖deriv g 0‖) (x := atTop) tendsto_const_nhds
        (fun _ => le_refl _) |>.trans ?_
      have h6 : Tendsto (fun y : ℝ => N / y) atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_id
      refine ge_of_tendsto h6 ?_
      filter_upwards [eventually_ge_atTop R₀] with y hy
      have hy0 : 0 < y := by linarith
      have hn : ‖(y : ℂ) * I‖ = y := by simp [hy0.le]
      have h7 := hψ (y * I) (by simp; linarith) (by rw [hn]; exact hy)
      rwa [hn, h4] at h7
    exact fun k => by rw [h4 k]; exact norm_le_zero_iff.1 h5
  have hg0 : ∀ k, g k = g 0 := fun k => is_const_of_deriv_eq_zero dg hconst k 0
  -- hence `w` is a polynomial
  set p : Polynomial ℂ := Polynomial.C (cexp (g 0)) *
    ∏ z ∈ Z, (Polynomial.X - Polynomial.C z) ^ n z - Polynomial.C (2 * I) * Polynomial.X
  have hp : ∀ k, p.eval k = w k - 2 * I * k := fun k => by
    rw [hwP, hg0]; simp [p, P, Polynomial.eval_prod]; ring
  exact h.linear_of_poly p hp

end RapidDecay
