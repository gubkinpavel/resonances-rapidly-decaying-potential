module

public import RapidDecay.QFun
public import Mathlib.Analysis.Complex.JensenFormula
public import Mathlib.Analysis.Complex.BorelCaratheodory
public import Mathlib.Analysis.Complex.Liouville

/-!
# Logarithms of quotients of entire functions of finite order

If `w = H e^g` with entire `w`, `H` of growth `exp(C(1+|k|)^N)`, then `g` is a polynomial of degree
at most `N`. The proof uses Jensen's formula and the Poisson formula.
-/

@[expose] public section

noncomputable section

open Filter Topology Complex Set Real Metric Polynomial

namespace RapidDecay

/-- An entire function of polynomial growth is a polynomial. -/
theorem polynomial_of_growth {f : ℂ → ℂ} (hf : Differentiable ℂ f) {C : ℝ} {N : ℕ}
    (h : ∀ k, ‖f k‖ ≤ C * (1 + ‖k‖) ^ N) :
    ∃ p : ℂ[X], p.natDegree ≤ N ∧ ∀ k, p.eval k = f k := by
  induction N generalizing f C with
  | zero =>
    refine ⟨Polynomial.C (f 0), by simp, fun k => ?_⟩
    rw [Polynomial.eval_C]
    exact hf.apply_eq_apply_of_bounded (isBounded_iff_forall_norm_le.2
      ⟨C, by rintro _ ⟨k, rfl⟩; simpa using h k⟩) 0 k
  | succ N ih =>
    obtain ⟨g, dg, hg⟩ := exists_div_linear (hf.sub_const (f 0)) (a := 0) (by simp)
    obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_bound_of_continuousOn
      dg.continuous.continuousOn
    have hC : 0 ≤ C := by have := (norm_nonneg _).trans (h 0); simpa using this
    have hb : ∀ k, ‖g k‖ ≤ (|M| + 4 * C) * (1 + ‖k‖) ^ N := fun k => by
      have h1 : 1 ≤ (1 + ‖k‖) ^ N := one_le_pow₀ (by linarith [norm_nonneg k])
      rcases le_total ‖k‖ 1 with hk | hk
      · calc _ ≤ |M| * 1 := by rw [mul_one]; exact (hM k (by simpa using hk)).trans (le_abs_self M)
          _ ≤ _ := by gcongr; linarith
      · have hk0 : 0 < ‖k‖ := by linarith
        have h2 : ‖k‖ * ‖g k‖ ≤ 2 * C * (1 + ‖k‖) ^ (N + 1) := by
          have h3 := hg k
          rw [sub_zero] at h3
          rw [← norm_mul, h3]
          have h4 := h k
          have h5 := h 0
          rw [norm_zero, add_zero, one_pow, mul_one] at h5
          have h6 : 1 ≤ (1 + ‖k‖) ^ (N + 1) := one_le_pow₀ (by linarith)
          have := norm_sub_le (f k) (f 0)
          nlinarith
        have h3 : ‖k‖ * ‖g k‖ ≤ ‖k‖ * (4 * C * (1 + ‖k‖) ^ N) := by
          refine h2.trans ?_
          rw [pow_succ]
          have : 0 ≤ 2 * C * (1 + ‖k‖) ^ N := by positivity
          nlinarith
        refine (le_of_mul_le_mul_left h3 hk0).trans ?_
        gcongr
        linarith [abs_nonneg M]
    obtain ⟨p, hp, hp'⟩ := ih dg hb
    refine ⟨Polynomial.X * p + Polynomial.C (f 0), ?_, fun k => ?_⟩
    · refine (Polynomial.natDegree_add_C).le.trans ((Polynomial.natDegree_mul_le).trans ?_)
      have := Polynomial.natDegree_X_le (R := ℂ)
      omega
    · have := hg k
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_C, hp']
      linear_combination this

/-- The mean value of `|log|f||` over a circle. -/
theorem avg_abs_log {f : ℂ → ℂ} (hf : Differentiable ℂ f) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ r M : ℝ, 1 ≤ r → 0 ≤ M → (∀ z, ‖z‖ = r → ‖f z‖ ≤ Real.exp M) →
      circleAverage (fun z => |Real.log ‖f z‖|) 0 r ≤ 2 * M + c := by
  have hfa : ∀ s, AnalyticOnNhd ℂ f s := fun s z _ => hf.analyticAt z
  refine ⟨|Real.log ‖meromorphicTrailingCoeffAt f 0‖|, abs_nonneg _, fun r M hr hM hfM => ?_⟩
  have hr0 : |r| = r := abs_of_nonneg (by linarith)
  have i1 : CircleIntegrable (fun z => Real.log ‖f z‖) 0 r :=
    (hfa _).meromorphicOn.circleIntegrable_log_norm
  have h1 : Real.log ‖meromorphicTrailingCoeffAt f 0‖ ≤ circleAverage (fun z => Real.log ‖f z‖) 0 r := by
    rw [MeromorphicOn.circleAverage_log_norm (by linarith) (hfa _).meromorphicOn]
    have hd := MeromorphicOn.AnalyticOnNhd.divisor_nonneg (hfa (closedBall 0 |r|))
    have h2 : 0 ≤ ∑ᶠ u, (MeromorphicOn.divisor f (closedBall 0 |r|) u : ℝ) *
        Real.log (r * ‖(0 : ℂ) - u‖⁻¹) := by
      refine finsum_nonneg fun u => ?_
      by_cases hu : u ∈ closedBall (0 : ℂ) |r|
      · refine mul_nonneg (by exact_mod_cast hd u) ?_
        rw [mem_closedBall_zero_iff, hr0] at hu
        rw [zero_sub, norm_neg]
        rcases eq_or_ne u 0 with rfl | hu0
        · simp
        · refine Real.log_nonneg ?_
          rw [← div_eq_mul_inv, le_div_iff₀ (norm_pos_iff.2 hu0)]; linarith
      · rw [Function.locallyFinsuppWithin.apply_eq_zero_of_notMem _ hu]; simp
    have h3 : 0 ≤ (MeromorphicOn.divisor f (closedBall 0 |r|) 0 : ℝ) * Real.log r :=
      mul_nonneg (by exact_mod_cast hd 0) (Real.log_nonneg hr)
    linarith
  have h2 : circleAverage (fun z => |Real.log ‖f z‖|) 0 r ≤
      circleAverage (fun z => 2 * M - Real.log ‖f z‖) 0 r := by
    refine circleAverage_mono i1.abs ((circleIntegrable_const _ _ _).sub i1) fun z hz => ?_
    have h4 : Real.log ‖f z‖ ≤ M := by
      rcases eq_or_ne (f z) 0 with h5 | h5
      · simpa [h5] using hM
      · rw [Real.log_le_iff_le_exp (norm_pos_iff.2 h5)]
        exact hfM z (by simpa [hr0] using hz)
    rcases abs_cases (Real.log ‖f z‖) with h5 | h5 <;> linarith
  have h3 : circleAverage (fun z => 2 * M - Real.log ‖f z‖) 0 r =
      2 * M - circleAverage (fun z => Real.log ‖f z‖) 0 r := by
    have := circleAverage_sub (circleIntegrable_const (2 * M) 0 r) i1
    rw [circleAverage_const] at this
    exact this
  rw [h3] at h2
  have := neg_abs_le (Real.log ‖meromorphicTrailingCoeffAt f 0‖)
  linarith

/-- Growth of an entire function in terms of the mean values of its real part. -/
theorem growth_of_avg {g : ℂ → ℂ} (hg : Differentiable ℂ g) {C : ℝ} {N : ℕ} (hC : 0 ≤ C)
    (h : ∀ r, 1 ≤ r → circleAverage (fun z => |(g z).re|) 0 r ≤ C * (1 + r) ^ N) :
    ∃ C' : ℝ, ∀ k, ‖g k‖ ≤ C' * (1 + ‖k‖) ^ N := by
  have hc := hg.continuous
  -- the Poisson formula
  have h1 : ∀ r, 1 ≤ r → ∀ z, ‖z‖ ≤ r → (g z).re ≤ 3 * (C * (1 + 2 * r) ^ N) := fun r hr z hz => by
    have hz' : z ∈ ball (0 : ℂ) (2 * r) := by rw [mem_ball_zero_iff]; linarith
    have e1 := (hg.diffContOnCl (s := ball 0 (2 * r))).circleAverage_poissonKernel_smul hz'
    have hns : z ∉ sphere (0 : ℂ) |2 * r| := by
      rw [mem_sphere_zero_iff_norm, abs_of_pos (by linarith)]; intro h; linarith
    have cP := continuousOn_poissonKernel_sphere hns
    have i1 : CircleIntegrable (poissonKernel 0 z • g) 0 (2 * r) :=
      (cP.smul hc.continuousOn).circleIntegrable'
    have e2 := reCLM.circleAverage_comp_comm i1
    rw [e1] at e2
    change _ = (g z).re at e2
    rw [← e2]
    have hr2 : |2 * r| = 2 * r := abs_of_pos (by linarith)
    calc _ ≤ circleAverage (fun z => 3 * |(g z).re|) 0 (2 * r) := by
          refine circleAverage_mono (ContinuousOn.circleIntegrable' ?_)
            (ContinuousOn.circleIntegrable' (by fun_prop)) fun ζ hζ => ?_
          · exact reCLM.continuous.comp_continuousOn (cP.smul hc.continuousOn)
          · rw [mem_sphere_zero_iff_norm, hr2] at hζ
            have p1 : poissonKernel 0 z ζ = (‖ζ‖ ^ 2 - ‖z‖ ^ 2) / ‖ζ - z‖ ^ 2 := by
              simp [poissonKernel_def]
            have p2 : 2 * r - ‖z‖ ≤ ‖ζ - z‖ := by rw [← hζ]; exact norm_sub_norm_le _ _
            have p3 : 0 < 2 * r - ‖z‖ := by linarith
            have p0 := norm_nonneg z
            have p4 : 0 ≤ poissonKernel 0 z ζ := by
              rw [p1, hζ]; exact div_nonneg (by nlinarith) (by positivity)
            have p5 : poissonKernel 0 z ζ ≤ 3 := by
              rw [p1, hζ, div_le_iff₀ (by have := p3.trans_le p2; positivity)]
              have : (2 * r - ‖z‖) ^ 2 ≤ ‖ζ - z‖ ^ 2 := pow_le_pow_left₀ p3.le p2 2
              nlinarith
            change (poissonKernel 0 z ζ • g ζ).re ≤ _
            rw [Complex.smul_re, smul_eq_mul]
            calc _ ≤ poissonKernel 0 z ζ * |(g ζ).re| := by gcongr; exact le_abs_self _
              _ ≤ _ := by gcongr
      _ = 3 * circleAverage (fun z => |(g z).re|) 0 (2 * r) :=
          circleAverage_fun_smul (a := (3 : ℝ)) (f := fun z => |(g z).re|)
      _ ≤ _ := by gcongr; exact h _ (by linarith)
  -- Borel–Carathéodory
  refine ⟨2 * (3 * C * 5 ^ N + 1) + 3 * ‖g 0‖, fun k => ?_⟩
  set R := 2 * ‖k‖ + 1
  have hk0 := norm_nonneg k
  have hR : 1 ≤ R := by simp only [R]; linarith
  set M := 3 * (C * (1 + 2 * R) ^ N) + 1
  have hM : 0 < M := by positivity
  have hkR : k ∈ ball (0 : ℂ) R := by rw [mem_ball_zero_iff]; simp only [R]; linarith
  have h2 := Complex.borelCaratheodory (M := M) (f := g) hM hg.differentiableOn
    (fun z hz => by
      rw [mem_ball_zero_iff] at hz
      have := h1 R hR z hz.le
      change (g z).re ≤ M
      simp only [M]; linarith) (by linarith) hkR
  have h3 : 0 < R - ‖k‖ := by simp only [R]; linarith
  have h4 : 2 * M * ‖k‖ / (R - ‖k‖) ≤ 2 * M := by
    rw [div_le_iff₀ h3]; gcongr; simp only [R]; linarith
  have h5 : ‖g 0‖ * (R + ‖k‖) / (R - ‖k‖) ≤ 3 * ‖g 0‖ := by
    rw [div_le_iff₀ h3]
    calc _ ≤ ‖g 0‖ * (3 * (R - ‖k‖)) := by gcongr; simp only [R]; linarith
      _ = _ := by ring
  have h6 : (1 + 2 * R) ^ N ≤ 5 ^ N * (1 + ‖k‖) ^ N := by
    rw [← mul_pow]; gcongr; simp only [R]; linarith
  have h7 : 1 ≤ (1 + ‖k‖) ^ N := one_le_pow₀ (by linarith)
  calc ‖g k‖ ≤ 2 * M + 3 * ‖g 0‖ := h2.trans (add_le_add h4 h5)
    _ ≤ 2 * (3 * (C * (5 ^ N * (1 + ‖k‖) ^ N)) + 1 * (1 + ‖k‖) ^ N) +
        3 * ‖g 0‖ * (1 + ‖k‖) ^ N := by
        have h8 : C * (1 + 2 * R) ^ N ≤ C * (5 ^ N * (1 + ‖k‖) ^ N) := by gcongr
        have h9 : 3 * ‖g 0‖ * 1 ≤ 3 * ‖g 0‖ * (1 + ‖k‖) ^ N := by gcongr
        simp only [M]
        linarith
    _ = _ := by ring

/-- **The logarithm of a quotient is a polynomial.** -/
theorem log_quotient_poly {w H g : ℂ → ℂ} (dw : Differentiable ℂ w) (dH : Differentiable ℂ H)
    (dg : Differentiable ℂ g) (hH0 : ∀ z, analyticOrderAt H z ≠ ⊤) (he : ∀ k, w k = H k * cexp (g k)) {C : ℝ} {N : ℕ}
    (hC : 0 ≤ C) (gw : ∀ k, ‖w k‖ ≤ Real.exp (C * (1 + ‖k‖) ^ N))
    (gH : ∀ k, ‖H k‖ ≤ Real.exp (C * (1 + ‖k‖) ^ N)) :
    ∃ p : ℂ[X], p.natDegree ≤ N ∧ ∀ k, p.eval k = g k := by
  obtain ⟨c₁, hc₁, h1⟩ := avg_abs_log dw
  obtain ⟨c₂, hc₂, h2⟩ := avg_abs_log dH
  have hHa : AnalyticOnNhd ℂ H univ := fun z _ => dH.analyticAt z
  have hwa : AnalyticOnNhd ℂ w univ := fun z _ => dw.analyticAt z
  suffices hs : ∀ r, 1 ≤ r → circleAverage (fun z => |(g z).re|) 0 r ≤
      (4 * C + c₁ + c₂) * (1 + r) ^ N by
    obtain ⟨C', hC'⟩ := growth_of_avg dg (by positivity) hs
    exact polynomial_of_growth dg hC'
  intro r hr
  have hpow : 1 ≤ (1 + r) ^ N := one_le_pow₀ (by linarith)
  have i1 : CircleIntegrable (fun z => |Real.log ‖w z‖|) 0 r :=
    ((hwa.mono (subset_univ _)).meromorphicOn.circleIntegrable_log_norm).abs
  have i2 : CircleIntegrable (fun z => |Real.log ‖H z‖|) 0 r :=
    ((hHa.mono (subset_univ _)).meromorphicOn.circleIntegrable_log_norm).abs
  have hcod : ∀ᶠ z in codiscreteWithin (sphere (0 : ℂ) |r|), H z ≠ 0 := by
    have h3 : H ⁻¹' {0}ᶜ ∈ codiscrete ℂ := by
      obtain ⟨x, hx⟩ : ∃ x, H x ≠ 0 := by
        by_contra h; push Not at h
        exact hH0 0 (analyticOrderAt_eq_top.2 (Eventually.of_forall h))
      exact hHa.preimage_zero_mem_codiscrete hx
    exact codiscreteWithin_mono (subset_univ _) h3
  have e : circleAverage (fun z => |(g z).re|) 0 r =
      circleAverage (fun z => |Real.log ‖w z‖ - Real.log ‖H z‖|) 0 r := by
    refine circleAverage_congr_codiscreteWithin ?_ (by linarith)
    filter_upwards [hcod] with z hz
    rw [he, norm_mul, Real.log_mul (norm_ne_zero_iff.2 hz) (norm_ne_zero_iff.2
      (Complex.exp_ne_zero _)), Complex.norm_exp, Real.log_exp]
    congr 1; ring
  rw [e]
  have i3 : CircleIntegrable (fun z => |Real.log ‖w z‖ - Real.log ‖H z‖|) 0 r :=
    (((hwa.mono (subset_univ _)).meromorphicOn.circleIntegrable_log_norm).sub
      ((hHa.mono (subset_univ _)).meromorphicOn.circleIntegrable_log_norm)).abs
  calc _ ≤ circleAverage ((fun z => |Real.log ‖w z‖|) + fun z => |Real.log ‖H z‖|) 0 r :=
        circleAverage_mono i3 (i1.add i2) fun z _ => abs_sub _ _
    _ = circleAverage (fun z => |Real.log ‖w z‖|) 0 r +
        circleAverage (fun z => |Real.log ‖H z‖|) 0 r := circleAverage_add i1 i2
    _ ≤ (2 * (C * (1 + r) ^ N) + c₁) + (2 * (C * (1 + r) ^ N) + c₂) := by
        refine add_le_add (h1 r _ hr (by positivity) fun z hz => ?_)
          (h2 r _ hr (by positivity) fun z hz => ?_)
        · rw [← hz]; exact gw z
        · rw [← hz]; exact gH z
    _ ≤ _ := by nlinarith

end RapidDecay
