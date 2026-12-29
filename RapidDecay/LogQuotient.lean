module

public import RapidDecay.CircleLog

/-!
# Logarithms of quotients of entire functions: real exponents

The results of `CircleLog` for the growth `exp(C(1+|k|)^a)` with a real exponent `a ≥ 0`: the logarithm
of a quotient without zeros and poles is a polynomial of degree at most `⌊a⌋`.
-/

@[expose] public section

noncomputable section

open Filter Topology Complex Set Real Metric Polynomial

namespace RapidDecay

/-- The degree of a polynomial of growth `(1+|k|)^a`. -/
theorem natDegree_le_of_growth {p : ℂ[X]} {C a : ℝ} (ha : 0 ≤ a)
    (h : ∀ k : ℂ, ‖p.eval k‖ ≤ C * (1 + ‖k‖) ^ a) : p.natDegree ≤ ⌊a⌋₊ := by
  by_contra! hd
  have hd' : a < p.natDegree := (Nat.floor_lt ha).1 hd
  have hp : p ≠ 0 := by rintro rfl; simp at hd
  have hC : 0 ≤ C := by have := (norm_nonneg _).trans (h 0); simpa using this
  set L := ‖p.leadingCoeff‖
  have hL : 0 < L := norm_pos_iff.2 (leadingCoeff_ne_zero.2 hp)
  have t1 : Tendsto (fun x : ℝ => ‖p.reverse.eval ((x : ℂ)⁻¹)‖) atTop (𝓝 L) := by
    have h1 : Tendsto (fun x : ℝ => (x : ℂ)⁻¹) atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      refine (tendsto_inv_atTop_zero.comp (tendsto_abs_atTop_atTop (G := ℝ))).congr fun x => ?_
      simp
    have h2 := ((p.reverse.continuous.tendsto 0).comp h1).norm
    rwa [← coeff_zero_eq_eval_zero, coeff_zero_reverse] at h2
  have t2 : Tendsto (fun x : ℝ => x ^ ((p.natDegree : ℝ) - a)) atTop atTop :=
    tendsto_rpow_atTop (by linarith)
  obtain ⟨x, hx1, hx2, hx3⟩ := ((t1.eventually_const_lt (half_lt_self hL)).and
    ((t2.eventually_gt_atTop (2 * C * 2 ^ a / L)).and (eventually_ge_atTop 1))).exists
  have hx0 : 0 < x := by linarith
  have hxc : (x : ℂ) ≠ 0 := by exact_mod_cast hx0.ne'
  have e1 : p.eval (x : ℂ) = p.reverse.eval ((x : ℂ)⁻¹) * (x : ℂ) ^ p.natDegree := by
    let _ := invertibleOfNonzero hxc
    have := eval₂_reverse_mul_pow (RingHom.id ℂ) (x : ℂ) p
    rw [invOf_eq_inv] at this
    simpa [eval₂_id] using this.symm
  have h1 := h x
  rw [e1, norm_mul, norm_pow, norm_real, Real.norm_of_nonneg hx0.le] at h1
  have h2 : (1 + x) ^ a ≤ 2 ^ a * x ^ a := by
    rw [← Real.mul_rpow (by norm_num) hx0.le]; gcongr; linarith
  have h3 : x ^ p.natDegree = x ^ ((p.natDegree : ℝ) - a) * x ^ a := by
    rw [← Real.rpow_add hx0, sub_add_cancel, Real.rpow_natCast]
  have hxa : 0 < x ^ a := by positivity
  rw [h3] at h1
  have h4 : L / 2 * (x ^ ((p.natDegree : ℝ) - a) * x ^ a) ≤ C * (2 ^ a * x ^ a) :=
    ((mul_le_mul_of_nonneg_right hx1.le (by positivity)).trans h1).trans
      (mul_le_mul_of_nonneg_left h2 hC)
  have h5 : L / 2 * x ^ ((p.natDegree : ℝ) - a) ≤ C * 2 ^ a :=
    le_of_mul_le_mul_right (by linarith) hxa
  rw [div_lt_iff₀ hL] at hx2
  linarith

/-- An entire function of growth `(1+|k|)^a` is a polynomial. -/
theorem polynomial_of_growth_rpow {f : ℂ → ℂ} (hf : Differentiable ℂ f) {C a : ℝ} (ha : 0 ≤ a)
    (h : ∀ k, ‖f k‖ ≤ C * (1 + ‖k‖) ^ a) :
    ∃ p : ℂ[X], p.natDegree ≤ ⌊a⌋₊ ∧ ∀ k, p.eval k = f k := by
  have hC : 0 ≤ C := by have := (norm_nonneg _).trans (h 0); simpa using this
  obtain ⟨p, -, hp⟩ := polynomial_of_growth hf (N := ⌈a⌉₊) (C := C) fun k => (h k).trans (by
    rw [← Real.rpow_natCast]
    gcongr
    · linarith [norm_nonneg k]
    · exact Nat.le_ceil a)
  exact ⟨p, natDegree_le_of_growth ha fun k => by rw [hp]; exact h k, hp⟩

/-- Growth of an entire function in terms of the mean values of its real part. -/
theorem growth_of_avg_rpow {g : ℂ → ℂ} (hg : Differentiable ℂ g) {C N : ℝ} (hN : 0 ≤ N) (hC : 0 ≤ C)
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
    rw [← Real.mul_rpow (by norm_num) (by positivity)]; gcongr; simp only [R]; linarith
  have h7 : 1 ≤ (1 + ‖k‖) ^ N := Real.one_le_rpow (by linarith) hN
  calc ‖g k‖ ≤ 2 * M + 3 * ‖g 0‖ := h2.trans (add_le_add h4 h5)
    _ ≤ 2 * (3 * (C * (5 ^ N * (1 + ‖k‖) ^ N)) + 1 * (1 + ‖k‖) ^ N) +
        3 * ‖g 0‖ * (1 + ‖k‖) ^ N := by
        have h8 : C * (1 + 2 * R) ^ N ≤ C * (5 ^ N * (1 + ‖k‖) ^ N) := by gcongr
        have h9 : 3 * ‖g 0‖ * 1 ≤ 3 * ‖g 0‖ * (1 + ‖k‖) ^ N := by gcongr
        simp only [M]
        linarith
    _ = _ := by ring

/-- **The logarithm of a quotient is a polynomial.** -/
theorem log_quotient_poly_rpow {w H g : ℂ → ℂ} (dw : Differentiable ℂ w) (dH : Differentiable ℂ H)
    (dg : Differentiable ℂ g) (hH0 : ∀ z, analyticOrderAt H z ≠ ⊤) (he : ∀ k, w k = H k * cexp (g k)) {C N : ℝ}
    (hN : 0 ≤ N) (hC : 0 ≤ C) (gw : ∀ k, ‖w k‖ ≤ Real.exp (C * (1 + ‖k‖) ^ N))
    (gH : ∀ k, ‖H k‖ ≤ Real.exp (C * (1 + ‖k‖) ^ N)) :
    ∃ p : ℂ[X], p.natDegree ≤ ⌊N⌋₊ ∧ ∀ k, p.eval k = g k := by
  obtain ⟨c₁, hc₁, h1⟩ := avg_abs_log dw
  obtain ⟨c₂, hc₂, h2⟩ := avg_abs_log dH
  have hHa : AnalyticOnNhd ℂ H univ := fun z _ => dH.analyticAt z
  have hwa : AnalyticOnNhd ℂ w univ := fun z _ => dw.analyticAt z
  suffices hs : ∀ r, 1 ≤ r → circleAverage (fun z => |(g z).re|) 0 r ≤
      (4 * C + c₁ + c₂) * (1 + r) ^ N by
    obtain ⟨C', hC'⟩ := growth_of_avg_rpow dg hN (by positivity) hs
    exact polynomial_of_growth_rpow dg hN hC'
  intro r hr
  have hpow : 1 ≤ (1 + r) ^ N := Real.one_le_rpow (by linarith) hN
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
