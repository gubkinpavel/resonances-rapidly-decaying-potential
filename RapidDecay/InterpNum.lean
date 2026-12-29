module

public import RapidDecay.InterpB
public import RapidDecay.OuterSplit

/-!
# The numerator with prescribed values: conclusion
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Complex Set Topology Metric
open scoped ComplexConjugate

namespace RapidDecay

variable {η a r σ C A : ℝ} {S : ℂ → ℕ} {φ : ℕ → ℂ → ℝ}

theorem differentiable_refl_conj {f : ℂ → ℂ} (hf : Differentiable ℂ f) :
    Differentiable ℂ fun k => conj (f (-conj k)) := fun z => by
  have h1 : DifferentiableAt ℂ (fun w => f (-w)) (conj z) := (hf.comp differentiable_neg) (conj z)
  simpa [Function.comp_def] using h1.hasDerivAt.conj_conj.differentiableAt

/-- Division by a power. -/
theorem exists_pow_factor {f : ℂ → ℂ} (hf : Differentiable ℂ f) {ζ : ℂ} {m : ℕ}
    (h : (m : ℕ∞) ≤ analyticOrderAt f ζ) :
    ∃ g : ℂ → ℂ, Differentiable ℂ g ∧ ∀ k, f k = (k - ζ) ^ m * g k := by
  obtain ⟨g, dg, hg⟩ := exists_div_msProd (Multiset.replicate m ζ) hf fun z => by
    rw [Multiset.count_replicate]
    split_ifs with h1
    · exact h1 ▸ h
    · simp
  exact ⟨g, dg, fun k => by rw [hg]; simp [msProd]⟩

theorem le_order_of_factor {f g : ℂ → ℂ} (hf : Differentiable ℂ f) (dg : Differentiable ℂ g) {ζ : ℂ}
    {m : ℕ} (h : ∀ k, f k = (k - ζ) ^ m * g k) : (m : ℕ∞) ≤ analyticOrderAt f ζ :=
  (natCast_le_analyticOrderAt (hf.analyticAt ζ)).2 ⟨g, dg.analyticAt ζ, .of_forall fun k => h k⟩

/-- Symmetrization preserves the values at the nodes. -/
theorem symm_factor {b : ℂ → ℂ} (db : Differentiable ℂ b) {c : ℝ} {ζ : ℂ} {m : ℕ}
    (h1 : (m : ℕ∞) ≤ analyticOrderAt (fun k => b k - 2 * c * I * k) ζ)
    (h2 : (m : ℕ∞) ≤ analyticOrderAt (fun k => b k - 2 * c * I * k) (-conj ζ)) :
    ∃ g : ℂ → ℂ, Differentiable ℂ g ∧
      ∀ k, (b k + conj (b (-conj k))) / 2 = 2 * c * I * k + (k - ζ) ^ m * g k := by
  have d1 : Differentiable ℂ fun k => b k - 2 * c * I * k := db.sub (by fun_prop)
  obtain ⟨g₁, dg₁, e₁⟩ := exists_pow_factor d1 h1
  obtain ⟨g₂, dg₂, e₂⟩ := exists_pow_factor d1 h2
  refine ⟨fun k => (g₁ k + (-1) ^ m * conj (g₂ (-conj k))) / 2,
    (dg₁.add ((differentiable_refl_conj dg₂).const_mul _)).div_const _, fun k => ?_⟩
  have a1 := e₁ k
  have a2 := congrArg conj (e₂ (-conj k))
  simp only [map_sub, map_mul, map_pow, map_neg, conj_conj, conj_I, map_ofNat, conj_ofReal] at a2
  have e3 : (-k - -ζ) ^ m = (-1) ^ m * (k - ζ) ^ m := by rw [← mul_pow]; congr 1; ring
  rw [e3] at a2
  linear_combination a1 / 2 + a2 / 2

/-- The bound for the entire function obtained from the weights. -/
theorem num_bound {B T : ℂ → ℂ} {M D E : ℝ} (dB : Differentiable ℂ B) (M0 : 0 ≤ M)
    (hB : ∫⁻ k, ENNReal.ofReal (‖T k - B k‖ ^ 2 * Real.exp (-2 * (1 / 2 * (C +
      A * (1 + k.im ^ 2) ^ (σ / 2) - 4 * Real.log (1 + ‖k‖ ^ 2))))) ≤ ENNReal.ofReal M)
    (hA : 0 ≤ A) (hσ : 0 ≤ σ) (E0 : 0 ≤ E) (hT : ∀ k, ∀ z ∈ ball k 1,
      ‖T z‖ ≤ D * ((1 + ‖k‖) ^ 4)⁻¹ * Real.exp (E * (1 + |k.im|) ^ σ)) :
    ∃ D' E' : ℝ, 0 ≤ D' ∧ 0 ≤ E' ∧
      ∀ k, ‖B k‖ ≤ D' * ((1 + ‖k‖) ^ 4)⁻¹ * Real.exp (E' * (1 + |k.im|) ^ σ) := by
  set E' := E + A * 2 ^ σ with hE'
  set D' := √(2 * D ^ 2 + M * (Real.exp C * 1296)) with hD'
  refine ⟨D', E', by positivity, by positivity, fun k => ?_⟩
  set X := (1 + |k.im|) ^ σ with hX
  have X0 : 0 ≤ X := by positivity
  have n0 := norm_nonneg k
  set q := ((1 + ‖k‖) ^ 4)⁻¹ with hq
  have q0 : 0 ≤ q := by positivity
  have p1 := interp_point dB M0 hB (k := k) (t := D * q * Real.exp (E * X))
    (p := 1 / 2 * (C + A * (2 ^ σ * X) - 4 * Real.log ((1 + ‖k‖ ^ 2) / 3)))
    (fun z hz => hT k z hz) fun z hz => by
      have hz1 : ‖z - k‖ < 1 := by rwa [mem_ball, dist_eq_norm] at hz
      have a1 : (1 + z.im ^ 2) ^ (σ / 2) ≤ 2 ^ σ * X := by
        have b1 : |z.im| ≤ |k.im| + 1 := by
          have : |(z - k).im| ≤ 1 := (abs_im_le_norm _).trans hz1.le
          rw [sub_im] at this
          linarith [abs_sub_abs_le_abs_sub z.im k.im]
        have b2 : 1 + z.im ^ 2 ≤ (2 * (1 + |k.im|)) ^ 2 := by
          rw [← sq_abs z.im]; nlinarith [abs_nonneg z.im, abs_nonneg k.im]
        calc (1 + z.im ^ 2) ^ (σ / 2) ≤ ((2 * (1 + |k.im|)) ^ 2) ^ (σ / 2) :=
              Real.rpow_le_rpow (by positivity) b2 (by linarith)
          _ = (2 * (1 + |k.im|)) ^ σ := by
              rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; congr 1; push_cast; ring
          _ = _ := Real.mul_rpow (by norm_num) (by positivity)
      have a2 : Real.log ((1 + ‖k‖ ^ 2) / 3) ≤ Real.log (1 + ‖z‖ ^ 2) := by
        refine Real.log_le_log (by positivity) ?_
        have : ‖k‖ ≤ ‖z‖ + 1 := by
          calc ‖k‖ = ‖z - (z - k)‖ := by congr 1; ring
            _ ≤ _ := (norm_sub_le _ _).trans (by linarith)
        rw [div_le_iff₀ (by norm_num)]
        nlinarith [sq_nonneg (‖z‖ - 1), norm_nonneg z]
      have := mul_le_mul_of_nonneg_left a1 hA
      linarith
  have p2 : Real.exp (2 * (1 / 2 * (C + A * (2 ^ σ * X) - 4 * Real.log ((1 + ‖k‖ ^ 2) / 3)))) ≤
      Real.exp C * 1296 * (q ^ 2 * Real.exp (2 * (A * 2 ^ σ * X))) := by
    have e1 : 2 * (1 / 2 * (C + A * (2 ^ σ * X) - 4 * Real.log ((1 + ‖k‖ ^ 2) / 3))) =
        C + A * 2 ^ σ * X + -((4 : ℕ) * Real.log ((1 + ‖k‖ ^ 2) / 3)) := by push_cast; ring
    rw [e1, Real.exp_add, Real.exp_add, exp_neg_log_mul (by positivity)]
    have e2 : (((1 + ‖k‖ ^ 2) / 3) ^ 4)⁻¹ ≤ 1296 * q ^ 2 := by
      rw [hq, inv_pow, ← pow_mul, ← div_eq_mul_inv, inv_eq_one_div,
        div_le_div_iff₀ (by positivity) (by positivity), one_mul]
      have : (1 + ‖k‖) ^ 2 ≤ 6 * ((1 + ‖k‖ ^ 2) / 3) := by nlinarith [sq_nonneg (1 - ‖k‖)]
      have := pow_le_pow_left₀ (by positivity) this 4
      calc (1 + ‖k‖) ^ (4 * 2) = ((1 + ‖k‖) ^ 2) ^ 4 := by ring
        _ ≤ _ := this
        _ = _ := by ring
    have e3 : Real.exp (A * 2 ^ σ * X) ≤ Real.exp (2 * (A * 2 ^ σ * X)) :=
      Real.exp_le_exp.2 (by have : 0 ≤ A * 2 ^ σ * X := by positivity
                            linarith)
    calc _ ≤ Real.exp C * Real.exp (2 * (A * 2 ^ σ * X)) * (1296 * q ^ 2) :=
          mul_le_mul (mul_le_mul_of_nonneg_left e3 (Real.exp_pos _).le) e2 (by positivity)
            (by positivity)
      _ = _ := by ring
  have p3 : ‖B k‖ ^ 2 ≤ (D' * q * Real.exp (E' * X)) ^ 2 := by
    have s1 : Real.exp (E' * X) ^ 2 =
        Real.exp (2 * (E * X)) * Real.exp (2 * (A * 2 ^ σ * X)) := by
      rw [← Real.exp_natCast_mul, ← Real.exp_add]; congr 1; rw [hE']; push_cast; ring
    have s2 : D' ^ 2 = 2 * D ^ 2 + M * (Real.exp C * 1296) := Real.sq_sqrt (by positivity)
    have s3 : Real.exp (E * X) ^ 2 = Real.exp (2 * (E * X)) := by
      rw [← Real.exp_natCast_mul]; norm_num
    have s4 : 1 ≤ Real.exp (2 * (E * X)) := Real.one_le_exp (by positivity)
    have s5 : 1 ≤ Real.exp (2 * (A * 2 ^ σ * X)) := Real.one_le_exp (by positivity)
    rw [mul_pow, mul_pow, s1, s2]
    refine p1.trans ((add_le_add le_rfl (mul_le_mul_of_nonneg_left p2 M0)).trans ?_)
    rw [mul_pow, mul_pow, s3]
    set x := Real.exp (2 * (E * X))
    set y := Real.exp (2 * (A * 2 ^ σ * X))
    have t1 : 2 * (D ^ 2 * q ^ 2 * x) ≤ 2 * (D ^ 2 * q ^ 2 * x) * y :=
      le_mul_of_one_le_right (by positivity) s5
    have t2 : M * (Real.exp C * 1296 * (q ^ 2 * y)) ≤ M * (Real.exp C * 1296 * (q ^ 2 * y)) * x :=
      le_mul_of_one_le_right (by positivity) s4
    linarith
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 p3

/-- **The numerator.** -/
theorem IsWeight.exists_num (h : IsWeight η a r σ C A S φ) (hη : 0 < η) (ha : 0 ≤ a) (ha1 : a ≤ 1)
    (hr : 0 < r) (hrη : 4 * r ≤ η) (hσ : 1 ≤ σ) (haσ : a * σ = 1) (hA : 0 ≤ A) (hs : IsSymmetric S)
    (hd : ∀ z, S z ≠ 0 → hgt η a z.re ≤ -z.im) :
    ∃ b : ℂ → ℂ, Differentiable ℂ b ∧ (∀ k, b (-conj k) = conj (b k)) ∧ b 0 = -1 ∧
      (∃ D E : ℝ, 0 ≤ D ∧ 0 ≤ E ∧ ∀ k, ‖b k‖ ≤ D * ((1 + ‖k‖) ^ 4)⁻¹ *
        Real.exp (E * (1 + |k.im|) ^ σ)) ∧
      ∀ z, (S z : ℕ∞) ≤ analyticOrderAt (Ub b) z := by
  obtain ⟨M, M0, hM⟩ := h.integral hη ha ha1 hr hrη
  have cT := tgt_contDiff (a := a) hη ha r
  have hs1 : ∀ n k, ((1 + ‖k‖ ^ 2) ^ 2)⁻¹ ≤ 2 * lapl (fun k => 1 / 2 * φ n k) k := fun n k => by
    have e : lapl (fun k => 1 / 2 * φ n k) k = 1 / 2 * lapl (φ n) k := by
      have d : ∀ (f : ℂ → ℝ) (v : ℂ), Dv v (fun k => 1 / 2 * f k) = fun k => 1 / 2 * Dv v f k :=
        fun f v => funext fun k => by
          simp only [Dv]
          rw [show (fun k => 1 / 2 * f k) = (1 / 2 : ℝ) • f from rfl, fderiv_const_smul_field]
          rfl
      simp only [lapl, d]; ring
    rw [e]; linarith [h.lap n k]
  set Ψ : ℂ → ℝ := fun k => 1 / 2 * (C + A * (1 + k.im ^ 2) ^ (σ / 2) -
    4 * Real.log (1 + ‖k‖ ^ 2)) with hΨ
  have cΨ : Continuous Ψ := by
    have a1 : Continuous fun k : ℂ => (1 + k.im ^ 2) ^ (σ / 2) :=
      Continuous.rpow_const (by fun_prop) fun k => .inl (by positivity)
    have a2 : Continuous fun k : ℂ => Real.log (1 + ‖k‖ ^ 2) :=
      Continuous.log (by fun_prop) fun k => by positivity
    fun_prop
  obtain ⟨B, dB, hB, hord⟩ := dbar_interp cT M0 (ψ := fun n k => 1 / 2 * φ n k)
    (fun n => contDiff_const.mul (h.smooth n)) (μ := fun k => ((1 + ‖k‖ ^ 2) ^ 2)⁻¹)
    (Continuous.inv₀ (by fun_prop) fun k => by positivity) (fun k => by positivity) hs1 cΨ
    (fun n k => by simp only [hΨ]; linarith [h.up n k]) (fun n => (hM n).1) fun n => (hM n).2
  -- the values at the nodes
  have hnode : ∀ {ζ m} (f : ℂ → ℂ), Node φ ζ m → Differentiable ℂ f →
      (∃ s, 0 < s ∧ ∀ k ∈ ball ζ s, tgt η a r k = f k) →
      (m : ℕ∞) ≤ analyticOrderAt (fun k => B k - f k) ζ := by
    rintro ζ m f ⟨r', C', ε, hr', hε, tε, hw⟩ df ⟨s, hs, hf⟩
    refine hord ζ m (min r' s) C' ε f df (lt_min hr' hs) hε tε
      (fun k hk => hf k (ball_subset_ball (min_le_right _ _) hk)) ?_
    filter_upwards [hw] with n hn k hk
    have := hn k (ball_subset_ball (min_le_left _ _) hk)
    linarith
  have ch : Continuous fun k : ℂ => hgt η a k.re :=
    ((hgt_contDiff η a).continuous).comp continuous_re
  have low : ∀ ζ, S ζ ≠ 0 → (S ζ : ℕ∞) ≤ analyticOrderAt (fun k => B k - 2 * (1 : ℝ) * I * k) ζ := by
    intro ζ hζ
    refine hnode _ (h.node ζ hζ).1 (by fun_prop) ?_
    have h1 := hd ζ hζ
    have h2 := hgt_pos hη ha ζ.re
    have h3 : ∀ᶠ k in 𝓝 ζ, 7 / 10 * hgt η a k.re < -k.im :=
      (isOpen_lt (by fun_prop) (by fun_prop)).mem_nhds (by simp only [mem_ofPred_eq]; linarith)
    obtain ⟨s, hs, h4⟩ := Metric.eventually_nhds_iff.1 h3
    refine ⟨s, hs, fun k hk => ?_⟩
    rw [tgt_lower hη ha hr hrη (h4 hk).le]; simp
  have upp : ∀ ζ, S ζ ≠ 0 →
      (S ζ : ℕ∞) ≤ analyticOrderAt (fun k => B k - 2 * (-1 : ℝ) * I * k) (-ζ) := by
    intro ζ hζ
    refine hnode _ (h.node ζ hζ).2 (by fun_prop) ?_
    have h1 := hd (-conj ζ) (by rwa [hs])
    have e1 : (-conj ζ).re = (-ζ).re := by simp
    have e2 : -(-conj ζ).im = (-ζ).im := by simp
    rw [e1, e2] at h1
    have h2 := hgt_pos hη ha (-ζ).re
    have h3 : ∀ᶠ k in 𝓝 (-ζ), 7 / 10 * hgt η a k.re < k.im :=
      (isOpen_lt (by fun_prop) (by fun_prop)).mem_nhds (by simp only [mem_ofPred_eq]; linarith)
    obtain ⟨s, hs, h4⟩ := Metric.eventually_nhds_iff.1 h3
    refine ⟨s, hs, fun k hk => ?_⟩
    rw [tgt_upper hη ha hr hrη (h4 hk).le]; push_cast; ring
  have B0 : B 0 = -1 := by
    have h1 := hnode (fun _ => -1) h.orig (by fun_prop)
      ⟨r, hr, fun k hk => tgt_zero hη ha hr hrη (by simpa using (mem_ball_zero_iff.1 hk).le)⟩
    by_contra hne
    have h2 := ((dB.sub_const (-1)).analyticAt 0).analyticOrderAt_eq_zero.2
      (by simpa [sub_eq_zero] using fun h => hne (eq_neg_of_add_eq_zero_left h))
    rw [h2] at h1
    simp at h1
  set b : ℂ → ℂ := fun k => (B k + conj (B (-conj k))) / 2 with hb
  have db : Differentiable ℂ b := (dB.add (differentiable_refl_conj dB)).div_const _
  refine ⟨b, db, fun k => ?_, ?_, ?_, fun z => ?_⟩
  · simp only [hb, map_div₀, map_add, conj_conj, map_neg, neg_neg, map_ofNat]
    ring
  · simp only [hb, map_zero, neg_zero, B0, map_neg, map_one]; norm_num
  · -- the bound
    obtain ⟨D, E, D0, E0, hT⟩ := tgt_decay (a := a) hη ha ha1 hr hσ haσ
    obtain ⟨D', E', D'0, E'0, hB1⟩ := num_bound dB M0 hB hA (by linarith) E0 hT
    refine ⟨D', E', D'0, E'0, fun k => ?_⟩
    have h1 := hB1 k
    have h2 := hB1 (-conj k)
    have e1 : |(-conj k).im| = |k.im| := by simp
    rw [e1, norm_neg, RCLike.norm_conj] at h2
    simp only [hb]
    rw [norm_div, Complex.norm_ofNat, div_le_iff₀ two_pos]
    refine (norm_add_le _ _).trans ?_
    rw [RCLike.norm_conj]
    linarith
  · by_cases hz : S z = 0
    · rw [hz]; simp
    obtain ⟨g₁, dg₁, e₁⟩ := symm_factor dB (low z hz) (by
      have := low (-conj z) (by rwa [hs]); rwa [hs] at this)
    obtain ⟨g₂, dg₂, e₂⟩ := symm_factor dB (upp z hz) (by
      have := upp (-conj z) (by rwa [hs])
      rw [hs] at this; simpa using this)
    have dU : Differentiable ℂ (Ub b) :=
      (by fun_prop : Differentiable ℂ fun k : ℂ => 4 * k ^ 2).add
        (db.mul (db.comp differentiable_neg))
    refine le_order_of_factor dU (g := fun k => 2 * I * k * g₁ k + (-1) ^ S z * (2 * I * k) *
      g₂ (-k) + (-1) ^ S z * (k - z) ^ S z * g₁ k * g₂ (-k)) ?_ fun k => ?_
    · have := dg₂.comp differentiable_neg
      fun_prop
    · have a1 : b k = _ := e₁ k
      have a2 : b (-k) = _ := e₂ (-k)
      have e3 : (-k - -z) ^ S z = (-1) ^ S z * (k - z) ^ S z := by rw [← mul_pow]; congr 1; ring
      rw [e3] at a2
      rw [Ub, a1, a2]
      push_cast
      linear_combination (4 * k ^ 2) * I_sq

end RapidDecay
