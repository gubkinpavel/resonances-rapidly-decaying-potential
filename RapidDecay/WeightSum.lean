module

public import RapidDecay.Bounds

/-!
# Weighted square norms from estimates on unit intervals
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology Set

namespace RapidDecay

theorem integral_Ioi_of_unit {F : ℝ → ℝ} (hc : Continuous F) (h0 : ∀ x, 0 ≤ F x) {A γ : ℝ}
    (hγ : 0 < γ) {N : ℕ}
    (h : ∀ n : ℕ, N ≤ n → ∫ x in Ioc (n : ℝ) (n + 1), F x ≤ A * Real.exp (-γ * n)) :
    IntegrableOn F (Ioi (N : ℝ)) ∧ ∫ x in Ioi (N : ℝ), F x ≤ A / (1 - Real.exp (-γ)) := by
  have hA : 0 ≤ A := nonneg_of_mul_nonneg_left
    ((integral_nonneg fun x => h0 x).trans (h N le_rfl)) (Real.exp_pos _)
  have hr : Real.exp (-γ) < 1 := by rw [Real.exp_lt_one_iff]; linarith
  have hsum : HasSum (fun n : ℕ => A * Real.exp (-γ) ^ n) (A * (1 - Real.exp (-γ))⁻¹) :=
    (hasSum_geometric_of_lt_one (Real.exp_pos _).le hr).mul_left A
  have hsub : Ioi (N : ℝ) ⊆ ⋃ n : ℕ, Ioc ((N + n : ℕ) : ℝ) ((N + n : ℕ) + 1) := fun x hx => by
    have hx' : (N : ℝ) < x := hx
    have h1 : 1 ≤ ⌈x⌉₊ := Nat.one_le_iff_ne_zero.2 fun h => by
      rw [Nat.ceil_eq_zero] at h; linarith [(Nat.cast_nonneg N : (0 : ℝ) ≤ N)]
    have h2 : N < ⌈x⌉₊ := Nat.lt_ceil.2 hx'
    refine mem_iUnion.2 ⟨⌈x⌉₊ - 1 - N, ?_⟩
    have e : N + (⌈x⌉₊ - 1 - N) = ⌈x⌉₊ - 1 := by omega
    rw [e, Nat.cast_sub h1]
    have h3 := Nat.ceil_lt_add_one (by linarith [(Nat.cast_nonneg N : (0 : ℝ) ≤ N)] : 0 ≤ x)
    exact ⟨by push_cast; linarith, by push_cast; linarith [Nat.le_ceil x]⟩
  have hl : ∫⁻ x in Ioi (N : ℝ), ENNReal.ofReal (F x) ≤
      ENNReal.ofReal (A * (1 - Real.exp (-γ))⁻¹) := by
    calc _ ≤ ∫⁻ x in ⋃ n : ℕ, Ioc ((N + n : ℕ) : ℝ) ((N + n : ℕ) + 1), ENNReal.ofReal (F x) :=
          lintegral_mono_set hsub
      _ ≤ ∑' n : ℕ, ∫⁻ x in Ioc ((N + n : ℕ) : ℝ) ((N + n : ℕ) + 1), ENNReal.ofReal (F x) :=
          lintegral_iUnion_le _ _
      _ ≤ ∑' n : ℕ, ENNReal.ofReal (A * Real.exp (-γ) ^ n) := by
          refine tsum_le_tsum fun n => ?_
          simp only
          rw [← ofReal_integral_eq_lintegral_ofReal hc.integrableOn_Ioc
            (Eventually.of_forall fun x => h0 x)]
          refine ENNReal.ofReal_le_ofReal ((h (N + n) (Nat.le_add_right _ _)).trans ?_)
          rw [← Real.exp_natCast_mul]
          gcongr A * Real.exp ?_
          push_cast; nlinarith [(Nat.cast_nonneg N : (0 : ℝ) ≤ N)]
      _ = _ := by
          rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity) hsum.summable, hsum.tsum_eq]
  have hi : IntegrableOn F (Ioi (N : ℝ)) := ⟨hc.aestronglyMeasurable, by
    rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun x => h0 x)]
    exact hl.trans_lt ENNReal.ofReal_lt_top⟩
  refine ⟨hi, ?_⟩
  rw [← ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall fun x => h0 x)] at hl
  have h1 : 0 ≤ A * (1 - Real.exp (-γ))⁻¹ := mul_nonneg hA (inv_nonneg.2 (by linarith))
  rw [div_eq_mul_inv]
  exact (ENNReal.ofReal_le_ofReal_iff h1).1 hl

/-- From exponential estimates of the tails to the weight `exp(c x^{1+δ})`. -/
theorem weight_of_tails {δ C : ℝ} (hδ : 0 < δ) (hC : 1 ≤ C) (Y₀ : ℝ) :
    ∃ (c A : ℝ) (N : ℕ), 0 < c ∧ ∀ V : ℝ → ℝ, Continuous V →
      (∀ Y X : ℝ, Y₀ ≤ Y → 1 ≤ Y → Real.exp (C * Y ^ rho δ) * Real.exp (-(2 * Y) * X) ≤ 1 / 8 →
        IntegrableOn (fun x => V x ^ 2 * Real.exp (4 * Y * x)) (Ioi X) ∧
          ∫ x in Ioi X, V x ^ 2 * Real.exp (4 * Y * x) ≤ 5 * Real.exp (C * Y ^ rho δ) ^ 2) →
      IntegrableOn (fun x => V x ^ 2 * Real.exp (c * |x| ^ (1 + δ))) (Ioi (N : ℝ)) ∧
        ∫ x in Ioi (N : ℝ), V x ^ 2 * Real.exp (c * |x| ^ (1 + δ)) ≤ A := by
  set ε : ℝ := 1 / (2 * C)
  have hε : 0 < ε := by positivity
  set a : ℝ := ε ^ δ
  have ha : 0 < a := by positivity
  set c : ℝ := a / 2 ^ (1 + δ)
  have hc0 : 0 < c := by positivity
  obtain ⟨N, hN⟩ := exists_nat_ge (max 1 (max (2 / a) (max Y₀ 1 ^ (1 / δ) / ε)))
  have hN1 : (1 : ℝ) ≤ N := (le_max_left _ _).trans hN
  have hN2 : 2 / a ≤ N := (le_max_left _ _).trans ((le_max_right _ _).trans hN)
  have hN3 : max Y₀ 1 ^ (1 / δ) / ε ≤ N :=
    (le_max_right _ _).trans ((le_max_right _ _).trans hN)
  refine ⟨c, 5 / (1 - Real.exp (-(2 * a))), N, hc0, fun V hV h => ?_⟩
  refine integral_Ioi_of_unit (γ := 2 * a) (by fun_prop (disch := positivity))
    (fun x => by positivity) (by positivity) fun n hn => ?_
  have hn1 : (1 : ℝ) ≤ n := hN1.trans (by exact_mod_cast hn)
  have hnN : (N : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  set Y : ℝ := (ε * n) ^ δ
  have hY : max Y₀ 1 ≤ Y := by
    have h1 : max Y₀ 1 ^ (1 / δ) ≤ ε * n := by
      rw [div_le_iff₀ hε] at hN3; nlinarith
    have h2 : (max Y₀ 1 ^ (1 / δ)) ^ δ ≤ Y := Real.rpow_le_rpow (by positivity) h1 hδ.le
    rwa [← Real.rpow_mul (by positivity), one_div_mul_cancel hδ.ne', Real.rpow_one] at h2
  have hY1 : 1 ≤ Y := (le_max_right _ _).trans hY
  have hY0 : 0 < Y := by linarith
  have eY : Y * n = a * (n : ℝ) ^ (1 + δ) := by
    rw [Real.rpow_add hn0, Real.rpow_one]
    simp only [Y, a]; rw [Real.mul_rpow hε.le hn0.le]; ring
  have eR : C * Y ^ rho δ = Y * n / 2 := by
    have h1 : Y ^ (1 / δ) = ε * n := by
      simp only [Y]
      rw [← Real.rpow_mul (by positivity), mul_one_div_cancel hδ.ne', Real.rpow_one]
    rw [rho, Real.rpow_add hY0, Real.rpow_one, h1]
    simp only [ε]; field_simp
  have hp : (n : ℝ) ≤ (n : ℝ) ^ (1 + δ) := by
    conv_lhs => rw [← Real.rpow_one (n : ℝ)]
    exact Real.rpow_le_rpow_of_exponent_le hn1 (by linarith)
  have hYn : 2 ≤ Y * n := by
    rw [eY]
    rw [div_le_iff₀ ha] at hN2
    nlinarith
  obtain ⟨i1, v1⟩ := h Y n ((le_max_left _ _).trans hY) hY1 (by
    rw [← Real.exp_add, eR]
    have h1 : Real.exp (Y * n / 2 + -(2 * Y) * n) ≤ Real.exp (-3) :=
      Real.exp_le_exp.2 (by linarith)
    refine h1.trans ?_
    rw [Real.exp_neg, inv_eq_one_div]
    refine one_div_le_one_div_of_le (by norm_num) ?_
    have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    calc (8 : ℝ) = 2 ^ 3 := by norm_num
      _ ≤ Real.exp 1 ^ 3 := by gcongr
      _ = Real.exp 3 := by rw [← Real.exp_natCast_mul]; norm_num)
  have hw : ∀ x ∈ Ioc (n : ℝ) (n + 1), V x ^ 2 * Real.exp (c * |x| ^ (1 + δ)) ≤
      Real.exp (Y * n - 4 * (Y * n)) * (V x ^ 2 * Real.exp (4 * Y * x)) := fun x hx => by
    have hx0 : 0 < x := by linarith [hx.1]
    have h1 : c * |x| ^ (1 + δ) ≤ Y * n := by
      rw [abs_of_pos hx0, eY]
      have : x ^ (1 + δ) ≤ (2 * n) ^ (1 + δ) :=
        Real.rpow_le_rpow hx0.le (by linarith [hx.2]) (by linarith)
      rw [Real.mul_rpow two_pos.le hn0.le] at this
      calc _ ≤ c * (2 ^ (1 + δ) * (n : ℝ) ^ (1 + δ)) := by gcongr
        _ = _ := by simp only [c]; field_simp
    have h2 : Y * n ≤ Y * x := by gcongr; exact hx.1.le
    rw [show Real.exp (Y * n - 4 * (Y * n)) * (V x ^ 2 * Real.exp (4 * Y * x)) =
      V x ^ 2 * (Real.exp (Y * n - 4 * (Y * n)) * Real.exp (4 * Y * x)) by ring, ← Real.exp_add]
    gcongr
    linarith
  calc _ ≤ ∫ x in Ioc (n : ℝ) (n + 1),
        Real.exp (Y * n - 4 * (Y * n)) * (V x ^ 2 * Real.exp (4 * Y * x)) := by
        refine setIntegral_mono_on ?_ ((i1.mono_set Ioc_subset_Ioi_self).const_mul _)
          measurableSet_Ioc hw
        exact Continuous.integrableOn_Ioc (by fun_prop (disch := positivity))
    _ ≤ Real.exp (Y * n - 4 * (Y * n)) * (5 * Real.exp (C * Y ^ rho δ) ^ 2) := by
        rw [integral_const_mul]
        gcongr
        exact (setIntegral_mono_set i1 (Eventually.of_forall fun x => by positivity)
          (Eventually.of_forall fun x => show x ∈ Ioc (n : ℝ) (n + 1) → x ∈ Ioi (n : ℝ) from
            fun hx => hx.1)).trans v1
    _ = 5 * Real.exp (-(2 * (Y * n))) := by
        rw [eR, ← Real.exp_natCast_mul, mul_left_comm, ← Real.exp_add]
        congr 2; push_cast; ring
    _ ≤ _ := by
        gcongr 5 * Real.exp ?_
        rw [eY]; nlinarith

end RapidDecay
