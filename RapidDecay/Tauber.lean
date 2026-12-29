module

public import RapidDecay.TauberKernel
public import RapidDecay.CountSum

/-!
# An elementary Tauberian theorem

Let `N(t) = ∑ log⁺ (t / |λ|)` over a multiset with `O(r)` points in the disc of radius `r`. If
`N(t) ≤ D t + o(t)` and `∑ log (1 + y² / |λ|²) ≥ π D y - o(y)`, then the number of the points in the
disc of radius `r` is `D r + o(r)`.
-/

@[expose] public section

noncomputable section

open Filter Topology Set MeasureTheory
open Real (posLog)
open scoped ENNReal

namespace RapidDecay

variable {S : ℂ → ℕ} {D : ℝ}

/-- The integrated counting function. -/
def cN (S : ℂ → ℕ) (t : ℝ) : ℝ := ∑' z : ℂ, (S z : ℝ) * posLog (t / ‖z‖)

theorem cN_support (hf : ∀ r : ℝ, {z : ℂ | ‖z‖ ≤ r ∧ S z ≠ 0}.Finite) {t : ℝ} (ht : 0 ≤ t) (z : ℂ)
    (hz : z ∉ (hf t).toFinset) : (S z : ℝ) * posLog (t / ‖z‖) = 0 := by
  by_cases h : S z = 0
  · simp [h]
  have h1 : t < ‖z‖ := by
    by_contra h2
    exact hz ((hf t).mem_toFinset.2 ⟨not_lt.1 h2, h⟩)
  rw [(Real.posLog_eq_zero_iff _).2, mul_zero]
  rw [abs_of_nonneg (by positivity), div_le_one (ht.trans_lt h1)]
  exact h1.le

theorem cN_summable (hf : ∀ r : ℝ, {z : ℂ | ‖z‖ ≤ r ∧ S z ≠ 0}.Finite) {t : ℝ} (ht : 0 ≤ t) :
    Summable fun z : ℂ => (S z : ℝ) * posLog (t / ‖z‖) :=
  summable_of_ne_finset_zero fun z hz => cN_support hf ht z hz

theorem cN_nonneg (S : ℂ → ℕ) (t : ℝ) : 0 ≤ cN S t :=
  tsum_nonneg fun z => mul_nonneg (Nat.cast_nonneg _) Real.posLog_nonneg

theorem cN_mono (hf : ∀ r : ℝ, {z : ℂ | ‖z‖ ≤ r ∧ S z ≠ 0}.Finite) {s t : ℝ} (hs : 0 ≤ s)
    (hst : s ≤ t) : cN S s ≤ cN S t :=
  (cN_summable hf hs).tsum_le_tsum (fun (z : ℂ) => by
    have h1 : 0 ≤ s / ‖z‖ := by positivity
    have h2 : s / ‖z‖ ≤ t / ‖z‖ := by gcongr
    exact mul_le_mul_of_nonneg_left (Real.monotoneOn_posLog (by simp only [mem_Ici]; linarith)
      (by simp only [mem_Ici]; linarith) h2) (Nat.cast_nonneg _)) (cN_summable hf (hs.trans hst))

theorem countable_support (hf : ∀ r : ℝ, {z : ℂ | ‖z‖ ≤ r ∧ S z ≠ 0}.Finite) :
    {z : ℂ | S z ≠ 0}.Countable := by
  refine (countable_iUnion fun n : ℕ => (hf n).countable).mono fun z hz => ?_
  obtain ⟨n, hn⟩ := exists_nat_ge ‖z‖
  exact mem_iUnion.2 ⟨n, hn, hz⟩

/-- The integral representation. -/
theorem integral_cN {c : ℝ} (hc : 0 ≤ c) (h0 : S 0 = 0)
    (hcount : ∀ s : ℝ, 0 < s → countIn S {z | ‖z‖ ≤ s} ≤ ENNReal.ofReal (c * s))
    (hf : ∀ r : ℝ, {z : ℂ | ‖z‖ ≤ r ∧ S z ≠ 0}.Finite) {y : ℝ} (hy : 0 < y) :
    ∫ t in Ioi 0, cN S t * tk y t = logSum S y := by
  have hT : Countable {z : ℂ | S z ≠ 0} := (countable_support hf).to_subtype
  have hi : ∀ z : {z : ℂ | S z ≠ 0},
      IntegrableOn (fun t => (S z : ℝ) * (posLog (t / ‖(z : ℂ)‖) * tk y t)) (Ioi 0) ∧
      ∫ t in Ioi 0, (S z : ℝ) * (posLog (t / ‖(z : ℂ)‖) * tk y t) =
        S z * Real.log (1 + (y / ‖(z : ℂ)‖) ^ 2) := fun z => by
    obtain ⟨h1, h2⟩ := integral_posLog_tk hy
      (norm_pos_iff.2 fun h => z.2 (by rw [h]; exact h0) : 0 < ‖(z : ℂ)‖)
    exact ⟨h1.const_mul _, by rw [integral_const_mul, h2]⟩
  have h1 := hasSum_integral_of_summable_integral_norm (fun z => (hi z).1)
    (((summable_logSum hc hcount hy).subtype _).congr fun z => by
      simp only [Function.comp_apply]
      rw [← (hi z).2]
      refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
      exact (Real.norm_of_nonneg (mul_nonneg (Nat.cast_nonneg _) (mul_nonneg Real.posLog_nonneg
        (tk_nonneg y (le_of_lt ht))))).symm)
  have e : ∀ f : ℂ → ℝ, ∑' z : {z : ℂ | S z ≠ 0}, (S z : ℝ) * f z = ∑' z, (S z : ℝ) * f z :=
    fun f => tsum_subtype_eq_of_support_subset (f := fun z => (S z : ℝ) * f z) fun z hz h => hz (by
      simp [h])
  rw [logSum, ← e fun z => Real.log (1 + (y / ‖z‖) ^ 2), ← tsum_congr fun z => (hi z).2, h1.tsum_eq]
  refine setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
  rw [cN, ← e fun z => posLog (t / ‖z‖), ← tsum_mul_right]
  exact tsum_congr fun z => by ring

/-- The lower bound of the integrated counting function. -/
theorem cN_lower {c : ℝ} (hc : 0 ≤ c) (h0 : S 0 = 0)
    (hcount : ∀ s : ℝ, 0 < s → countIn S {z | ‖z‖ ≤ s} ≤ ENNReal.ofReal (c * s))
    (hf : ∀ r : ℝ, {z : ℂ | ‖z‖ ≤ r ∧ S z ≠ 0}.Finite) (hD : 0 ≤ D)
    (hup : ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, 0 < t → cN S t ≤ (D + ε) * t + C)
    (hlo : ∀ ε : ℝ, 0 < ε → ∀ᶠ y : ℝ in atTop, (Real.pi * D - ε) * y ≤ logSum S y)
    {ε : ℝ} (hε : 0 < ε) : ∀ᶠ r : ℝ in atTop, (D - ε) * r ≤ cN S r := by
  set η := min (1 / 2) (ε / (2 * (D + 1)))
  have hη : 0 < η := by positivity
  have hη1 : η ≤ 1 / 2 := min_le_left _ _
  have hη2 : D * η ≤ ε / 2 := by
    have h1 : η * (2 * (D + 1)) ≤ ε := by
      rw [← le_div_iff₀ (by positivity)]; exact min_le_right _ _
    nlinarith
  set ε' := ε * η / 40
  have hε' : 0 < ε' := by positivity
  obtain ⟨C, hC, hup'⟩ := hup ε' hε'
  filter_upwards [hlo ε' hε', eventually_gt_atTop 0, eventually_gt_atTop (16 * C / (ε * η))]
    with r h1 hr h2
  by_contra hcon
  rw [not_le] at hcon
  obtain ⟨k1, k2⟩ := integral_tk hr
  obtain ⟨k3, k4⟩ := integral_mul_tk hr
  have hNi : IntegrableOn (fun t => cN S t * tk r t) (Ioi 0) := by
    have hm : AEMeasurable (cN S) (volume.restrict (Ioi 0)) :=
      aemeasurable_restrict_of_monotoneOn measurableSet_Ioi fun s hs t _ hst =>
        cN_mono hf (le_of_lt hs) hst
    refine ((k3.const_mul (D + ε')).add (k1.const_mul C)).mono' (hm.mul
      k1.aestronglyMeasurable.aemeasurable).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht0 : 0 < t := ht
    have h3 := tk_nonneg r ht0.le
    rw [Real.norm_of_nonneg (mul_nonneg (cN_nonneg S t) h3)]
    simp only [Pi.add_apply]
    calc _ ≤ ((D + ε') * t + C) * tk r t := by gcongr; exact hup' t ht0
      _ = _ := by ring
  set f : ℝ → ℝ := fun t => (D + ε') * (t * tk r t) + C * tk r t - cN S t * tk r t
  have hfi : IntegrableOn f (Ioi 0) := ((k3.const_mul (D + ε')).add (k1.const_mul C)).sub hNi
  have hf0 : ∀ t ∈ Ioi (0 : ℝ), 0 ≤ f t := fun t ht => by
    have h3 := mul_le_mul_of_nonneg_right (hup' t ht) (tk_nonneg r (le_of_lt ht))
    simp only [f]; linarith
  have hfI : ∫ t in Ioi 0, f t = (D + ε') * (Real.pi * r) + C * 2 - logSum S r := by
    have v1 := integral_sub ((k3.const_mul (D + ε')).add (k1.const_mul C)) hNi
    have v2 := integral_add (k3.const_mul (D + ε')) (k1.const_mul C)
    simp only [Pi.add_apply] at v1 v2
    simp only [f]
    rw [v1, v2, integral_const_mul, integral_const_mul, k2, k4, integral_cN hc h0 hcount hf hr]
  -- the lower bound of the integral
  have hsub : Icc ((1 - η) * r) r ⊆ Ioi 0 := fun t ht => mem_Ioi.2 (by nlinarith [ht.1])
  have hlow : ∀ t ∈ Icc ((1 - η) * r) r, ε / 4 ≤ f t := fun t ht => by
    have ht0 : 0 < t := hsub ht
    have ht1 : r / 2 ≤ t := by nlinarith [ht.1]
    have h3 : (2 * r)⁻¹ ≤ tk r t := by
      unfold tk
      rw [inv_eq_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
      have h4 : (t ^ 2 + r ^ 2) ^ 2 ≤ (2 * r ^ 2) ^ 2 := by
        have : t ^ 2 ≤ r ^ 2 := by nlinarith [ht.2]
        gcongr; linarith
      calc _ ≤ (2 * r ^ 2) ^ 2 := by rw [one_mul]; exact h4
        _ = 4 * r ^ 2 * (r / 2) * (2 * r) := by ring
        _ ≤ _ := by gcongr
    have h5 : ε / 2 * r ≤ (D + ε') * t + C - cN S t := by
      have h6 := cN_mono hf ht0.le ht.2
      have h7 : D * ((1 - η) * r) ≤ D * t := by gcongr; exact ht.1
      have h8 : D * η * r ≤ ε / 2 * r := by gcongr
      have h9 : 0 ≤ ε' * t := by positivity
      nlinarith
    calc ε / 4 = ε / 2 * r * (2 * r)⁻¹ := by field_simp; ring
      _ ≤ ((D + ε') * t + C - cN S t) * tk r t :=
          mul_le_mul h5 h3 (by positivity) (le_trans (by positivity) h5)
      _ = _ := by simp only [f]; ring
  have h3 : ε / 4 * (η * r) ≤ ∫ t in Icc ((1 - η) * r) r, f t := by
    have h4 := setIntegral_mono_on (μ := volume) (integrableOn_const (C := ε / 4) (by simp))
      (hfi.mono_set hsub) measurableSet_Icc hlow
    rw [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Icc, ENNReal.toReal_ofReal
      (by nlinarith)] at h4
    calc _ = (r - (1 - η) * r) * (ε / 4) := by ring
      _ ≤ _ := h4
  have h4 : ∫ t in Icc ((1 - η) * r) r, f t ≤ ∫ t in Ioi 0, f t :=
    setIntegral_mono_set hfi ((ae_restrict_mem measurableSet_Ioi).mono hf0)
      (Eventually.of_forall hsub)
  rw [hfI] at h4
  rw [div_lt_iff₀ (by positivity)] at h2
  have h5 : ε' * (Real.pi * r) ≤ ε' * (4 * r) := by gcongr; exact Real.pi_le_four
  have h6 : 5 * (ε' * r) = ε * η * r / 8 := by simp only [ε']; ring
  nlinarith

/-- The number of the points in a disc. -/
theorem count_eq (S : ℂ → ℕ) (r : ℝ) :
    (countIn S {z | ‖z‖ ≤ r}).toReal = ∑' z : ℂ, (S z : ℝ) * if ‖z‖ ≤ r then 1 else 0 := by
  rw [countIn, tsum_subtype {z : ℂ | ‖z‖ ≤ r} fun z => (S z : ℝ≥0∞), ENNReal.tsum_toReal_eq fun z => by
    by_cases h : ‖z‖ ≤ r <;> simp [indicator, h]]
  exact tsum_congr fun z => by by_cases h : ‖z‖ ≤ r <;> simp [indicator, h]

theorem count_compare (hf : ∀ r : ℝ, {z : ℂ | ‖z‖ ≤ r ∧ S z ≠ 0}.Finite) (h0 : S 0 = 0) {s t : ℝ}
    (hs : 0 < s) (hst : s ≤ t) :
    (countIn S {z | ‖z‖ ≤ s}).toReal * Real.log (t / s) ≤ cN S t - cN S s ∧
      cN S t - cN S s ≤ (countIn S {z | ‖z‖ ≤ t}).toReal * Real.log (t / s) := by
  have ht : 0 < t := hs.trans_le hst
  have hsum : ∀ r : ℝ, Summable fun z : ℂ => (S z : ℝ) * if ‖z‖ ≤ r then (1 : ℝ) else 0 := fun r =>
    summable_of_ne_finset_zero (s := (hf r).toFinset) fun z hz => by
      by_cases h : ‖z‖ ≤ r
      · have : S z = 0 := by
          by_contra h1; exact hz ((hf r).mem_toFinset.2 ⟨h, h1⟩)
        simp [this]
      · simp [h]
  have hl : 0 ≤ Real.log (t / s) := Real.log_nonneg ((one_le_div hs).2 hst)
  have hN := (cN_summable hf ht.le).sub (cN_summable hf hs.le)
  have hle : ∀ x r : ℝ, 0 < x → 0 < r → x ≤ r → posLog (r / x) = Real.log r - Real.log x :=
    fun x r hx hr h => by
      rw [Real.posLog_eq_log (by rw [abs_of_pos (by positivity)]; exact (one_le_div hx).2 h),
        Real.log_div hr.ne' hx.ne']
  have hge : ∀ x r : ℝ, 0 < x → 0 < r → r ≤ x → posLog (r / x) = 0 := fun x r hx hr h =>
    (Real.posLog_eq_zero_iff _).2 (by rw [abs_of_pos (by positivity)]; exact (div_le_one hx).2 h)
  have key : ∀ z : ℂ, (S z : ℝ) * (if ‖z‖ ≤ s then 1 else 0) * Real.log (t / s) ≤
      S z * posLog (t / ‖z‖) - S z * posLog (s / ‖z‖) ∧
      S z * posLog (t / ‖z‖) - S z * posLog (s / ‖z‖) ≤
        (S z : ℝ) * (if ‖z‖ ≤ t then 1 else 0) * Real.log (t / s) := fun z => by
    by_cases h : S z = 0
    · simp [h]
    have hz : 0 < ‖z‖ := norm_pos_iff.2 fun h1 => h (h1 ▸ h0)
    have hS : (0 : ℝ) ≤ S z := Nat.cast_nonneg _
    rw [← mul_sub, mul_assoc, mul_assoc]
    have e := Real.log_div ht.ne' hs.ne'
    rcases le_total ‖z‖ s with h1 | h1
    · rw [ite_eq_left h1, ite_eq_left (h1.trans hst), hle _ _ hz hs h1, hle _ _ hz ht (h1.trans hst), e]
      constructor <;> apply le_of_eq <;> ring
    · rw [hge _ _ hz hs h1]
      have h2 : 0 ≤ posLog (t / ‖z‖) := Real.posLog_nonneg
      constructor
      · by_cases h3 : ‖z‖ ≤ s
        · have h4 : ‖z‖ = s := le_antisymm h3 h1
          rw [ite_eq_left h3, hle _ _ hz ht (h4 ▸ hst), h4, e]; simp
        · rw [ite_eq_right h3]; simp only [zero_mul, mul_zero, sub_zero]; positivity
      · by_cases h3 : ‖z‖ ≤ t
        · rw [ite_eq_left h3, hle _ _ hz ht h3, e]
          have := Real.log_le_log hs h1
          gcongr; linarith
        · rw [ite_eq_right h3, hge _ _ hz ht (not_le.1 h3).le]; simp
  rw [count_eq, count_eq, cN, cN, ← tsum_mul_right, ← tsum_mul_right,
    ← (cN_summable hf ht.le).tsum_sub (cN_summable hf hs.le)]
  exact ⟨((hsum s).mul_right _).tsum_le_tsum (fun z => (key z).1) hN,
    hN.tsum_le_tsum (fun z => (key z).2) ((hsum t).mul_right _)⟩

/-- **The Tauberian theorem.** -/
theorem count_asymp {c : ℝ} (hc : 0 ≤ c) (h0 : S 0 = 0)
    (hcount : ∀ s : ℝ, 0 < s → countIn S {z | ‖z‖ ≤ s} ≤ ENNReal.ofReal (c * s))
    (hf : ∀ r : ℝ, {z : ℂ | ‖z‖ ≤ r ∧ S z ≠ 0}.Finite) (hD : 0 ≤ D)
    (hup : ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, 0 < t → cN S t ≤ (D + ε) * t + C)
    (hlo : ∀ ε : ℝ, 0 < ε → ∀ᶠ y : ℝ in atTop, (Real.pi * D - ε) * y ≤ logSum S y) :
    Tendsto (fun r : ℝ => (countIn S {z | ‖z‖ ≤ r}).toReal / r) atTop (𝓝 D) := by
  have hN : ∀ ε : ℝ, 0 < ε → ∀ᶠ r : ℝ in atTop, (D - ε) * r ≤ cN S r ∧ cN S r ≤ (D + ε) * r :=
    fun ε hε => by
      obtain ⟨C, hC, h1⟩ := hup (ε / 2) (by positivity)
      filter_upwards [cN_lower hc h0 hcount hf hD hup hlo hε, eventually_gt_atTop 0,
        eventually_ge_atTop (C / (ε / 2))] with r h2 h3 h4
      rw [div_le_iff₀ (by positivity)] at h4
      exact ⟨h2, by linarith [h1 r h3]⟩
  have hlog : ∀ η : ℝ, 0 < η → η / (1 + η) ≤ Real.log (1 + η) := fun η hη => by
    have h1 := Real.one_sub_inv_le_log_of_pos (show 0 < 1 + η by positivity)
    have h2 : η / (1 + η) = 1 - (1 + η)⁻¹ := by field_simp; ring
    rw [h2]; exact h1
  rw [Metric.tendsto_nhds]
  intro ε hε
  -- the parameter
  obtain ⟨η, hη, hη1, h1⟩ : ∃ η : ℝ, 0 < η ∧ η ≤ 1 ∧ (D + 4) * (2 * η) < ε := by
    refine ⟨min 1 (ε / (4 * (D + 4))), by positivity, min_le_left _ _, ?_⟩
    have h2 : min 1 (ε / (4 * (D + 4))) * (4 * (D + 4)) ≤ ε := by
      rw [← le_div_iff₀ (by positivity)]; exact min_le_right _ _
    linarith
  have hsc : Tendsto (fun r : ℝ => (1 + η) * r) atTop atTop :=
    tendsto_id.const_mul_atTop (by positivity)
  have hsc' : Tendsto (fun r : ℝ => (1 + η)⁻¹ * r) atTop atTop :=
    tendsto_id.const_mul_atTop (by positivity)
  have hη2 := hN (η ^ 2) (by positivity)
  filter_upwards [hη2, hsc.eventually hη2, hsc'.eventually hη2, eventually_gt_atTop 0]
    with r h2 h3 h4 hr
  set n := (countIn S {z | ‖z‖ ≤ r}).toReal
  have hn : 0 ≤ n := ENNReal.toReal_nonneg
  have hl := hlog η hη
  have hl' : Real.log (1 + η) ≤ η := by linarith [Real.log_le_sub_one_of_pos (show 0 < 1 + η by positivity)]
  have u1 := (count_compare hf h0 hr (show r ≤ (1 + η) * r by nlinarith)).1
  have u2 := (count_compare hf h0 (show 0 < (1 + η)⁻¹ * r by positivity)
    (show (1 + η)⁻¹ * r ≤ r from mul_le_of_le_one_left hr.le
      (inv_le_one_of_one_le₀ (by linarith)))).2
  rw [mul_div_cancel_right₀ _ hr.ne'] at u1
  rw [show r / ((1 + η)⁻¹ * r) = 1 + η by field_simp] at u2
  rw [Real.dist_eq, abs_lt]
  constructor
  · -- the lower bound
    have h5 : (D * η - 3 * η ^ 2) * r ≤ n * η * (1 + η) := by
      have h6 : cN S r - cN S ((1 + η)⁻¹ * r) ≤ n * η := u2.trans (by gcongr)
      have h7 := mul_le_mul_of_nonneg_right h6 (show 0 ≤ 1 + η by positivity)
      have h8 : (D + η ^ 2) * ((1 + η)⁻¹ * r) * (1 + η) = (D + η ^ 2) * r := by field_simp
      have h9 := mul_le_mul_of_nonneg_right h4.2 (show 0 ≤ 1 + η by positivity)
      have h10 := mul_le_mul_of_nonneg_right h2.1 (show 0 ≤ 1 + η by positivity)
      rw [h8] at h9
      have h11 : 0 ≤ η ^ 2 * (1 - η) * r := by
        have : 0 ≤ 1 - η := by linarith
        positivity
      nlinarith
    have h6 : (D - 3 * η) * r ≤ n * (1 + η) := by
      refine le_of_mul_le_mul_right ?_ hη
      nlinarith
    have h7 : (D - ε) * r < n := by
      by_contra h8
      rw [not_lt] at h8
      have h9 := mul_le_mul_of_nonneg_right h8 (show 0 ≤ 1 + η by positivity)
      have h10 : (D - 3 * η) * r ≤ (D - ε) * (1 + η) * r := by nlinarith
      have h11 := le_of_mul_le_mul_right h10 hr
      nlinarith
    have : D - ε < n / r := by rwa [lt_div_iff₀ hr]
    linarith
  · have h5 : n * (η / (1 + η)) ≤ (D * η + 3 * η ^ 2) * r := by
      have h6 : n * (η / (1 + η)) ≤ n * Real.log (1 + η) := by gcongr
      have h7 : 0 ≤ η ^ 2 * (1 - η) * r := by
        have : 0 ≤ 1 - η := by linarith
        positivity
      nlinarith [h3.2, h2.1]
    have h6 : n ≤ (D + 3 * η) * (1 + η) * r := by
      have h7 : n * η ≤ (D * η + 3 * η ^ 2) * r * (1 + η) := by
        rwa [mul_div_assoc', div_le_iff₀ (by positivity)] at h5
      refine le_of_mul_le_mul_right ?_ hη
      nlinarith
    have h7 : n / r ≤ (D + 3 * η) * (1 + η) := by rwa [div_le_iff₀ hr]
    nlinarith

end RapidDecay
