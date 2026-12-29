module

public import RapidDecay.LaplCalc

/-!
# Local weights

The function `locW ε s ζ` is a smooth regularisation of `log (|k - ζ|² / s)`, cut off outside the
disc `|k - ζ|² < s`. Its Laplacian is at least `-C / s` on this disc, uniformly in `ε`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Complex Set Topology Metric
open scoped ComplexConjugate

namespace RapidDecay

/-- A smooth cut-off: `1` for `t ≤ 1/4` and `0` for `t ≥ 1`. -/
def cutDisc (t : ℝ) : ℝ := Real.smoothTransition ((1 - t) * (4 / 3))

theorem cutDisc_contDiff : ContDiff ℝ 2 cutDisc :=
  (Real.smoothTransition.contDiff (n := 2)).comp (by fun_prop)

theorem cutDisc_zero {t : ℝ} (h : 1 ≤ t) : cutDisc t = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)

theorem cutDisc_one {t : ℝ} (h : t ≤ 1 / 4) : cutDisc t = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

theorem cutDisc_mem (t : ℝ) : 0 ≤ cutDisc t ∧ cutDisc t ≤ 1 :=
  ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

theorem cutDisc_deriv (t : ℝ) : HasDerivAt cutDisc (deriv cutDisc t) t :=
  ((cutDisc_contDiff.differentiable (by norm_num)) t).hasDerivAt

theorem cutDisc_deriv2 (t : ℝ) : HasDerivAt (deriv cutDisc) (deriv (deriv cutDisc) t) t :=
  (((contDiff_succ_iff_deriv (n := 1)).1 cutDisc_contDiff).2.2.differentiable
    (by norm_num) t).hasDerivAt

/-- The derivatives of the cut-off. -/
theorem cutDisc_bounds : ∃ D : ℝ, 0 ≤ D ∧
    (∀ t ∈ Icc (0 : ℝ) 1, |deriv cutDisc t| ≤ D ∧ |deriv (deriv cutDisc) t| ≤ D) ∧
    ∀ t, t < 1 / 4 ∨ 1 < t → deriv cutDisc t = 0 ∧ deriv (deriv cutDisc) t = 0 := by
  have c1 : ContDiff ℝ 1 (deriv cutDisc) :=
    ((contDiff_succ_iff_deriv (n := 1)).1 cutDisc_contDiff).2.2
  obtain ⟨D1, h1⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    c1.continuous.continuousOn
  obtain ⟨D2, h2⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    (c1.continuous_deriv le_rfl).continuousOn
  have loc : ∀ t, t < 1 / 4 ∨ 1 < t → ∃ c : ℝ, cutDisc =ᶠ[𝓝 t] fun _ => c := fun t ht => by
    rcases ht with h | h
    · exact ⟨1, by filter_upwards [gt_mem_nhds h] with s hs using cutDisc_one hs.le⟩
    · exact ⟨0, by filter_upwards [lt_mem_nhds h] with s hs using cutDisc_zero hs.le⟩
  refine ⟨max D1 D2, ((norm_nonneg _).trans (h1 0 (by simp))).trans (le_max_left _ _),
    fun t ht => ⟨(h1 t ht).trans (le_max_left _ _), (h2 t ht).trans (le_max_right _ _)⟩,
    fun t ht => ?_⟩
  obtain ⟨c, hc⟩ := loc t ht
  have e1 : deriv cutDisc =ᶠ[𝓝 t] fun _ => 0 := by
    filter_upwards [hc.eventuallyEq_nhds] with s hs
    rw [hs.deriv_eq, deriv_const]
  exact ⟨e1.self_of_nhds, by rw [e1.deriv_eq, deriv_const]⟩

/-- The profile of the local weights. -/
def locG (ε t : ℝ) : ℝ := cutDisc t * (Real.log (t + ε) - Real.log (1 + ε))

/-- The local weight. -/
def locW (ε s : ℝ) (ζ k : ℂ) : ℝ := locG ε (‖k - ζ‖ ^ 2 / s)

variable {ε s : ℝ} {ζ k : ℂ}

theorem locW_contDiff (hε : 0 < ε) (hs : 0 < s) (ζ : ℂ) : ContDiff ℝ 2 (locW ε s ζ) := by
  have h : ContDiff ℝ 2 fun k : ℂ => ‖k - ζ‖ ^ 2 / s :=
    (ContDiff.norm_sq ℝ (contDiff_id.sub contDiff_const)).div_const s
  exact (cutDisc_contDiff.comp h).mul
    (((h.add contDiff_const).log fun k => by positivity).sub contDiff_const)

theorem locW_nonpos (hε : 0 < ε) (hs : 0 < s) : locW ε s ζ k ≤ 0 := by
  have t0 : 0 ≤ ‖k - ζ‖ ^ 2 / s := by positivity
  rcases le_total (‖k - ζ‖ ^ 2 / s) 1 with h | h
  · refine mul_nonpos_of_nonneg_of_nonpos (cutDisc_mem _).1 (sub_nonpos.2 ?_)
    exact Real.log_le_log (by positivity) (by linarith)
  · rw [locW, locG, cutDisc_zero h, zero_mul]

theorem locW_zero (hs : 0 < s) (h : s ≤ ‖k - ζ‖ ^ 2) : locW ε s ζ k = 0 := by
  rw [locW, locG, cutDisc_zero ((one_le_div hs).2 h), zero_mul]

theorem locW_le_log (hε : 0 < ε) (hs : 0 < s) (h : ‖k - ζ‖ ^ 2 ≤ s / 4) :
    locW ε s ζ k ≤ Real.log (‖k - ζ‖ ^ 2 + s * ε) - Real.log s := by
  have h1 : ‖k - ζ‖ ^ 2 / s ≤ 1 / 4 := by rw [div_le_iff₀ hs]; linarith
  rw [locW, locG, cutDisc_one h1, one_mul, ← Real.log_div (by positivity) hs.ne',
    show (‖k - ζ‖ ^ 2 + s * ε) / s = ‖k - ζ‖ ^ 2 / s + ε by field_simp]
  linarith [Real.log_nonneg (show 1 ≤ 1 + ε by linarith)]

/-- The lower bound of the Laplacian. -/
theorem lapl_locW_ge : ∃ C : ℝ, 0 ≤ C ∧ ∀ (ε s : ℝ) (ζ k : ℂ), 0 < ε → 0 < s →
    (‖k - ζ‖ ^ 2 ≤ s → -(C / s) ≤ lapl (locW ε s ζ) k) ∧
    (s < ‖k - ζ‖ ^ 2 → 0 ≤ lapl (locW ε s ζ) k) := by
  obtain ⟨D, D0, hD, hz⟩ := cutDisc_bounds
  refine ⟨4 * (6 * D), by positivity, fun ε s ζ k hε hs => ?_⟩
  set g1 : ℝ → ℝ := fun t => deriv cutDisc t * (Real.log (t + ε) - Real.log (1 + ε)) +
    cutDisc t * (t + ε)⁻¹ with hg1
  set g2 : ℝ → ℝ := fun t => deriv (deriv cutDisc) t * (Real.log (t + ε) - Real.log (1 + ε)) +
    deriv cutDisc t * (t + ε)⁻¹ + (deriv cutDisc t * (t + ε)⁻¹ +
      cutDisc t * -((t + ε) ^ 2)⁻¹) with hg2
  have l1 : ∀ t : ℝ, 0 ≤ t → HasDerivAt (fun t => Real.log (t + ε) - Real.log (1 + ε))
      (t + ε)⁻¹ t := fun t ht => by
    have := (((hasDerivAt_id t).add_const ε).log (by simp only [id]; positivity)).sub_const
      (Real.log (1 + ε))
    simpa using this
  have l2 : ∀ t : ℝ, 0 ≤ t → HasDerivAt (fun t => (t + ε)⁻¹) (-((t + ε) ^ 2)⁻¹) t :=
      fun t ht => by
    have := ((hasDerivAt_id t).add_const ε).fun_inv (by simp only [id]; positivity)
    simpa [neg_div] using this
  have d1 : ∀ t, 0 ≤ t → HasDerivAt (locG ε) (g1 t) t := fun t ht =>
    (cutDisc_deriv t).mul (l1 t ht)
  have d2 : ∀ t, 0 ≤ t → HasDerivAt g1 (g2 t) t := fun t ht =>
    ((cutDisc_deriv2 t).fun_mul (l1 t ht)).fun_add ((cutDisc_deriv t).fun_mul (l2 t ht))
  have sc : ∀ t : ℝ, HasDerivAt (fun t => t / s) (1 / s) t := fun t => (hasDerivAt_id t).div_const s
  have s1 : ∀ t : ℝ, 0 ≤ t → HasDerivAt (fun t => locG ε (t / s)) (g1 (t / s) * (1 / s)) t :=
    fun t ht => HasDerivAt.comp (h₂ := locG ε) (h := fun t => t / s) t
      (d1 (t / s) (div_nonneg ht hs.le)) (sc t)
  have s2 : ∀ t : ℝ, 0 ≤ t → HasDerivAt (fun t => g1 (t / s)) (g2 (t / s) * (1 / s)) t :=
    fun t ht => HasDerivAt.comp (h₂ := g1) (h := fun t => t / s) t
      (d2 (t / s) (div_nonneg ht hs.le)) (sc t)
  have e := lapl_radial (g := fun t => locG ε (t / s)) (g1 := fun t => g1 (t / s) * (1 / s))
    (g2 := fun t => g2 (t / s) * (1 / s) * (1 / s))
    s1 (fun t ht => (s2 t ht).mul_const _) ζ k
  change lapl (locW ε s ζ) k = _ at e
  set t := ‖k - ζ‖ ^ 2 / s with ht
  have t0 : 0 ≤ t := by positivity
  have e' : lapl (locW ε s ζ) k = 4 / s * (t * g2 t + g1 t) := by
    rw [e, show ‖k - ζ‖ ^ 2 = t * s by rw [ht]; field_simp]
    field_simp
  have e3 : t * g2 t + g1 t = (Real.log (t + ε) - Real.log (1 + ε)) *
      (t * deriv (deriv cutDisc) t + deriv cutDisc t) + deriv cutDisc t * (2 * (t / (t + ε))) +
      cutDisc t * (ε / (t + ε) ^ 2) := by
    rw [hg1, hg2]
    have : t + ε ≠ 0 := by positivity
    field_simp; ring
  have p0 : 0 ≤ cutDisc t * (ε / (t + ε) ^ 2) := mul_nonneg (cutDisc_mem t).1 (by positivity)
  have out : t < 1 / 4 ∨ 1 < t → 0 ≤ lapl (locW ε s ζ) k := fun h => by
    obtain ⟨h1, h2⟩ := hz t h
    rw [e', e3, h1, h2]
    have : 0 ≤ 4 / s := by positivity
    exact mul_nonneg this (by simpa using p0)
  refine ⟨fun h => ?_, fun h => out (.inr ((one_lt_div hs).2 h))⟩
  rcases lt_or_ge t (1 / 4) with h4 | h4
  · exact le_trans (by rw [neg_nonpos]; positivity) (out (.inl h4))
  have t1 : t ≤ 1 := (div_le_one hs).2 h
  obtain ⟨b1, b2⟩ := hD t ⟨t0, t1⟩
  have hL : |Real.log (t + ε) - Real.log (1 + ε)| ≤ 2 := by
    have h1 : Real.log (t + ε) ≤ Real.log (1 + ε) := Real.log_le_log (by positivity) (by linarith)
    rw [abs_of_nonpos (by linarith), neg_sub, ← Real.log_div (by positivity) (by positivity)]
    have h2 : (1 + ε) / (t + ε) ≤ 4 := by rw [div_le_iff₀ (by positivity)]; linarith
    have h3 : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
    have h5 := Real.log_le_log (by positivity) h2
    have h6 := Real.log_two_lt_d9
    linarith
  have hq : |2 * (t / (t + ε))| ≤ 2 := by
    rw [abs_of_nonneg (by positivity)]
    have := (div_le_one (by positivity : 0 < t + ε)).2 (show t ≤ t + ε by linarith)
    linarith
  have h1 : |t * deriv (deriv cutDisc) t + deriv cutDisc t| ≤ 2 * D := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_of_nonneg t0]
    linarith [mul_le_of_le_one_left (abs_nonneg (deriv (deriv cutDisc) t)) t1]
  have h2 : |(Real.log (t + ε) - Real.log (1 + ε)) *
      (t * deriv (deriv cutDisc) t + deriv cutDisc t)| ≤ 2 * (2 * D) := by
    rw [abs_mul]; exact mul_le_mul hL h1 (abs_nonneg _) (by norm_num)
  have h3 : |deriv cutDisc t * (2 * (t / (t + ε)))| ≤ D * 2 := by
    rw [abs_mul]; exact mul_le_mul b1 hq (abs_nonneg _) D0
  have h4 : -(6 * D) ≤ t * g2 t + g1 t := by
    rw [e3]; linarith [neg_abs_le ((Real.log (t + ε) - Real.log (1 + ε)) *
      (t * deriv (deriv cutDisc) t + deriv cutDisc t)),
      neg_abs_le (deriv cutDisc t * (2 * (t / (t + ε))))]
  rw [e']
  calc -(4 * (6 * D) / s) = 4 / s * (-(6 * D)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left h4 (by positivity)

end RapidDecay
