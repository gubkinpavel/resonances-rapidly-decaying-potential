module

public import RapidDecay.ContourShift

/-!
# A Poisson type formula in the upper half-plane

Let `φ` be analytic in the upper half-plane, `z φ(z)` continuous up to the real axis, and
`z φ(z) = iL/2 + O(1/z)`. Then `π (L/2 - y φ(iy)) = ∫ u (Φ(u) - iL/2) / (u² + y²) du` with
`Φ(z) = z φ(z)`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology Complex Set

namespace RapidDecay

theorem integrable_inv_sq_add {y : ℝ} (hy : 0 < y) :
    Integrable (fun u : ℝ => (u ^ 2 + y ^ 2)⁻¹) ∧ ∫ u : ℝ, (u ^ 2 + y ^ 2)⁻¹ = Real.pi / y := by
  have e : ∀ u : ℝ, (u ^ 2 + y ^ 2)⁻¹ = (y ^ 2)⁻¹ * (1 + (u * y⁻¹) ^ 2)⁻¹ := fun u => by
    field_simp; ring
  constructor
  · simp only [e]
    exact (integrable_inv_one_add_sq.comp_mul_right' (inv_ne_zero hy.ne')).const_mul _
  · simp only [e]
    rw [integral_const_mul]
    have := Measure.integral_comp_mul_right (fun u : ℝ => (1 + u ^ 2)⁻¹) y⁻¹
    rw [this, integral_univ_inv_one_add_sq, inv_inv, abs_of_pos hy, smul_eq_mul]
    field_simp

theorem cauchy_im {H : ℂ → ℂ} (hc : ContinuousOn H {z | 0 ≤ z.im})
    (hd : DifferentiableOn ℂ H {z | 0 < z.im}) {M : ℝ} (hM : ∀ z : ℂ, 0 ≤ z.im → ‖H z‖ ≤ M) {y : ℝ}
    (hy : 0 < y) : ∫ u : ℝ, H u * ((u ^ 2 + y ^ 2)⁻¹ : ℝ) = H (y * I) * (Real.pi / y : ℝ) := by
  have o : IsOpen {z : ℂ | 0 < z.im} := isOpen_lt continuous_const continuous_im
  set p : ℂ := y * I
  have hp : p.im = y := by simp [p]
  have hp' : p ∈ {z : ℂ | 0 < z.im} := by show 0 < p.im; rw [hp]; exact hy
  have hn : {z : ℂ | 0 ≤ z.im} ∈ 𝓝 p := mem_of_superset (o.mem_nhds hp')
    fun z (hz : 0 < z.im) => show 0 ≤ z.im from hz.le
  set F : ℂ → ℂ := fun z => dslope H p z / (z + p)
  have hne : ∀ z : ℂ, 0 ≤ z.im → z + p ≠ 0 := fun z hz h => by
    have := congrArg im h; rw [add_im, hp, zero_im] at this; linarith
  have Fc : ContinuousOn F {z | 0 ≤ z.im} :=
    ((continuousOn_dslope hn).2 ⟨hc, hd.differentiableAt (o.mem_nhds hp')⟩).div (by fun_prop) hne
  have Fd : DifferentiableOn ℂ F {z | 0 < z.im} :=
    ((differentiableOn_dslope (o.mem_nhds hp')).2 hd).div (by fun_prop) fun z hz =>
      hne z (le_of_lt hz)
  have Fe : ∀ z : ℂ, z ≠ p → F z = (H z - H p) * (z ^ 2 + y ^ 2)⁻¹ := fun z hz => by
    have e : z ^ 2 + (y : ℂ) ^ 2 = (z - p) * (z + p) := by
      simp only [p]; linear_combination (y : ℂ) ^ 2 * I_sq
    simp only [F]
    rw [dslope_of_ne _ hz, slope_def_field, e, mul_inv, div_eq_mul_inv, div_eq_mul_inv]; ring
  have M0 : 0 ≤ M := (norm_nonneg _).trans (hM 0 le_rfl)
  obtain ⟨M₁, hM₁⟩ : ∃ M₁, ∀ z ∈ Metric.closedBall (0 : ℂ) (2 * y) ∩ {z | 0 ≤ z.im}, ‖F z‖ ≤ M₁ :=
    ((isCompact_closedBall _ _).inter_right (isClosed_le continuous_const continuous_im))
      |>.exists_bound_of_continuousOn (Fc.mono inter_subset_right)
  have M₁0 : 0 ≤ M₁ := (norm_nonneg _).trans (hM₁ 0 ⟨by simp [hy.le], show (0 : ℝ) ≤ (0 : ℂ).im by simp⟩)
  have hb : ∀ k : ℂ, (0 : ℝ) ≤ k.im → ‖F k‖ ≤
      (M₁ * (1 + (2 * y) ^ 2) + 2 * M * (2 + 1 / y ^ 2)) / (1 + k.re ^ 2 + (k.im - 0) ^ 2) := by
    intro k hk
    have e : 1 + k.re ^ 2 + (k.im - 0) ^ 2 = 1 + ‖k‖ ^ 2 := by
      rw [← normSq_eq_norm_sq, normSq_apply]; ring
    rw [e, le_div_iff₀ (by positivity)]
    rcases le_total ‖k‖ (2 * y) with h | h
    · have h1 := hM₁ k ⟨by simpa using h, hk⟩
      have : 0 ≤ 2 * M * (2 + 1 / y ^ 2) := by positivity
      calc _ ≤ M₁ * (1 + (2 * y) ^ 2) := by gcongr
        _ ≤ _ := by linarith
    · have hkp : k ≠ p := fun h1 => by
        rw [h1] at h; simp only [p, norm_mul, norm_I, norm_real, mul_one, Real.norm_eq_abs,
          abs_of_pos hy] at h; linarith
      rw [Fe k hkp, norm_mul, norm_inv]
      have h2 : ‖H k - H p‖ ≤ 2 * M :=
        (norm_sub_le _ _).trans (by linarith [hM k hk, hM p (le_of_lt hp')])
      have h3 : ‖k‖ ^ 2 - y ^ 2 ≤ ‖k ^ 2 + (y : ℂ) ^ 2‖ := by
        have := norm_sub_le (k ^ 2 + (y : ℂ) ^ 2) ((y : ℂ) ^ 2)
        rw [add_sub_cancel_right, norm_pow, norm_pow, norm_real, Real.norm_of_nonneg hy.le] at this
        linarith
      have h4 : 0 < ‖k‖ ^ 2 - y ^ 2 := by nlinarith
      have h5 : ‖k ^ 2 + (y : ℂ) ^ 2‖⁻¹ * (1 + ‖k‖ ^ 2) ≤ 2 + 1 / y ^ 2 := by
        rw [inv_mul_le_iff₀ (by linarith)]
        have h6 : 1 + ‖k‖ ^ 2 ≤ (‖k‖ ^ 2 - y ^ 2) * (2 + 1 / y ^ 2) := by
          have : (‖k‖ ^ 2 - y ^ 2) * (2 + 1 / y ^ 2) - (1 + ‖k‖ ^ 2) =
              (‖k‖ ^ 2 - (2 * y ^ 2)) + (‖k‖ ^ 2 - 2 * y ^ 2) / y ^ 2 := by field_simp; ring
          have h7 : 0 ≤ ‖k‖ ^ 2 - 2 * y ^ 2 := by nlinarith
          have h8 : 0 ≤ (‖k‖ ^ 2 - 2 * y ^ 2) / y ^ 2 := by positivity
          linarith
        exact h6.trans (by gcongr)
      have : 0 ≤ M₁ * (1 + (2 * y) ^ 2) := by positivity
      calc _ = ‖H k - H p‖ * (‖k ^ 2 + (y : ℂ) ^ 2‖⁻¹ * (1 + ‖k‖ ^ 2)) := by ring
        _ ≤ 2 * M * (2 + 1 / y ^ 2) := by gcongr
        _ ≤ _ := by linarith
  have h0 := integral_line_eq_zero (Y := 0) Fc Fd hb
  simp only [ln_zero] at h0
  obtain ⟨i1, v1⟩ := integrable_inv_sq_add hy
  have e1 : ∀ u : ℝ, F u = H u * ((u ^ 2 + y ^ 2)⁻¹ : ℝ) - H p * ((u ^ 2 + y ^ 2)⁻¹ : ℝ) := fun u => by
    rw [Fe u fun h => by have := congrArg im h; rw [hp, ofReal_im] at this; linarith]
    push_cast; ring
  have Hc : Continuous fun u : ℝ => H u := hc.comp_continuous continuous_ofReal fun u => by simp
  have i2 : Integrable fun u : ℝ => H u * ((u ^ 2 + y ^ 2)⁻¹ : ℝ) := by
    refine (i1.const_mul M).mono' (Hc.aestronglyMeasurable.mul
      (continuous_ofReal.measurable.comp (by fun_prop)).aestronglyMeasurable)
      (Eventually.of_forall fun u => ?_)
    rw [norm_mul, norm_real, Real.norm_of_nonneg (by positivity)]
    gcongr; exact hM _ (by simp)
  simp only [e1] at h0
  have i3 : Integrable fun u : ℝ => H p * ((u ^ 2 + y ^ 2)⁻¹ : ℝ) := i1.ofReal.const_mul _
  have v3 : ∫ u : ℝ, (((u ^ 2 + y ^ 2)⁻¹ : ℝ) : ℂ) = (Real.pi / y : ℝ) := by
    rw [← v1]; exact integral_ofReal
  rw [integral_sub i2 i3, integral_const_mul, v3] at h0
  exact sub_eq_zero.1 h0

/-- `z log(1 + is/z)` is continuous in the closed upper half-plane. -/
theorem continuousOn_mul_log {s : ℝ} (hs : 0 < s) :
    ContinuousOn (fun z : ℂ => z * Complex.log (1 + s * I / z)) {z | 0 ≤ z.im} ∧
    DifferentiableOn ℂ (fun z : ℂ => Complex.log (1 + s * I / z)) {z | 0 < z.im} ∧
    ∀ z : ℂ, 0 ≤ z.im → z ≠ 0 → 1 + s * I / z ≠ 0 := by
  have hre : ∀ z : ℂ, 0 ≤ z.im → 1 ≤ (1 + s * I / z).re := fun z hz => by
    have : (s * I / z : ℂ).re = s * z.im / normSq z := by
      rw [div_re]; simp
    rw [add_re, this, one_re]
    have : 0 ≤ s * z.im / normSq z := div_nonneg (by positivity) (normSq_nonneg _)
    linarith
  have hsl : ∀ z : ℂ, 0 ≤ z.im → 1 + s * I / z ∈ slitPlane := fun z hz =>
    Or.inl (by linarith [hre z hz])
  have hd : ∀ z : ℂ, 0 ≤ z.im → z ≠ 0 →
      DifferentiableAt ℂ (fun z : ℂ => Complex.log (1 + s * I / z)) z := fun z hz h0 =>
    ((differentiableAt_const _).add ((differentiableAt_const _).div differentiableAt_id h0)).clog
      (hsl z hz)
  refine ⟨fun z hz => ?_, fun z hz => (hd z (le_of_lt hz) fun h => by
    have h1 : 0 < z.im := hz
    rw [h] at h1; simp at h1).differentiableWithinAt, fun z hz _ =>
      slitPlane_ne_zero (hsl z hz)⟩
  rcases eq_or_ne z 0 with rfl | h0
  · rw [ContinuousWithinAt, zero_mul]
    have t1 : Tendsto (fun z : ℂ => (‖z‖ + s) * Real.log (‖z‖ + s) - s * Real.log (‖z‖ + s) -
        ‖z‖ * Real.log ‖z‖ + ‖z‖ * Real.pi) (𝓝[{z | 0 ≤ z.im}] 0) (𝓝 0) := by
      have c1 : Continuous fun z : ℂ => ‖z‖ * Real.log ‖z‖ :=
        Real.continuous_mul_log.comp continuous_norm
      have c2 : Continuous fun z : ℂ => (‖z‖ + s) * Real.log (‖z‖ + s) :=
        Real.continuous_mul_log.comp (continuous_norm.add continuous_const)
      have c3 : Continuous fun z : ℂ => Real.log (‖z‖ + s) :=
        (continuous_norm.add continuous_const).log fun z =>
          (by positivity : 0 < ‖z‖ + s).ne'
      have : Continuous fun z : ℂ => (‖z‖ + s) * Real.log (‖z‖ + s) - s * Real.log (‖z‖ + s) -
        ‖z‖ * Real.log ‖z‖ + ‖z‖ * Real.pi := by fun_prop
      have := (this.tendsto 0).mono_left (nhdsWithin_le_nhds (s := {z : ℂ | 0 ≤ z.im}))
      simpa using this
    refine squeeze_zero_norm' (eventually_nhdsWithin_of_forall fun z hz => ?_) t1
    rcases eq_or_ne z 0 with rfl | h0
    · simp
    have hn := norm_pos_iff.2 h0
    have h1 : 1 ≤ ‖1 + s * I / z‖ := (hre z hz).trans (re_le_norm _)
    have h2 : ‖1 + s * I / z‖ ≤ (‖z‖ + s) / ‖z‖ := by
      refine (norm_add_le _ _).trans (le_of_eq ?_)
      rw [norm_div, norm_mul, norm_I, norm_real, Real.norm_of_nonneg hs.le, norm_one]
      field_simp
    have h3 : ‖Complex.log (1 + s * I / z)‖ ≤ Real.log ((‖z‖ + s) / ‖z‖) + Real.pi := by
      refine (norm_le_abs_re_add_abs_im _).trans (add_le_add ?_ ?_)
      · rw [log_re, abs_of_nonneg (Real.log_nonneg h1)]
        exact Real.log_le_log (by linarith) h2
      · rw [log_im]; exact abs_arg_le_pi _
    rw [norm_mul]
    calc _ ≤ ‖z‖ * (Real.log ((‖z‖ + s) / ‖z‖) + Real.pi) := by gcongr
      _ = _ := by rw [Real.log_div (by positivity) hn.ne']; ring
  · exact (continuousAt_id.mul (hd z hz h0).continuousAt).continuousWithinAt

end RapidDecay
