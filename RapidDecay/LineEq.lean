module

public import RapidDecay.ContourShift
public import RapidDecay.HolomorphicIntegral

/-!
# The Marchenko equation on a horizontal line

On the line `Im k = Y` the Marchenko equation takes the form
`α(k) = ε + ∫ m(k') α(k') / (k + k') dk'`, where `m(k) = (i/2π) (b/w)(k) e^{2ikx}`. We show that a
solution on one line extends to an entire function that solves the equation on all higher lines.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology Complex Set

namespace RapidDecay

/-- The integral `∫ F(k') / (k + k') dk'` over the line `Im k' = Y`. -/
def cT (Y : ℝ) (F : ℂ → ℂ) (k : ℂ) : ℂ := ∫ u, F (ln Y u) * (ln Y u + k)⁻¹

theorem ln_add_im (Y u : ℝ) (k : ℂ) : (ln Y u + k).im = Y + k.im := by simp

theorem ln_add_ne {Y : ℝ} {k : ℂ} (hk : -Y < k.im) (u : ℝ) : ln Y u + k ≠ 0 := fun h => by
  have := congrArg im h; rw [ln_add_im, zero_im] at this; linarith

theorem le_norm_ln_add {Y : ℝ} {k : ℂ} (u : ℝ) : Y + k.im ≤ ‖ln Y u + k‖ := by
  rw [← ln_add_im Y u k]; exact im_le_norm _

theorem norm_inv_ln_add_le {Y δ : ℝ} (hδ : 0 < δ) {k : ℂ} (hk : δ ≤ Y + k.im) (u : ℝ) :
    ‖(ln Y u + k)⁻¹‖ ≤ δ⁻¹ := by
  rw [norm_inv]
  exact inv_anti₀ hδ (hk.trans (le_norm_ln_add u))

theorem inv_cube_le {n u : ℝ} (hn : |u| ≤ n) : ((1 + n) ^ 3)⁻¹ ≤ (1 + u ^ 2)⁻¹ := by
  have h0 := abs_nonneg u
  apply inv_anti₀ (by positivity)
  calc 1 + u ^ 2 = 1 + |u| ^ 2 := by rw [sq_abs]
    _ ≤ 1 + n ^ 2 := by gcongr
    _ ≤ _ := by nlinarith [h0.trans hn, sq_nonneg n, pow_nonneg (h0.trans hn) 3]

theorem cT_integrable {Y C : ℝ} {F : ℂ → ℂ} (hc : Continuous fun u => F (ln Y u))
    (hb : ∀ u, ‖F (ln Y u)‖ ≤ C * ((1 + ‖ln Y u‖) ^ 3)⁻¹) {k : ℂ} (hk : -Y < k.im) :
    Integrable fun u => F (ln Y u) * (ln Y u + k)⁻¹ := by
  have hC : 0 ≤ C := by
    have := (norm_nonneg _).trans (hb 0)
    exact nonneg_of_mul_nonneg_left this (by positivity)
  have hi : Continuous fun u => (ln Y u + k)⁻¹ :=
    (by fun_prop : Continuous fun u => ln Y u + k).inv₀ (ln_add_ne hk)
  refine (integrable_inv_one_add_sq.const_mul (C * (Y + k.im)⁻¹)).mono'
    (hc.mul hi).aestronglyMeasurable (Eventually.of_forall fun u => ?_)
  have h1 := norm_inv_ln_add_le (by linarith : 0 < Y + k.im) le_rfl u
  have h2 := inv_cube_le (abs_le_norm_ln Y u)
  rw [norm_mul]
  have h3 : 0 < Y + k.im := by linarith
  calc _ ≤ C * ((1 + ‖ln Y u‖) ^ 3)⁻¹ * (Y + k.im)⁻¹ := by gcongr; exact hb u
    _ ≤ C * (1 + u ^ 2)⁻¹ * (Y + k.im)⁻¹ := by gcongr
    _ = _ := by ring

theorem differentiableOn_cT {Y C : ℝ} {F : ℂ → ℂ} (hc : Continuous fun u => F (ln Y u))
    (hb : ∀ u, ‖F (ln Y u)‖ ≤ C * ((1 + ‖ln Y u‖) ^ 3)⁻¹) :
    DifferentiableOn ℂ (cT Y F) {k | -Y < k.im} := by
  have hC : 0 ≤ C := by
    have := (norm_nonneg _).trans (hb 0)
    exact nonneg_of_mul_nonneg_left this (by positivity)
  have ho : IsOpen {k : ℂ | -Y < k.im} := isOpen_lt continuous_const Complex.continuous_im
  intro k₀ hk₀
  -- work in a smaller half-plane
  set δ := (Y + k₀.im) / 2
  have hδ : 0 < δ := by have := mem_ofPred.1 hk₀; simp only [δ]; linarith
  have ho' : IsOpen {k : ℂ | δ < Y + k.im} :=
    isOpen_lt continuous_const (continuous_const.add Complex.continuous_im)
  have hmem : k₀ ∈ {k : ℂ | δ < Y + k.im} := by
    have := mem_ofPred.1 hk₀; simp only [δ, mem_ofPred]; linarith
  have hsub : ∀ k ∈ {k : ℂ | δ < Y + k.im}, -Y < k.im := fun k hk => by
    have := mem_ofPred.1 hk; linarith
  have key : DifferentiableOn ℂ (cT Y F) {k : ℂ | δ < Y + k.im} := by
    refine differentiableOn_integral ho' (fun z hz => (cT_integrable hc hb (hsub z hz)).1)
      (fun u z hz => ?_) (fun z₀ hz₀ => ?_)
    · exact (((differentiableAt_id.const_add _).inv (ln_add_ne (hsub z hz) u)).const_mul
        _).differentiableWithinAt
    · obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 ho' z₀ hz₀
      refine ⟨ε, hε, fun u => C * δ⁻¹ * (1 + u ^ 2)⁻¹, integrable_inv_one_add_sq.const_mul _,
        fun z hz u => ?_⟩
      have h1 := norm_inv_ln_add_le hδ (mem_ofPred.1 (hball hz)).le u
      rw [norm_mul]
      calc _ ≤ C * ((1 + ‖ln Y u‖) ^ 3)⁻¹ * δ⁻¹ := by gcongr; exact hb u
        _ ≤ C * (1 + u ^ 2)⁻¹ * δ⁻¹ := by
            have := inv_cube_le (abs_le_norm_ln Y u)
            gcongr ?_ * _
            exact mul_le_mul_of_nonneg_left this hC
        _ = _ := by ring
  exact (key.differentiableAt (ho'.mem_nhds hmem)).differentiableWithinAt

/-- `cT Y F k = O(1/|k|)` as long as `-k` stays away from the line. -/
theorem norm_cT_le' {Y C δ : ℝ} (hδ : 0 < δ) {F : ℂ → ℂ}
    (hb : ∀ u, ‖F (ln Y u)‖ ≤ C * ((1 + ‖ln Y u‖) ^ 3)⁻¹) {k : ℂ}
    (hk : ∀ u, δ ≤ ‖ln Y u + k‖) (hk0 : k ≠ 0) :
    ‖cT Y F k‖ ≤ C * (1 + δ⁻¹) * Real.pi / ‖k‖ := by
  have hC : 0 ≤ C := by
    have := (norm_nonneg _).trans (hb 0)
    exact nonneg_of_mul_nonneg_left this (by positivity)
  have hk1 : 0 < ‖k‖ := norm_pos_iff.2 hk0
  have h1 : ∀ u, ‖F (ln Y u) * (ln Y u + k)⁻¹‖ ≤ C * (1 + δ⁻¹) / ‖k‖ * (1 + u ^ 2)⁻¹ := by
    intro u
    set n := ‖ln Y u‖
    have hn : 0 ≤ n := norm_nonneg _
    have h2 : ‖(ln Y u + k)⁻¹‖ ≤ δ⁻¹ := by rw [norm_inv]; exact inv_anti₀ hδ (hk u)
    have h3 : ‖k‖ * ‖(ln Y u + k)⁻¹‖ ≤ 1 + n * δ⁻¹ := by
      have hne : 0 < ‖ln Y u + k‖ := hδ.trans_le (hk u)
      have h4 : ‖k‖ ≤ ‖ln Y u + k‖ + n := by
        calc ‖k‖ = ‖(ln Y u + k) - ln Y u‖ := by congr 1; ring
          _ ≤ _ := norm_sub_le _ _
      calc _ ≤ (‖ln Y u + k‖ + n) * ‖(ln Y u + k)⁻¹‖ := by gcongr
        _ = 1 + n * ‖(ln Y u + k)⁻¹‖ := by rw [add_mul, norm_inv, mul_inv_cancel₀ hne.ne']
        _ ≤ _ := by gcongr
    have h5 : ((1 + n) ^ 3)⁻¹ * (1 + n * δ⁻¹) ≤ (1 + δ⁻¹) * (1 + u ^ 2)⁻¹ := by
      have h6 : 1 + n * δ⁻¹ ≤ (1 + δ⁻¹) * (1 + n) := by
        have : 0 < δ⁻¹ := by positivity
        nlinarith
      have h7 : 1 + u ^ 2 ≤ (1 + n) ^ 2 := by
        have := abs_le_norm_ln Y u
        nlinarith [sq_abs u, abs_nonneg u]
      calc _ ≤ ((1 + n) ^ 3)⁻¹ * ((1 + δ⁻¹) * (1 + n)) := by gcongr
        _ = (1 + δ⁻¹) * ((1 + n) ^ 2)⁻¹ := by field_simp
        _ ≤ _ := by gcongr
    rw [norm_mul, div_mul_eq_mul_div, le_div_iff₀ hk1]
    calc ‖F (ln Y u)‖ * ‖(ln Y u + k)⁻¹‖ * ‖k‖
        = ‖F (ln Y u)‖ * (‖k‖ * ‖(ln Y u + k)⁻¹‖) := by ring
      _ ≤ C * ((1 + n) ^ 3)⁻¹ * (1 + n * δ⁻¹) := by gcongr; exact hb u
      _ = C * (((1 + n) ^ 3)⁻¹ * (1 + n * δ⁻¹)) := by ring
      _ ≤ C * ((1 + δ⁻¹) * (1 + u ^ 2)⁻¹) := by gcongr
      _ = _ := by ring
  refine (norm_integral_le_of_norm_le (integrable_inv_one_add_sq.const_mul _)
    (Eventually.of_forall h1)).trans (le_of_eq ?_)
  rw [integral_const_mul, integral_univ_inv_one_add_sq]; ring

/-- `cT Y F k = O(1/|k|)` for `Im k ≥ -Y + δ`. -/
theorem norm_cT_le {Y C δ : ℝ} (hδ : 0 < δ) {F : ℂ → ℂ}
    (hb : ∀ u, ‖F (ln Y u)‖ ≤ C * ((1 + ‖ln Y u‖) ^ 3)⁻¹) {k : ℂ} (hk : δ ≤ Y + k.im)
    (hk0 : k ≠ 0) : ‖cT Y F k‖ ≤ C * (1 + δ⁻¹) * Real.pi / ‖k‖ :=
  norm_cT_le' hδ hb (fun u => hk.trans (le_norm_ln_add u)) hk0

/-- The class of multipliers: analytic for `Im k ≥ Y₀` and `O(|k|^{-3})` in strips. -/
structure Mult (Y₀ : ℝ) (m : ℂ → ℂ) : Prop where
  diff : ∀ k : ℂ, Y₀ ≤ k.im → DifferentiableAt ℂ m k
  bound : ∀ Y, ∃ C, ∀ k ∈ strip Y₀ Y, ‖m k‖ ≤ C * ((1 + ‖k‖) ^ 3)⁻¹

theorem Mult.continuous_line {Y₀ Y : ℝ} {m : ℂ → ℂ} (h : Mult Y₀ m) (hY : Y₀ ≤ Y) :
    Continuous fun u => m (ln Y u) :=
  continuous_iff_continuousAt.2 fun u => ContinuousAt.comp (f := ln Y) (g := m)
    (h.diff _ (by simpa using hY)).continuousAt (continuous_ln Y).continuousAt

theorem Mult.mul {Y₀ : ℝ} {m α : ℂ → ℂ} (h : Mult Y₀ m)
    (hα : ∀ k : ℂ, Y₀ ≤ k.im → DifferentiableAt ℂ α k) {M : ℝ}
    (hM : ∀ k : ℂ, Y₀ ≤ k.im → ‖α k‖ ≤ M) : Mult Y₀ fun k => m k * α k := by
  refine ⟨fun k hk => (h.diff k hk).mul (hα k hk), fun Y => ?_⟩
  obtain ⟨C, hC⟩ := h.bound Y
  refine ⟨C * M, fun k hk => ?_⟩
  rw [norm_mul, mul_right_comm]
  have h1 := hC k hk
  have h2 := (norm_nonneg _).trans h1
  gcongr
  exact hM k hk.1

theorem Mult.shift {Y₀ Y Y' : ℝ} {F : ℂ → ℂ} (h : Mult Y₀ F) (hY : Y₀ ≤ Y) (hY' : Y ≤ Y') {k : ℂ}
    (hk : -Y < k.im) : cT Y F k = cT Y' F k := by
  obtain ⟨C, hC⟩ := h.bound Y'
  have hne : ∀ z : ℂ, Y ≤ z.im → z + k ≠ 0 := fun z hz h => by
    have := congrArg im h; rw [add_im, zero_im] at this; linarith
  have hd : DifferentiableOn ℂ (fun z => F z * (z + k)⁻¹) (strip Y Y') := fun z hz =>
    ((h.diff z (hY.trans hz.1)).mul ((differentiableAt_id.add_const k).inv
      (hne z hz.1))).differentiableWithinAt
  refine line_shift (F := fun z => F z * (z + k)⁻¹) (C := C * (Y + k.im)⁻¹) hY' hd.continuousOn
    (hd.mono fun z hz => ⟨hz.1.le, hz.2.le⟩) fun z hz => ?_
  have h1 := hC z ⟨hY.trans hz.1, hz.2⟩
  have h0 : 0 < Y + k.im := by linarith
  have h2 : ‖(z + k)⁻¹‖ ≤ (Y + k.im)⁻¹ := by
    rw [norm_inv]
    refine inv_anti₀ h0 ?_
    have := im_le_norm (z + k); rw [add_im] at this; linarith [hz.1]
  have hC0 : 0 ≤ C := nonneg_of_mul_nonneg_left ((norm_nonneg _).trans h1) (by positivity)
  rw [norm_mul, div_eq_mul_inv]
  calc _ ≤ C * ((1 + ‖z‖) ^ 3)⁻¹ * (Y + k.im)⁻¹ := by gcongr
    _ ≤ C * (1 + z.re ^ 2)⁻¹ * (Y + k.im)⁻¹ := by
        have := inv_cube_le (abs_re_le_norm z)
        gcongr ?_ * _
        exact mul_le_mul_of_nonneg_left this hC0
    _ = _ := by ring

/-- `α` is an entire solution of the equation on all lines `Im k = Y`, `Y ≥ Y₀`. -/
structure LineSol (Y₀ : ℝ) (m : ℂ → ℂ) (ε : ℂ) (α : ℂ → ℂ) : Prop where
  diff : Differentiable ℂ α
  eq : ∀ Y, Y₀ ≤ Y → ∀ k : ℂ, -Y < k.im → α k = ε + cT Y (fun z => m z * α z) k
  bound : ∀ Y, ∃ C, ∀ k : ℂ, -Y ≤ k.im → k ≠ 0 → ‖α k - ε‖ ≤ C / ‖k‖

theorem LineSol.bdd {Y₀ : ℝ} {m : ℂ → ℂ} {ε : ℂ} {α : ℂ → ℂ} (h : LineSol Y₀ m ε α)
    (h0 : 0 < Y₀) : ∃ M, ∀ k : ℂ, Y₀ ≤ k.im → ‖α k‖ ≤ M := by
  obtain ⟨C, hC⟩ := h.bound 0
  refine ⟨‖ε‖ + |C| / Y₀, fun k hk => ?_⟩
  have h1 : Y₀ ≤ ‖k‖ := hk.trans (im_le_norm k)
  have hk0 : k ≠ 0 := norm_pos_iff.1 (h0.trans_le h1)
  calc ‖α k‖ = ‖ε + (α k - ε)‖ := by ring_nf
    _ ≤ ‖ε‖ + ‖α k - ε‖ := norm_add_le _ _
    _ ≤ ‖ε‖ + |C| / Y₀ := by
        gcongr
        refine (hC k (by linarith) hk0).trans ?_
        gcongr
        exact le_abs_self C

theorem LineSol.mult {Y₀ : ℝ} {m : ℂ → ℂ} {ε : ℂ} {α : ℂ → ℂ} (h : LineSol Y₀ m ε α)
    (h0 : 0 < Y₀) (hm : Mult Y₀ m) : Mult Y₀ fun z => m z * α z := by
  obtain ⟨M, hM⟩ := h.bdd h0
  exact hm.mul (fun k _ => h.diff k) hM

/-- Extension of a solution from the line `Im k = Y₀`. -/
theorem Mult.extend {Y₀ : ℝ} (h0 : 0 < Y₀) {m : ℂ → ℂ} (hm : Mult Y₀ m) {ε : ℂ} {g : ℝ → ℂ}
    (hg : Continuous g) {M : ℝ} (hM : ∀ u, ‖g u‖ ≤ M)
    (he : ∀ v, g v = ε + ∫ u, m (ln Y₀ u) * g u * (ln Y₀ u + ln Y₀ v)⁻¹) :
    ∃ α, LineSol Y₀ m ε α ∧ ∀ u, α (ln Y₀ u) = g u := by
  obtain ⟨C, hC⟩ := hm.bound Y₀
  -- the solution in the half-plane `Im k > -Y₀`
  set G : ℂ → ℂ := fun z => m z * g z.re
  have hGc : Continuous fun u => G (ln Y₀ u) := by
    have := hm.continuous_line le_rfl; simp only [G, ln_re]; exact this.mul hg
  have hGb : ∀ u, ‖G (ln Y₀ u)‖ ≤ C * M * ((1 + ‖ln Y₀ u‖) ^ 3)⁻¹ := by
    intro u
    have h1 := hC (ln Y₀ u) (by simp [strip])
    have h2 := (norm_nonneg _).trans h1
    simp only [G, ln_re]
    rw [norm_mul, mul_right_comm]; gcongr; exact hM u
  set α₀ : ℂ → ℂ := fun k => ε + cT Y₀ G k
  have hα₀d : DifferentiableOn ℂ α₀ {k | -Y₀ < k.im} := (differentiableOn_cT hGc hGb).const_add _
  have ho : ∀ Y : ℝ, IsOpen {k : ℂ | -Y < k.im} := fun Y =>
    isOpen_lt continuous_const Complex.continuous_im
  have hα₀g : ∀ u, α₀ (ln Y₀ u) = g u := fun v => by
    rw [he v]; simp only [α₀, cT, G, ln_re]
  have hα₀b : ∀ k : ℂ, Y₀ ≤ k.im → ‖α₀ k‖ ≤ ‖ε‖ + |C * M * (1 + (2 * Y₀)⁻¹) * Real.pi| / Y₀ := by
    intro k hk
    have h1 : Y₀ ≤ ‖k‖ := hk.trans (im_le_norm k)
    have hk0 : k ≠ 0 := norm_pos_iff.1 (h0.trans_le h1)
    refine (norm_add_le _ _).trans (add_le_add le_rfl ?_)
    refine (norm_cT_le (δ := 2 * Y₀) (by positivity) hGb (by linarith) hk0).trans ?_
    gcongr
    exact le_abs_self _
  have hF : Mult Y₀ fun z => m z * α₀ z := hm.mul (fun k hk => hα₀d.differentiableAt
    ((ho Y₀).mem_nhds (by have : 0 < k.im := h0.trans_le hk
                          show -Y₀ < k.im
                          linarith))) hα₀b
  -- the entire solution
  set α : ℂ → ℂ := fun k => ε + cT (max Y₀ (1 - k.im)) (fun z => m z * α₀ z) k
  have hαe : ∀ Y, Y₀ ≤ Y → ∀ k : ℂ, -Y < k.im → α k = ε + cT Y (fun z => m z * α₀ z) k := by
    intro Y hY k hk
    simp only [α]
    congr 1
    have h1 : -max Y₀ (1 - k.im) < k.im := by linarith [le_max_right Y₀ (1 - k.im)]
    rcases le_total Y (max Y₀ (1 - k.im)) with h | h
    · exact (hF.shift hY h hk).symm
    · exact hF.shift (le_max_left _ _) h h1
  have hαα₀ : ∀ k : ℂ, -Y₀ < k.im → α k = α₀ k := by
    intro k hk
    rw [hαe Y₀ le_rfl k hk]
    simp only [cT, hα₀g]
    simp only [α₀, cT, G, ln_re]
  have hline : ∀ Y, Y₀ ≤ Y → (Continuous fun u => m (ln Y u) * α₀ (ln Y u)) ∧
      ∃ C', ∀ u, ‖m (ln Y u) * α₀ (ln Y u)‖ ≤ C' * ((1 + ‖ln Y u‖) ^ 3)⁻¹ := by
    intro Y hY
    obtain ⟨C', hC'⟩ := hF.bound Y
    exact ⟨hF.continuous_line hY, C', fun u => hC' _ (by simpa [strip] using hY)⟩
  refine ⟨α, ⟨fun k => ?_, fun Y hY k hk => ?_, fun Y => ?_⟩, fun u => ?_⟩
  · set Y := max Y₀ (1 - k.im)
    obtain ⟨hc, C', hC'⟩ := hline Y (le_max_left _ _)
    have h1 : k ∈ {k : ℂ | -Y < k.im} := by
      have := le_max_right Y₀ (1 - k.im); show -Y < k.im; simp only [Y]; linarith
    have h2 : DifferentiableOn ℂ α {k : ℂ | -Y < k.im} :=
      ((differentiableOn_cT (F := fun z => m z * α₀ z) hc hC').const_add ε).congr
        fun z hz => hαe Y (le_max_left _ _) z hz
    exact h2.differentiableAt ((ho Y).mem_nhds h1)
  · rw [hαe Y hY k hk]
    simp only [cT]
    congr 2; ext u
    rw [hαα₀ (ln Y u) (by rw [ln_im]; linarith)]
  · set Y' := max Y₀ (Y + 1)
    obtain ⟨_, C', hC'⟩ := hline Y' (le_max_left _ _)
    refine ⟨C' * (1 + 1⁻¹) * Real.pi, fun k hk hk0 => ?_⟩
    have h1 : 1 ≤ Y' + k.im := by linarith [le_max_right Y₀ (Y + 1)]
    rw [hαe Y' (le_max_left _ _) k (by linarith), add_sub_cancel_left]
    exact norm_cT_le (F := fun z => m z * α₀ z) one_pos hC' h1 hk0
  · rw [hαα₀ _ (by rw [ln_im]; linarith), hα₀g]

end RapidDecay
