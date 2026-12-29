module

public import RapidDecay.ContourShift

/-!
# Integrals over the real line of functions with simple poles in the upper half-plane
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology Complex Set

namespace RapidDecay

/-- Removal of finitely many singularities. -/
theorem exists_removable {F : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U) (Z : Finset ℂ)
    (hd : ∀ k ∈ U, k ∉ Z → DifferentiableAt ℂ F k)
    (h0 : ∀ c ∈ Z, Tendsto (fun z => (z - c) * F z) (𝓝[≠] c) (𝓝 0)) :
    ∃ G : ℂ → ℂ, DifferentiableOn ℂ G U ∧ ∀ k ∉ Z, G k = F k := by
  classical
  refine ⟨fun z => if z ∈ Z then limUnder (𝓝[≠] z) F else F z, fun c hc => ?_,
    fun k hk => by simp [hk]⟩
  have hZ : ((Z.erase c : Finset ℂ) : Set ℂ)ᶜ ∈ 𝓝 c :=
    (Finset.isClosed _).isOpen_compl.mem_nhds (by simp)
  by_cases hcZ : c ∈ Z
  · set s := U ∩ ((Z.erase c : Finset ℂ) : Set ℂ)ᶜ
    have hs : s ∈ 𝓝 c := inter_mem (hU.mem_nhds hc) hZ
    have hd' : DifferentiableOn ℂ F (s \ {c}) := fun k hk =>
      (hd k hk.1.1 fun h => hk.1.2 (Finset.mem_coe.2 (Finset.mem_erase.2 ⟨hk.2, h⟩))).differentiableWithinAt
    have ho : (fun z => F z - F c) =o[𝓝[≠] c] fun z => (z - c)⁻¹ := by
      refine (Asymptotics.isLittleO_iff_tendsto' ?_).2 ?_
      · filter_upwards [self_mem_nhdsWithin] with z hz h
        exact absurd h (inv_ne_zero (sub_ne_zero.2 hz))
      · have h1 : Tendsto (fun z => (z - c) * F c) (𝓝[≠] c) (𝓝 0) := by
          have : Tendsto (fun z => (z - c) * F c) (𝓝 c) (𝓝 ((c - c) * F c)) :=
            (Continuous.tendsto (by fun_prop) c)
          rw [sub_self, zero_mul] at this
          exact this.mono_left nhdsWithin_le_nhds
        have h2 := (h0 c hcZ).sub h1
        rw [sub_zero] at h2
        refine h2.congr fun z => ?_
        rw [div_inv_eq_mul]; ring
    have := (Complex.differentiableOn_update_limUnder_of_isLittleO hs hd' ho).differentiableAt hs
    refine (this.congr_of_eventuallyEq ?_).differentiableWithinAt
    filter_upwards [hs] with z hz
    rcases eq_or_ne z c with rfl | hzc
    · simp [hcZ]
    · have : z ∉ Z := fun h => hz.2 (Finset.mem_coe.2 (Finset.mem_erase.2 ⟨hzc, h⟩))
      simp [this, hzc]
  · refine ((hd c hc hcZ).congr_of_eventuallyEq ?_).differentiableWithinAt
    filter_upwards [hZ] with z hz
    have : z ∉ Z := fun h => by
      rw [Finset.erase_eq_of_notMem hcZ] at hz; exact hz h
    simp [this]

theorem integral_inv_sq_add_sq {κ : ℝ} (hκ : 0 < κ) :
    Integrable (fun u : ℝ => ((u : ℂ) ^ 2 + κ ^ 2)⁻¹) ∧
      ∫ u : ℝ, ((u : ℂ) ^ 2 + κ ^ 2)⁻¹ = Real.pi / κ := by
  have e : ∀ u : ℝ, ((u : ℂ) ^ 2 + κ ^ 2)⁻¹ =
      ((κ⁻¹ * (κ⁻¹ * (1 + (κ⁻¹ * u) ^ 2)⁻¹) : ℝ) : ℂ) := by
    intro u
    rw [← ofReal_pow, ← ofReal_pow, ← ofReal_add, ← ofReal_inv]
    congr 1; field_simp; ring
  simp_rw [e]
  have hi : Integrable fun u : ℝ => (1 + (κ⁻¹ * u) ^ 2)⁻¹ :=
    integrable_inv_one_add_sq.comp_mul_left' (inv_ne_zero hκ.ne')
  refine ⟨((hi.const_mul _).const_mul _).ofReal, ?_⟩
  rw [integral_complex_ofReal, integral_const_mul, integral_const_mul,
    Measure.integral_comp_mul_left (fun u : ℝ => (1 + u ^ 2)⁻¹) κ⁻¹,
    integral_univ_inv_one_add_sq, inv_inv, abs_of_pos hκ, smul_eq_mul]
  push_cast; field_simp

/-- The principal parts at the points `iκ`, completed to functions that are even in `k`. -/
def resPart (K : Finset ℝ) (ρ : ℝ → ℂ) (k : ℂ) : ℂ :=
  ∑ κ ∈ K, 2 * I * κ * ρ κ * (k ^ 2 + κ ^ 2)⁻¹

/-- The possible singular points: `0` and `iκ`, `κ ∈ K`. -/
def poles (K : Finset ℝ) : Finset ℂ :=
  insert 0 (K.image fun κ : ℝ => (κ * I : ℂ))

theorem mem_poles {K : Finset ℝ} {k : ℂ} : k ∈ poles K ↔ k = 0 ∨ ∃ κ ∈ K, (κ * I : ℂ) = k := by
  simp [poles]

theorem sq_add_sq_eq (k : ℂ) (κ : ℝ) : k ^ 2 + κ ^ 2 = (k - κ * I) * (k + κ * I) := by
  linear_combination (κ : ℂ) ^ 2 * I_sq

theorem sq_add_sq_ne {K : Finset ℝ} (hK : ∀ κ ∈ K, 0 < κ) :
    ∀ k : ℂ, 0 ≤ k.im → ∀ κ ∈ K, k ≠ κ * I → k ^ 2 + (κ : ℂ) ^ 2 ≠ 0 := by
  intro k hk κ hκ hne h
  rw [sq_add_sq_eq, mul_eq_zero, sub_eq_zero] at h
  rcases h with h | h
  · exact hne h
  · have := congrArg im h
    simp at this; linarith [hK κ hκ]

/-- The residue of `N/w` at a simple zero of `w`. -/
theorem tendsto_simple_pole {N w : ℂ → ℂ} (hN : Differentiable ℂ N) (hw : Differentiable ℂ w)
    {K : Finset ℝ} (hz : ∀ κ ∈ K, w (κ * I) = 0 ∧ deriv w (κ * I) ≠ 0) :
    ∀ κ ∈ K, Tendsto (fun z => (z - κ * I) * (N z / w z)) (𝓝[≠] (κ * I : ℂ))
      (𝓝 (N (κ * I) / deriv w (κ * I))) := by
  intro κ hκ
  have h1 := (hw (κ * I)).hasDerivAt.tendsto_slope
  have h2 : Tendsto N (𝓝[≠] (κ * I : ℂ)) (𝓝 (N (κ * I))) :=
    (hN.continuous.tendsto _).mono_left nhdsWithin_le_nhds
  refine (h2.div h1 (hz κ hκ).2).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with z hz'
  have : z - κ * I ≠ 0 := sub_ne_zero.2 hz'
  rw [Pi.div_apply, slope_def_field, (hz κ hκ).1, sub_zero]
  by_cases h : w z = 0
  · simp [h]
  · field_simp

/-- Near the closed upper half-plane the denominators vanish only at the points of `poles K`. -/
theorem mem_interior_regular {w : ℂ → ℂ} (hw : Differentiable ℂ w) {K : Finset ℝ}
    (hK : ∀ κ ∈ K, 0 < κ)
    (hw0 : ∀ k : ℂ, 0 ≤ k.im → k ≠ 0 → (∀ κ ∈ K, k ≠ κ * I) → w k ≠ 0)
    (k : ℂ) (hk : 0 ≤ k.im) :
    k ∈ interior {k | k ∈ poles K ∨ (w k ≠ 0 ∧ ∀ κ ∈ K, k ^ 2 + (κ : ℂ) ^ 2 ≠ 0)} := by
  have hisol : ∀ c ∈ poles K, ∀ᶠ z in 𝓝[≠] c, w z ≠ 0 := by
    intro c hc
    rcases (hw.analyticAt c).eventually_eq_zero_or_eventually_ne_zero with h | h
    · exfalso
      have h1 : w = 0 := (hw.differentiableOn.analyticOnNhd isOpen_univ).eq_of_eventuallyEq
        (g := 0) (fun _ _ => analyticAt_const) h
      obtain ⟨y, hy1, hy2⟩ : ∃ y : ℝ, 0 < y ∧ ∀ κ ∈ K, y ≠ κ := by
        obtain ⟨y, hy⟩ := (Ioi_infinite (0 : ℝ)).exists_notMem_finset K
        exact ⟨y, hy.1, fun κ hκ h => hy.2 (h ▸ hκ)⟩
      refine hw0 (y * I) (by simpa using hy1.le) (by simp [hy1.ne']) (fun κ hκ h => hy2 κ hκ ?_)
        (by rw [h1]; rfl)
      simpa using congrArg im h
    · exact h
  rw [mem_interior_iff_mem_nhds]
  by_cases hkZ : k ∈ poles K
  · have h1 : ∀ᶠ z in 𝓝[≠] k, ∀ κ ∈ K, z ^ 2 + (κ : ℂ) ^ 2 ≠ 0 := by
      rw [Filter.eventually_all_finset]
      intro κ hκ
      have ha : AnalyticAt ℂ (fun z : ℂ => z ^ 2 + (κ : ℂ) ^ 2) k := by fun_prop
      rcases ha.eventually_eq_zero_or_eventually_ne_zero with h | h
      · exfalso
        have h1 := (Differentiable.differentiableOn (by fun_prop :
          Differentiable ℂ fun z : ℂ => z ^ 2 + (κ : ℂ) ^ 2)).analyticOnNhd isOpen_univ
          |>.eq_of_eventuallyEq (g := 0) (fun _ _ => analyticAt_const) h
        have h2 := congrFun h1 0
        simp [(hK κ hκ).ne'] at h2
      · exact h
    have h2 := eventually_nhdsWithin_iff.1 ((hisol k hkZ).and h1)
    filter_upwards [h2] with z hz
    by_cases h : z = k
    · left; rwa [h]
    · right; exact hz h
  · have hk0 : k ≠ 0 := fun h => hkZ (mem_poles.2 (.inl h))
    have hkκ : ∀ κ ∈ K, k ≠ κ * I := fun κ hκ h =>
      hkZ (mem_poles.2 (.inr ⟨κ, hκ, h.symm⟩))
    have h1 : ∀ᶠ z in 𝓝 k, w z ≠ 0 := hw.continuous.continuousAt.eventually_ne (hw0 k hk hk0 hkκ)
    have h2 : ∀ᶠ z in 𝓝 k, ∀ κ ∈ K, z ^ 2 + (κ : ℂ) ^ 2 ≠ 0 := by
      rw [Filter.eventually_all_finset]
      intro κ hκ
      have hc : ContinuousAt (fun z : ℂ => z ^ 2 + (κ : ℂ) ^ 2) k := by fun_prop
      exact hc.eventually_ne (sq_add_sq_ne hK k hk κ hκ (hkκ κ hκ))
    filter_upwards [h1, h2] with z hz1 hz2 using .inr ⟨hz1, hz2⟩

/-- After subtracting the principal parts the singularities are removable. -/
theorem tendsto_sub_resPart {K : Finset ℝ} (hK : ∀ κ ∈ K, 0 < κ) {g : ℂ → ℂ} {ρ : ℝ → ℂ}
    (h0 : Tendsto (fun z => z * g z) (𝓝[≠] 0) (𝓝 0))
    (hsimple : ∀ κ ∈ K, Tendsto (fun z => (z - κ * I) * g z) (𝓝[≠] (κ * I : ℂ)) (𝓝 (ρ κ))) :
    ∀ c ∈ poles K, Tendsto (fun z => (z - c) * (g z - resPart K ρ z)) (𝓝[≠] c) (𝓝 0) := by
  intro c hc
  have hterm : ∀ κ ∈ K, c ≠ κ * I → 0 ≤ c.im →
      Tendsto (fun z : ℂ => (z - c) * (2 * I * κ * ρ κ * (z ^ 2 + κ ^ 2)⁻¹)) (𝓝[≠] c)
        (𝓝 0) := by
    intro κ hκ hne him
    have : ContinuousAt (fun z => (z - c) * (2 * I * κ * ρ κ * (z ^ 2 + (κ : ℂ) ^ 2)⁻¹)) c :=
      (continuousAt_id.sub continuousAt_const).mul (continuousAt_const.mul
        (ContinuousAt.inv₀ (by fun_prop) (sq_add_sq_ne hK c him κ hκ hne)))
    have h1 := this.tendsto
    simp only [sub_self, zero_mul] at h1
    exact h1.mono_left nhdsWithin_le_nhds
  have hF : ∀ z, (z - c) * (g z - resPart K ρ z) = (z - c) * g z -
      ∑ κ ∈ K, (z - c) * (2 * I * κ * ρ κ * (z ^ 2 + κ ^ 2)⁻¹) := fun z => by
    rw [resPart]; rw [mul_sub, Finset.mul_sum]
  simp_rw [hF]
  rcases mem_poles.1 hc with rfl | ⟨κ₀, hκ₀, rfl⟩
  · have h1 := h0.sub (tendsto_finsetSum K fun κ hκ => hterm κ hκ (by
      simpa [eq_comm] using (hK κ hκ).ne') (by simp))
    simpa using h1
  · have h1 : Tendsto (fun z : ℂ => (z - κ₀ * I) * (2 * I * κ₀ * ρ κ₀ * (z ^ 2 + κ₀ ^ 2)⁻¹))
        (𝓝[≠] (κ₀ * I : ℂ)) (𝓝 (ρ κ₀)) := by
      have hk0 : (κ₀ : ℂ) ≠ 0 := by exact_mod_cast (hK κ₀ hκ₀).ne'
      have hne : (κ₀ * I + κ₀ * I : ℂ) ≠ 0 := by
        rw [← two_mul]; simp [hk0]
      have h2 : ContinuousAt (fun z : ℂ => 2 * I * κ₀ * ρ κ₀ * (z + κ₀ * I)⁻¹) (κ₀ * I) :=
        continuousAt_const.mul (ContinuousAt.inv₀ (by fun_prop) hne)
      have h3 := h2.tendsto.mono_left (nhdsWithin_le_nhds (s := {(κ₀ * I : ℂ)}ᶜ))
      have e : 2 * I * κ₀ * ρ κ₀ * (κ₀ * I + κ₀ * I : ℂ)⁻¹ = ρ κ₀ := by
        field_simp; ring
      rw [e] at h3
      refine h3.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with z hz'
      have : z - κ₀ * I ≠ 0 := sub_ne_zero.2 hz'
      rw [sq_add_sq_eq, mul_inv]
      linear_combination -(2 * I * κ₀ * ρ κ₀ * (z + κ₀ * I)⁻¹) * mul_inv_cancel₀ this
    have h2 := (hsimple κ₀ hκ₀).sub (h1.add (tendsto_finsetSum (K.erase κ₀) fun κ hκ =>
      hterm κ (Finset.mem_of_mem_erase hκ) (fun h => (Finset.ne_of_mem_erase hκ) (by
        simpa using (congrArg im h).symm)) (by simpa using (hK κ₀ hκ₀).le)))
    simp only [Finset.sum_const_zero, add_zero, sub_self] at h2
    refine h2.congr fun z => ?_
    rw [← Finset.add_sum_erase K _ hκ₀]

theorem norm_resPart_le {K : Finset ℝ} (hK : ∀ κ ∈ K, 0 < κ) (ρ : ℝ → ℂ) {k : ℂ}
    (hR : 1 + ∑ κ ∈ K, 2 * κ ≤ ‖k‖) :
    ‖resPart K ρ k‖ ≤ (∑ κ ∈ K, ‖2 * I * κ * ρ κ‖ * 4) / (1 + ‖k‖ ^ 2) := by
  rw [resPart, Finset.sum_div]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun κ hκ => ?_)
  have h1 : 1 + 2 * κ ≤ ‖k‖ := by
    refine le_trans ?_ hR
    gcongr
    exact Finset.single_le_sum (f := fun κ => 2 * κ) (fun i hi => by linarith [hK i hi]) hκ
  have h2 : (1 + ‖k‖ ^ 2) / 4 ≤ ‖k ^ 2 + (κ : ℂ) ^ 2‖ := by
    have h3 := norm_sub_le_norm_add (k ^ 2) ((κ : ℂ) ^ 2)
    rw [norm_pow, norm_pow, norm_real, Real.norm_eq_abs, sq_abs] at h3
    nlinarith [hK κ hκ]
  rw [norm_mul, norm_inv, mul_div_assoc]
  gcongr
  rw [inv_le_comm₀ (lt_of_lt_of_le (by positivity) h2) (by positivity), inv_div]
  exact h2

/-- The residue theorem for a quotient `N/w` that is `O(1/|k|²)` in the closed upper half-plane.
The zeros of `w` there are simple and lie on the imaginary axis; at `0` the singularity is
removable. -/
theorem integral_quotient {N w : ℂ → ℂ} (hN : Differentiable ℂ N) (hw : Differentiable ℂ w)
    {K : Finset ℝ} (hK : ∀ κ ∈ K, 0 < κ)
    (hw0 : ∀ k : ℂ, 0 ≤ k.im → k ≠ 0 → (∀ κ ∈ K, k ≠ κ * I) → w k ≠ 0)
    (hz : ∀ κ ∈ K, w (κ * I) = 0 ∧ deriv w (κ * I) ≠ 0)
    (h0 : Tendsto (fun z => z * (N z / w z)) (𝓝[≠] 0) (𝓝 0))
    {R C : ℝ} (hb : ∀ k : ℂ, 0 ≤ k.im → R ≤ ‖k‖ → ‖N k / w k‖ ≤ C / (1 + ‖k‖ ^ 2)) :
    Integrable (fun u : ℝ => N u / w u) ∧
      ∫ u : ℝ, N u / w u = ∑ κ ∈ K, 2 * Real.pi * I * (N (κ * I) / deriv w (κ * I)) := by
  classical
  set ρ : ℝ → ℂ := fun κ => N (κ * I) / deriv w (κ * I)
  set F : ℂ → ℂ := fun k => N k / w k - resPart K ρ k
  set U : Set ℂ := interior {k | k ∈ poles K ∨ (w k ≠ 0 ∧ ∀ κ ∈ K, k ^ 2 + (κ : ℂ) ^ 2 ≠ 0)}
  obtain ⟨G, hG, hGF⟩ := exists_removable (F := F) (U := U) isOpen_interior (poles K) (fun k hk hkZ => by
    have h1 := (mem_ofPred.1 (interior_subset hk)).resolve_left hkZ
    refine ((hN k).div (hw k) h1.1).sub (DifferentiableAt.fun_sum fun κ hκ => ?_)
    exact (((differentiableAt_id.pow 2).add_const _).inv (h1.2 κ hκ)).const_mul _) (tendsto_sub_resPart hK h0 (tendsto_simple_pole hN hw hz))
  have hGd : DifferentiableOn ℂ G {k | 0 ≤ k.im} := hG.mono fun k hk => mem_interior_regular hw hK hw0 k hk
  obtain ⟨R', C', hR'⟩ : ∃ R' C' : ℝ, ∀ k : ℂ, 0 ≤ k.im → R' ≤ ‖k‖ →
      ‖F k‖ ≤ C' / (1 + ‖k‖ ^ 2) := by
    refine ⟨max R (1 + ∑ κ ∈ K, 2 * κ), C + ∑ κ ∈ K, ‖2 * I * κ * ρ κ‖ * 4, fun k hk hR => ?_⟩
    rw [add_div]
    exact (norm_sub_le _ _).trans (add_le_add (hb k hk ((le_max_left _ _).trans hR))
      (norm_resPart_le hK ρ ((le_max_right _ _).trans hR)))
  have hGF' : ∀ k : ℂ, max R' (1 + ∑ κ ∈ K, 2 * κ) ≤ ‖k‖ → G k = F k := by
    intro k hk
    refine hGF k fun h => ?_
    have h0 : 0 ≤ ∑ κ ∈ K, 2 * κ := Finset.sum_nonneg fun i hi => by linarith [hK i hi]
    have hk' := (le_max_right _ _).trans hk
    rcases mem_poles.1 h with rfl | ⟨κ, hκ, rfl⟩
    · rw [norm_zero] at hk'; linarith
    · have := Finset.single_le_sum (f := fun κ => 2 * κ) (fun i hi => by linarith [hK i hi]) hκ
      have h3 := hK κ hκ
      rw [norm_mul, norm_I, mul_one, norm_real, Real.norm_of_nonneg h3.le] at hk'
      linarith
  set R₁ := max R' (1 + ∑ κ ∈ K, 2 * κ)
  have hcomp : IsCompact (Metric.closedBall (0 : ℂ) R₁ ∩ {k | 0 ≤ k.im}) :=
    (isCompact_closedBall _ _).inter_right (isClosed_le continuous_const Complex.continuous_im)
  obtain ⟨M, hM⟩ := hcomp.exists_bound_of_continuousOn (hGd.continuousOn.mono fun k hk => hk.2)
  have hGb : ∀ k : ℂ, 0 ≤ k.im →
      ‖G k‖ ≤ max C' (M * (1 + R₁ ^ 2)) / (1 + k.re ^ 2 + (k.im - 0) ^ 2) := by
    intro k hk
    have e : 1 + k.re ^ 2 + (k.im - 0) ^ 2 = 1 + ‖k‖ ^ 2 := by
      rw [← normSq_eq_norm_sq, normSq_apply]; ring
    rw [e]
    rcases le_total R₁ ‖k‖ with h | h
    · rw [hGF' k h]
      exact (hR' k hk ((le_max_left _ _).trans h)).trans (by gcongr; exact le_max_left _ _)
    · have h1 := hM k ⟨by simpa using h, hk⟩
      have h3 := (norm_nonneg _).trans h1
      rw [le_div_iff₀ (by positivity)]
      calc _ ≤ M * (1 + R₁ ^ 2) := by gcongr
        _ ≤ _ := le_max_right _ _
  have hint := integral_line_eq_zero (Y := 0) hGd.continuousOn
    (hGd.mono fun k hk => (mem_ofPred.1 hk).le) hGb
  have hGi : Integrable fun u => G (ln 0 u) :=
    integrable_line (C := max C' (M * (1 + R₁ ^ 2))) (hGd.continuousOn.comp_continuous (continuous_ln 0) fun u => by simp)
      fun u => (hGb _ (by simp)).trans (by simp)
  have hae : (fun u => G (ln 0 u)) =ᵐ[volume] fun u : ℝ => F u := by
    have : ∀ᵐ u : ℝ, u ≠ 0 := by simp [ae_iff, measure_singleton]
    filter_upwards [this] with u hu
    rw [ln_zero]
    refine hGF _ fun h => ?_
    rcases mem_poles.1 h with h | ⟨κ, hκ, h⟩
    · exact hu (by exact_mod_cast h)
    · have := congrArg im h; simp at this; exact (hK κ hκ).ne' this
  rw [integral_congr_ae hae] at hint
  have hFi : Integrable fun u : ℝ => F u := hGi.congr hae
  have hsi : ∀ κ ∈ K, Integrable fun u : ℝ => 2 * I * κ * ρ κ * ((u : ℂ) ^ 2 + κ ^ 2)⁻¹ :=
    fun κ hκ => (integral_inv_sq_add_sq (hK κ hκ)).1.const_mul _
  have hS := integrable_finsetSum K hsi
  have hsum : (fun u : ℝ => N u / w u) = fun u : ℝ =>
      F u + ∑ κ ∈ K, 2 * I * κ * ρ κ * ((u : ℂ) ^ 2 + κ ^ 2)⁻¹ := by
    ext u; simp [F, resPart]
  rw [hsum]
  refine ⟨hFi.add hS, ?_⟩
  rw [integral_add hFi hS, hint, zero_add, integral_finsetSum K hsi]
  refine Finset.sum_congr rfl fun κ hκ => ?_
  rw [integral_const_mul, (integral_inv_sq_add_sq (hK κ hκ)).2]
  have : (κ : ℂ) ≠ 0 := by exact_mod_cast (hK κ hκ).ne'
  field_simp
  simp only [ρ]; ring_nf

end RapidDecay
