module

public import RapidDecay.Approx
public import RapidDecay.WeakLimit
public import RapidDecay.UniformDecay
public import RapidDecay.Inverse

/-!
# The inverse problem with square integrable data

Every numerator `b` whose norms on the horizontal lines are `O(exp(C(1+|y|)^ρ))` and that
satisfies the sign conditions at the points of `K` comes from a potential of the class `𝒲_δ` whose
eigenvalues are given by `K`.
-/

@[expose] public section

noncomputable section

open scoped ComplexConjugate
open MeasureTheory Filter Topology Complex Set

namespace RapidDecay

theorem tendsto_zero_of_exp_bound {U : ℝ → ℝ} {S Y : ℝ} (hY : 0 < Y)
    (h : ∀ x, S * Real.exp (-2 * Y * x) ≤ 1 / 4 → |U x| ≤ 16 * Real.pi * (S * Real.exp (-2 * Y * x))) :
    Tendsto U atTop (𝓝 0) := by
  have ht : Tendsto (fun x : ℝ => S * Real.exp (-2 * Y * x)) atTop (𝓝 0) := by
    have h2 : Tendsto (fun x : ℝ => -2 * Y * x) atTop atBot :=
      tendsto_id.const_mul_atTop_of_neg (by linarith)
    simpa using (Real.tendsto_exp_atBot.comp h2).const_mul S
  have h3 := ht.const_mul (16 * Real.pi)
  rw [mul_zero] at h3
  refine squeeze_zero_norm' ?_ h3
  filter_upwards [ht.eventually_le_const (by norm_num : (0 : ℝ) < 1 / 4)] with x hx using h x hx

theorem bounded_of_tendsto {U : ℝ → ℝ} (hU : Continuous U) (h1 : Tendsto U atTop (𝓝 0))
    (h2 : Tendsto U atBot (𝓝 0)) : ∃ B, ∀ x, |U x| ≤ B := by
  have h3 : Tendsto U (cocompact ℝ) (𝓝 0) := by
    rw [cocompact_eq_atBot_atTop]; exact h2.sup h1
  let f : C(ℝ, ℝ) := ⟨U, hU⟩
  let g : ZeroAtInftyContinuousMap ℝ ℝ := ⟨f, h3⟩
  exact ⟨‖g.toBCF‖, fun x => g.toBCF.norm_coe_le_norm x⟩

variable {b : ℂ → ℂ} {δ C : ℝ} {K : Finset ℝ}

/-- Potentials for numerators that decay in strips. -/
theorem exists_strip_potential (db : Differentiable ℂ b) (sb : ∀ k, b (-conj k) = conj (b k))
    (hb : StripDecay b) (hs : SignK b K) :
    ∃ (V : ℝ → ℝ) (g : ℂ → ℂ) (B : ℝ), EM V ∧ Continuous V ∧ Tendsto V atTop (𝓝 0) ∧
      Tendsto V atBot (𝓝 0) ∧ (∀ x, |V x| ≤ B) ∧ bJ (cpx V) = b ∧
      ScatData (wJ (cpx V)) (bJ (cpx V)) K ∧ OuterRep (wJ (cpx V)) K g := by
  obtain ⟨w, g, h, hR⟩ := exists_outerData db sb hb hs
  obtain ⟨V, hV, hVs, ew, eb, hr, hl⟩ := h.exists_potential hb
  have hT := one_le_topY K
  obtain ⟨S, hS⟩ := h.exists_lineBound hb (Y := topY K) (by linarith) fun κ hκ => lt_topY hκ
  obtain ⟨S', hS'⟩ := h.refl.exists_lineBound hb.refl (Y := topY K) (by linarith)
    fun κ hκ => lt_topY hκ
  have t1 : Tendsto V atTop (𝓝 0) :=
    tendsto_zero_of_exp_bound (by linarith) (hr _ _ le_rfl hS)
  have t2 : Tendsto V atBot (𝓝 0) := by
    have := (tendsto_zero_of_exp_bound (U := fun x => V (-x)) (by linarith)
      (hl _ _ le_rfl hS')).comp tendsto_neg_atBot_atTop
    refine this.congr fun x => by simp
  obtain ⟨B, hB⟩ := bounded_of_tendsto hV t1 t2
  refine ⟨V, g, B, hVs.em, hV, t1, t2, hB, eb, ?_, ?_⟩
  · rw [ew, eb]; exact h
  · rw [ew]; exact hR

/-- **The inverse problem for square integrable data.** -/
theorem inverse_L2 (hδ : 0 < δ) (hC : 0 ≤ C) (db : Differentiable ℂ b)
    (sb : ∀ k, b (-conj k) = conj (b k)) (hpos : ∀ κ ∈ K, 0 < κ) (hz : ∀ κ ∈ K, Ub b (κ * I) = 0)
    (hs : ∀ κ ∈ K, 0 < (b (κ * I)).re * ∏ κ' ∈ K.erase κ, (κ - κ'))
    (ho : (b 0).re * ∏ κ ∈ K, (-κ) ≤ 0) (hL : LineL2 b δ C) :
    ∃ V : ℝ → ℝ, DecayClass δ V ∧ bJ (cpx V) = b ∧
      ∀ k : ℂ, 0 < k.im → (wJ (cpx V) k = 0 ↔ ∃ κ ∈ K, k = κ * I) := by
  obtain ⟨bn, C', C1, hbn, ht⟩ := exists_approx hδ hC db sb hpos hz hs ho hL
  choose Vn gn Bn em cV t1 t2 bd eb hS hR using fun n =>
    exists_strip_potential (hbn n).1 (hbn n).2.1 (hbn n).2.2.1 (hbn n).2.2.2.1
  obtain ⟨c, A, hc, hU⟩ := uniform_decay hδ C1 K
  have hU' := fun n => hU (Vn n) (gn n) (Bn n) (em n) (cV n) (t2 n) (bd n) (hS n) (hR n)
    (by rw [eb n]; exact (hbn n).2.2.1) (by rw [eb n]; exact (hbn n).2.2.2.2)
  obtain ⟨φ, V, hφ, hV, hP⟩ := exists_weak_limit hδ hc (fun n => (cV n).aestronglyMeasurable)
    (fun n => (hU' n).1) fun n => (hU' n).2
  refine ⟨V, hV, funext fun k => ?_, fun k hk => ⟨fun h0 => ?_, ?_⟩⟩
  · refine tendsto_nhds_unique (hP.bJ_tendsto k) ?_
    simp only [eb]
    exact (ht k).comp hφ.tendsto_atTop
  · by_contra hne
    push Not at hne
    have hw := (hP.wJ_tendsto k).norm
    rw [h0, norm_zero] at hw
    have hn : numK K k ≠ 0 := Finset.prod_ne_zero_iff.2 fun κ hκ => sub_ne_zero.2 (hne κ hκ)
    have hd : denK K k ≠ 0 := denK_ne fun κ hκ => by linarith [hpos κ hκ]
    have hk0 : k ≠ 0 := fun h => by rw [h] at hk; simp at hk
    have hp : 0 < ‖numK K k / denK K k‖ * (2 * ‖k‖) := by
      have := norm_pos_iff.2 hk0
      have := norm_pos_iff.2 (div_ne_zero hn hd)
      positivity
    refine absurd (ge_of_tendsto' hw fun n => ?_) (not_le.2 hp)
    have h1 := outer_lower (hS (φ n)) (hR (φ n)) hk.le
    obtain ⟨δ', -, hδ', -, -, -, he⟩ := hR (φ n)
    rw [he k (by linarith), norm_mul]
    gcongr
  · rintro ⟨κ, hκ, rfl⟩
    refine tendsto_nhds_unique (hP.wJ_tendsto _) ?_
    simp only [((hS _).eig κ hκ).1]
    exact tendsto_const_nhds

end RapidDecay
