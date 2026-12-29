module

public import RapidDecay.QFun
public import Mathlib.Analysis.Normed.Module.MultipliableUniformlyOn
public import Mathlib.Analysis.Complex.LocallyUniformLimit
public import Mathlib.Analysis.Meromorphic.NormalForm
public import Mathlib.Analysis.Calculus.LogDerivUniformlyOn

/-!
# Products of genus zero

For a family `l` of nonzero points with `∑ 1/|l i| < ∞` the product `∏ (1 - k / l i)` is an entire
function of zero exponential type with zeros at `l i`.
-/

@[expose] public section

noncomputable section

open Filter Topology Complex Set

namespace RapidDecay

/-- The quotient of entire functions with the same zeros. -/
theorem exists_quotient {f h : ℂ → ℂ} (hf : Differentiable ℂ f) (hh : Differentiable ℂ h)
    (h0 : ∀ z, analyticOrderAt h z ≠ ⊤) (he : ∀ z, analyticOrderAt f z = analyticOrderAt h z) :
    ∃ g : ℂ → ℂ, Differentiable ℂ g ∧ (∀ k, g k ≠ 0) ∧ ∀ k, f k = h k * g k := by
  have mf : ∀ z, MeromorphicAt f z := fun z => (hf.analyticAt z).meromorphicAt
  have mh : ∀ z, MeromorphicAt h z := fun z => (hh.analyticAt z).meromorphicAt
  have mq : MeromorphicOn (f / h) univ := fun z _ => (mf z).div (mh z)
  set g := toMeromorphicNFOn (f / h) univ
  have hnf : ∀ z, MeromorphicNFAt g z := fun z => meromorphicNFOn_toMeromorphicNFOn _ _ (mem_univ z)
  have heq : ∀ z, g =ᶠ[𝓝[≠] z] f / h := fun z => mq.toMeromorphicNFOn_eq_self_on_nhdsNE (mem_univ z)
  have hord : ∀ z, meromorphicOrderAt g z = 0 := fun z => by
    rw [meromorphicOrderAt_congr (heq z), meromorphicOrderAt_div (mf z) (mh z),
      (hf.analyticAt z).meromorphicOrderAt_eq, (hh.analyticAt z).meromorphicOrderAt_eq, he]
    obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.1 (h0 z)
    rw [← hn, ENat.map_natCast]
    norm_cast; simp
  have ga : ∀ z, AnalyticAt ℂ g z := fun z =>
    (hnf z).meromorphicOrderAt_nonneg_iff_analyticAt.1 (hord z).ge
  have dg : Differentiable ℂ g := fun z => (ga z).differentiableAt
  refine ⟨g, dg, fun k => (hnf k).meromorphicOrderAt_eq_zero_iff.1 (hord k), fun k => ?_⟩
  have h1 : ∀ᶠ z in 𝓝[≠] k, h z ≠ 0 := by
    rcases (hh.analyticAt k).eventually_eq_zero_or_eventually_ne_zero with h2 | h2
    · exact absurd (analyticOrderAt_eq_top.2 h2) (h0 k)
    · exact h2
  have h2 : f =ᶠ[𝓝[≠] k] fun z => h z * g z := by
    filter_upwards [h1, heq k] with z z1 z2
    rw [z2, Pi.div_apply]; field_simp
  have t1 := hf.continuous.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (a := k) (s := {k}ᶜ))
  have t2 := (hh.continuous.mul dg.continuous).continuousAt.tendsto.mono_left
    (nhdsWithin_le_nhds (a := k) (s := {k}ᶜ))
  exact tendsto_nhds_unique t1 (t2.congr' h2.symm)

variable {ι : Type*} {l : ι → ℂ}

/-- The product of genus zero. -/
def canProd (l : ι → ℂ) (k : ℂ) : ℂ := ∏' i, (1 + -(k / l i))

theorem summable_div (hs : Summable fun i => ‖l i‖⁻¹) (k : ℂ) :
    Summable fun i => ‖-(k / l i)‖ := by
  simpa [div_eq_mul_inv] using hs.mul_left ‖k‖

theorem differentiable_canProd (hs : Summable fun i => ‖l i‖⁻¹) :
    Differentiable ℂ (canProd l) := by
  intro z
  have h1 := Summable.hasProdLocallyUniformlyOn_one_add (R := ℂ)
    (f := fun (i : ι) (k : ℂ) => -(k / l i)) (K := Metric.ball 0 (‖z‖ + 1)) Metric.isOpen_ball
    (hs.mul_left (‖z‖ + 1)) (Eventually.of_forall fun i k hk => by
      rw [mem_ball_zero_iff] at hk
      rw [norm_neg, norm_div, div_eq_mul_inv]
      gcongr) fun i => by fun_prop
  have h2 : DifferentiableOn ℂ (canProd l) (Metric.ball 0 (‖z‖ + 1)) :=
    h1.differentiableOn (Eventually.of_forall fun s => by
      simpa [Finset.prod_fn] using DifferentiableOn.finsetProd (fun _ _ => by fun_prop))
      Metric.isOpen_ball
  exact h2.differentiableAt (Metric.isOpen_ball.mem_nhds (by simp))

theorem canProd_split (hs : Summable fun i => ‖l i‖⁻¹) (F : Finset ι) (k : ℂ) :
    canProd l k = (∏ i ∈ F, (1 + -(k / l i))) * canProd (fun i : ((F : Set ι)ᶜ : Set ι) => l i) k := by
  have h1 : Multipliable ((fun i => 1 + -(k / l i)) ∘ fun i : (F : Set ι) => i.val) :=
    (multipliable_one_add_of_summable ((summable_div hs k).comp_injective Subtype.val_injective))
  have h2 : Multipliable ((fun i => 1 + -(k / l i)) ∘ fun i : ((F : Set ι)ᶜ : Set ι) => i.val) :=
    (multipliable_one_add_of_summable ((summable_div hs k).comp_injective Subtype.val_injective))
  have h3 := Multipliable.tprod_mul_tprod_compl h1 h2
  rw [← Finset.tprod_subtype' F fun i => 1 + -(k / l i)]
  exact h3.symm

theorem canProd_ne_zero (hs : Summable fun i => ‖l i‖⁻¹) (h0 : ∀ i, l i ≠ 0) {k : ℂ}
    (hk : ∀ i, l i ≠ k) : canProd l k ≠ 0 :=
  tprod_one_add_ne_zero_of_summable (fun i h => hk i (by
    have := h0 i; field_simp at h; linear_combination h)) (summable_div hs k)

/-- The finitely many factors that vanish at a point. -/
theorem canProd_order (hs : Summable fun i => ‖l i‖⁻¹) (h0 : ∀ i, l i ≠ 0) (z : ℂ)
    (F : Finset ι) (hF : ∀ i, i ∈ F ↔ l i = z) :
    analyticOrderAt (canProd l) z = F.card := by
  set r := canProd fun i : ((F : Set ι)ᶜ : Set ι) => l i
  have hs' : Summable fun i : ((F : Set ι)ᶜ : Set ι) => ‖l i‖⁻¹ := hs.comp_injective Subtype.val_injective
  have dr : Differentiable ℂ r := differentiable_canProd hs'
  have hr : r z ≠ 0 := canProd_ne_zero hs' (fun i => h0 i) fun i h => i.2 (Finset.mem_coe.2 ((hF i).2 h))
  refine ((differentiable_canProd hs).analyticAt z).analyticOrderAt_eq_natCast.2
    ⟨fun k => (∏ i ∈ F, -(l i)⁻¹) * r k, by have := dr.analyticAt z; fun_prop, ?_,
      Eventually.of_forall fun k => ?_⟩
  · refine mul_ne_zero (Finset.prod_ne_zero_iff.2 fun i _ => ?_) hr
    simpa using h0 i
  · rw [canProd_split hs F k, smul_eq_mul, ← mul_assoc, ← Finset.prod_const, ← Finset.prod_mul_distrib]
    congr 1
    refine Finset.prod_congr rfl fun i hi => ?_
    have h1 := (hF i).1 hi
    have := h0 i
    rw [← h1]; field_simp; ring

theorem norm_canProd_le (hs : Summable fun i => ‖l i‖⁻¹) (k : ℂ) :
    ‖canProd l k‖ ≤ Real.exp (‖k‖ * ∑' i, ‖l i‖⁻¹) := by
  have h1 : Multipliable fun i => 1 + -(k / l i) := multipliable_one_add_of_summable (summable_div hs k)
  refine le_of_tendsto (h1.hasProd.norm) (Eventually.of_forall fun s => ?_)
  calc _ ≤ ∏ i ∈ s, Real.exp (‖k‖ * ‖l i‖⁻¹) := by
        refine Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun i _ => ?_
        refine (norm_add_le _ _).trans ?_
        rw [norm_one, norm_neg, norm_div, ← div_eq_mul_inv, add_comm]
        exact Real.add_one_le_exp _
    _ = Real.exp (‖k‖ * ∑ i ∈ s, ‖l i‖⁻¹) := by rw [← Real.exp_sum, Finset.mul_sum]
    _ ≤ _ := by
        gcongr
        exact hs.sum_le_tsum s fun _ _ => by positivity

/-- The product has zero exponential type. -/
theorem canProd_zero_type (hs : Summable fun i => ‖l i‖⁻¹) {η : ℝ} (hη : 0 < η) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ k, ‖canProd l k‖ ≤ C * Real.exp (η * ‖k‖) := by
  classical
  obtain ⟨F, hF⟩ := ((tendsto_order.1 (tendsto_tsum_compl_atTop_zero fun i => ‖l i‖⁻¹)).2 (η / 2)
    (by positivity)).exists
  -- one linear factor
  have h1 : ∀ s : Finset ι, ∀ δ : ℝ, 0 < δ → ∃ C : ℝ, 0 ≤ C ∧ ∀ k : ℂ,
      ‖∏ i ∈ s, (1 + -(k / l i))‖ ≤ C * Real.exp (δ * ‖k‖) := by
    intro s
    induction s using Finset.induction_on with
    | empty => exact fun δ hδ => ⟨1, zero_le_one, fun k => by
        simpa using Real.one_le_exp (by positivity : 0 ≤ δ * ‖k‖)⟩
    | insert i s hi ih =>
      intro δ hδ
      obtain ⟨C, hC, h⟩ := ih (δ / 2) (by positivity)
      refine ⟨(1 + 2 / δ * ‖l i‖⁻¹) * C, by positivity, fun k => ?_⟩
      rw [Finset.prod_insert hi, norm_mul]
      have h2 : ‖1 + -(k / l i)‖ ≤ (1 + 2 / δ * ‖l i‖⁻¹) * Real.exp (δ / 2 * ‖k‖) := by
        have h3 : ‖k‖ ≤ 2 / δ * Real.exp (δ / 2 * ‖k‖) := by
          have := Real.add_one_le_exp (δ / 2 * ‖k‖)
          calc ‖k‖ = 2 / δ * (δ / 2 * ‖k‖) := by field_simp
            _ ≤ _ := by gcongr; linarith
        have h4 : 1 ≤ Real.exp (δ / 2 * ‖k‖) := Real.one_le_exp (by positivity)
        calc _ ≤ 1 + ‖k‖ * ‖l i‖⁻¹ := by
              refine (norm_add_le _ _).trans ?_
              rw [norm_one, norm_neg, norm_div, ← div_eq_mul_inv]
          _ ≤ Real.exp (δ / 2 * ‖k‖) + 2 / δ * Real.exp (δ / 2 * ‖k‖) * ‖l i‖⁻¹ := by gcongr
          _ = _ := by ring
      calc _ ≤ ((1 + 2 / δ * ‖l i‖⁻¹) * Real.exp (δ / 2 * ‖k‖)) *
            (C * Real.exp (δ / 2 * ‖k‖)) := by gcongr; exact h k
        _ = (1 + 2 / δ * ‖l i‖⁻¹) * C * (Real.exp (δ / 2 * ‖k‖) * Real.exp (δ / 2 * ‖k‖)) := by ring
        _ = _ := by rw [← Real.exp_add]; ring_nf
  obtain ⟨C, hC, h2⟩ := h1 F (η / 2) (by positivity)
  refine ⟨C, hC, fun k => ?_⟩
  have h3 := norm_canProd_le (l := fun i : ((F : Set ι)ᶜ : Set ι) => l i) (hs.comp_injective Subtype.val_injective) k
  rw [canProd_split hs F k, norm_mul]
  calc _ ≤ C * Real.exp (η / 2 * ‖k‖) * Real.exp (‖k‖ * (η / 2)) := by
        gcongr
        · exact h2 k
        · refine h3.trans ?_
          gcongr
          exact hF.le
    _ = _ := by rw [mul_assoc, ← Real.exp_add]; ring_nf

/-- The logarithmic derivative tends to zero along the imaginary axis. -/
theorem logDeriv_canProd_tendsto (hs : Summable fun i => ‖l i‖⁻¹) (h0 : ∀ i, l i ≠ 0) {Y : ℝ}
    (hl : ∀ i, 0 < (l i).im → ‖l i‖ ≤ Y) :
    Tendsto (fun y : ℝ => logDeriv (canProd l) (y * I)) atTop (𝓝 0) := by
  have hd : ∀ (y : ℝ), 2 * |Y| + 1 ≤ y → ∀ i, ‖l i‖ ≤ 2 * ‖(y : ℂ) * I - l i‖ ∧
      y ≤ 2 * ‖(y : ℂ) * I - l i‖ := by
    intro y hy i
    have hy0 : 0 < y := by linarith [abs_nonneg Y]
    have hn : ‖(y : ℂ) * I‖ = y := by simp [hy0.le]
    rcases le_or_gt (l i).im 0 with h | h
    · have h1 : y ^ 2 + ‖l i‖ ^ 2 ≤ ‖(y : ℂ) * I - l i‖ ^ 2 := by
        rw [← normSq_eq_norm_sq, ← normSq_eq_norm_sq, normSq_apply, normSq_apply]
        simp; nlinarith
      have h2 := norm_nonneg ((y : ℂ) * I - l i)
      have h3 := norm_nonneg (l i)
      constructor
      · exact (le_of_sq_le_sq (by nlinarith) h2).trans (by linarith : ‖(y : ℂ) * I - l i‖ ≤ _)
      · exact (le_of_sq_le_sq (by nlinarith) h2).trans (by linarith : ‖(y : ℂ) * I - l i‖ ≤ _)
    · have h1 := hl i h
      have h2 := norm_sub_norm_le ((y : ℂ) * I) (l i)
      rw [hn] at h2
      constructor <;> linarith [le_abs_self Y]
  have h1 : ∀ᶠ y : ℝ in atTop, logDeriv (canProd l) (y * I) = ∑' i, ((y : ℂ) * I - l i)⁻¹ := by
    filter_upwards [eventually_ge_atTop (2 * |Y| + 1)] with y hy
    have hy0 : 0 < y := by linarith [abs_nonneg Y]
    have hne : ∀ i, (y : ℂ) * I - l i ≠ 0 := fun i h => by
      have := (hd y hy i).2; rw [h, norm_zero] at this; linarith
    have hs1 : ∀ i, 1 + -((y : ℂ) * I / l i) ≠ 0 := fun i h => by
      have := h0 i; field_simp at h; exact hne i (by linear_combination -h)
    have hlu := Summable.hasProdLocallyUniformlyOn_one_add (R := ℂ)
      (f := fun (i : ι) (k : ℂ) => -(k / l i)) (K := Metric.ball 0 (y + 1)) Metric.isOpen_ball
      (hs.mul_left (y + 1)) (Eventually.of_forall fun i k hk => by
        rw [mem_ball_zero_iff] at hk
        rw [norm_neg, norm_div, div_eq_mul_inv]
        gcongr) fun i => by fun_prop
    have e : ∀ i, logDeriv (fun k => 1 + -(k / l i)) (y * I) = ((y : ℂ) * I - l i)⁻¹ := fun i => by
      have e1 : deriv (fun k => 1 + -(k / l i)) ((y : ℂ) * I) = -(l i)⁻¹ := by
        simp [div_eq_mul_inv]
      rw [logDeriv_apply, e1]
      have := h0 i; have := hne i; have := hs1 i
      rw [div_eq_iff (hs1 i)]
      field_simp; ring
    have := logDeriv_tprod_eq_tsum (s := Metric.ball (0 : ℂ) (y + 1)) (x := y * I)
      (f := fun (i : ι) (k : ℂ) => 1 + -(k / l i)) Metric.isOpen_ball
      (by simp [abs_of_pos hy0]) hs1 (fun i => by fun_prop) (by
        simp only [e]
        refine Summable.of_norm_bounded (hs.mul_left 2) fun i => ?_
        have hli := norm_pos_iff.2 (h0 i)
        rw [norm_inv, ← div_eq_mul_inv, inv_le_comm₀ (norm_pos_iff.2 (hne i)) (by positivity)]
        rw [inv_div]; linarith [(hd y hy i).1])
      hlu.multipliableLocallyUniformlyOn (canProd_ne_zero hs h0 fun i h => hne i (by rw [h]; ring))
    rw [← tsum_congr e]; exact this
  refine Tendsto.congr' (EventuallyEq.symm h1) ?_
  have h2 := tendsto_tsum_of_dominated_convergence (𝓕 := (atTop : Filter ℝ))
    (f := fun (y : ℝ) i => ((y : ℂ) * I - l i)⁻¹) (g := fun _ => 0) (hs.mul_left 2) (fun i => ?_) ?_
  · simpa using h2
  · refine squeeze_zero_norm' (a := fun y : ℝ => 2 * y⁻¹) ?_
      (by simpa using (tendsto_inv_atTop_zero (𝕜 := ℝ)).const_mul 2)
    filter_upwards [eventually_ge_atTop (2 * |Y| + 1)] with y hy
    have hy0 : 0 < y := by linarith [abs_nonneg Y]
    have h3 := (hd y hy i).2
    rw [norm_inv, ← div_eq_mul_inv, inv_le_comm₀ (by linarith) (by positivity), inv_div]
    linarith
  · filter_upwards [eventually_ge_atTop (2 * |Y| + 1)] with y hy i
    have hy0 : 0 < y := by linarith [abs_nonneg Y]
    have hli := norm_pos_iff.2 (h0 i)
    obtain ⟨h3, h4⟩ := hd y hy i
    rw [norm_inv, ← div_eq_mul_inv, inv_le_comm₀ (by linarith) (by positivity), inv_div]
    linarith

end RapidDecay
