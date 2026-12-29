module

public import RapidDecay.LogSeries
public import RapidDecay.CountSum

/-!
# The derivatives of the logarithm of the canonical product

The termwise formula for the product over a multiset, and the sum of inverse powers in (1.16).
-/

@[expose] public section

noncomputable section

open scoped ComplexConjugate
open Filter Topology Complex Set Metric

namespace RapidDecay

variable {S : ℂ → ℕ} {q m : ℕ} {Q : Polynomial ℝ}

theorem GenSum.finite_two (h : GenSum 2 q S) (R : ℝ) : {z : ℂ | ‖z‖ < R ∧ S z ≠ 0}.Finite := by
  rcases le_or_gt R 0 with hR | hR
  · exact finite_empty.subset fun z hz => by linarith [hz.1, norm_nonneg z]
  have h1 := h.tendsto_cofinite_zero.eventually_lt_const
    (show (0 : ℝ) < (R ^ (2 * (q + 1)))⁻¹ by positivity)
  refine ((eventually_cofinite.1 h1).union (finite_singleton 0)).subset fun z hz => ?_
  rcases eq_or_ne z 0 with rfl | h0
  · exact Or.inr rfl
  refine Or.inl fun h2 => absurd h2 (not_lt.2 ?_)
  have h3 : (1 : ℝ) ≤ S z := by exact_mod_cast Nat.one_le_iff_ne_zero.2 hz.2
  have h4 : 0 < ‖z‖ := norm_pos_iff.2 h0
  calc (R ^ (2 * (q + 1)))⁻¹ ≤ 1 * (‖z‖ ^ (2 * (q + 1)))⁻¹ := by
        rw [one_mul]; gcongr; exact hz.1.le
    _ ≤ _ := by gcongr

theorem genFac_ne_of_prod {k : ℂ} (hk : genProd 2 q S k ≠ 0) (z : ℂ) : genFac 2 q S z k ≠ 0 :=
  fun h => hk (tprod_of_exists_eq_zero ⟨z, h⟩)

theorem logDeriv_genFac (z k : ℂ) : logDeriv (genFac 2 q S z) k = S z * psiFac q z k := by
  have h1 : DifferentiableAt ℂ (fun k => primE q ((k / z) ^ 2)) k :=
    (differentiable_primE q).comp (by fun_prop : Differentiable ℂ fun k : ℂ => (k / z) ^ 2) k
  exact logDeriv_fun_pow h1 (S z)

/-- A summable bound for the logarithmic derivatives near a point. -/
theorem GenSum.exists_bound (h : GenSum 2 q S) {x : ℂ} {r : ℝ} (hr : 0 < r)
    (hne : ∀ w ∈ ball x r, genProd 2 q S w ≠ 0) : ∃ u : ℂ → ℝ, Summable u ∧
      ∀ z, ∀ w ∈ ball x (r / 2), ‖logDeriv (genFac 2 q S z) w‖ ≤ u z := by
  classical
  set R := ‖x‖ + r + 1
  have hR : 1 ≤ R := by simp only [R]; linarith [norm_nonneg x]
  have hsub : closedBall x (r / 2) ⊆ ball x r := closedBall_subset_ball (by linarith)
  have h1 : ∀ z, ∃ M : ℝ, ∀ w ∈ closedBall x (r / 2), ‖logDeriv (genFac 2 q S z) w‖ ≤ M := fun z => by
    refine (isCompact_closedBall x (r / 2)).exists_bound_of_continuousOn ?_
    have hd := differentiable_genFac 2 q S z
    have hd' : Continuous (deriv (genFac 2 q S z)) := hd.contDiff.continuous_deriv le_rfl
    exact hd'.continuousOn.div hd.continuous.continuousOn fun w hw =>
      genFac_ne_of_prod (hne w (hsub hw)) z
  choose M hM using h1
  refine ⟨fun z => if ‖z‖ < 2 * R ∧ S z ≠ 0 then M z else
    4 * R ^ (2 * q + 1) * (S z * (‖z‖ ^ (2 * (q + 1)))⁻¹), ?_, fun z w hw => ?_⟩
  · refine (h.mul_left (4 * R ^ (2 * q + 1))).congr_cofinite ?_
    filter_upwards [(h.finite_two (2 * R)).compl_mem_cofinite] with z hz
    exact (ite_eq_right hz).symm
  · simp only
    split_ifs with hz
    · exact hM z w (ball_subset_closedBall hw)
    · rw [logDeriv_genFac, norm_mul, norm_natCast]
      by_cases h0 : S z = 0
      · simp [h0]
      · have h2 : 2 * R ≤ ‖z‖ := by by_contra hc; exact hz ⟨not_le.1 hc, h0⟩
        have h3 : ‖w‖ ≤ R := by
          have : ‖w - x‖ < r / 2 := by simpa [dist_eq_norm] using hw
          have := norm_le_norm_add_norm_sub' w x
          simp only [R]; linarith
        calc _ ≤ (S z : ℝ) * (4 * R ^ (2 * q + 1) * (‖z‖ ^ (2 * (q + 1)))⁻¹) := by
              gcongr; exact norm_psiFac_le q hR h3 h2
          _ = _ := by ring

/-- **Termwise differentiation.** -/
theorem GenSum.hasSum_deriv (h : GenSum 2 q S) (h0 : S 0 = 0) {x : ℂ} (hx : genProd 2 q S x ≠ 0)
    {n : ℕ} (hn : 2 * q ≤ n) (hn0 : 0 < n) :
    HasSum (fun z : ℂ => (S z : ℂ) * ((-1) ^ n * n.factorial *
      (((x - z) ^ (n + 1))⁻¹ + ((x + z) ^ (n + 1))⁻¹)))
      (iteratedDeriv n (logDeriv (genProd 2 q S)) x) := by
  obtain ⟨r, hr, hne⟩ := Metric.eventually_nhds_iff_ball.1
    (h.differentiable.continuous.continuousAt.eventually_ne hx)
  obtain ⟨u, hu, hb⟩ := h.exists_bound hr hne
  have hsub : ball x (r / 2) ⊆ ball x r := ball_subset_ball (by linarith)
  have hd : ∀ z, DifferentiableOn ℂ (logDeriv (genFac 2 q S z)) (ball x (r / 2)) := fun z w hw => by
    have hd := differentiable_genFac 2 q S z
    have hd' : Differentiable ℂ (deriv (genFac 2 q S z)) := hd.deriv
    exact ((hd' w).div (hd w) (genFac_ne_of_prod (hne w (hsub hw)) z)).differentiableWithinAt
  have h1 := hasSum_iteratedDeriv n hu isOpen_ball hd hb (mem_ball_self (by linarith))
  have h2 : (fun w => ∑' z, logDeriv (genFac 2 q S z) w) =ᶠ[𝓝 x] logDeriv (genProd 2 q S) := by
    filter_upwards [ball_mem_nhds x (by linarith : 0 < r / 2)] with w hw
    have hw' : w ∈ ball (0 : ℂ) (‖w‖ + 1) := by simp
    exact (logDeriv_tprod_eq_tsum isOpen_ball hw' (genFac_ne_of_prod (hne w (hsub hw)))
      (fun z => (differentiable_genFac 2 q S z).differentiableOn)
      (Summable.of_norm_bounded hu fun z => hb z w hw)
      (h.hasProdLocallyUniformlyOn _).multipliableLocallyUniformlyOn (hne w (hsub hw))).symm
  rw [h2.iteratedDeriv_eq n] at h1
  refine h1.congr_fun fun z => ?_
  by_cases hz : S z = 0
  · have : genFac 2 q S z = fun _ => 1 := funext fun k => genFac_eq_one hz k
    have h3 : logDeriv (genFac 2 q S z) = fun _ => (0 : ℂ) := by rw [this]; ext; simp
    rw [h3]; simp [hz]
  · have hz0 : z ≠ 0 := by rintro rfl; exact hz h0
    have h3 := genFac_ne_of_prod hx z
    have h4 : (x / z) ^ 2 ≠ 1 := fun h4 => by
      refine h3 ?_
      rw [genFac, h4, primE_eq_zero.2 rfl, zero_pow hz]
    have h5 : x ≠ z := by rintro rfl; exact h4 (by field_simp)
    have h6 : x ≠ -z := by rintro rfl; exact h4 (by field_simp)
    have h7 : logDeriv (genFac 2 q S z) = fun k => (S z : ℂ) * psiFac q z k :=
      funext fun k => logDeriv_genFac z k
    rw [h7, iteratedDeriv_const_mul_field, iteratedDeriv_psiFac hn hn0 hz0 h5 h6]

/-- For symmetric multisets the derivative at a real point is the real part of a power sum. -/
theorem GenSum.iteratedDeriv_real (h : GenSum 2 q S) (h0 : S 0 = 0) (hs : IsSymmetric S) {x : ℝ}
    (hx : genProd 2 q S x ≠ 0) {n : ℕ} (hn : 2 * q ≤ n) (hn0 : 0 < n)
    (hsum : Summable fun z : ℂ => (S z : ℂ) / ((x : ℂ) - z) ^ (n + 1)) :
    iteratedDeriv n (logDeriv (genProd 2 q S)) x = (((-1) ^ n * n.factorial * 2 *
      (∑' z : ℂ, (S z : ℂ) / ((x : ℂ) - z) ^ (n + 1)).re : ℝ) : ℂ) := by
  set P := ∑' z : ℂ, (S z : ℂ) / ((x : ℂ) - z) ^ (n + 1)
  have h2 : HasSum (fun z : ℂ => (S z : ℂ) / ((x : ℂ) + z) ^ (n + 1)) (conj P) := by
    have h3 := hsum.hasSum.map (starRingEnd ℂ) continuous_conj
    let φ : ℂ ≃ ℂ := ⟨fun z => -conj z, fun z => -conj z, fun z => by simp, fun z => by simp⟩
    have h4 := (φ.hasSum_iff (f := (starRingEnd ℂ) ∘ fun z : ℂ => (S z : ℂ) / ((x : ℂ) - z) ^ (n + 1))
      (a := conj P)).2 h3
    refine h4.congr_fun fun z => ?_
    change _ = conj ((S (-conj z) : ℂ) / ((x : ℂ) - -conj z) ^ (n + 1))
    rw [hs z]; simp
  have h5 := (hsum.hasSum.add h2).mul_left ((-1) ^ n * n.factorial : ℂ)
  have h6 := h.hasSum_deriv h0 hx hn hn0
  rw [h6.unique (h5.congr_fun fun z => by ring), add_conj]
  push_cast; ring

end RapidDecay
