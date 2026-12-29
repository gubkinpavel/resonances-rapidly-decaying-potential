module

public import Mathlib.Analysis.Complex.TaylorSeries
public import Mathlib.Analysis.Complex.Liouville
public import Mathlib.Analysis.Complex.LocallyUniformLimit
public import Mathlib.Analysis.Normed.Group.Tannery
public import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Montel's theorem for functions on growing discs
-/

@[expose] public section

noncomputable section

open Filter Topology Metric Set

namespace RapidDecay

/-- Functions that are analytic on discs exhausting the plane and locally bounded have a
subsequence that converges to an entire function. -/
theorem montel_entire (Zn : ℕ → ℂ → ℂ)
    (h : ∀ m : ℕ, ∃ B : ℝ, ∀ᶠ n in atTop, DifferentiableOn ℂ (Zn n) (ball 0 (m + 1)) ∧
      ∀ z : ℂ, ‖z‖ ≤ m → ‖Zn n z‖ ≤ B) :
    ∃ (φ : ℕ → ℕ) (Z : ℂ → ℂ), StrictMono φ ∧ Differentiable ℂ Z ∧
      ∀ z, Tendsto (fun n => Zn (φ n) z) atTop (𝓝 (Z z)) := by
  choose B hB using h
  set c : ℕ → ℕ → ℂ := fun n k => (k.factorial : ℂ)⁻¹ * iteratedDeriv k (Zn n) 0
  -- Cauchy's estimate
  have hc : ∀ m : ℕ, 0 < m → ∀ᶠ n in atTop, ∀ k, ‖c n k‖ ≤ B m / m ^ k := fun m hm => by
    have hm' : (0 : ℝ) < m := by exact_mod_cast hm
    filter_upwards [hB m] with n ⟨h1, h2⟩ k
    have h3 := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le k hm'
      ((h1.mono (closedBall_subset_ball (by linarith))).diffContOnCl_ball subset_rfl)
      fun z hz => h2 z (by simpa using (mem_sphere_iff_norm.1 hz).le)
    have hf : (0 : ℝ) < k.factorial := by exact_mod_cast k.factorial_pos
    rw [norm_mul, norm_inv, RCLike.norm_natCast, inv_mul_le_iff₀ hf]
    refine h3.trans (le_of_eq (by ring))
  -- the series
  have hs : ∀ m : ℕ, ∀ᶠ n in atTop, ∀ z : ℂ, ‖z‖ ≤ m → HasSum (fun k => c n k * z ^ k) (Zn n z) :=
    fun m => by
      filter_upwards [hB m] with n ⟨h1, _⟩ z hz
      have := Complex.hasSum_taylorSeries_on_ball h1 (z := z)
        (by rw [mem_ball_zero_iff]; linarith)
      refine this.congr_fun fun k => ?_
      simp only [c, smul_eq_mul, sub_zero]; ring
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hc 1 one_pos)
  obtain ⟨a, -, φ, hφ, ha⟩ := (isCompact_univ_pi fun k : ℕ => isCompact_closedBall (0 : ℂ) (B 1)).tendsto_subseq
    (x := fun n k => c (N + n) k) fun n => by
      refine mem_univ_pi.2 fun k => mem_closedBall_zero_iff.2 ?_
      simpa using hN (N + n) (Nat.le_add_right _ _) k
  rw [tendsto_pi_nhds] at ha
  set ψ : ℕ → ℕ := fun n => N + φ n
  have hψ : StrictMono ψ := fun x y hxy => Nat.add_lt_add_left (hφ hxy) N
  have ha' : ∀ k, Tendsto (fun n => c (ψ n) k) atTop (𝓝 (a k)) := ha
  have hab : ∀ m : ℕ, 0 < m → ∀ k, ‖a k‖ ≤ B m / m ^ k := fun m hm k =>
    le_of_tendsto (ha' k).norm ((hψ.tendsto_atTop.eventually (hc m hm)).mono fun n h => h k)
  have term : ∀ {m : ℕ} {x z : ℂ} {k : ℕ}, 0 < m → ‖x‖ ≤ B m / m ^ k → ‖z‖ ≤ m / 2 →
      ‖x * z ^ k‖ ≤ B m * (1 / 2) ^ k := fun {m x z k} hm hx hz => by
    have hm' : (0 : ℝ) < m := by exact_mod_cast hm
    have hB0 : 0 ≤ B m / m ^ k := (norm_nonneg _).trans hx
    rw [norm_mul, norm_pow]
    calc _ ≤ B m / m ^ k * (m / 2) ^ k := by gcongr
      _ = _ := by rw [div_pow, div_pow, one_pow]; field_simp
  have sumg : ∀ m, Summable fun k : ℕ => B m * (1 / 2 : ℝ) ^ k := fun m =>
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
  have big : ∀ z : ℂ, ∃ m : ℕ, 0 < m ∧ ‖z‖ < m / 2 := fun z => by
    obtain ⟨m, hm⟩ := exists_nat_gt (2 * ‖z‖ + 1)
    refine ⟨m, ?_, by linarith⟩
    have : (0 : ℝ) < m := by linarith [norm_nonneg z]
    exact_mod_cast this
  refine ⟨ψ, fun z => ∑' k, a k * z ^ k, hψ, fun z => ?_, fun z => ?_⟩
  · obtain ⟨m, hm, hz⟩ := big z
    have := Complex.differentiableOn_tsum_of_summable_norm (F := fun k z => a k * z ^ k) (sumg m)
      (fun k => (by fun_prop : Differentiable ℂ fun z : ℂ => a k * z ^ k).differentiableOn)
      (isOpen_ball (x := (0 : ℂ)) (ε := (m : ℝ) / 2)) fun k w hw =>
        term hm (hab m hm k) (mem_ball_zero_iff.1 hw).le
    exact this.differentiableAt (isOpen_ball.mem_nhds (mem_ball_zero_iff.2 hz))
  · obtain ⟨m, hm, hz⟩ := big z
    have hzm : ‖z‖ ≤ m := by linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
    have h1 := tendsto_tsum_of_dominated_convergence (𝓕 := atTop)
      (f := fun n k => c (ψ n) k * z ^ k) (g := fun k => a k * z ^ k) (sumg m)
      (fun k => (ha' k).mul_const _)
      ((hψ.tendsto_atTop.eventually (hc m hm)).mono fun n h k => term hm (h k) hz.le)
    refine h1.congr' ?_
    filter_upwards [hψ.tendsto_atTop.eventually (hs m)] with n h
    exact (h z hzm).tsum_eq

end RapidDecay
