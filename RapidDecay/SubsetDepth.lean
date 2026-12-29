module

public import RapidDecay.SubsetCompact
public import RapidDecay.RectCount

/-!
# The depth of the resonances

At a zero of `w` the bound of `w(k) - 2ik` gives `log (1 + |k|) ≤ C (1 + |Im k|)^σ`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Complex Set Topology Metric
open scoped ComplexConjugate ENNReal

namespace RapidDecay

variable {S : ℂ → ℕ} {V : ℝ → ℝ} {a σ C δ : ℝ}

/-- Growth of the Jost function in terms of the exponential moments. -/
theorem wJ_bound_of_moment (hem : EM V) (hσ : 1 ≤ σ) (hC : 0 ≤ C)
    (hM : ∀ v : ℝ, 0 ≤ v → ∫ t, |V t| * Real.exp (v * |t|) ≤ Real.exp (C * (1 + v) ^ σ)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ k : ℂ,
      ‖wJ (cpx V) k - 2 * I * k‖ ≤ Real.exp (C * (1 + max 0 (-k.im)) ^ σ) := by
  set A := 10 * cst (cpx V) ^ 3
  have hA : 0 ≤ A := by have := (cst_bounds (cpx V)).1; positivity
  refine extend_bound (g := fun k => (1 + max 0 (-k.im)) ^ σ)
    ((differentiable_wJ hem.ofReal).continuous.sub (by fun_prop))
    (C := 4 * A + 2 * (C * 2 ^ σ)) (by positivity)
    (fun k => Real.one_le_rpow (by linarith [le_max_left 0 (-k.im)]) (by linarith)) fun k hk => ?_
  set X := (1 + max 0 (-k.im)) ^ σ
  have hX : 1 ≤ X := Real.one_le_rpow (by linarith [le_max_left 0 (-k.im)]) (by linarith)
  have hs : (1 + sig k) ^ σ ≤ 2 ^ σ * X := by
    rw [← Real.mul_rpow (by norm_num) (by positivity)]
    have h1 := sig_nonneg k
    gcongr
    unfold sig
    rcases le_total 0 (-k.im) with h2 | h2
    · rw [max_eq_right h2, max_eq_right (by linarith)]; linarith
    · rw [max_eq_left h2, max_eq_left (by linarith)]; norm_num
  have h1 : ∫ t, |V t| * Real.exp (sig k * |t|) ≤ Real.exp (C * 2 ^ σ * X) :=
    (hM _ (sig_nonneg k)).trans (Real.exp_le_exp.2 (by rw [mul_assoc]; gcongr))
  refine (norm_wJ_sub_le hem.ofReal hk ((wtail_cpx_le hem (sig_nonneg k)).trans h1)
    ((wtail_refl_le hem (sig_nonneg k)).trans h1)).trans ?_
  refine (poly_le_exp hA (by positivity) (by positivity)).trans (Real.exp_le_exp.2 ?_)
  nlinarith

theorem CompactClass.wJ_bound (h : CompactClass V) : ∃ C : ℝ, 0 ≤ C ∧ ∀ k : ℂ,
    ‖wJ (cpx V) k - 2 * I * k‖ ≤ Real.exp (C * (1 + max 0 (-k.im)) ^ (1 : ℝ)) := by
  have hem := h.em
  obtain ⟨R, hR⟩ := h.2
  have hi : Integrable fun t => |V t| := by simpa using hem.integrable.abs
  set L := ∫ t, |V t| with hL
  have L0 : 0 ≤ L := integral_nonneg fun _ => abs_nonneg _
  refine wJ_bound_of_moment hem le_rfl (C := L + |R|) (by positivity) fun v hv => ?_
  calc ∫ t, |V t| * Real.exp (v * |t|) ≤ ∫ t, |V t| * Real.exp (v * |R|) := by
        refine integral_mono_of_nonneg (.of_forall fun t => by positivity) (hi.mul_const _) ?_
        filter_upwards [hR] with t ht
        rcases le_total R |t| with h1 | h1
        · simp [ht h1]
        · refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (abs_nonneg _)
          exact mul_le_mul_of_nonneg_left (h1.trans (le_abs_self R)) hv
    _ = L * Real.exp (v * |R|) := integral_mul_const _ _
    _ ≤ Real.exp L * Real.exp (v * |R|) := by
        gcongr; linarith [Real.add_one_le_exp L]
    _ ≤ _ := by
        rw [← Real.exp_add, Real.rpow_one]
        exact Real.exp_le_exp.2 (by nlinarith [abs_nonneg R])

/-- The logarithmic depth from the growth. -/
theorem logDepth_of_log (hσ : 1 ≤ σ) (haσ : a * σ = 1)
    (hfin : ∀ r : ℝ, {z | ‖z‖ ≤ r ∧ S z ≠ 0}.Finite) (hi : ∀ z, S z ≠ 0 → z.im ≠ 0) (hC : 0 ≤ C)
    (hb : ∀ z, S z ≠ 0 → Real.log (1 + ‖z‖) ≤ C * (1 + |z.im|) ^ σ) : LogDepth S a := by
  have a0 : 0 ≤ a := by
    by_contra! h
    nlinarith
  have e1 := Real.exp_pos 1
  have l1 : ∀ z : ℂ, 1 ≤ Real.log (Real.exp 1 + ‖z‖) := fun z => by
    rw [Real.le_log_iff_exp_le (by positivity)]; linarith [norm_nonneg z]
  have l2 : ∀ z, S z ≠ 0 → Real.log (Real.exp 1 + ‖z‖) ≤ (1 + C) * (1 + |z.im|) ^ σ := fun z hz => by
    have h1 : Real.log (Real.exp 1 + ‖z‖) ≤ 1 + Real.log (1 + ‖z‖) := by
      have h2 := Real.log_mul e1.ne' (show 1 + ‖z‖ ≠ 0 by positivity)
      rw [Real.log_exp] at h2
      rw [← h2]
      refine Real.log_le_log (by positivity) ?_
      nlinarith [norm_nonneg z, Real.one_le_exp zero_le_one]
    have h2 : 1 ≤ (1 + |z.im|) ^ σ := Real.one_le_rpow (by linarith [abs_nonneg z.im]) (by linarith)
    nlinarith [hb z hz]
  set R := Real.exp ((1 + C) * 2 ^ σ) with hR
  obtain ⟨c1, hc1, h1⟩ : ∃ c : ℝ, 0 < c ∧ ∀ z, S z ≠ 0 → |z.im| < 1 →
      c * Real.log (Real.exp 1 + ‖z‖) ^ a ≤ |z.im| := by
    set T := (hfin R).toFinset with hT
    have mem : ∀ z, S z ≠ 0 → |z.im| < 1 → z ∈ T := fun z hz h => by
      rw [hT, Finite.mem_toFinset]
      refine ⟨?_, hz⟩
      have h3 : Real.log (Real.exp 1 + ‖z‖) ≤ (1 + C) * 2 ^ σ := (l2 z hz).trans (by
        gcongr; linarith)
      rw [Real.log_le_iff_le_exp (by positivity)] at h3
      linarith
    obtain ⟨d, hd, h4⟩ : ∃ d : ℝ, 0 < d ∧ ∀ z ∈ T, d ≤ |z.im| / Real.log (Real.exp 1 + ‖z‖) ^ a := by
      have pos : ∀ z ∈ T, 0 < |z.im| / Real.log (Real.exp 1 + ‖z‖) ^ a := fun z hz => by
        rw [hT, Finite.mem_toFinset] at hz
        have := abs_pos.2 (hi z hz.2)
        have := l1 z
        positivity
      rcases T.eq_empty_or_nonempty with h0 | h0
      · exact ⟨1, one_pos, by simp [h0]⟩
      · obtain ⟨z0, hz0, h5⟩ := T.exists_min_image (fun z => |z.im| /
          Real.log (Real.exp 1 + ‖z‖) ^ a) h0
        exact ⟨_, pos z0 hz0, h5⟩
    refine ⟨d, hd, fun z hz h => ?_⟩
    have := l1 z
    exact (le_div_iff₀ (by positivity)).1 (h4 z (mem z hz h))
  set c2 := (2 * (1 + C) ^ a)⁻¹ with hc2
  have c20 : 0 < c2 := by positivity
  refine ⟨min c1 c2, lt_min hc1 c20, fun z hz => ?_⟩
  have := l1 z
  have p : 0 ≤ Real.log (Real.exp 1 + ‖z‖) ^ a := by positivity
  rcases lt_or_ge |z.im| 1 with h | h
  · exact (mul_le_mul_of_nonneg_right (min_le_left _ _) p).trans (h1 z hz h)
  · refine (mul_le_mul_of_nonneg_right (min_le_right _ _) p).trans ?_
    rw [hc2, inv_mul_le_iff₀ (by positivity)]
    calc _ ≤ ((1 + C) * (1 + |z.im|) ^ σ) ^ a := Real.rpow_le_rpow (by linarith) (l2 z hz) a0
      _ = (1 + C) ^ a * (1 + |z.im|) := by
        rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul (by positivity),
          mul_comm σ a, haσ, Real.rpow_one]
      _ ≤ (1 + C) ^ a * (2 * |z.im|) := by gcongr; linarith
      _ = _ := by ring

/-- **Necessity of the depth condition**. -/
theorem logDepth_of_bound (hem : EM V) (hσ : 1 ≤ σ) (haσ : a * σ = 1) (hC : 0 ≤ C)
    (hg : ExpGrowth (wJ (cpx V)) σ)
    (hb : ∀ k : ℂ, ‖wJ (cpx V) k - 2 * I * k‖ ≤ Real.exp (C * (1 + max 0 (-k.im)) ^ σ))
    (hS : InLowerHalfPlane S) (h : S ≤ res V) : LogDepth S a := by
  have hD := (discGrowth_res hem (by linarith) hg).mono h
  refine logDepth_of_log hσ haσ hD.finite (fun z hz => (hS z hz).ne) (C := C + 1) (by positivity)
    fun z hz => ?_
  have z1 : res V z ≠ 0 := fun h0 => hz (Nat.le_zero.1 (h0 ▸ h z))
  have z0 : z ≠ 0 := by rintro rfl; exact z1 (res_zero V)
  have w0 : wJ (cpx V) z = 0 := by
    by_contra h2; exact z1 ((res_eq_zero_iff hem z0).2 h2)
  have h3 := hb z
  rw [w0, zero_sub, norm_neg, norm_mul, norm_mul, norm_I, norm_ofNat,
    max_eq_right (by linarith [hS z hz]), ← abs_of_neg (hS z hz)] at h3
  set X := (1 + |z.im|) ^ σ
  have hX : 1 ≤ X := Real.one_le_rpow (by linarith [abs_nonneg z.im]) (by linarith)
  rw [Real.log_le_iff_le_exp (by positivity)]
  have h4 : 1 ≤ Real.exp (C * X) := Real.one_le_exp (by positivity)
  calc 1 + ‖z‖ ≤ 2 * Real.exp (C * X) := by linarith [norm_nonneg z]
    _ ≤ Real.exp 1 * Real.exp (C * X) := by gcongr; linarith [Real.add_one_le_exp (1 : ℝ)]
    _ = Real.exp (1 + C * X) := (Real.exp_add _ _).symm
    _ ≤ _ := Real.exp_le_exp.2 (by nlinarith)

/-- **Theorem 1.4**, necessity, with eigenvalues. -/
theorem subset_decay_nec (hδ : 0 < δ) (hV : DecayClass δ V) (hS : InLowerHalfPlane S)
    (h : S ≤ res V) : LogDepth S (1 / rho δ) ∧ RectGrowth S (rho δ) := by
  have hρ := one_lt_rho hδ
  obtain ⟨C, hC, hb⟩ := hV.wJ_bound hδ
  refine ⟨logDepth_of_bound (hV.em hδ) hρ.le (by field_simp) hC (hV.expGrowth_wJ hδ) hb hS h, ?_⟩
  obtain ⟨C, hC⟩ := rectGrowth_res hδ hV
  exact ⟨C, fun Y hY x => (_root_.tsum_le_tsum fun z => by exact_mod_cast h z).trans (hC Y hY x)⟩

theorem CompactClass.logDepth (hV : CompactClass V) (hS : InLowerHalfPlane S) (h : S ≤ res V) :
    LogDepth S 1 := by
  obtain ⟨C, hC, hb⟩ := hV.wJ_bound
  exact logDepth_of_bound hV.em le_rfl (one_mul 1) hC (expGrowth_of_compact hV.em hV.2) hb hS h

end RapidDecay
