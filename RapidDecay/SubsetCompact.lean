module

public import RapidDecay.WeightCompact
public import RapidDecay.SubsetDecay

/-!
# Compactly supported potentials with prescribed resonances
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Complex Set Topology Metric
open scoped ComplexConjugate ENNReal

namespace RapidDecay

variable {S : ℂ → ℕ} {M : ℝ}

theorem poisK_eq (ζ : ℂ) (x : ℝ) : poisK ζ x = |ζ.im| / ‖(x : ℂ) - ζ‖ ^ 2 := by
  rw [poisK, norm_sub_sq_sep, ofReal_re, ofReal_im, zero_sub, neg_sq]

/-- Condition (1.6) for finite sums. -/
theorem poissonBounded_iff : PoissonBounded S ↔
    ∃ M : ℝ, ∀ (G : Finset ℂ) (x : ℝ), ∑ ζ ∈ G, (S ζ : ℝ) * poisK ζ x ≤ M := by
  have e : ∀ (G : Finset ℂ) (x : ℝ), ENNReal.ofReal (∑ ζ ∈ G, (S ζ : ℝ) * poisK ζ x) =
      ∑ ζ ∈ G, (S ζ : ℝ≥0∞) * ENNReal.ofReal (|ζ.im| / ‖(x : ℂ) - ζ‖ ^ 2) := fun G x => by
    rw [ENNReal.ofReal_sum_of_nonneg fun ζ _ => mul_nonneg (Nat.cast_nonneg _) (poisK_nonneg ζ x)]
    refine Finset.sum_congr rfl fun ζ _ => ?_
    rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast, poisK_eq]
  constructor
  · intro h
    refine ⟨_, fun G x => (ENNReal.ofReal_le_iff_le_toReal h.ne).1 ?_⟩
    rw [e]
    exact (sum_le_tsum G).trans (le_iSup (fun x : ℝ => ∑' z : ℂ, (S z : ℝ≥0∞) *
      ENNReal.ofReal (|z.im| / ‖(x : ℂ) - z‖ ^ 2)) x)
  · rintro ⟨M, hM⟩
    refine lt_of_le_of_lt (iSup_le fun x => ?_) (ENNReal.ofReal_lt_top (r := M))
    rw [_root_.tsum_eq_iSup_sum]
    refine iSup_le fun G => ?_
    rw [← e]
    exact ENNReal.ofReal_le_ofReal (hM G x)

theorem PoissonBounded.symS (h : PoissonBounded S) : PoissonBounded (symS S) := by
  rw [poissonBounded_iff] at h ⊢
  obtain ⟨M, hM⟩ := h
  refine ⟨M + M, fun G x => ?_⟩
  calc _ = ∑ ζ ∈ G, (S ζ : ℝ) * poisK ζ x + ∑ ζ ∈ G, (S (-conj ζ) : ℝ) * poisK ζ x := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun ζ _ => by rw [RapidDecay.symS]; push_cast; ring
    _ = ∑ ζ ∈ G, (S ζ : ℝ) * poisK ζ x + ∑ ζ ∈ G.map reflE.toEmbedding, (S ζ : ℝ) * poisK ζ (-x) := by
        rw [Finset.sum_map]
        congr 1
        exact Finset.sum_congr rfl fun ζ _ => by
          change _ = (S (-conj ζ) : ℝ) * poisK (-conj ζ) (-x)
          rw [poisK_neg]
    _ ≤ _ := add_le_add (hM _ _) (hM _ _)

/-- Exhaustion of the multiset by finite sets. -/
theorem exists_exhaustion (hP : ∀ (G : Finset ℂ) (x : ℝ), ∑ ζ ∈ G, (S ζ : ℝ) * poisK ζ x ≤ M)
    (hi : ∀ ζ, S ζ ≠ 0 → ζ.im ≠ 0) : ∃ F : ℕ → Finset ℂ, (∀ n, ∀ ζ ∈ F n, S ζ ≠ 0) ∧
      ∀ ζ, S ζ ≠ 0 → ∀ᶠ n in atTop, ζ ∈ F n := by
  have hs : Summable fun ζ : ℂ => (S ζ : ℝ) * poisK ζ 0 :=
    summable_of_sum_le (fun ζ => mul_nonneg (Nat.cast_nonneg _) (poisK_nonneg ζ 0)) fun G => hP G 0
  have hc := hs.countable_support
  have e : (Function.support fun ζ : ℂ => (S ζ : ℝ) * poisK ζ 0) = {ζ | S ζ ≠ 0} := by
    ext ζ
    simp only [Function.mem_support, mem_ofPred_eq]
    refine ⟨fun h h0 => h (by simp [h0]), fun h => mul_ne_zero (by exact_mod_cast h) ?_⟩
    have := hi ζ h
    rw [poisK]; positivity
  rw [e] at hc
  rcases eq_empty_or_nonempty {ζ | S ζ ≠ 0} with h0 | h0
  · refine ⟨fun _ => ∅, by simp, fun ζ hζ => ?_⟩
    have : ζ ∈ {ζ | S ζ ≠ 0} := hζ
    rw [h0] at this; exact absurd this (notMem_empty _)
  obtain ⟨f, hf⟩ := hc.exists_eq_range h0
  classical
  refine ⟨fun n => (Finset.range n).image f, fun n ζ hζ => ?_, fun ζ hζ => ?_⟩
  · obtain ⟨m, -, rfl⟩ := Finset.mem_image.1 hζ
    have : f m ∈ {ζ | S ζ ≠ 0} := by rw [hf]; exact mem_range_self m
    exact this
  · have : ζ ∈ range f := by rw [← hf]; exact hζ
    obtain ⟨m, rfl⟩ := this
    filter_upwards [eventually_gt_atTop m] with n hn
    exact Finset.mem_image_of_mem _ (Finset.mem_range.2 hn)

/-- **Theorem 1.1**, sufficiency. -/
theorem subset_compact_suff (hS : InLowerHalfPlane S) (h1 : PoissonBounded S) (h2 : LogDepth S 1) :
    ∃ V : ℝ → ℝ, CompactClass V ∧ NoEigenvalues V ∧ S ≤ res V := by
  have hS' : InLowerHalfPlane (symS S) := fun z hz => by
    rcases symS_ne hz with h | h
    · exact hS z h
    · simpa using hS _ h
  obtain ⟨M, hM⟩ := poissonBounded_iff.1 h1.symS
  obtain ⟨F, hF, hF'⟩ := exists_exhaustion hM fun ζ hζ => (hS' ζ hζ).ne
  obtain ⟨c, hc, hd⟩ := h2.symS
  set η := min (c / 2) (1 / 4) with hη
  have η0 : 0 < η := by positivity
  have hd1 : ∀ z, symS S z ≠ 0 → hgt η 1 z.re ≤ |z.im| := fun z hz => by
    refine (hgt_le η0.le zero_le_one le_rfl z).trans (le_trans ?_ (hd z hz))
    refine mul_le_mul_of_nonneg_right (by linarith [min_le_left (c / 2) (1 / 4)]) ?_
    exact Real.rpow_nonneg (Real.log_nonneg (by linarith [Real.one_le_exp zero_le_one, norm_nonneg z])) _
  obtain ⟨A, C, φ, A0, hφ⟩ := exists_weight_compact η0 (min_le_right _ _)
    (show 0 < η / 4 by positivity) (by linarith) hM (symS_symm S) hd1 hF hF'
  obtain ⟨b, db, sb, b0, ⟨D, E, D0, E0, hb⟩, ho⟩ := hφ.exists_num η0 zero_le_one le_rfl
    (by positivity) (by linarith) le_rfl (one_mul 1) A0 (symS_symm S) fun z hz => by
      rw [← abs_of_neg (hS' z hz)]; exact hd1 z hz
  have nb : NumBound b 1 D E := hb
  obtain ⟨V, cV, eV, nV, hU, hne, -, hl⟩ := exists_line_potential db sb
    (nb.strip zero_le_one D0 E0) (by rw [b0]; simp)
  refine ⟨V, compact_of_lines (E := E) cV D0 fun Y T hY hT e x hx => ?_, nV,
    (le_symS S).trans (le_res_of_order eV hU hne hS' ho)⟩
  obtain ⟨l1, l2⟩ := nb.line D0 Y hY
  exact hl Y T hY hT (by rw [e]; exact l1) (by rw [e]; exact l2) x hx

end RapidDecay
