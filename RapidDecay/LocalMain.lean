module

public import RapidDecay.LocalCount

/-!
# The local form of `𝒰`

Assembly of the local form of `log |𝒰|` with uniform constants.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology Complex Set

namespace RapidDecay

variable {S : ℂ → ℕ} {σ A : ℝ} {q p : ℕ}

/-- A finite part of the product approximates the logarithm in a disc. -/
theorem genProd_log_tail {d : ℕ} (h : GenSum d q S) (ρ : ℝ) : ∃ F : Finset ℂ, ∀ k : ℂ, ‖k‖ ≤ ρ →
    genProd d q S k ≠ 0 →
      |Real.log ‖genProd d q S k‖ - ∑ z ∈ F, Real.log ‖genFac d q S z k‖| ≤ 1 := by
  set N := d * (q + 1)
  set c : ℝ := 2 * |ρ| ^ N
  have hs : Summable fun z : ℂ => c * ((S z : ℝ) * (‖z‖ ^ N)⁻¹) := h.mul_left c
  obtain ⟨F₁, hF₁⟩ := summable_iff_vanishing_norm.1 hs 1 one_pos
  have ht := h.tail ρ
  rw [Filter.eventually_cofinite] at ht
  classical
  set F := F₁ ∪ ht.toFinset
  refine ⟨F, fun k hk hne => ?_⟩
  have hfn : ∀ z, genFac d q S z k ≠ 0 := fun z hz => hne (by
    rw [h.split {z}, Finset.prod_singleton, hz, zero_mul])
  have hb : ∀ z, z ∉ F → |Real.log ‖genFac d q S z k‖| ≤ c * ((S z : ℝ) * (‖z‖ ^ N)⁻¹) :=
    fun z hz => by
      have : ∀ k : ℂ, ‖k‖ ≤ ρ → ∃ r : ℂ, genFac d q S z k = cexp r ∧
          ‖r‖ ≤ 2 * ‖k‖ ^ (d * (q + 1)) * (S z * (‖z‖ ^ (d * (q + 1)))⁻¹) ∧ ‖r‖ ≤ 1 := by
        by_contra hcon
        exact hz (Finset.mem_union_right _ (ht.mem_toFinset.2 hcon))
      obtain ⟨r, h1, h2, -⟩ := this k hk
      rw [h1, Complex.norm_exp, Real.log_exp]
      refine (abs_re_le_norm r).trans (h2.trans ?_)
      simp only [c]
      gcongr
      exact hk.trans (le_abs_self ρ)
  have hsum : Summable fun z => Real.log ‖genFac d q S z k‖ := by
    refine Summable.of_norm_bounded_eventually hs ?_
    filter_upwards [F.finite_toSet.compl_mem_cofinite] with z hz using hb z hz
  have e2 : Real.log ‖genProd d q S k‖ = ∑' z, Real.log ‖genFac d q S z k‖ := by
    have h1 : Real.exp (∑' z, Real.log ‖genFac d q S z k‖) = ‖genProd d q S k‖ := by
      rw [Real.rexp_tsum_eq_tprod (fun z => norm_pos_iff.2 (hfn z)) hsum, genProd,
        (h.multipliable k).norm_tprod]
    rw [← h1, Real.log_exp]
  rw [e2, ← hsum.sum_add_tsum_compl (s := F), add_sub_cancel_left]
  have hs' : Summable fun z : ↑(↑F : Set ℂ)ᶜ => c * ((S z : ℝ) * (‖(z : ℂ)‖ ^ N)⁻¹) :=
    hs.subtype _
  refine (tsum_of_norm_bounded (f := fun z : ↑(↑F : Set ℂ)ᶜ => Real.log ‖genFac d q S z k‖) hs'.hasSum fun z => hb z z.2).trans ?_
  refine hs'.tsum_le_of_sum_le fun G => ?_
  have h3 := hF₁ (G.map (Function.Embedding.subtype _)) (by
    rw [Finset.disjoint_left]
    intro z hz hz'
    obtain ⟨w, -, rfl⟩ := Finset.mem_map.1 hz
    exact w.2 (Finset.mem_union_left _ hz'))
  rw [Finset.sum_map] at h3
  exact (le_abs_self _).trans h3.le

/-- The near logarithms. -/
def nearLog (S : ℂ → ℕ) (F : Finset ℂ) (x R : ℝ) (z : ℂ) : ℝ :=
  ∑ a ∈ F, (S a : ℝ) * (nearW x R a * Real.log ‖z - (a - x) / R‖)

theorem DiscCount.nearLog_le (h : DiscCount S σ A) (x : ℝ) {R : ℝ} (hR : 1 ≤ R)
    (F : Finset ℂ) {z : ℂ} (hz : ‖z‖ ≤ 1) : nearLog S F x R z ≤ 2 * (A * 2 ^ σ) * R ^ σ := by
  have hR0 : 0 < R := by linarith
  calc nearLog S F x R z ≤ ∑ a ∈ F, 2 * ((S a : ℝ) * nearW x R a) := by
        refine Finset.sum_le_sum fun a _ => ?_
        rw [show 2 * ((S a : ℝ) * nearW x R a) = (S a : ℝ) * (2 * nearW x R a) by ring]
        refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
        unfold nearW
        split_ifs with hd
        · rw [one_mul, mul_one]
          rcases (norm_nonneg (z - (a - x) / R)).eq_or_lt with h0 | h0
          · rw [← h0, Real.log_zero]; norm_num
          · have h1 : ‖z - (a - x) / R‖ ≤ 3 := by
              refine (norm_sub_le _ _).trans ?_
              have : ‖(a - x) / R‖ ≤ 2 := by
                rw [norm_div, norm_real, Real.norm_of_nonneg hR0.le, div_le_iff₀ hR0]; exact hd
              linarith
            linarith [Real.log_le_sub_one_of_pos h0]
        · simp
    _ ≤ 2 * (A * 2 ^ σ * R ^ σ) := by rw [← Finset.mul_sum]; gcongr; exact h.near x hR F
    _ = _ := by ring

theorem DiscCount.nearLog_integral (h : DiscCount S σ A) (hA : 0 ≤ A) : ∃ B : ℝ, 0 ≤ B ∧
    ∀ (x R : ℝ), 1 ≤ R → ∀ F : Finset ℂ,
      IntervalIntegrable (fun t : ℝ => nearLog S F x R t) volume (-1) 1 ∧
        ∫ t in (-1 : ℝ)..1, |nearLog S F x R t| ≤ B * R ^ σ := by
  obtain ⟨L, hL, hl⟩ := integral_abs_log_le
  refine ⟨L * (A * 2 ^ σ), by positivity, fun x R hR F => ?_⟩
  have hR0 : 0 < R := by linarith
  have key : ∀ a : ℂ, IntervalIntegrable (fun t : ℝ => nearW x R a *
      |Real.log ‖(t : ℂ) - (a - x) / R‖|) volume (-1) 1 ∧
      ∫ t in (-1 : ℝ)..1, nearW x R a * |Real.log ‖(t : ℂ) - (a - x) / R‖| ≤ nearW x R a * L :=
    fun a => by
      unfold nearW
      split_ifs with hd
      · obtain ⟨i1, i2⟩ := hl ((a - x) / R) (by
          rw [norm_div, norm_real, Real.norm_of_nonneg hR0.le, div_le_iff₀ hR0]; exact hd)
        exact ⟨by simpa using i1, by simpa using i2⟩
      · simp
  have hi : ∀ a ∈ F, IntervalIntegrable (fun t : ℝ => (S a : ℝ) * (nearW x R a *
      |Real.log ‖(t : ℂ) - (a - x) / R‖|)) volume (-1) 1 := fun a _ => (key a).1.const_mul _
  have hsum := IntervalIntegrable.sum F hi
  have hle : ∀ t : ℝ, |nearLog S F x R t| ≤ ∑ a ∈ F, (S a : ℝ) * (nearW x R a *
      |Real.log ‖(t : ℂ) - (a - x) / R‖|) := fun t => by
    refine (Finset.abs_sum_le_sum_abs _ _).trans_eq (Finset.sum_congr rfl fun a _ => ?_)
    rw [abs_mul, abs_mul, abs_of_nonneg (nearW_nonneg x R a), Nat.abs_cast]
  have hm : Measurable fun t : ℝ => nearLog S F x R t := by unfold nearLog; fun_prop
  have hfn : (∑ a ∈ F, fun t : ℝ => (S a : ℝ) * (nearW x R a *
      |Real.log ‖(t : ℂ) - (a - x) / R‖|)) = fun t : ℝ => ∑ a ∈ F, (S a : ℝ) * (nearW x R a *
      |Real.log ‖(t : ℂ) - (a - x) / R‖|) := by ext t; simp
  rw [hfn] at hsum
  have i1 : IntervalIntegrable (fun t : ℝ => nearLog S F x R t) volume (-1) 1 :=
    hsum.mono_fun hm.aestronglyMeasurable (Eventually.of_forall fun t => by
      beta_reduce
      rw [Real.norm_eq_abs, Real.norm_of_nonneg ((abs_nonneg _).trans (hle t))]; exact hle t)
  refine ⟨i1, (intervalIntegral.integral_mono_on (by norm_num) i1.abs hsum fun t _ => hle t).trans ?_⟩
  rw [intervalIntegral.integral_finsetSum hi]
  calc _ ≤ ∑ a ∈ F, L * ((S a : ℝ) * nearW x R a) := by
        refine Finset.sum_le_sum fun a _ => ?_
        rw [intervalIntegral.integral_const_mul]
        have := mul_le_mul_of_nonneg_left (key a).2 (Nat.cast_nonneg (α := ℝ) (S a))
        linarith
    _ ≤ L * (A * 2 ^ σ * R ^ σ) := by rw [← Finset.mul_sum]; gcongr; exact h.near x hR F
    _ = _ := by ring

end RapidDecay
