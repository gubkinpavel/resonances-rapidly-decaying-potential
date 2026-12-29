module

public import RapidDecay.CountSum
public import RapidDecay.GenProduct

/-!
# The sum `∑ log(1 + r²/|z|²)` over a multiset

It controls canonical products of genus one. It is `O(r)` if the counting function is `O(r)`, and
`o(r)` if the counting function is `o(r)`.
-/

@[expose] public section

noncomputable section

open Filter Topology Complex Set
open scoped ENNReal

namespace RapidDecay

variable {S : ℂ → ℕ}

/-- `∑_{z ∈ S} log(1 + r²/|z|²)`. -/
def logSum (S : ℂ → ℕ) (r : ℝ) : ℝ := ∑' z : ℂ, (S z : ℝ) * Real.log (1 + (r / ‖z‖) ^ 2)

theorem logTerm_nonneg (S : ℂ → ℕ) (r : ℝ) (z : ℂ) :
    0 ≤ (S z : ℝ) * Real.log (1 + (r / ‖z‖) ^ 2) :=
  mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by linarith [sq_nonneg (r / ‖z‖)]))

theorem logSum_nonneg (S : ℂ → ℕ) (r : ℝ) : 0 ≤ logSum S r := tsum_nonneg (logTerm_nonneg S r)

/-- The weights of the dyadic discs. -/
def dyad (t : ℝ) (j : ℕ) : ℝ :=
  (if 2 ^ j ≤ t then 3 else 0) + (if (1 / 2 : ℝ) ^ (j + 1) ≤ t then (1 / 4 : ℝ) ^ j else 0)

theorem dyad_nonneg (t : ℝ) (j : ℕ) : 0 ≤ dyad t j := by
  unfold dyad; split_ifs <;> positivity

theorem log_le_dyad {t : ℝ} (ht : 0 ≤ t) :
    ∃ N₀ : ℕ, ∀ N, N₀ ≤ N → Real.log (1 + t ^ 2) ≤ ∑ j ∈ Finset.range N, dyad t j := by
  rcases ht.eq_or_lt with rfl | ht
  · exact ⟨0, fun N _ => by simpa using Finset.sum_nonneg fun j _ => dyad_nonneg 0 j⟩
  rcases le_total 1 t with h1 | h1
  · obtain ⟨J, h2, h3⟩ := exists_nat_pow_near h1 one_lt_two
    refine ⟨J + 1, fun N hN => ?_⟩
    have h4 : ∑ j ∈ Finset.range (J + 1), (3 : ℝ) ≤ ∑ j ∈ Finset.range N, dyad t j :=
      (Finset.sum_le_sum fun j hj => by
        have h5 : (2 : ℝ) ^ j ≤ t := (pow_le_pow_right₀ one_le_two
          (Nat.lt_succ_iff.1 (Finset.mem_range.1 hj))).trans h2
        rw [dyad, ite_eq_left h5]
        have : (0 : ℝ) ≤ if (1 / 2 : ℝ) ^ (j + 1) ≤ t then (1 / 4 : ℝ) ^ j else 0 := by
          split_ifs <;> positivity
        linarith).trans (Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.range_subset_range.2 hN) fun j _ _ => dyad_nonneg t j)
    refine le_trans ?_ h4
    have h6 : 1 + t ^ 2 ≤ 2 ^ (2 * (J + 1) + 1) := by
      have h7 : t ^ 2 ≤ (2 ^ (J + 1)) ^ 2 := by gcongr
      have h8 : (1 : ℝ) ≤ (2 ^ (J + 1)) ^ 2 := one_le_pow₀ (one_le_pow₀ one_le_two)
      calc _ ≤ 2 * ((2 : ℝ) ^ (J + 1)) ^ 2 := by linarith
        _ = _ := by ring
    calc _ ≤ Real.log (2 ^ (2 * (J + 1) + 1)) := Real.log_le_log (by positivity) h6
      _ = (2 * (J + 1) + 1) * Real.log 2 := by rw [Real.log_pow]; push_cast; ring
      _ ≤ (2 * (J + 1) + 1) * 0.6931471808 := by gcongr; exact Real.log_two_lt_d9.le
      _ ≤ _ := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast
        have : (0 : ℝ) ≤ J := J.cast_nonneg
        nlinarith
  · obtain ⟨n, h2, h3⟩ := exists_nat_pow_near_of_lt_one ht h1 (y := (1 / 2 : ℝ)) (by norm_num)
      (by norm_num)
    refine ⟨n + 1, fun N hN => ?_⟩
    refine le_trans ?_ (Finset.single_le_sum (fun j _ => dyad_nonneg t j)
      (Finset.mem_range.2 (Nat.lt_of_succ_le hN)))
    have h4 : (1 / 4 : ℝ) ^ n ≤ dyad t n := by
      rw [dyad, ite_eq_left h2.le]
      have : (0 : ℝ) ≤ if (2 : ℝ) ^ n ≤ t then 3 else 0 := by split_ifs <;> norm_num
      linarith
    refine le_trans ?_ h4
    calc _ ≤ t ^ 2 := by linarith [Real.log_le_sub_one_of_pos (show 0 < 1 + t ^ 2 by positivity)]
      _ ≤ ((1 / 2 : ℝ) ^ n) ^ 2 := by gcongr
      _ = _ := by rw [← pow_mul, mul_comm n 2, pow_mul]; norm_num

theorem logSum_finset {c r : ℝ} (hc : 0 ≤ c)
    (h : ∀ s : ℝ, 0 < s → countIn S {z | ‖z‖ ≤ s} ≤ ENNReal.ofReal (c * s)) (hr : 0 < r)
    (F : Finset ℂ) : ∑ z ∈ F, (S z : ℝ) * Real.log (1 + (r / ‖z‖) ^ 2) ≤ 10 * c * r := by
  have hF : ∀ s : ℝ, 0 < s → ∀ p : ℂ → Prop, [DecidablePred p] → (∀ z, p z → ‖z‖ ≤ s) →
      ∑ z ∈ F.filter p, (S z : ℝ) ≤ c * s := fun s hs p _ hp =>
    (countIn_le_iff (by positivity)).1 (h s hs) _ fun z hz => hp z (Finset.mem_filter.1 hz).2
  choose N hN using fun z : ℂ => log_le_dyad (show 0 ≤ r / ‖z‖ by positivity)
  set M := F.sup N
  calc _ ≤ ∑ z ∈ F, (S z : ℝ) * ∑ j ∈ Finset.range M, dyad (r / ‖z‖) j := by
        gcongr with z hz
        exact hN z M (Finset.le_sup hz)
    _ = ∑ j ∈ Finset.range M, ∑ z ∈ F, (S z : ℝ) * dyad (r / ‖z‖) j := by
        simp_rw [Finset.mul_sum]; exact Finset.sum_comm
    _ ≤ ∑ j ∈ Finset.range M, 5 * c * r * (1 / 2 : ℝ) ^ j := by
        gcongr with j
        have h1 : ∑ z ∈ F, (S z : ℝ) * dyad (r / ‖z‖) j =
            3 * ∑ z ∈ F.filter (fun z => (2 : ℝ) ^ j ≤ r / ‖z‖), (S z : ℝ) + (1 / 4 : ℝ) ^ j *
              ∑ z ∈ F.filter (fun z => (1 / 2 : ℝ) ^ (j + 1) ≤ r / ‖z‖), (S z : ℝ) := by
          rw [Finset.sum_filter, Finset.sum_filter, Finset.mul_sum, Finset.mul_sum,
            ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun z _ => ?_
          unfold dyad; split_ifs <;> ring
        have key : ∀ (a : ℝ) (z : ℂ), 0 < a → a ≤ r / ‖z‖ → ‖z‖ ≤ r / a := fun a z ha hz => by
          rcases (norm_nonneg z).eq_or_lt with h2 | h2
          · rw [← h2]; positivity
          · rwa [le_div_comm₀ h2 ha]
        have h2 := hF (r / 2 ^ j) (by positivity) (fun z => (2 : ℝ) ^ j ≤ r / ‖z‖)
          fun z hz => key _ z (by positivity) hz
        have h3 := hF (r / (1 / 2) ^ (j + 1)) (by positivity)
          (fun z => (1 / 2 : ℝ) ^ (j + 1) ≤ r / ‖z‖) fun z hz => key _ z (by positivity) hz
        rw [h1]
        calc _ ≤ 3 * (c * (r / 2 ^ j)) + (1 / 4 : ℝ) ^ j * (c * (r / (1 / 2) ^ (j + 1))) := by
              gcongr
          _ = _ := by
              have e1 : (1 / 4 : ℝ) ^ j = (1 / 2) ^ j * (1 / 2) ^ j := by rw [← mul_pow]; norm_num
              have e2 : r / (2 : ℝ) ^ j = r * (1 / 2) ^ j := by rw [one_div, inv_pow]; rfl
              have e3 : (0 : ℝ) < (1 / 2) ^ j := by positivity
              rw [e1, e2, pow_succ]; field_simp; ring
    _ = 5 * c * r * ∑ j ∈ Finset.range M, (1 / 2 : ℝ) ^ j := by rw [Finset.mul_sum]
    _ ≤ 5 * c * r * 2 := by gcongr; exact sum_geometric_two_le M
    _ = _ := by ring

theorem summable_logSum {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ s : ℝ, 0 < s → countIn S {z | ‖z‖ ≤ s} ≤ ENNReal.ofReal (c * s)) {r : ℝ} (hr : 0 < r) :
    Summable fun z : ℂ => (S z : ℝ) * Real.log (1 + (r / ‖z‖) ^ 2) :=
  summable_of_sum_le (logTerm_nonneg S r) (logSum_finset hc h hr)

theorem logSum_le {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ s : ℝ, 0 < s → countIn S {z | ‖z‖ ≤ s} ≤ ENNReal.ofReal (c * s)) {r : ℝ} (hr : 0 < r) :
    logSum S r ≤ 10 * c * r :=
  Real.tsum_le_of_sum_le (logTerm_nonneg S r) (logSum_finset hc h hr)

/-- If a bound holds for large discs and there are no points near the origin, it holds for all. -/
theorem countIn_linear {c R : ℝ} (hc : 0 ≤ c) (h0 : ∀ z, ‖z‖ ≤ R → S z = 0)
    (h : ∀ s : ℝ, R ≤ s → countIn S {z | ‖z‖ ≤ s} ≤ ENNReal.ofReal (c * s)) (s : ℝ) (hs : 0 < s) :
    countIn S {z | ‖z‖ ≤ s} ≤ ENNReal.ofReal (c * s) := by
  rcases le_total R s with h1 | h1
  · exact h s h1
  · refine (countIn_le_iff (by positivity)).2 fun F hF => ?_
    rw [Finset.sum_eq_zero fun z hz => by rw [h0 z ((hF z hz).trans h1), Nat.cast_zero]]
    positivity

theorem DiscGrowth.linear (h : DiscGrowth S 1) (h0 : S 0 = 0) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ s : ℝ, 0 < s → countIn S {z | ‖z‖ ≤ s} ≤ ENNReal.ofReal (c * s) := by
  have hf := h.finite 1
  obtain ⟨C, hC⟩ := h
  have h1 : ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 ∧ ∀ z, ‖z‖ ≤ ε → S z = 0 := by
    have h2 : ∀ᶠ z in 𝓝 (0 : ℂ), z ∉ {z | ‖z‖ ≤ 1 ∧ S z ≠ 0} :=
      hf.isClosed.isOpen_compl.mem_nhds fun h3 => h3.2 h0
    obtain ⟨ε, hε, h3⟩ := Metric.eventually_nhds_iff.1 h2
    refine ⟨min 1 (ε / 2), by positivity, min_le_left _ _, fun z hz => ?_⟩
    by_contra h4
    exact h3 (by rw [dist_zero_right]; linarith [hz.trans (min_le_right _ _)])
      ⟨hz.trans (min_le_left _ _), h4⟩
  obtain ⟨ε, hε, hε1, h2⟩ := h1
  refine ⟨|C| / ε, by positivity, countIn_linear (by positivity) h2 fun s hs => ?_⟩
  have h3 : |C| ≤ |C| / ε := by rw [le_div_iff₀ hε]; nlinarith [abs_nonneg C]
  rcases le_total 1 s with h1 | h1
  · refine (hC s h1).trans (ENNReal.ofReal_le_ofReal ?_)
    rw [Real.rpow_one]
    gcongr
    exact (le_abs_self C).trans h3
  · refine ((countIn_mono S (ofPred_subset_ofPred.2 fun z (hz : ‖z‖ ≤ s) =>
      hz.trans h1)).trans (hC 1 le_rfl)).trans
      (ENNReal.ofReal_le_ofReal ?_)
    rw [Real.one_rpow, mul_one, div_mul_eq_mul_div, le_div_iff₀ hε]
    calc C * ε ≤ |C| * ε := by gcongr; exact le_abs_self C
      _ ≤ _ := by gcongr

theorem log_one_add_sq_le {a η : ℝ} (ha : 0 ≤ a) (hη : 0 < η) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ r : ℝ, 0 < r → Real.log (1 + (r * a) ^ 2) ≤ C + η * r := by
  set δ := min 1 (η / (2 * (a + 1)))
  have hδ : 0 < δ := by positivity
  have hδ1 : δ ≤ 1 := min_le_left _ _
  have hδ2 : 2 * (δ * a) ≤ η := by
    have h1 : δ * (2 * (a + 1)) ≤ η := by
      rw [← le_div_iff₀ (by positivity)]; exact min_le_right _ _
    nlinarith
  refine ⟨2 * -Real.log δ, by linarith [Real.log_nonpos hδ.le hδ1], fun r hr => ?_⟩
  have h1 : 1 + (r * a) ^ 2 ≤ (1 + r * a) ^ 2 := by nlinarith [show 0 ≤ r * a by positivity]
  have h2 : Real.log (δ * (1 + r * a)) ≤ δ * (r * a) := by
    rw [Real.log_le_iff_le_exp (by positivity)]
    linarith [Real.add_one_le_exp (δ * (r * a))]
  rw [Real.log_mul hδ.ne' (by positivity)] at h2
  calc _ ≤ Real.log ((1 + r * a) ^ 2) := Real.log_le_log (by positivity) h1
    _ = 2 * Real.log (1 + r * a) := by rw [Real.log_pow]; norm_num
    _ ≤ 2 * -Real.log δ + 2 * (δ * a) * r := by linarith
    _ ≤ _ := by gcongr

/-- If `n(r) = o(r)`, then the sum is `o(r)`. -/
theorem logSum_small (h : ∀ ε : ℝ, 0 < ε → ∃ R : ℝ, ∀ r, R ≤ r →
    countIn S {z | ‖z‖ ≤ r} ≤ ENNReal.ofReal (ε * r)) {η : ℝ} (hη : 0 < η) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ r : ℝ, 0 < r → logSum S r ≤ C + η * r := by
  obtain ⟨R, hR⟩ := h (η / 20) (by positivity)
  set R' := max R 0
  have hfin : {z | z ∈ {z : ℂ | ‖z‖ ≤ R'} ∧ S z ≠ 0}.Finite :=
    finite_of_countIn ((hR R' (le_max_left _ _)).trans_lt ENNReal.ofReal_lt_top).ne
  set F := hfin.toFinset
  have h1 : ∀ s : ℝ, 0 < s →
      countIn (offSet S F) {z | ‖z‖ ≤ s} ≤ ENNReal.ofReal (η / 20 * s) := by
    refine countIn_linear (R := R') (by positivity) (fun z hz => ?_) fun s hs => ?_
    · unfold offSet
      split_ifs with h2
      · rfl
      · by_contra h3; exact h2 (hfin.mem_toFinset.2 ⟨hz, h3⟩)
    · exact (tsum_le_tsum (fun z => by exact_mod_cast offSet_le S F z)).trans
        (hR s ((le_max_left _ _).trans hs))
  -- the finitely many remaining terms
  set n : ℝ := ∑ z ∈ F, (S z : ℝ)
  have hn : 0 ≤ n := Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
  choose C hC0 hC using fun z : ℂ => log_one_add_sq_le (inv_nonneg.2 (norm_nonneg z))
    (show 0 < η / (2 * (n + 1)) by positivity)
  refine ⟨∑ z ∈ F, S z * C z, Finset.sum_nonneg fun z _ => mul_nonneg (Nat.cast_nonneg _) (hC0 z),
    fun r hr => ?_⟩
  have hs := summable_logSum (by positivity) h1 hr
  have hF : Summable fun z => (if z ∈ F then (S z : ℝ) else 0) * Real.log (1 + (r / ‖z‖) ^ 2) :=
    summable_of_ne_finset_zero (s := F) fun z hz => by simp [hz]
  have e : logSum S r = (∑ z ∈ F, (S z : ℝ) * Real.log (1 + (r / ‖z‖) ^ 2)) +
      logSum (offSet S F) r := by
    have e1 : ∑ z ∈ F, (S z : ℝ) * Real.log (1 + (r / ‖z‖) ^ 2) =
        ∑' z, (if z ∈ F then (S z : ℝ) else 0) * Real.log (1 + (r / ‖z‖) ^ 2) := by
      rw [tsum_eq_sum (s := F) fun z hz => by simp [hz]]
      exact Finset.sum_congr rfl fun z hz => by simp [hz]
    rw [e1, logSum, logSum, ← hF.tsum_add hs]
    refine tsum_congr fun z => ?_
    unfold offSet; split_ifs <;> simp
  have h2 : ∑ z ∈ F, (S z : ℝ) * Real.log (1 + (r / ‖z‖) ^ 2) ≤
      ∑ z ∈ F, S z * C z + η / 2 * r := by
    calc _ ≤ ∑ z ∈ F, (S z : ℝ) * (C z + η / (2 * (n + 1)) * r) := by
          gcongr with z hz
          rw [div_eq_mul_inv]; exact hC z r hr
      _ = ∑ z ∈ F, S z * C z + n * (η / (2 * (n + 1)) * r) := by
          simp_rw [mul_add, Finset.sum_add_distrib, n, Finset.sum_mul]
      _ ≤ _ := by
          have h3 : n * (η / (2 * (n + 1))) ≤ η / 2 := by
            rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
            nlinarith
          rw [← mul_assoc]
          gcongr
  have h3 := logSum_le (by positivity) h1 hr
  rw [e]; linarith

end RapidDecay
