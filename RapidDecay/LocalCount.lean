module

public import RapidDecay.LocalForm
public import RapidDecay.Count

/-!
# Local counting

The sums over the near and the far points in the local form of `log |𝒰|`, bounded by the counting
function in discs with centers on the real line.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology Complex Set

namespace RapidDecay

variable {S : ℂ → ℕ} {σ A : ℝ}

/-- The number of points in the discs with centers on the real line. -/
def DiscCount (S : ℂ → ℕ) (σ A : ℝ) : Prop :=
  ∀ (x r : ℝ), 1 ≤ r → ∀ F : Finset ℂ, ∑ a ∈ F with ‖a - (x : ℂ)‖ ≤ r, (S a : ℝ) ≤ A * r ^ σ

theorem RectGrowth.discCount (h : RectGrowth S σ) : ∃ A : ℝ, 0 ≤ A ∧ DiscCount S σ A := by
  obtain ⟨C, hC⟩ := h
  refine ⟨max C 0, le_max_right _ _, fun x r hr F => ?_⟩
  have hr0 : 0 ≤ r ^ σ := by positivity
  have h1 : countIn S {z | |z.re - x| ≤ r ∧ |z.im| ≤ r} ≤ ENNReal.ofReal (max C 0 * r ^ σ) :=
    (hC r hr x).trans (ENNReal.ofReal_le_ofReal (by gcongr; exact le_max_left _ _))
  refine (countIn_le_iff (by positivity)).1 h1 _ fun z hz => ?_
  have h2 := (Finset.mem_filter.1 hz).2
  exact ⟨by simpa using (abs_re_le_norm (z - x)).trans h2,
    by simpa using (abs_im_le_norm (z - x)).trans h2⟩

theorem DiscCount.near (h : DiscCount S σ A) (x : ℝ) {R : ℝ} (hR : 1 ≤ R) (F : Finset ℂ) :
    ∑ a ∈ F, (S a : ℝ) * nearW x R a ≤ A * 2 ^ σ * R ^ σ := by
  have := h x (2 * R) (by linarith) F
  rw [Real.mul_rpow (by norm_num) (by linarith), ← mul_assoc, Finset.sum_filter] at this
  refine (Finset.sum_le_sum fun a _ => ?_).trans this
  unfold nearW; split_ifs <;> simp

theorem DiscCount.far (h : DiscCount S σ A) (hA : 0 ≤ A) {p : ℕ} (hp : σ < p) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (x R : ℝ), 1 ≤ R → ∀ F : Finset ℂ,
      ∑ a ∈ F, (S a : ℝ) * farW p x R a ≤ B * R ^ σ := by
  set θ : ℝ := 2 ^ (σ - p)
  have h0 : 0 < θ := by positivity
  have h1 : θ < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  refine ⟨A * 2 ^ σ * (1 - θ)⁻¹, by have := sub_pos.2 h1; positivity, fun x R hR F => ?_⟩
  have hR0 : 0 < R := by linarith
  have hn : ∀ a : ℂ, ∃ n : ℕ, 2 * R < ‖a - x‖ →
      (2 : ℝ) ^ n * R ≤ ‖a - x‖ ∧ ‖a - x‖ ≤ 2 ^ (n + 1) * R := fun a => by
    by_cases ha : 2 * R < ‖a - x‖
    · obtain ⟨n, h2, h3⟩ := exists_nat_pow_near (x := ‖a - x‖ / R) (y := 2)
        (by rw [le_div_iff₀ hR0]; linarith) (by norm_num)
      exact ⟨n, fun _ => ⟨(le_div_iff₀ hR0).1 h2, ((div_lt_iff₀ hR0).1 h3).le⟩⟩
    · exact ⟨0, fun h => absurd h ha⟩
  choose n hn using hn
  set J := F.sup n + 1
  have hle : ∀ a ∈ F, farW p x R a ≤
      ∑ j ∈ Finset.range J, (1 / 2 : ℝ) ^ (j * p) * if ‖a - x‖ ≤ 2 ^ (j + 1) * R then 1 else 0 :=
    fun a ha => by
      have hnn : ∀ j ∈ Finset.range J,
          0 ≤ (1 / 2 : ℝ) ^ (j * p) * if ‖a - x‖ ≤ 2 ^ (j + 1) * R then (1 : ℝ) else 0 :=
        fun j _ => by split_ifs <;> positivity
      unfold farW
      split_ifs with hd
      · exact Finset.sum_nonneg hnn
      · push Not at hd
        obtain ⟨h2, h3⟩ := hn a hd
        have hd0 : 0 < ‖a - x‖ := by linarith
        refine le_trans ?_ (Finset.single_le_sum hnn
          (Finset.mem_range.2 (Nat.lt_succ_of_le (Finset.le_sup (f := n) ha))))
        rw [ite_eq_left h3, mul_one, pow_mul]
        gcongr
        rw [div_le_iff₀ hd0, one_div, inv_pow, inv_mul_eq_div, le_div_iff₀ (by positivity)]
        linarith
  calc _ ≤ ∑ a ∈ F, (S a : ℝ) * ∑ j ∈ Finset.range J, (1 / 2 : ℝ) ^ (j * p) *
        if ‖a - (x : ℂ)‖ ≤ 2 ^ (j + 1) * R then 1 else 0 :=
        Finset.sum_le_sum fun a ha => mul_le_mul_of_nonneg_left (hle a ha) (Nat.cast_nonneg _)
    _ = ∑ j ∈ Finset.range J, (1 / 2 : ℝ) ^ (j * p) *
        ∑ a ∈ F with ‖a - (x : ℂ)‖ ≤ 2 ^ (j + 1) * R, (S a : ℝ) := by
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun a _ => ?_
        split_ifs <;> ring
    _ ≤ ∑ j ∈ Finset.range J, A * 2 ^ σ * R ^ σ * θ ^ j := by
        refine Finset.sum_le_sum fun j _ => ?_
        have h2 := h x (2 ^ (j + 1) * R) (one_le_mul_of_one_le_of_one_le
          (one_le_pow₀ (by norm_num)) hR) F
        calc _ ≤ (1 / 2 : ℝ) ^ (j * p) * (A * (2 ^ (j + 1) * R) ^ σ) := by gcongr
          _ = _ := by
              rw [Real.mul_rpow (by positivity) hR0.le, ← Real.rpow_natCast 2 (j + 1),
                ← Real.rpow_mul (by norm_num), ← Real.rpow_natCast θ j, ← Real.rpow_mul (by norm_num),
                one_div, ← Real.rpow_natCast, Real.inv_rpow (by norm_num),
                ← Real.rpow_neg (by norm_num)]
              have : (2 : ℝ) ^ ((σ - p) * j) = 2 ^ (-((j * p : ℕ) : ℝ)) * 2 ^ (((j + 1 : ℕ) : ℝ) * σ) *
                  2 ^ (-σ) := by
                rw [← Real.rpow_add (by norm_num), ← Real.rpow_add (by norm_num)]
                congr 1; push_cast; ring
              rw [this, Real.rpow_neg (by norm_num) σ]
              have : (2 : ℝ) ^ σ ≠ 0 := by positivity
              field_simp
    _ ≤ A * 2 ^ σ * R ^ σ * (1 - θ)⁻¹ := by
        rw [← Finset.mul_sum]
        gcongr
        rw [← tsum_geometric_of_lt_one h0.le h1]
        exact (summable_geometric_of_lt_one h0.le h1).sum_le_tsum _ fun _ _ => by positivity
    _ = _ := by ring

end RapidDecay
