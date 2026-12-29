module

public import RapidDecay.SignSum
public import Mathlib.Algebra.Order.Floor.Ring

/-!
# The discrepancy bound

Telescoping of Taylor polynomials over dyadic grids: the balanced sum of a function supported in a
disc of radius `2r` is bounded by its supremum and by its third derivatives.
-/

@[expose] public section

noncomputable section

open Finset

namespace RapidDecay

/-- The signs `ε` are balanced on `B` for the grids of sides `s 2^k`, `k ≤ n`. -/
def Balanced (B : Finset ℂ) (ε : ℂ → ℝ) (s : ℝ) (n : ℕ) : Prop :=
  (∀ a, ε a = 1 ∨ ε a = -1) ∧
    ∀ k ≤ n, ∀ (m : ℤ × ℤ) (T : ℂ → ℝ) (K : ℝ), IsQuad T → 0 ≤ K →
      (∀ a ∈ B, cell s k a = m → |T a| ≤ K) → |∑ a ∈ B with cell s k a = m, ε a * T a| ≤ 12 * K

/-- The lower left corner of a cell. -/
def corner (s : ℝ) (k : ℕ) (p : ℤ × ℤ) : ℂ := ⟨p.1 * (s * 2 ^ k), p.2 * (s * 2 ^ k)⟩

theorem norm_sub_corner {s : ℝ} (hs : 0 < s) (k : ℕ) (a : ℂ) :
    ‖a - corner s k (cell s k a)‖ ≤ 2 * (s * 2 ^ k) := by
  have hl : 0 < s * 2 ^ k := by positivity
  have h : ∀ x : ℝ, |x - ⌊x / (s * 2 ^ k)⌋ * (s * 2 ^ k)| ≤ s * 2 ^ k := fun x => by
    have h1 := Int.floor_le (x / (s * 2 ^ k))
    have h2 := Int.lt_floor_add_one (x / (s * 2 ^ k))
    rw [le_div_iff₀ hl] at h1
    rw [div_lt_iff₀ hl] at h2
    exact abs_le.2 ⟨by linarith, by linarith⟩
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  have h1 := h a.re
  have h2 := h a.im
  simp only [corner, cell, Complex.sub_re, Complex.sub_im]
  linarith

theorem norm_corner_succ {s : ℝ} (hs : 0 < s) (k : ℕ) (p : ℤ × ℤ) :
    ‖corner s k p - corner s (k + 1) (p.1 / 2, p.2 / 2)‖ ≤ 2 * (s * 2 ^ k) := by
  have hl : 0 < s * 2 ^ k := by positivity
  have h : ∀ x : ℤ, |(x : ℝ) * (s * 2 ^ k) - (x / 2 : ℤ) * (s * 2 ^ (k + 1))| ≤ s * 2 ^ k := fun x => by
    have h1 : (0 : ℤ) ≤ x - 2 * (x / 2) := by omega
    have h2 : x - 2 * (x / 2) ≤ 1 := by omega
    have h1' : (0 : ℝ) ≤ x - 2 * (x / 2 : ℤ) := by exact_mod_cast h1
    have h2' : (x : ℝ) - 2 * (x / 2 : ℤ) ≤ 1 := by exact_mod_cast h2
    have e : (x : ℝ) * (s * 2 ^ k) - (x / 2 : ℤ) * (s * 2 ^ (k + 1)) =
        (x - 2 * (x / 2 : ℤ)) * (s * 2 ^ k) := by ring
    rw [e, abs_of_nonneg (by positivity)]
    exact mul_le_of_le_one_left hl.le h2'
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  have h1 := h p.1
  have h2 := h p.2
  simp only [corner, Complex.sub_re, Complex.sub_im]
  linarith

variable {B : Finset ℂ} {ε : ℂ → ℝ} {s r : ℝ} {n : ℕ}

theorem near_cells (x : ℝ) {l : ℝ} (hl : 0 < l) (hr : l ≤ r) :
    ((Icc ⌈(x - 5 * r) / l⌉ ⌊(x + 5 * r) / l⌋).card : ℝ) ≤ 11 * (r / l) ∧
      ∀ m : ℤ, m ∉ Icc ⌈(x - 5 * r) / l⌉ ⌊(x + 5 * r) / l⌋ → 5 * r ≤ |m * l - x| := by
  constructor
  · rw [Int.card_Icc]
    have h1 : 1 ≤ r / l := (one_le_div hl).2 hr
    have h2 := Int.floor_le ((x + 5 * r) / l)
    have h3 := Int.le_ceil ((x - 5 * r) / l)
    have h4 : (x + 5 * r) / l - (x - 5 * r) / l = 10 * (r / l) := by ring
    have h5 : (((⌊(x + 5 * r) / l⌋ + 1 - ⌈(x - 5 * r) / l⌉).toNat : ℤ) : ℝ) ≤ 11 * (r / l) := by
      rw [Int.toNat_eq_max]
      push_cast
      exact max_le (by linarith) (by linarith)
    exact_mod_cast h5
  · intro m hm
    rw [mem_Icc, not_and_or, not_le, not_le, Int.lt_ceil, Int.floor_lt, lt_div_iff₀ hl,
      div_lt_iff₀ hl] at hm
    rcases hm with h | h
    · exact le_abs.2 (Or.inr (by linarith))
    · exact le_abs.2 (Or.inl (by linarith))

theorem cells_sum (h : Balanced B ε s n) (hs : 0 < s) {k : ℕ} (hk : k ≤ n) (hr : s * 2 ^ k ≤ r)
    (z : ℂ) {U : ℤ × ℤ → ℂ → ℝ} (hU : ∀ p, IsQuad (U p)) {K : ℝ} (K0 : 0 ≤ K)
    (hK : ∀ a ∈ B, |U (cell s k a) a| ≤ K)
    (h0 : ∀ p, 5 * r ≤ ‖corner s k p - z‖ → ∀ w, U p w = 0) :
    |∑ a ∈ B, ε a * U (cell s k a) a| ≤ (11 * (r / (s * 2 ^ k))) ^ 2 * (12 * K) := by
  classical
  set l := s * 2 ^ k
  have hl : 0 < l := by positivity
  obtain ⟨c1, m1⟩ := near_cells z.re hl hr
  obtain ⟨c2, m2⟩ := near_cells z.im hl hr
  set N := Icc ⌈(z.re - 5 * r) / l⌉ ⌊(z.re + 5 * r) / l⌋ ×ˢ Icc ⌈(z.im - 5 * r) / l⌉ ⌊(z.im + 5 * r) / l⌋
  rw [← sum_fiberwise_of_maps_to (t := B.image (cell s k)) (g := cell s k)
    (fun a ha => mem_image_of_mem _ ha)]
  have h1 : ∀ p, |∑ a ∈ B with cell s k a = p, ε a * U (cell s k a) a| ≤
      if p ∈ N then 12 * K else 0 := fun p => by
    have e : ∑ a ∈ B with cell s k a = p, ε a * U (cell s k a) a =
        ∑ a ∈ B with cell s k a = p, ε a * U p a :=
      sum_congr rfl fun a ha => by rw [(mem_filter.1 ha).2]
    rw [e]
    split_ifs with hp
    · exact h.2 k hk p _ K (hU p) K0 fun a ha hap => hap ▸ hK a ha
    · have hf : 5 * r ≤ ‖corner s k p - z‖ := by
        rw [mem_product, not_and_or] at hp
        rcases hp with hp | hp
        · refine (m1 _ hp).trans ?_
          simpa [corner] using Complex.abs_re_le_norm (corner s k p - z)
        · refine (m2 _ hp).trans ?_
          simpa [corner] using Complex.abs_im_le_norm (corner s k p - z)
      simp [h0 p hf]
  calc _ ≤ ∑ p ∈ B.image (cell s k), if p ∈ N then 12 * K else 0 :=
        (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun p _ => h1 p)
    _ = ∑ p ∈ (B.image (cell s k)).filter (· ∈ N), 12 * K := by rw [sum_filter]
    _ ≤ ∑ p ∈ N, 12 * K := sum_le_sum_of_subset_of_nonneg
        (fun p hp => (mem_filter.1 hp).2) fun _ _ _ => by positivity
    _ = N.card * (12 * K) := by rw [sum_const, nsmul_eq_mul]
    _ ≤ _ := by
        gcongr
        rw [card_product, Nat.cast_mul, sq]
        exact mul_le_mul c1 c2 (Nat.cast_nonneg _) ((Nat.cast_nonneg _).trans c1)

/-- Taylor polynomials in the cells, equal to zero far from the support. -/
theorem exists_cell_polys (hs : 0 < s) {f : ℂ → ℝ} {M : ℝ} (M0 : 0 ≤ M) (hf : Quad3 f M) (z : ℂ)
    (h0 : ∀ w, 2 * r ≤ ‖w - z‖ → f w = 0) :
    ∃ U : ℕ → ℤ × ℤ → ℂ → ℝ, (∀ k p, IsQuad (U k p)) ∧
      (∀ k a, |f a - U k (cell s k a) a| ≤ 8 * M * (s * 2 ^ k) ^ 3) ∧
      ∀ k p, 2 * r + 2 * (s * 2 ^ k) ≤ ‖corner s k p - z‖ → ∀ w, U k p w = 0 := by
  classical
  choose T hT hTf using hf
  refine ⟨fun k p w => if 2 * r + 2 * (s * 2 ^ k) ≤ ‖corner s k p - z‖ then 0 else
    T (corner s k p) w, fun k p => ?_, fun k a => ?_, fun k p h w => ite_eq_left h⟩
  · by_cases h : 2 * r + 2 * (s * 2 ^ k) ≤ ‖corner s k p - z‖
    · simp only [h, ite_true]; exact isQuad_zero
    · simp only [h, ite_false]; exact hT _
  · have h1 := norm_sub_corner hs k a
    beta_reduce
    split_ifs with h
    · have : f a = 0 := h0 a (by
        have := norm_sub_le_norm_sub_add_norm_sub (corner s k (cell s k a)) a z
        rw [norm_sub_rev] at h1
        linarith)
      rw [this, sub_zero, abs_zero]; positivity
    · refine (hTf _ a).trans ?_
      calc M * ‖a - corner s k (cell s k a)‖ ^ 3 ≤ M * (2 * (s * 2 ^ k)) ^ 3 := by gcongr
        _ = _ := by ring

/-- One step of the telescoping sum. -/
theorem cell_step (h : Balanced B ε s n) (hs : 0 < s) {f : ℂ → ℝ} {M : ℝ} (M0 : 0 ≤ M) (z : ℂ)
    {U : ℕ → ℤ × ℤ → ℂ → ℝ} (hUq : ∀ k p, IsQuad (U k p))
    (hUf : ∀ k a, |f a - U k (cell s k a) a| ≤ 8 * M * (s * 2 ^ k) ^ 3)
    (hU0 : ∀ k p, 2 * r + 2 * (s * 2 ^ k) ≤ ‖corner s k p - z‖ → ∀ w, U k p w = 0)
    {k : ℕ} (hk : k ≤ n) {l : ℝ} (hl : l = s * 2 ^ k) (h2l : 2 * l ≤ r) :
    |∑ a ∈ B, ε a * U k (cell s k a) a - ∑ a ∈ B, ε a * U (k + 1) (cell s (k + 1) a) a| ≤
      104544 * M * r ^ 2 * l := by
  have l0 : 0 < l := by rw [hl]; positivity
  have hl' : s * 2 ^ (k + 1) = 2 * l := by rw [hl]; ring
  have e : ∑ a ∈ B, ε a * U k (cell s k a) a - ∑ a ∈ B, ε a * U (k + 1) (cell s (k + 1) a) a =
      ∑ a ∈ B, ε a * (fun p w => U k p w - U (k + 1) (p.1 / 2, p.2 / 2) w) (cell s k a) a := by
    rw [← sum_sub_distrib]
    refine sum_congr rfl fun a _ => ?_
    rw [cell_succ]; ring
  rw [e]
  refine (cells_sum (r := r) h hs hk (by rw [← hl]; linarith) z
    (U := fun p w => U k p w - U (k + 1) (p.1 / 2, p.2 / 2) w)
    (fun p => (hUq _ _).sub (hUq _ _)) (K := 72 * M * l ^ 3) (by positivity) (fun a _ => ?_)
    fun p hp w => ?_).trans (le_of_eq ?_)
  · have h1 := hUf k a
    have h2 := hUf (k + 1) a
    rw [cell_succ, hl'] at h2
    rw [← hl] at h1
    have h3 := abs_sub_le (U k (cell s k a) a) (f a)
      (U (k + 1) ((cell s k a).1 / 2, (cell s k a).2 / 2) a)
    rw [abs_sub_comm _ (f a)] at h3
    have h4 : 8 * M * (2 * l) ^ 3 = 64 * M * l ^ 3 := by ring
    linarith
  · have h1 := norm_corner_succ hs k p
    have h2 := norm_sub_le_norm_sub_add_norm_sub (corner s k p) (corner s (k + 1) (p.1 / 2, p.2 / 2)) z
    rw [← hl] at h1
    rw [hU0 k p (by rw [← hl]; linarith), hU0 (k + 1) _ (by rw [hl']; linarith), sub_zero]
  · rw [← hl]; field_simp; ring

/-- **The discrepancy bound.** -/
theorem discrepancy (h : Balanced B ε s n) (hs : 0 < s) {j : ℕ} (hj : j ≤ n) (hr : r = s * 2 ^ j)
    {f : ℂ → ℝ} {M K : ℝ} (M0 : 0 ≤ M) (hf : Quad3 f M) (hK : ∀ w, |f w| ≤ K) (z : ℂ)
    (h0 : ∀ w, 2 * r ≤ ‖w - z‖ → f w = 0) :
    |∑ a ∈ B, ε a * f a| ≤ 150000 * (K + M * r ^ 3) + B.card * (8 * M * s ^ 3) := by
  have K0 : 0 ≤ K := (abs_nonneg _).trans (hK 0)
  have r0 : 0 < r := by rw [hr]; positivity
  obtain ⟨U, hUq, hUf, hU0⟩ := exists_cell_polys hs M0 hf z h0
  obtain ⟨S, hS⟩ : ∃ S : ℕ → ℝ, ∀ k, S k = ∑ a ∈ B, ε a * U k (cell s k a) a := ⟨_, fun _ => rfl⟩
  have tele : ∀ k ≤ j, |S 0 - S k| ≤ 104544 * M * r ^ 2 * (s * 2 ^ k) := fun k => by
    induction k with
    | zero => intro _; rw [sub_self, abs_zero]; positivity
    | succ k ih =>
      intro hk
      have h1 := ih (by omega)
      have h2 := cell_step h hs M0 z hUq hUf hU0 (k := k) (by omega) rfl (by
        rw [hr, show 2 * (s * 2 ^ k) = s * 2 ^ (k + 1) by ring]
        gcongr
        norm_num)
      rw [← hS, ← hS] at h2
      have h3 := abs_sub_le (S 0) (S k) (S (k + 1))
      calc _ ≤ 104544 * M * r ^ 2 * (s * 2 ^ k) + 104544 * M * r ^ 2 * (s * 2 ^ k) := by linarith
        _ = _ := by ring
  have top : |S j| ≤ 1452 * (K + 8 * M * r ^ 3) := by
    rw [hS]
    refine (cells_sum h hs hj hr.symm.le z (hUq j) (K := K + 8 * M * r ^ 3) (by positivity)
      (fun a _ => ?_) fun p hp w => hU0 j p (by rw [← hr]; linarith) w).trans (le_of_eq ?_)
    · have h1 := hUf j a
      have h2 := hK a
      have h3 := abs_sub_abs_le_abs_sub (U j (cell s j a) a) (f a)
      rw [abs_sub_comm, ← hr] at h1
      rw [abs_sub_comm] at h1
      rw [abs_sub_comm] at h3
      linarith
    · rw [← hr, div_self r0.ne']; ring
  have bot : |∑ a ∈ B, ε a * f a - S 0| ≤ B.card * (8 * M * s ^ 3) := by
    rw [hS, ← sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_card_nsmul _ _ _ fun a _ => ?_).trans
      (le_of_eq (nsmul_eq_mul _ _)))
    rw [← mul_sub, abs_mul]
    have h1 : |ε a| = 1 := by rcases h.1 a with h | h <;> rw [h] <;> simp
    rw [h1, one_mul]
    simpa using hUf 0 a
  have t := tele j le_rfl
  have f1 := abs_sub_le (∑ a ∈ B, ε a * f a) (S 0) 0
  have f2 := abs_sub_le (S 0) (S j) 0
  simp only [sub_zero] at f1 f2
  have e : 104544 * M * r ^ 2 * (s * 2 ^ j) = 104544 * (M * r ^ 3) := by rw [← hr]; ring
  have p3 : 0 ≤ M * r ^ 3 := by positivity
  linarith

end RapidDecay
