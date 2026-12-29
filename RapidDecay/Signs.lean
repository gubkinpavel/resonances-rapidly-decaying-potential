module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.Dimension.Finite
public import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# Balanced signs

The method of floating variables of Beck and Fiala: the points of a finite set in the plane get signs
such that the signed sums of quadratic polynomials over the cells of dyadic grids are bounded.
-/

@[expose] public section

noncomputable section

open Finset

namespace RapidDecay

/-- The monomials of degree at most two in the real coordinates. -/
def mono (a : ℂ) : Fin 6 → ℝ := ![1, a.re, a.im, a.re ^ 2, a.re * a.im, a.im ^ 2]

/-- Real polynomials of degree at most two in the real coordinates. -/
def IsQuad (T : ℂ → ℝ) : Prop := ∃ c : Fin 6 → ℝ, ∀ w, T w = ∑ i, c i * mono w i

theorem IsQuad.sub {T U : ℂ → ℝ} (hT : IsQuad T) (hU : IsQuad U) : IsQuad fun w => T w - U w := by
  obtain ⟨c, hc⟩ := hT
  obtain ⟨d, hd⟩ := hU
  exact ⟨fun i => c i - d i, fun w => by
    simp only [hc, hd, ← sum_sub_distrib, sub_mul]⟩

theorem isQuad_zero : IsQuad fun _ => 0 := ⟨0, fun w => by simp⟩

theorem mono_injective : Function.Injective mono := fun a b h =>
  Complex.ext (by simpa [mono] using congrFun h 1) (by simpa [mono] using congrFun h 2)

/-- One move of the floating variables. -/
theorem float_move {F : Finset ℂ} (hF : 6 < F.card) {t : ℂ → ℝ} (ht : ∀ a ∈ F, |t a| < 1) :
    ∃ d : ℂ → ℝ, (∀ i, ∑ a ∈ F, d a * mono a i = 0) ∧ (∀ a ∈ F, |t a + d a| ≤ 1) ∧
      ∃ a ∈ F, |t a + d a| = 1 := by
  classical
  have h1 : Module.finrank ℝ (Fin 6 → ℝ) < (F.image mono).card := by
    rw [card_image_of_injective _ mono_injective]; simpa using hF
  obtain ⟨f, hf, x, hx, hx0⟩ := Module.exists_nontrivial_relation_of_finrank_lt_card h1
  obtain ⟨a₀, ha₀, rfl⟩ := mem_image.1 hx
  rw [sum_image (mono_injective.injOn)] at hf
  set c : ℂ → ℝ := fun a => f (mono a)
  set l : ℂ → ℝ := fun a => if 0 < c a then (1 - t a) / c a else (-1 - t a) / c a
  obtain ⟨b, hb, hmin⟩ := (F.filter fun a => c a ≠ 0).exists_min_image l
    ⟨a₀, mem_filter.2 ⟨ha₀, hx0⟩⟩
  obtain ⟨hbF, hb0⟩ := mem_filter.1 hb
  have hl0 : 0 < l b := by
    have := abs_lt.1 (ht b hbF)
    simp only [l]; split_ifs with h
    · exact div_pos (by linarith) h
    · exact div_pos_of_neg_of_neg (by linarith) (lt_of_le_of_ne (not_lt.1 h) hb0)
  refine ⟨fun a => l b * c a, fun i => ?_, fun a ha => ?_, b, hbF, ?_⟩
  · have := congrFun hf i
    rw [Finset.sum_apply] at this
    simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at this
    simp only [mul_assoc, ← mul_sum]
    rw [show ∑ a ∈ F, c a * mono a i = 0 from this, mul_zero]
  · have h2 := abs_lt.1 (ht a ha)
    rcases eq_or_ne (c a) 0 with h0 | h0
    · simp only [h0, mul_zero, add_zero]; exact (ht a ha).le
    · have h3 := hmin a (mem_filter.2 ⟨ha, h0⟩)
      simp only [l] at h3 hl0 ⊢
      set L := if 0 < c b then (1 - t b) / c b else (-1 - t b) / c b
      split_ifs at h3 with h
      · rw [le_div_iff₀ h] at h3
        exact abs_le.2 ⟨by nlinarith, by linarith⟩
      · have h4 : c a < 0 := lt_of_le_of_ne (not_lt.1 h) h0
        rw [le_div_iff_of_neg h4] at h3
        exact abs_le.2 ⟨by linarith, by nlinarith⟩
  · simp only [l]; split_ifs with h
    · rw [div_mul_cancel₀ _ hb0]; simp
    · rw [div_mul_cancel₀ _ hb0]; simp

/-- `t'` keeps the values `±1` of `t`. -/
def Ext (t t' : ℂ → ℝ) : Prop := (∀ a, |t' a| ≤ 1) ∧ ∀ a, |t a| = 1 → t' a = t a

theorem Ext.trans {t u v : ℂ → ℝ} (h1 : Ext t u) (h2 : Ext u v) : Ext t v :=
  ⟨h2.1, fun a ha => by
    have := h1.2 a ha
    rw [h2.2 a (by rw [this]; exact ha), this]⟩

/-- All but six variables in a finite set can be fixed without changing the sums. -/
theorem float_set (S : Finset ℂ) (t : ℂ → ℝ) (ht : ∀ a, |t a| ≤ 1) :
    ∃ t' : ℂ → ℝ, Ext t t' ∧ (∀ i, ∑ a ∈ S, t' a * mono a i = ∑ a ∈ S, t a * mono a i) ∧
      (S.filter fun a => |t' a| ≠ 1).card ≤ 6 := by
  classical
  induction hn : (S.filter fun a => |t a| ≠ 1).card using Nat.strong_induction_on generalizing t with
  | _ n ih =>
    rcases Nat.lt_or_ge 6 n with h | h
    · set F := S.filter fun a => |t a| ≠ 1
      obtain ⟨d, h1, h2, b, hb, h3⟩ := float_move (F := F) (hn ▸ h) (t := t) fun a ha =>
        lt_of_le_of_ne (ht a) (mem_filter.1 ha).2
      set u : ℂ → ℝ := fun a => if a ∈ F then t a + d a else t a
      have hu : Ext t u := by
        refine ⟨fun a => ?_, fun a ha => ?_⟩
        · simp only [u]; split_ifs with h
          · exact h2 a h
          · exact ht a
        · exact ite_eq_right fun h : a ∈ F => (mem_filter.1 h).2 ha
      have hsum : ∀ i, ∑ a ∈ S, u a * mono a i = ∑ a ∈ S, t a * mono a i := fun i => by
        have e : ∀ a, u a * mono a i = t a * mono a i + if a ∈ F then d a * mono a i else 0 :=
          fun a => by simp only [u]; split_ifs <;> ring
        simp only [e, sum_add_distrib]
        rw [← sum_filter, show S.filter (· ∈ F) = F by ext a; simp [F], h1, add_zero]
      have hlt : (S.filter fun a => |u a| ≠ 1).card < n := by
        rw [← hn]
        refine card_lt_card ⟨fun a ha => ?_, fun h => ?_⟩
        · obtain ⟨ha1, ha2⟩ := mem_filter.1 ha
          refine mem_filter.2 ⟨ha1, fun h4 => ha2 ?_⟩
          rw [hu.2 a h4, h4]
        · refine (mem_filter.1 (h hb)).2 ?_
          simp only [u, ite_eq_left hb]; exact h3
      obtain ⟨t', h4, h5, h6⟩ := ih _ hlt u hu.1 rfl
      exact ⟨t', hu.trans h4, fun i => (h5 i).trans (hsum i), h6⟩
    · exact ⟨t, ⟨ht, fun _ _ => rfl⟩, fun _ => rfl, hn ▸ h⟩

/-- The cell of the grid of side `s 2^k` that contains `a`. -/
def cell (s : ℝ) (k : ℕ) (a : ℂ) : ℤ × ℤ := (⌊a.re / (s * 2 ^ k)⌋, ⌊a.im / (s * 2 ^ k)⌋)

theorem cell_succ (s : ℝ) (k : ℕ) (a : ℂ) :
    cell s (k + 1) a = ((cell s k a).1 / 2, (cell s k a).2 / 2) := by
  have h : ∀ x : ℝ, ⌊x / (s * 2 ^ (k + 1))⌋ = ⌊x / (s * 2 ^ k)⌋ / 2 := fun x => by
    have := Int.floor_div_natCast (x / (s * 2 ^ k)) 2
    rw [Nat.cast_ofNat, Nat.cast_ofNat] at this
    rw [← this]; congr 1; rw [div_div]; ring
  simp only [cell, h]

variable {B : Finset ℂ} {s : ℝ}

theorem level_step (k : ℕ) (t : ℂ → ℝ) (ht : ∀ a, |t a| ≤ 1)
    (h0 : ∀ m i, ∑ a ∈ B with cell s k a = m, t a * mono a i = 0) :
    ∃ t' : ℂ → ℝ, Ext t t' ∧ (∀ m i, ∑ a ∈ B with cell s k a = m, t' a * mono a i = 0) ∧
      ∀ m, ((B.filter fun a => cell s k a = m).filter fun a => |t' a| ≠ 1).card ≤ 6 := by
  classical
  choose u h1 h2 h3 using fun m => float_set (B.filter fun a => cell s k a = m) t ht
  refine ⟨fun a => u (cell s k a) a, ⟨fun a => (h1 _).1 a, fun a ha => (h1 _).2 a ha⟩,
    fun m i => ?_, fun m => ?_⟩
  · rw [← h0 m i, ← h2 m i]
    refine sum_congr rfl fun a ha => ?_
    simp only [(mem_filter.1 ha).2]
  · refine le_trans (le_of_eq ?_) (h3 m)
    congr 1
    refine filter_congr fun a ha => ?_
    simp only [(mem_filter.1 ha).2]

/-- **Balanced signs.** -/
theorem exists_signs (B : Finset ℂ) (s : ℝ) (n : ℕ) : ∃ ε : ℂ → ℝ, (∀ a, ε a = 1 ∨ ε a = -1) ∧
    ∀ k ≤ n, ∀ (m : ℤ × ℤ) (T : ℂ → ℝ) (K : ℝ), IsQuad T → 0 ≤ K →
      (∀ a ∈ B, cell s k a = m → |T a| ≤ K) →
      |∑ a ∈ B with cell s k a = m, ε a * T a| ≤ 12 * K := by
  classical
  -- the bound for all extensions of a state with zero sums and at most six free variables
  have good : ∀ (k : ℕ) (t : ℂ → ℝ), (∀ a, |t a| ≤ 1) →
      (∀ m i, ∑ a ∈ B with cell s k a = m, t a * mono a i = 0) →
      (∀ m, ((B.filter fun a => cell s k a = m).filter fun a => |t a| ≠ 1).card ≤ 6) →
      ∀ u, Ext t u → ∀ (m : ℤ × ℤ) (T : ℂ → ℝ) (K : ℝ), IsQuad T → 0 ≤ K →
      (∀ a ∈ B, cell s k a = m → |T a| ≤ K) →
      |∑ a ∈ B with cell s k a = m, u a * T a| ≤ 12 * K := by
    intro k t ht h0 h6 u hu m T K ⟨c, hc⟩ K0 hK
    have z : ∑ a ∈ B with cell s k a = m, t a * T a = 0 := by
      simp only [hc, mul_sum]
      rw [sum_comm]
      refine sum_eq_zero fun i _ => ?_
      have := h0 m i
      calc _ = c i * ∑ a ∈ B with cell s k a = m, t a * mono a i := by
            rw [mul_sum]; exact sum_congr rfl fun a _ => by ring
        _ = 0 := by rw [this, mul_zero]
    have e : ∑ a ∈ B with cell s k a = m, u a * T a =
        ∑ a ∈ (B.filter fun a => cell s k a = m).filter (fun a => |t a| ≠ 1), (u a - t a) * T a := by
      rw [← sub_zero (∑ a ∈ B with cell s k a = m, u a * T a), ← z, ← sum_sub_distrib]
      rw [sum_filter (fun a => |t a| ≠ 1)]
      refine sum_congr rfl fun a _ => ?_
      split_ifs with h
      · ring
      · rw [hu.2 a (not_not.1 h)]; ring
    rw [e]
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_card_nsmul _ _ (2 * K) fun a ha => ?_).trans ?_)
    · obtain ⟨h1, -⟩ := mem_filter.1 ha
      obtain ⟨h2, h3⟩ := mem_filter.1 h1
      rw [abs_mul]
      have h4 : |u a - t a| ≤ 2 := (abs_sub _ _).trans (by linarith [hu.1 a, ht a])
      exact mul_le_mul h4 (hK a h2 h3) (abs_nonneg _) (by norm_num)
    · rw [nsmul_eq_mul]
      have : ((((B.filter fun a => cell s k a = m).filter fun a => |t a| ≠ 1).card : ℕ) : ℝ) ≤ 6 := by
        exact_mod_cast h6 m
      nlinarith
  have main : ∀ n : ℕ, ∃ t : ℂ → ℝ, (∀ a, |t a| ≤ 1) ∧
      (∀ m i, ∑ a ∈ B with cell s n a = m, t a * mono a i = 0) ∧
      ∀ k ≤ n, ∀ u, Ext t u → ∀ (m : ℤ × ℤ) (T : ℂ → ℝ) (K : ℝ), IsQuad T → 0 ≤ K →
        (∀ a ∈ B, cell s k a = m → |T a| ≤ K) →
        |∑ a ∈ B with cell s k a = m, u a * T a| ≤ 12 * K := by
    intro n
    induction n with
    | zero =>
      obtain ⟨t, h1, h2, h3⟩ := level_step (B := B) (s := s) 0 (fun _ => 0) (by simp) (by simp)
      exact ⟨t, h1.1, h2, fun k hk => Nat.le_zero.1 hk ▸ good 0 t h1.1 h2 h3⟩
    | succ n ih =>
      obtain ⟨t, h1, h2, h3⟩ := ih
      have h4 : ∀ m i, ∑ a ∈ B with cell s (n + 1) a = m, t a * mono a i = 0 := fun m i => by
        rw [← sum_fiberwise_of_maps_to (t := B.image (cell s n)) (g := cell s n)
          (fun a ha => mem_image_of_mem _ (mem_filter.1 ha).1)]
        refine sum_eq_zero fun p _ => ?_
        by_cases hp : (p.1 / 2, p.2 / 2) = m
        · rw [← h2 p i]
          congr 1
          ext a
          simp only [mem_filter, cell_succ]
          constructor
          · rintro ⟨⟨h, -⟩, h'⟩; exact ⟨h, h'⟩
          · rintro ⟨h, h'⟩; exact ⟨⟨h, by rw [h']; exact hp⟩, h'⟩
        · refine sum_eq_zero fun a ha => absurd ?_ hp
          simp only [mem_filter, cell_succ] at ha
          rw [← ha.2]; exact ha.1.2
      obtain ⟨t', h5, h6, h7⟩ := level_step (B := B) (s := s) (n + 1) t h1 h4
      refine ⟨t', h5.1, h6, fun k hk u hu => ?_⟩
      rcases Nat.lt_or_ge n k with h | h
      · obtain rfl : k = n + 1 := by omega
        exact good _ t' h5.1 h6 h7 u hu
      · exact h3 k h u (h5.trans hu)
  obtain ⟨t, h1, -, h3⟩ := main n
  refine ⟨fun a => if |t a| = 1 then t a else 1, fun a => ?_, fun k hk => h3 k hk _
    ⟨fun a => ?_, fun a ha => ite_eq_left ha⟩⟩
  · beta_reduce; split_ifs with h
    · exact (abs_eq zero_le_one).1 h
    · exact Or.inl rfl
  · beta_reduce; split_ifs with h
    · exact h.le
    · simp

end RapidDecay
