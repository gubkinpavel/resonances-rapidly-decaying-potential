module

public import RapidDecay.ChangeIff

/-!
# Corollary 1.9: moving a pair of resonances
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Complex Set Topology
open scoped ComplexConjugate

namespace RapidDecay

variable {V W : ℝ → ℝ} {a b : ℂ} {𝒞 : (ℝ → ℝ) → Prop}

theorem symm_pair (a : ℂ) : SymmFin {a, -conj a} := by
  rw [SymmFin]
  simp only [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton, map_neg, conj_conj,
    neg_neg]
  exact Multiset.pair_comm _ _

theorem powerDiff_pair (a b : ℂ) : powerDiff {a, -conj a} {b, -conj b} 2 =
    ((2 * ((b ^ 2).re - (a ^ 2).re) : ℝ) : ℂ) := by
  have h : ∀ z : ℂ, z ^ 2 + (-conj z) ^ 2 = ((2 * (z ^ 2).re : ℝ) : ℂ) := fun z => by
    rw [neg_sq, ← map_pow, add_conj]
  simp only [powerDiff, Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton,
    Multiset.sum_cons, Multiset.sum_singleton, h]
  push_cast; ring

/-- The function `ϱ` of two pairs. -/
theorem changeRho_pair (a b k : ℂ) : changeRho {a, -conj a} {b, -conj b} k =
    (k ^ 2 - b ^ 2) * (k ^ 2 - conj b ^ 2) / ((k ^ 2 - a ^ 2) * (k ^ 2 - conj a ^ 2)) := by
  simp only [changeRho, changeR, Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton,
    Multiset.prod_cons, Multiset.prod_singleton, Multiset.card_cons, Multiset.card_singleton,
    sub_self, zpow_zero, one_mul]
  rw [div_mul_div_comm]
  congr 1 <;> ring

theorem mul_conj_real (r : ℝ) (b : ℂ) :
    ((r : ℂ) - b ^ 2) * (r - conj b ^ 2) = (‖(r : ℂ) - b ^ 2‖ ^ 2 : ℝ) := by
  rw [← normSq_eq_norm_sq, ← mul_conj, map_sub, conj_ofReal, map_pow]

theorem norm_sq_pair (r : ℝ) (b : ℂ) :
    ‖(r : ℂ) - b ^ 2‖ ^ 2 = r ^ 2 - 2 * (b ^ 2).re * r + ‖b‖ ^ 4 := by
  have h : ‖b‖ ^ 4 = ‖b ^ 2‖ ^ 2 := by rw [norm_pow]; ring
  rw [h, ← normSq_eq_norm_sq, ← normSq_eq_norm_sq, normSq_apply, normSq_apply, sub_re, sub_im,
    ofReal_re, ofReal_im]
  ring

/-- Values of `ϱ` at the points with real `k²`. -/
theorem changeRho_pair_real (a b : ℂ) {k : ℂ} {r : ℝ} (hk : k ^ 2 = r) :
    changeRho {a, -conj a} {b, -conj b} k =
      (‖(r : ℂ) - b ^ 2‖ ^ 2 / ‖(r : ℂ) - a ^ 2‖ ^ 2 : ℝ) := by
  rw [changeRho_pair, hk, mul_conj_real, mul_conj_real, ofReal_div]

theorem pair_den_pos (ha : a.im ≠ 0) (ha' : a.re ≠ 0) (r : ℝ) : 0 < ‖(r : ℂ) - a ^ 2‖ ^ 2 := by
  have : (r : ℂ) - a ^ 2 ≠ 0 := fun h => by
    have := congrArg Complex.im h
    simp only [sub_im, ofReal_im, zero_im, sq, mul_im] at this
    have : a.re * a.im = 0 := by linarith
    exact (mul_ne_zero ha' ha) this
  positivity

theorem im_ne_of_resLow (ha : resLow V a ≠ 0) : a.im < 0 ∧ res V a ≠ 0 := by
  rw [resLow] at ha
  split_ifs at ha with h
  · exact ⟨h, ha⟩
  · exact absurd rfl ha

theorem pair_le_res (hE : EM V) (ha : resLow V a ≠ 0) (ha' : a.re ≠ 0) (z : ℂ) :
    ({a, -conj a} : Multiset ℂ).count z ≤ res V z := by
  obtain ⟨-, h1⟩ := im_ne_of_resLow ha
  have h2 : res V (-conj a) ≠ 0 := by
    have := res_symm hE a
    rwa [← this] at h1
  have h3 : a ≠ -conj a := fun h => ha' (by
    have := congrArg Complex.re h
    simp at this
    linarith)
  rw [Multiset.insert_eq_cons, Multiset.count_cons, Multiset.count_singleton]
  split_ifs with h4 h5 h5
  · exact absurd (h5.symm.trans h4) h3
  · rw [h4]; omega
  · rw [h5]; omega
  · omega

theorem mem_pair_im (hb : b.im < 0) : ∀ z ∈ ({b, -conj b} : Multiset ℂ), z.im < 0 := fun z hz => by
  rcases Multiset.mem_cons.1 hz with rfl | h
  · exact hb
  · rw [Multiset.mem_singleton.1 h]; simpa using hb

theorem changeCondition_pair (hE : EM V) (h2 : (b ^ 2).re = (a ^ 2).re) :
    ChangeCondition V {a, -conj a} {b, -conj b} ↔ ∀ x : ℝ, 0 < x →
      4 * x ^ 2 ≤ ‖(x : ℂ) ^ 2 - b ^ 2‖ ^ 2 / ‖(x : ℂ) ^ 2 - a ^ 2‖ ^ 2 *
        ‖jostFunction V x‖ ^ 2 := by
  have h3 : ∀ x : ℝ, (changeRho {a, -conj a} {b, -conj b} x).re =
      ‖(x : ℂ) ^ 2 - b ^ 2‖ ^ 2 / ‖(x : ℂ) ^ 2 - a ^ 2‖ ^ 2 := fun x => by
    rw [changeRho_pair_real a b (r := x ^ 2) (by push_cast; rfl), ofReal_re]
    push_cast; rfl
  rw [ChangeCondition]
  simp only [h3]
  refine ⟨fun h => h.2.2, fun h => ⟨?_, ?_, h⟩⟩
  · have := ordZero_le_one hE
    simp only [Multiset.insert_eq_cons, Multiset.card_cons, Multiset.card_singleton]
    omega
  · rw [powerDiff_pair, h2, sub_self, mul_zero, ofReal_zero]

/-- Outward moves preserve the gap condition. -/
theorem changeGap_pair (hE : EM V) (ha : a.im < 0) (ha' : a.re ≠ 0) (hb : b.im < 0)
    (h2 : (b ^ 2).re = (a ^ 2).re) (hab : ‖a‖ < ‖b‖) :
    ChangeGap V {a, -conj a} {b, -conj b} := by
  obtain ⟨K, hK, s⟩ := exists_scatData hE
  refine ⟨K, s.pos, fun z hz => ?_, fun κ' h' κ h hlt hn => ?_⟩
  · have hz0 : z ≠ 0 := by rintro rfl; simp at hz
    have n : ∀ {b : ℂ}, b.im < 0 → ({b, -conj b} : Multiset ℂ).count z = 0 := fun hb =>
      Multiset.count_eq_zero_of_notMem fun h => by linarith [mem_pair_im hb z h]
    rw [n ha, n hb, zero_add, add_zero]
    split_ifs with hc
    · have e : z = (z.im : ℂ) * I := by apply Complex.ext <;> simp [hc.1]
      have h1 : wJ (cpx V) z = 0 := by rw [e]; exact ((hK _).1 hc.2).2
      exact (res_upper_spec hE hz.le (by rwa [Ne, res_eq_zero_iff hE hz0, not_not])).2.2
    · by_contra h1
      have h2 := (res_upper_spec hE hz.le h1).2.1
      rw [← Ne, Ne, res_eq_zero_iff hE hz0, not_not] at h1
      obtain ⟨κ, hκ, rfl⟩ := s.zeros z hz h1
      exact hc (by simpa using hκ)
  · obtain ⟨y, y1, y2, y3⟩ := interlaced_wU hE hK κ' h' κ h hlt hn
    set r : ℝ → ℝ := fun t => ‖((-t ^ 2 : ℝ) : ℂ) - b ^ 2‖ ^ 2 / ‖((-t ^ 2 : ℝ) : ℂ) - a ^ 2‖ ^ 2
    have hr : ∀ t : ℝ, changeRho {a, -conj a} {b, -conj b} (t * I) = (r t : ℂ) := fun t =>
      changeRho_pair_real a b (by rw [mul_pow, I_sq]; push_cast; ring)
    have cr : Continuous r := by
      have h1 : ∀ c : ℂ, Continuous fun t : ℝ => ‖((-t ^ 2 : ℝ) : ℂ) - c ^ 2‖ ^ 2 := fun c => by
        fun_prop
      exact (h1 b).div (h1 a) fun t => (pair_den_pos ha.ne ha' _).ne'
    have r1 : ∀ t, 1 < r t := fun t => by
      rw [one_lt_div (pair_den_pos ha.ne ha' _), norm_sq_pair, norm_sq_pair, h2]
      have := pow_lt_pow_left₀ hab (norm_nonneg a) (n := 4) (by norm_num)
      linarith
    have him : ∀ t : ℝ, (wU V (t * I)).im = 0 := fun t => by
      have h1 := wJ_conj V (t * I)
      have h3 := wJ_conj V (-(t * I))
      have e1 : -conj ((t : ℂ) * I) = t * I := by simp
      have e2 : -conj (-((t : ℂ) * I)) = -(t * I) := by simp
      rw [e1] at h1
      rw [e2] at h3
      rw [← conj_eq_iff_im, wU, map_mul, ← h1, ← h3]
    set F : ℝ → ℝ := fun t => r t * (wU V (t * I)).re + 4 * t ^ 2 with hF
    have cF : Continuous F := by
      have := (differentiable_wU hE).continuous
      fun_prop
    have hF0 : ∀ κ ∈ K, 0 < F κ := fun κ hκ => by
      have h1 : wU V (κ * I) = 0 := by rw [wU, ((hK κ).1 hκ).2, zero_mul]
      have := s.pos κ hκ
      simp only [hF, h1, zero_re, mul_zero, zero_add]
      positivity
    have hy : 0 < y := (s.pos κ' h').trans y1
    have hFy : F y < 0 := by
      have h1 : (wU V (y * I)).re = -(4 * y ^ 2) := by
        have := congrArg Complex.re y3
        rw [show (4 * (y : ℂ) ^ 2) = ((4 * y ^ 2 : ℝ) : ℂ) by push_cast; ring, add_re, ofReal_re,
          zero_re] at this
        linarith
      simp only [hF, h1]
      nlinarith [r1 y, sq_pos_of_pos hy]
    obtain ⟨t, ht, ht0⟩ := intermediate_value_Icc' y1.le cF.continuousOn
      ⟨hFy.le, (hF0 κ' h').le⟩
    have t1 : κ' < t := lt_of_le_of_ne ht.1 fun h => by
      rw [← h] at ht0; exact (hF0 κ' h').ne' ht0
    refine ⟨t, t1, ht.2.trans_lt y2, ?_⟩
    have hc : Continuous fun t : ℝ => (r t : ℂ) * wU V (t * I) + 4 * (t : ℂ) ^ 2 := by
      have := (differentiable_wU hE).continuous
      fun_prop
    have h1 := (hc.tendsto t).mono_left (nhdsWithin_le_nhds (s := {t}ᶜ))
    have h3 : (r t : ℂ) * wU V (t * I) + 4 * (t : ℂ) ^ 2 = 0 := by
      rw [show wU V (t * I) = ((wU V (t * I)).re : ℂ) from
        Complex.ext (by simp) (by simp [him])]
      exact_mod_cast ht0
    rw [h3] at h1
    refine h1.congr fun u => ?_
    rw [hr, jostFunction_eq hE, wU]

/-- **Corollary 1.9.** -/
theorem change_pair' (h𝒞 : IsClass 𝒞) (hV : 𝒞 V) (ha : resLow V a ≠ 0) (ha' : a.re ≠ 0)
    (hb : b.im < 0) :
    ((∃ W : ℝ → ℝ, 𝒞 W ∧ IsChange V W {a, -conj a} {b, -conj b}) → (b ^ 2).re = (a ^ 2).re) ∧
    ((b ^ 2).re = (a ^ 2).re → ‖a‖ < ‖b‖ →
      ∃ W : ℝ → ℝ, 𝒞 W ∧ IsChange V W {a, -conj a} {b, -conj b}) ∧
    (NoEigenvalues V → (b ^ 2).re = (a ^ 2).re → ‖b‖ < ‖a‖ →
      ((∃ W : ℝ → ℝ, 𝒞 W ∧ IsChange V W {a, -conj a} {b, -conj b}) ↔
        ∀ x : ℝ, 0 < x → ‖a‖ ^ 4 - ‖b‖ ^ 4 ≤
          ‖(x : ℂ) ^ 2 - a ^ 2‖ ^ 2 * (1 - 4 * x ^ 2 / ‖jostFunction V x‖ ^ 2))) := by
  have hE := h𝒞.em hV
  have hA := pair_le_res hE ha ha'
  have hai := (im_ne_of_resLow ha).1
  have e : ∀ x : ℝ, ((x : ℂ) ^ 2) = ((x ^ 2 : ℝ) : ℂ) := fun x => by push_cast; rfl
  have hd : (b ^ 2).re = (a ^ 2).re → ∀ x : ℝ, ‖(x : ℂ) ^ 2 - b ^ 2‖ ^ 2 =
      ‖(x : ℂ) ^ 2 - a ^ 2‖ ^ 2 - (‖a‖ ^ 4 - ‖b‖ ^ 4) := fun h2 x => by
    rw [e, norm_sq_pair, norm_sq_pair, h2]; ring
  refine ⟨?_, fun h2 hab => ?_, fun eV h2 _ => ?_⟩
  · rintro ⟨W, hW, h⟩
    have h1 := (changeCondition_of h𝒞 hV hW (fun h => lt_irrefl _ (mem_pair_im hb 0 h))
      (fun a h => (mem_pair_im hai a h).ne) h).2.1
    rw [powerDiff_pair] at h1
    have : 2 * ((b ^ 2).re - (a ^ 2).re) = 0 := by exact_mod_cast h1
    linarith
  · refine exists_change_class h𝒞 hV hA (fun z h => (mem_pair_im hb z h).ne) (symm_pair a)
      (symm_pair b) ((changeCondition_pair hE h2).2 fun x hx => ?_)
      (changeGap_pair hE hai ha' hb h2 hab)
    have h3 := four_sq_le_norm_wJ hE x
    rw [jostFunction_eq hE]
    refine h3.trans (le_mul_of_one_le_left (by positivity) ?_)
    have h4 := pair_den_pos hai.ne ha' (x ^ 2)
    rw [← e] at h4
    rw [one_le_div h4, hd h2]
    have := pow_lt_pow_left₀ hab (norm_nonneg a) (n := 4) (by norm_num)
    linarith
  · rw [change_iff' h𝒞 hV eV hA (mem_pair_im hb) (symm_pair a) (symm_pair b),
      changeCondition_pair hE h2]
    refine forall₂_congr fun x hx => ?_
    have h3 := four_sq_le_norm_wJ hE x
    rw [← jostFunction_eq hE] at h3
    have h4 := pair_den_pos hai.ne ha' (x ^ 2)
    rw [← e] at h4
    have h5 : 0 < ‖jostFunction V x‖ ^ 2 := lt_of_lt_of_le (by positivity) h3
    rw [hd h2, div_mul_eq_mul_div, le_div_iff₀ h4,
      show ‖(x : ℂ) ^ 2 - a ^ 2‖ ^ 2 * (1 - 4 * x ^ 2 / ‖jostFunction V x‖ ^ 2) =
        ‖(x : ℂ) ^ 2 - a ^ 2‖ ^ 2 * (‖jostFunction V x‖ ^ 2 - 4 * x ^ 2) /
          ‖jostFunction V x‖ ^ 2 by
          rw [mul_div_assoc (‖(x : ℂ) ^ 2 - a ^ 2‖ ^ 2), sub_div, div_self h5.ne'], le_div_iff₀ h5]
    constructor <;> intro h <;> linarith

end RapidDecay
