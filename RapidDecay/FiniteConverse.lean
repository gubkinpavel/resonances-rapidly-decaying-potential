module

public import RapidDecay.SmallData

/-!
# The converse part of [PartI, Theorem 1.2]

Growth of the Jost function of a potential decaying faster than `e^{-a|x| log|x|}` for all `a`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology Complex Set

namespace RapidDecay

variable {q : ℝ → ℂ} {V : ℝ → ℝ}

/-- Exponential moments control the Jost function. -/
theorem norm_wJ_le_moment (hq : EM q) : ∃ C : ℝ, 1 ≤ C ∧ ∀ (k : ℂ) (m : ℝ), 1 ≤ ‖k‖ →
    ∫ y, ‖q y‖ * Real.exp (2 * ‖k‖ * |y|) ≤ m → ‖wJ q k‖ ≤ C * (‖k‖ + (1 + m) ^ 2) := by
  refine ⟨10 * cst q ^ 3 + 2, by have := (cst_bounds q).1; nlinarith [pow_pos (by linarith : 0 < cst q) 3],
    fun k m hk hm => ?_⟩
  have hs : sig k ≤ 2 * ‖k‖ := by
    refine max_le (by positivity) ?_
    have := (abs_le.1 (abs_im_le_norm k)).1; linarith
  have key : ∀ (q : ℝ → ℂ) (_ : EM q), ∫ y, ‖q y‖ * Real.exp (2 * ‖k‖ * |y|) ≤ m →
      wtail q (sig k) 0 ≤ m := by
    intro q hq hm
    refine le_trans ?_ hm
    refine (setIntegral_mono_on (hq.mul_exp _).integrableOn (hq.2 _).integrableOn measurableSet_Ioi
      fun y hy => ?_).trans (setIntegral_le_integral (hq.2 _)
        (Eventually.of_forall fun y => by positivity))
    have hy' : 0 < y := hy
    rw [abs_of_pos hy']
    gcongr
  have hm' : ∫ y, ‖refl q y‖ * Real.exp (2 * ‖k‖ * |y|) ≤ m := by
    refine le_trans (le_of_eq ?_) hm
    rw [← integral_neg_eq_self]
    congr 1; ext y; simp [refl]
  have h1 := norm_wJ_sub_le hq hk (key q hq hm) (key _ (em_refl hq) hm')
  have h2 : ‖2 * I * k‖ = 2 * ‖k‖ := by simp
  have h3 : ‖wJ q k‖ ≤ ‖wJ q k - 2 * I * k‖ + ‖2 * I * k‖ := by
    simpa using norm_add_le (wJ q k - 2 * I * k) (2 * I * k)
  have h4 := (cst_bounds q).1
  have h5 : 0 ≤ cst q ^ 3 := by positivity
  rw [h2] at h3
  nlinarith [sq_nonneg (1 + m), norm_nonneg k, mul_nonneg h5 (norm_nonneg k)]

/-- Exponential moments of a fast decreasing potential. -/
theorem moment_bound (hV : EM V)
    (hdecay : ∀ a : ℝ, 0 < a → ∃ C X : ℝ, ∀ᵐ x : ℝ, X ≤ |x| →
      |V x| ≤ C * Real.exp (-a * |x| * Real.log (2 + |x|))) {η : ℝ} (hη : 0 < η) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s : ℝ, 0 ≤ s →
      ∫ y, ‖V y‖ * Real.exp (s * |y|) ≤ Real.exp (C * Real.exp (η * s)) := by
  set a := 2 / η
  have ha : 0 < a := by positivity
  obtain ⟨C₀, X, hC⟩ := hdecay a ha
  set J := ∫ y : ℝ, Real.exp (-|y|)
  have hJ : 0 ≤ J := integral_nonneg fun _ => (Real.exp_pos _).le
  set L := ∫ y, ‖V y‖
  have hL : 0 ≤ L := integral_nonneg fun _ => norm_nonneg _
  set c := Real.exp (1 / a) * (1 + a)
  refine ⟨(|C₀| * J + L) + |X| / η + c, by positivity, fun s hs => ?_⟩
  -- the exponent
  have hexp : ∀ r : ℝ, 0 ≤ r → s * r - a * r * Real.log (2 + r) ≤ -r + c * Real.exp (η * s) := by
    intro r hr
    have h0 : 0 ≤ c * Real.exp (η * s) := by positivity
    rcases le_total ((s + 1) / a) (Real.log (2 + r)) with h | h
    · rw [div_le_iff₀ ha] at h
      nlinarith
    · have h1 : 0 ≤ Real.log (2 + r) := Real.log_nonneg (by linarith)
      have h2 : r ≤ Real.exp ((s + 1) / a) := by
        have := (Real.log_le_iff_le_exp (by linarith)).1 h
        linarith
      have h3 : Real.exp ((s + 1) / a) = Real.exp (1 / a) * Real.exp (η * s / 2) := by
        rw [← Real.exp_add]; congr 1; simp only [a]; field_simp; ring
      have h4 : s + 1 ≤ (1 + a) * Real.exp (η * s / 2) := by
        have h5 := Real.add_one_le_exp (η * s / 2)
        have h6 : a * (η * s / 2) = s := by simp only [a]; field_simp
        have h7 : 0 ≤ η * s / 2 := by positivity
        nlinarith
      calc s * r - a * r * Real.log (2 + r) ≤ -r + (s + 1) * r := by nlinarith [mul_nonneg (mul_nonneg ha.le hr) h1]
        _ ≤ -r + (1 + a) * Real.exp (η * s / 2) * (Real.exp (1 / a) * Real.exp (η * s / 2)) := by
            rw [← h3]; gcongr
        _ = -r + c * (Real.exp (η * s / 2) * Real.exp (η * s / 2)) := by simp only [c]; ring
        _ = _ := by rw [← Real.exp_add]; ring_nf
  set E := Real.exp (|X| * s + c * Real.exp (η * s))
  have hbound : ∀ᵐ y : ℝ, ‖‖V y‖ * Real.exp (s * |y|)‖ ≤
      |C₀| * E * Real.exp (-|y|) + E * ‖V y‖ := by
    filter_upwards [hC] with y hy
    rw [Real.norm_of_nonneg (by positivity)]
    rcases le_total X |y| with h | h
    · have h1 := hy h
      have h2 := hexp |y| (abs_nonneg y)
      have h3 : 0 ≤ E * ‖V y‖ := by positivity
      refine le_trans ?_ (le_add_of_nonneg_right h3)
      rw [Real.norm_eq_abs]
      calc _ ≤ |C₀| * Real.exp (-a * |y| * Real.log (2 + |y|)) * Real.exp (s * |y|) := by
            gcongr; exact h1.trans (by gcongr; exact le_abs_self C₀)
        _ = |C₀| * Real.exp (s * |y| - a * |y| * Real.log (2 + |y|)) := by
            rw [mul_assoc, ← Real.exp_add]; ring_nf
        _ ≤ |C₀| * Real.exp ((|X| * s + c * Real.exp (η * s)) + -|y|) := by
            gcongr
            have : 0 ≤ |X| * s := by positivity
            linarith
        _ = _ := by rw [Real.exp_add]; ring
    · have h3 : 0 ≤ |C₀| * E * Real.exp (-|y|) := by positivity
      refine le_trans ?_ (le_add_of_nonneg_left h3)
      rw [mul_comm]
      refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 ?_) (norm_nonneg _)
      calc s * |y| ≤ s * |X| := mul_le_mul_of_nonneg_left (h.trans (le_abs_self X)) hs
        _ ≤ _ := by
          have : 0 ≤ c * Real.exp (η * s) := by positivity
          linarith
  have hi1 : Integrable fun y : ℝ => |C₀| * E * Real.exp (-|y|) :=
    integrable_exp_neg_abs'.const_mul _
  have hi2 : Integrable fun y : ℝ => E * ‖V y‖ := hV.integrable.norm.const_mul _
  have h1 : ∫ y, ‖V y‖ * Real.exp (s * |y|) ≤ (|C₀| * J + L) * E := by
    refine (le_abs_self _).trans ((norm_integral_le_of_norm_le (hi1.add hi2) hbound).trans
      (le_of_eq ?_))
    simp only [Pi.add_apply]
    rw [integral_add hi1 hi2, integral_const_mul, integral_const_mul]
    simp only [J, L]; ring
  refine h1.trans ?_
  have h2 : 1 ≤ Real.exp (η * s) := Real.one_le_exp (by positivity)
  have h3 : |C₀| * J + L ≤ Real.exp ((|C₀| * J + L) * Real.exp (η * s)) := by
    calc _ ≤ (|C₀| * J + L) * Real.exp (η * s) := le_mul_of_one_le_right (by positivity) h2
      _ ≤ _ := by linarith [Real.add_one_le_exp ((|C₀| * J + L) * Real.exp (η * s))]
  have h4 : |X| * s ≤ |X| / η * Real.exp (η * s) := by
    calc |X| * s = |X| / η * (η * s) := by field_simp
      _ ≤ _ := by gcongr; linarith [Real.add_one_le_exp (η * s)]
  calc _ ≤ Real.exp ((|C₀| * J + L) * Real.exp (η * s)) *
        Real.exp (|X| / η * Real.exp (η * s) + c * Real.exp (η * s)) := by
        simp only [E]; gcongr
    _ = _ := by rw [← Real.exp_add]; ring_nf

theorem smallGrowth_wJ (hV : EM V)
    (hdecay : ∀ a : ℝ, 0 < a → ∃ C X : ℝ, ∀ᵐ x : ℝ, X ≤ |x| →
      |V x| ≤ C * Real.exp (-a * |x| * Real.log (2 + |x|))) : SmallGrowth (wJ (cpx V)) := by
  intro η hη
  have hq : EM (cpx V) := hV.ofReal
  obtain ⟨C, hC1, hC⟩ := norm_wJ_le_moment hq
  obtain ⟨C', hC0', hC'⟩ := moment_bound hV hdecay (show 0 < η / 2 by positivity)
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_bound_of_continuousOn
    (differentiable_wJ hq).continuous.continuousOn
  refine ⟨|M| + (C * (1 / η + 4)) + 2 * C', by positivity, fun k => ?_⟩
  set E := Real.exp (η * ‖k‖)
  have hE : 1 ≤ E := Real.one_le_exp (by positivity)
  have hpos : 0 ≤ C * (1 / η + 4) := by positivity
  rcases le_total ‖k‖ 1 with hk | hk
  · calc _ ≤ |M| := (hM k (by simpa using hk)).trans (le_abs_self M)
      _ ≤ (|M| + (C * (1 / η + 4)) + 2 * C') * E := by
          have := abs_nonneg M
          nlinarith
      _ ≤ _ := by linarith [Real.add_one_le_exp ((|M| + (C * (1 / η + 4)) + 2 * C') * E)]
  · have h1 := hC' (2 * ‖k‖) (by positivity)
    rw [show η / 2 * (2 * ‖k‖) = η * ‖k‖ by ring] at h1
    have h2 := hC k (Real.exp (C' * E)) hk (by simpa using h1)
    have h3 : 1 ≤ Real.exp (C' * E) := Real.one_le_exp (by positivity)
    have h4 : ‖k‖ ≤ 1 / η * E := by
      calc ‖k‖ = 1 / η * (η * ‖k‖) := by field_simp
        _ ≤ _ := by gcongr; linarith [Real.add_one_le_exp (η * ‖k‖)]
    have h5 : (Real.exp (C' * E)) ^ 2 = Real.exp (2 * C' * E) := by
      rw [← Real.exp_natCast_mul]; push_cast; ring_nf
    have h6 : 1 ≤ Real.exp (2 * C' * E) := Real.one_le_exp (by positivity)
    calc _ ≤ C * (1 / η * E + (2 * Real.exp (C' * E)) ^ 2) := by
          refine h2.trans ?_
          gcongr; linarith
      _ ≤ C * (1 / η * E * Real.exp (2 * C' * E) + 4 * E * Real.exp (2 * C' * E)) := by
          rw [mul_pow, h5]
          have h7 : 1 / η * E * 1 ≤ 1 / η * E * Real.exp (2 * C' * E) := by gcongr
          have h8 : (2 : ℝ) ^ 2 * Real.exp (2 * C' * E) ≤ 4 * E * Real.exp (2 * C' * E) := by
            gcongr; linarith
          refine mul_le_mul_of_nonneg_left (by linarith) (by linarith)
      _ = C * (1 / η + 4) * E * Real.exp (2 * C' * E) := by ring
      _ ≤ Real.exp ((|M| + (C * (1 / η + 4))) * E) * Real.exp (2 * C' * E) := by
          gcongr
          have := abs_nonneg M
          calc _ ≤ (|M| + (C * (1 / η + 4))) * E := by nlinarith
            _ ≤ _ := by linarith [Real.add_one_le_exp ((|M| + (C * (1 / η + 4))) * E)]
      _ = _ := by rw [← Real.exp_add]; ring_nf

/-- **[PartI, Theorem 1.2]**, converse. -/
theorem eq_zero_main (hV : SuperexpDecreasing V)
    (hfin : {k | wJ (cpx V) k = 0}.Finite)
    (hdecay : ∀ a : ℝ, 0 < a → ∃ C X : ℝ, ∀ᵐ x : ℝ, X ≤ |x| →
      |V x| ≤ C * Real.exp (-a * |x| * Real.log (2 + |x|))) :
    ∀ᵐ x : ℝ, V x = 0 := by
  obtain ⟨K, -, h⟩ := exists_scatData hV.em
  obtain ⟨c, hc⟩ := h.linear_of_finite hfin
    (smallGrowth_wJ hV.em hdecay)
  exact eq_zero_of_linear hV.em hc

/-- A nonzero potential with finitely many resonances has unbounded support. -/
theorem not_compact_of_finite (hV : SuperexpDecreasing V)
    (hfin : {k | wJ (cpx V) k = 0}.Finite) (h0 : ¬ ∀ᵐ x : ℝ, V x = 0) :
    ¬ EssCompactSupport V := fun ⟨R, hR⟩ => by
  refine h0 (eq_zero_main hV hfin fun a _ => ⟨0, R, ?_⟩)
  filter_upwards [hR] with x hx hxR
  simp [hx hxR]

end RapidDecay
