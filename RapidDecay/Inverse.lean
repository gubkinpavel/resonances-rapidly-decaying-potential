module

public import RapidDecay.RightSolution
public import RapidDecay.Coefficients

/-!
# The inverse scattering theorem

Scattering data with `b = O(|k|^{-4})` in every horizontal strip belong to a real continuous
superexponentially decreasing potential. The values of the potential at `x` are estimated by the
values of `b/w` on lines `Im k = Y`, from both ends.
-/

@[expose] public section

noncomputable section

open scoped ComplexConjugate
open MeasureTheory Filter Topology Complex Set

namespace RapidDecay

variable {w b : ℂ → ℂ} {K : Finset ℝ}

/-- From the equation for `a` to the equation for `e^{ikx} a`. -/
theorem sol_of_ode {V : ℝ → ℂ} (hV : Continuous V) {k : ℂ} {a a1 : ℝ → ℂ}
    (h1 : ∀ x, HasDerivAt a (a1 x) x)
    (h2 : ∀ x, HasDerivAt a1 (V x * a x - 2 * I * k * a1 x) x) :
    Sol V (k ^ 2) (fun x => cexp (I * k * x) * a x)
      fun x => cexp (I * k * x) * (I * k * a x + a1 x) := by
  have c0 : Continuous a := continuous_iff_continuousAt.2 fun x => (h1 x).continuousAt
  have c1 : Continuous a1 := continuous_iff_continuousAt.2 fun x => (h2 x).continuousAt
  constructor
  · refine IsPrim.of_hasDerivAt (fun x => ?_) (by fun_prop)
    exact ((hasDerivAt_expIk k x).mul (h1 x)).congr_deriv (by ring)
  · refine IsPrim.of_hasDerivAt (fun x => ?_) (by fun_prop)
    refine ((hasDerivAt_expIk k x).mul (((h1 x).const_mul (I * k)).fun_add (h2 x))).congr_deriv ?_
    linear_combination (k ^ 2 * cexp (I * k * x) * a x) * I_sq

theorem superexp_of_bounds {V : ℝ → ℂ} (hV : Continuous V)
    (hr : ∀ Y S : ℝ, topY K ≤ Y → LineBound w b Y S → ∀ x, S * Real.exp (-2 * Y * x) ≤ 1 / 4 →
      ‖V x‖ ≤ 16 * Real.pi * (S * Real.exp (-2 * Y * x)))
    (hl : ∀ Y S : ℝ, topY K ≤ Y → LineBound w (fun k => b (-k)) Y S →
      ∀ x, S * Real.exp (-2 * Y * x) ≤ 1 / 4 →
      ‖V (-x)‖ ≤ 16 * Real.pi * (S * Real.exp (-2 * Y * x)))
    (e1 : ∀ Y, topY K ≤ Y → ∃ S, LineBound w b Y S)
    (e2 : ∀ Y, topY K ≤ Y → ∃ S, LineBound w (fun k => b (-k)) Y S) :
    SuperexpDecreasing fun x => (V x).re := by
  refine ⟨(continuous_re.comp hV).locallyIntegrable, fun N hN => ?_⟩
  set Y := max (topY K) N
  have hY1 : topY K ≤ Y := le_max_left _ _
  have hY0 : 0 < Y := by linarith [one_le_topY K]
  obtain ⟨S₁, h1⟩ := e1 Y hY1
  obtain ⟨S₂, h2⟩ := e2 Y hY1
  set S := max (max S₁ S₂) 0
  have hS0 : 0 ≤ S := le_max_right _ _
  have ht : Tendsto (fun x : ℝ => S * Real.exp (-2 * Y * x)) atTop (𝓝 0) := by
    have h2 : Tendsto (fun x : ℝ => -2 * Y * x) atTop atBot :=
      tendsto_id.const_mul_atTop_of_neg (by linarith)
    simpa using (Real.tendsto_exp_atBot.comp h2).const_mul S
  obtain ⟨X, hX⟩ := eventually_atTop.1
    (ht.eventually_le_const (by norm_num : (0 : ℝ) < 1 / 4))
  have mono : ∀ {b' : ℂ → ℂ} {S' : ℝ}, S' ≤ S → LineBound w b' Y S' → LineBound w b' Y S :=
    fun hS' hb u => (hb u).trans (by gcongr)
  have hpi := Real.pi_pos
  refine ⟨16 * Real.pi * S, max X 0, Eventually.of_forall fun x hx => ?_⟩
  have hx1 := hX |x| ((le_max_left _ _).trans hx)
  have hb : ‖V x‖ ≤ 16 * Real.pi * (S * Real.exp (-2 * Y * |x|)) := by
    rcases le_total 0 x with h | h
    · rw [abs_of_nonneg h] at hx1 ⊢
      exact hr Y S hY1 (mono ((le_max_left _ _).trans (le_max_left _ _)) h1) x hx1
    · rw [abs_of_nonpos h] at hx1 ⊢
      have := hl Y S hY1 (mono ((le_max_right _ _).trans (le_max_left _ _)) h2) (-x) hx1
      rwa [neg_neg] at this
  refine (abs_re_le_norm _).trans (hb.trans ?_)
  rw [← mul_assoc]
  gcongr
  have h3 : N ≤ 2 * Y := by linarith [le_max_right (topY K) N]
  nlinarith [abs_nonneg x]

/-- The relation of the factorization problem in terms of the Jost solutions. -/
theorem rel_real {u : ℝ} (hu : u ≠ 0) {x : ℝ} {W B a a' g : ℂ}
    (h1 : 2 * I * u * g = W * a' - B * cexp (2 * I * u * x) * a) :
    cexp (I * u * (-x : ℝ)) * g = W / (2 * I * u) * (cexp (I * (-u : ℝ) * x) * a') +
      -B / (2 * I * u) * (cexp (I * u * x) * a) := by
  have h2 : (2 * I * u : ℂ) ≠ 0 := by simpa using hu
  have h3 : cexp (2 * I * u * x) * cexp (I * u * (-x : ℝ)) = cexp (I * u * x) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  have h4 : cexp (I * (-u : ℝ) * x) = cexp (I * u * (-x : ℝ)) := by
    congr 1; push_cast; ring
  refine mul_left_cancel₀ h2 ?_
  have h5 : 2 * I * u * (W / (2 * I * u) * (cexp (I * (-u : ℝ) * x) * a') +
      -B / (2 * I * u) * (cexp (I * u * x) * a)) =
      W * (cexp (I * (-u : ℝ) * x) * a') - B * (cexp (I * u * x) * a) := by
    field_simp; ring
  rw [h5, h4, ← h3]
  push_cast
  linear_combination cexp (I * u * (-x)) * h1

theorem wJ_bJ_of_rel {U : ℝ → ℝ} (hem : EM U) {u : ℝ} (hu : u ≠ 0) {W B : ℂ}
    (hM2 : ∀ x, fM (cpx U) u x = W / (2 * I * u) * fP (cpx U) (-u) x +
      -B / (2 * I * u) * fP (cpx U) u x) : wJ (cpx U) u = W ∧ bJ (cpx U) u = B := by
  have hM3 : ∀ x, fM' (cpx U) u x = W / (2 * I * u) * fP' (cpx U) (-u) x +
      -B / (2 * I * u) * fP' (cpx U) u x := fun x => by
    have s1 := (sol_fP_neg hem.ofReal (u : ℂ)).const_mul (W / (2 * I * u))
    have s3 := s1.add ((sol_fP hem.ofReal (u : ℂ)).const_mul (-B / (2 * I * u)))
    have s4 := sol_fM hem.ofReal (u : ℂ)
    rw [show fM (cpx U) u = _ from funext (hM2)] at s4
    exact (s4.fst.hasDerivAt s4.snd.continuous x).unique (s3.fst.hasDerivAt s3.snd.continuous x)
  have h1 := wr_fP hem.ofReal (u : ℂ) 0
  have h2 : (2 * I * u : ℂ) ≠ 0 := by simpa using hu
  unfold wr at h1
  constructor
  · unfold wJ wr
    rw [hM2, hM3]
    field_simp
    linear_combination -W * h1
  · unfold bJ wr
    rw [hM2, hM3]
    field_simp
    linear_combination -B * h1

/-- **The inverse scattering theorem.** -/
theorem ScatData.exists_potential (h : ScatData w b K) (hb : StripDecay b) :
    ∃ U : ℝ → ℝ, Continuous U ∧ SuperexpDecreasing U ∧ wJ (cpx U) = w ∧ bJ (cpx U) = b ∧
      (∀ Y S, topY K ≤ Y → LineBound w b Y S → ∀ x, S * Real.exp (-2 * Y * x) ≤ 1 / 4 →
        |U x| ≤ 16 * Real.pi * (S * Real.exp (-2 * Y * x))) ∧
      ∀ Y S, topY K ≤ Y → LineBound w (fun k => b (-k)) Y S →
        ∀ x, S * Real.exp (-2 * Y * x) ≤ 1 / 4 →
          |U (-x)| ≤ 16 * Real.pi * (S * Real.exp (-2 * Y * x)) := by
  obtain ⟨V, α, α1, γ, hV, hVr, hfp, hd, ht, hest⟩ := h.exists_right hb
  obtain ⟨V', α', α1', γ', hV', -, hfp', hd', ht', hest'⟩ := h.refl.exists_right hb.refl
  -- the two constructions agree
  have hγ : ∀ x k, γ x k = α' (-x) k := fun x k => by
    have h1 := (hfp' (-x)).refl h.refl
    simp only [neg_neg] at h1
    exact congrFun (FP.unique h (hfp x) h1).2 k
  -- the solutions
  have sP : ∀ k : ℂ, -1 < k.im → Sol V (k ^ 2) (fun x => cexp (I * k * x) * α x k)
      fun x => cexp (I * k * x) * (I * k * α x k + α1 x k) := fun k hk =>
    sol_of_ode hV (fun x => (hd x k hk).1) fun x => (hd x k hk).2
  have sM' : ∀ k : ℂ, -1 < k.im → Sol (fun x => V' (-x)) (k ^ 2)
      (fun x => cexp (I * k * (-x : ℝ)) * α' (-x) k)
      fun x => -(cexp (I * k * (-x : ℝ)) * (I * k * α' (-x) k + α1' (-x) k)) := fun k hk =>
    (sol_of_ode hV' (fun x => (hd' x k hk).1) fun x => (hd' x k hk).2).comp_neg
  have hrel : ∀ (u : ℝ), u ≠ 0 → ∀ x : ℝ, cexp (I * u * (-x : ℝ)) * α' (-x) u =
      w u / (2 * I * u) * (cexp (I * (-u : ℝ) * x) * α x (-u : ℝ)) +
        -b u / (2 * I * u) * (cexp (I * u * x) * α x u) := by
    intro u hu x
    have h1 := (hfp x).rel u
    rw [hγ] at h1
    exact rel_real hu (by rw [ofReal_neg]; exact h1)
  have sM : ∀ u : ℝ, u ≠ 0 → Sol V ((u : ℂ) ^ 2)
      (fun x => cexp (I * u * (-x : ℝ)) * α' (-x) u) _ := fun u hu => by
    have s1 := (sP (-u : ℝ) (by simp)).const_mul (w u / (2 * I * u))
    have s2 := (sP u (by simp)).const_mul (-b u / (2 * I * u))
    have e : (((-u : ℝ) : ℂ)) ^ 2 = (u : ℂ) ^ 2 := by push_cast; ring
    rw [e] at s1
    have s3 := s1.add s2
    have e2 : (fun x : ℝ => cexp (I * u * (-x : ℝ)) * α' (-x) u) = _ := funext (hrel u hu)
    rw [e2]; exact s3
  have hVV : ∀ x, V x = V' (-x) := by
    intro x
    obtain ⟨u, hu0, -, hu⟩ := (hfp x).exists_ne_zero
    rw [hγ] at hu
    have s1 := sM u hu0
    have s2 := sM' u (by simp)
    have c1 := s1.fst.continuous
    have e1 := funext fun x => (s1.fst.hasDerivAt s1.snd.continuous x).unique
      (s2.fst.hasDerivAt s2.snd.continuous x)
    have s3 := s1.snd
    rw [e1] at s3
    have hV'' : Continuous fun x => V' (-x) := hV'.comp continuous_neg
    have d1 := s3.hasDerivAt ((hV.sub continuous_const).mul c1) x
    have d2 := s2.snd.hasDerivAt ((hV''.sub continuous_const).mul c1) x
    have h3 := d1.unique d2
    have h4 := mul_right_cancel₀ (mul_ne_zero (Complex.exp_ne_zero _) hu) h3
    linear_combination h4
  -- the real potential
  set U : ℝ → ℝ := fun x => (V x).re
  have hU : cpx U = V := funext fun x => conj_eq_iff_re.1 (hVr x)
  have hU' : (fun x => (U x : ℂ)) = V := hU
  have hUs : SuperexpDecreasing U := superexp_of_bounds hV hest
    (fun Y S hY hS x hx => by rw [hVV, neg_neg]; exact hest' Y S hY hS x hx)
    (fun Y hY => h.exists_lineBound hb (by linarith [one_le_topY K])
      fun κ hκ => (lt_topY hκ).trans_le hY)
    fun Y hY => h.refl.exists_lineBound hb.refl (by linarith [one_le_topY K])
      fun κ hκ => (lt_topY hκ).trans_le hY
  have hem := hUs.em
  have hP : ∀ u : ℝ, fP (cpx U) u = fun x : ℝ => cexp (I * u * x) * α x u := fun u => by
    refine ((isJostPlus_iff hem (by simp)).1 ⟨?_, ?_⟩).symm
    · exact Sol.isSolution (by rw [hU']; exact sP u (by simp))
    · refine (ht u (by simp)).congr fun x => ?_
      rw [mul_right_comm, ← Complex.exp_add]; ring_nf; simp
  have hM : ∀ u : ℝ, u ≠ 0 → fM (cpx U) u = fun x : ℝ => cexp (I * u * (-x : ℝ)) * α' (-x) u :=
    fun u hu => by
      refine ((isJostMinus_iff hem (by simp)).1 ⟨?_, ?_⟩).symm
      · exact Sol.isSolution (by rw [hU']; exact sM u hu)
      · refine ((ht' u (by simp)).comp tendsto_neg_atBot_atTop).congr fun x => ?_
        rw [mul_right_comm, ← Complex.exp_add]; push_cast; ring_nf; simp
  have hM2 : ∀ u : ℝ, u ≠ 0 → ∀ x, fM (cpx U) u x = w u / (2 * I * u) * fP (cpx U) (-u) x +
      -b u / (2 * I * u) * fP (cpx U) u x := fun u hu x => by
    rw [hM u hu, hP u]
    have := hP (-u); push_cast at this
    rw [this]
    have := hrel u hu x; push_cast at this ⊢
    exact this
  have hwb : ∀ u : ℝ, u ≠ 0 → wJ (cpx U) u = w u ∧ bJ (cpx U) u = b u := fun u hu =>
    wJ_bJ_of_rel hem hu (hM2 u hu)
  refine ⟨U, continuous_re.comp hV, hUs, eq_of_eq_real (differentiable_wJ hem.ofReal) h.dw
    fun u hu => (hwb u hu).1, eq_of_eq_real (differentiable_bJ hem.ofReal) h.db fun u hu => (hwb u hu).2,
    fun Y S hY hS x hx => (abs_re_le_norm _).trans (hest Y S hY hS x hx),
    fun Y S hY hS x hx => (abs_re_le_norm _).trans ?_⟩
  rw [hVV, neg_neg]; exact hest' Y S hY hS x hx

end RapidDecay
