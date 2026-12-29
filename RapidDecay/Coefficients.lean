module

public import RapidDecay.JostUnique

/-!
# The scattering coefficients

`wJ`, `cB`, `cD` are the Jost function `w` and the coefficients `B`, `D` of [PartI, (1.7)], defined through
the explicit Jost solutions. We prove (2.2)-(2.4) of [PartI] and that the abstract definitions
`jostFunction` gives the same function.
-/

@[expose] public section

noncomputable section

open scoped ComplexConjugate
open MeasureTheory Filter Topology Complex Set

namespace RapidDecay

/-- The Jost function `w(k) = W(f₋(·,k), f₊(·,k))`. -/
def wJ (q : ℝ → ℂ) (k : ℂ) : ℂ := wr (fM q k) (fM' q k) (fP q k) (fP' q k) 0

/-- `W(f₋(·,k), f₊(·,-k))`. -/
def bJ (q : ℝ → ℂ) (k : ℂ) : ℂ := wr (fM q k) (fM' q k) (fP q (-k)) (fP' q (-k)) 0

/-- `D(k) = w(k) / (2ik)`. -/
def cD (q : ℝ → ℂ) (k : ℂ) : ℂ := wJ q k / (2 * I * k)

/-- `B(k) = -W(f₋(·,k), f₊(·,-k)) / (2ik)`. -/
def cB (q : ℝ → ℂ) (k : ℂ) : ℂ := -bJ q k / (2 * I * k)

variable {q : ℝ → ℂ}

theorem wr_smul_add (f f' u u' v v' : ℝ → ℂ) (a b : ℂ) (x : ℝ) :
    wr f f' (fun x => a * u x + b * v x) (fun x => a * u' x + b * v' x) x =
      a * wr f f' u u' x + b * wr f f' v v' x := by
  unfold wr; ring

theorem wr_symm (f f' g g' : ℝ → ℂ) (x : ℝ) : wr f f' g g' x = -wr g g' f f' x := by
  unfold wr; ring

theorem wr_self (f f' : ℝ → ℂ) (x : ℝ) : wr f f' f f' x = 0 := by unfold wr; ring

theorem Sol.expand' {E : ℂ} {f f' u u' v v' : ℝ → ℂ} (h : Sol q E f f') (hu : Sol q E u u')
    (hv : Sol q E v v') {w : ℂ} (hw : wr u u' v v' 0 = w) (hw0 : w ≠ 0) (x : ℝ) :
    f' x = wr f f' v v' 0 / w * u' x + wr u u' f f' 0 / w * v' x := by
  rw [h.wr_const hv 0 x, hu.wr_const h 0 x]
  rw [hu.wr_const hv 0 x] at hw
  rw [← hw] at hw0 ⊢
  field_simp
  unfold wr; ring

theorem sol_fP_neg (hq : EM q) (k : ℂ) : Sol q (k ^ 2) (fP q (-k)) (fP' q (-k)) := by
  simpa using sol_fP hq (-k)

/-- [PartI, (2.2)]. -/
theorem fM_eq (hq : EM q) {k : ℂ} (hk : k ≠ 0) (x : ℝ) :
    fM q k x = cB q k * fP q k x + cD q k * fP q (-k) x := by
  have hw0 : -(2 * I * k) ≠ 0 := by simp [hk]
  rw [(sol_fM hq k).expand (sol_fP hq k) (sol_fP_neg hq k) (wr_fP hq k 0) hw0 x,
    wr_symm (fP q k), cB, cD, bJ, wJ]
  simp only [neg_div, div_neg, neg_neg]

theorem fM'_eq (hq : EM q) {k : ℂ} (hk : k ≠ 0) (x : ℝ) :
    fM' q k x = cB q k * fP' q k x + cD q k * fP' q (-k) x := by
  have hw0 : -(2 * I * k) ≠ 0 := by simp [hk]
  rw [(sol_fM hq k).expand' (sol_fP hq k) (sol_fP_neg hq k) (wr_fP hq k 0) hw0 x,
    wr_symm (fP q k), cB, cD, bJ, wJ]
  simp only [neg_div, div_neg, neg_neg]

theorem wr_fM (hq : EM q) (k : ℂ) :
    wr (fM q k) (fM' q k) (fM q (-k)) (fM' q (-k)) 0 = 2 * I * k := by
  have := wr_fP (em_refl hq) k 0
  simp only [wr, fM, fM', neg_zero] at this ⊢
  linear_combination -this

/-- [PartI, (2.3)]. -/
theorem cD_mul_sub (hq : EM q) {k : ℂ} (hk : k ≠ 0) :
    cD q k * cD q (-k) - cB q k * cB q (-k) = 1 := by
  have h1 := wr_fM hq k
  have h2 := wr_fP hq k 0
  simp only [wr] at h1 h2
  rw [fM_eq hq hk, fM'_eq hq hk, fM_eq hq (neg_ne_zero.2 hk), fM'_eq hq (neg_ne_zero.2 hk),
    neg_neg] at h1
  have h3 : (2 * I * k) * (cD q k * cD q (-k) - cB q k * cB q (-k)) = (2 * I * k) * 1 := by
    linear_combination h1 - (cB q k * cB q (-k) - cD q k * cD q (-k)) * h2
  exact mul_left_cancel₀ (by simp [hk]) h3

/-! ### Analyticity -/

theorem differentiable_fP0 (hq : EM q) : Differentiable ℂ fun k => fP q k 0 := by
  simpa [fP] using differentiable_jostA hq 0

theorem differentiable_fP'0 (hq : EM q) : Differentiable ℂ fun k => fP' q k 0 := by
  have h1 := differentiable_jostA hq 0
  have h2 := differentiable_jostJ hq 0
  simp only [fP', ofReal_zero, mul_zero, Complex.exp_zero, one_mul]
  fun_prop

theorem differentiable_wJ (hq : EM q) : Differentiable ℂ (wJ q) := by
  have h1 := differentiable_fP0 hq
  have h2 := differentiable_fP'0 hq
  have h3 := differentiable_fP0 (em_refl hq)
  have h4 := differentiable_fP'0 (em_refl hq)
  unfold wJ wr fM fM'
  simp only [neg_zero]
  fun_prop

theorem differentiable_bJ (hq : EM q) : Differentiable ℂ (bJ q) := by
  have h1 : Differentiable ℂ fun k => fP q (-k) 0 := (differentiable_fP0 hq).comp differentiable_neg
  have h2 : Differentiable ℂ fun k => fP' q (-k) 0 :=
    (differentiable_fP'0 hq).comp differentiable_neg
  have h3 := differentiable_fP0 (em_refl hq)
  have h4 := differentiable_fP'0 (em_refl hq)
  unfold bJ wr fM fM'
  simp only [neg_zero]
  fun_prop

theorem wJ_eq (q : ℝ → ℂ) {k : ℂ} (hk : k ≠ 0) : wJ q k = 2 * I * k * cD q k := by
  rw [cD]; field_simp

theorem bJ_eq (q : ℝ → ℂ) {k : ℂ} (hk : k ≠ 0) : bJ q k = -(2 * I * k * cB q k) := by
  rw [cB]; field_simp

theorem bJ_zero (q : ℝ → ℂ) : bJ q 0 = wJ q 0 := by simp [bJ, wJ]

/-! ### Symmetry -/

theorem kap_conj (k : ℂ) (s : ℝ) : kap (-conj k) s = conj (kap k s) := by
  rw [kap, kap, intervalIntegral, intervalIntegral, map_sub, ← integral_conj, ← integral_conj]
  congr 2 <;>
  · ext v
    rw [← Complex.exp_conj]
    simp [map_ofNat]

theorem voltIt_conj (V : ℝ → ℝ) (k : ℂ) (n : ℕ) (x : ℝ) :
    voltIt (cpx V) (-conj k) n x = conj (voltIt (cpx V) k n x) := by
  induction n generalizing x with
  | zero => simp [voltIt]
  | succ n ih =>
    rw [voltIt, voltIt, volt, volt, ← integral_conj]
    congr 1; ext y
    rw [kap_conj, ih]; simp

theorem jostA_conj (V : ℝ → ℝ) (k : ℂ) (x : ℝ) :
    jostA (cpx V) (-conj k) x = conj (jostA (cpx V) k x) := by
  rw [jostA, jostA, Complex.conj_tsum]
  exact tsum_congr fun n => voltIt_conj V k n x

theorem jostJ_conj (V : ℝ → ℝ) (k : ℂ) (x : ℝ) :
    jostJ (cpx V) (-conj k) x = conj (jostJ (cpx V) k x) := by
  rw [jostJ, jostJ, tail, tail, ← integral_conj]
  congr 1; ext y
  rw [jostA_conj]; simp

theorem fP_conj (V : ℝ → ℝ) (k : ℂ) (x : ℝ) :
    fP (cpx V) (-conj k) x = conj (fP (cpx V) k x) := by
  rw [fP, fP, jostA_conj, map_mul, ← Complex.exp_conj]; simp

theorem fP'_conj (V : ℝ → ℝ) (k : ℂ) (x : ℝ) :
    fP' (cpx V) (-conj k) x = conj (fP' (cpx V) k x) := by
  rw [fP', fP', jostA_conj, jostJ_conj, map_mul, ← Complex.exp_conj]; simp

theorem refl_cpx (V : ℝ → ℝ) : refl (cpx V) = cpx fun x => V (-x) := rfl

/-- [PartI, (2.4)] for `w`. -/
theorem wJ_conj (V : ℝ → ℝ) (k : ℂ) : wJ (cpx V) (-conj k) = conj (wJ (cpx V) k) := by
  simp only [wJ, wr, fM, fM', refl_cpx, fP_conj, fP'_conj, map_sub, map_mul, map_neg]

theorem bJ_conj (V : ℝ → ℝ) (k : ℂ) : bJ (cpx V) (-conj k) = conj (bJ (cpx V) k) := by
  have h1 : ∀ x, fP (cpx V) (-(-conj k)) x = conj (fP (cpx V) (-k) x) := fun x => by
    rw [← fP_conj]; simp
  have h2 : ∀ x, fP' (cpx V) (-(-conj k)) x = conj (fP' (cpx V) (-k) x) := fun x => by
    rw [← fP'_conj]; simp
  simp only [bJ, wr, fM, fM', refl_cpx, h1, h2, fP_conj, fP'_conj, map_sub, map_mul, map_neg]

/-- [PartI, (2.4)] for `D`. -/
theorem cD_conj (V : ℝ → ℝ) (k : ℂ) : cD (cpx V) (-conj k) = conj (cD (cpx V) k) := by
  rw [cD, cD, wJ_conj]; simp [map_ofNat]

/-- [PartI, (2.4)] for `B`. -/
theorem cB_conj (V : ℝ → ℝ) (k : ℂ) : cB (cpx V) (-conj k) = conj (cB (cpx V) k) := by
  rw [cB, cB, bJ_conj]; simp [map_ofNat]

variable {V : ℝ → ℝ}

/-- `|D|² = 1 + |B|²` on the real line. -/
theorem norm_cD_sq (hV : EM V) {u : ℝ} (hu : u ≠ 0) :
    ‖cD (cpx V) u‖ ^ 2 = 1 + ‖cB (cpx V) u‖ ^ 2 := by
  have h := cD_mul_sub hV.ofReal (k := (u : ℂ)) (by exact_mod_cast hu)
  have h1 := cD_conj V u
  have h2 := cB_conj V u
  rw [conj_ofReal] at h1 h2
  rw [h1, h2, mul_conj, mul_conj, normSq_eq_norm_sq, normSq_eq_norm_sq] at h
  have h3 : ‖cD (cpx V) u‖ ^ 2 - ‖cB (cpx V) u‖ ^ 2 = 1 := by exact_mod_cast h
  linarith

theorem wJ_ne_zero (hV : EM V) {u : ℝ} (hu : u ≠ 0) : wJ (cpx V) u ≠ 0 := by
  intro h
  have := norm_cD_sq hV hu
  rw [cD, h] at this
  simp at this
  nlinarith [sq_nonneg ‖cB (cpx V) u‖]

/-! ### The abstract definitions -/

theorem isJostFunction_wJ (hV : EM V) : IsJostFunction V (wJ (cpx V)) := by
  refine ⟨differentiable_wJ hV.ofReal, fun k hk => ⟨_, _, (isJostMinus_iff hV hk).2 rfl,
    (isJostPlus_iff hV hk).2 rfl, ?_⟩⟩
  rw [wronskian, (sol_fM hV.ofReal k).deriv_eq, (sol_fP hV.ofReal k).deriv_eq]
  rfl

theorem IsJostFunction.eq_wJ (hV : EM V) {w : ℂ → ℂ} (h : IsJostFunction V w) :
    w = wJ (cpx V) := by
  have h1 : AnalyticOnNhd ℂ w univ := h.1.differentiableOn.analyticOnNhd isOpen_univ
  have h2 : AnalyticOnNhd ℂ (wJ (cpx V)) univ :=
    (differentiable_wJ hV.ofReal).differentiableOn.analyticOnNhd isOpen_univ
  refine h1.eq_of_eventuallyEq h2 (z₀ := I) ?_
  have : {k : ℂ | 0 < k.im} ∈ 𝓝 I :=
    (isOpen_lt continuous_const Complex.continuous_im).mem_nhds (by simp)
  filter_upwards [this] with k hk
  obtain ⟨fm, fp, hm, hp, he⟩ := h.2 k (le_of_lt hk)
  rw [he, (isJostMinus_iff hV (le_of_lt hk)).1 hm, (isJostPlus_iff hV (le_of_lt hk)).1 hp,
    wronskian, (sol_fM hV.ofReal k).deriv_eq, (sol_fP hV.ofReal k).deriv_eq]
  rfl

theorem jostFunction_eq (hV : EM V) : jostFunction V = wJ (cpx V) :=
  (Classical.epsilon_spec ⟨_, isJostFunction_wJ hV⟩ : IsJostFunction V (jostFunction V)).eq_wJ hV

theorem analyticOrderAt_wJ_ne_top (hV : EM V) (k : ℂ) : analyticOrderAt (wJ (cpx V)) k ≠ ⊤ := by
  intro h
  have h2 : AnalyticOnNhd ℂ (wJ (cpx V)) univ :=
    (differentiable_wJ hV.ofReal).differentiableOn.analyticOnNhd isOpen_univ
  have h3 := h2.eq_of_eventuallyEq (g := 0) (fun _ _ => analyticAt_const) (z₀ := k)
    (analyticOrderAt_eq_top.1 h)
  exact wJ_ne_zero hV (u := 1) one_ne_zero (by rw [h3]; rfl)

theorem jostFunction_spec' (hV : EM V) :
    IsJostFunction V (jostFunction V) ∧ (∀ w, IsJostFunction V w → w = jostFunction V) ∧
      ∀ k : ℂ, analyticOrderAt (jostFunction V) k ≠ ⊤ := by
  rw [jostFunction_eq hV]
  exact ⟨isJostFunction_wJ hV, fun w hw => hw.eq_wJ hV, analyticOrderAt_wJ_ne_top hV⟩

end RapidDecay
