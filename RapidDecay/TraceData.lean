module

public import RapidDecay.Trace
public import RapidDecay.OuterPhase

/-!
# The square norm of the potential in terms of the scattering data

`∫ V² ≤ (1/π) ∫ |b(u)|² du + 8 ∑ κ³` for a continuous potential tending to zero whose Jost function is
given by the outer factor. Also `|w(k)| ≥ 2|k| ∏ |k - iκ|/|k + iκ|` in the upper half-plane.
-/

@[expose] public section

noncomputable section

open scoped ComplexConjugate
open MeasureTheory Filter Topology Complex Set

namespace RapidDecay

variable {K : Finset ℝ} {g : ℂ → ℂ} {V : ℝ → ℝ}

theorem log_quot_ge {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1 / 2) :
    -(2 * x + x ^ 3) ≤ Real.log ((1 - x) / (1 + x)) := by
  set f : ℝ → ℝ := fun t => 2 * t + t ^ 3 + Real.log (1 - t) - Real.log (1 + t)
  have hd : ∀ t ∈ Icc (0 : ℝ) (1 / 2), HasDerivAt f
      (2 + 3 * t ^ 2 + -1 / (1 - t) - 1 / (1 + t)) t := fun t ht => by
    have a1 : (1 - t) ≠ 0 := by linarith [ht.2]
    have a2 : (1 + t) ≠ 0 := by linarith [ht.1]
    have d1 := (((hasDerivAt_id t).const_mul 2).add (hasDerivAt_pow 3 t)).add
      (((hasDerivAt_id t).const_sub 1).log a1)
    exact (d1.sub (((hasDerivAt_id t).const_add 1).log a2)).congr_deriv (by simp)
  have hm : MonotoneOn f (Icc 0 (1 / 2)) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc _ _)
      (fun t ht => (hd t ht).continuousAt.continuousWithinAt)
      (fun t ht => (hd t (interior_subset ht)).differentiableAt.differentiableWithinAt)
      fun t ht => ?_
    have ht' := interior_subset ht
    rw [(hd t ht').deriv]
    have a1 : 0 < 1 - t := by linarith [ht'.2]
    have a2 : 0 < 1 + t := by linarith [ht'.1]
    have : 2 + 3 * t ^ 2 + -1 / (1 - t) - 1 / (1 + t) =
        t ^ 2 * (1 - 3 * t ^ 2) / ((1 - t) * (1 + t)) := by field_simp; ring
    rw [this]
    have : 0 ≤ 1 - 3 * t ^ 2 := by nlinarith [ht'.1, ht'.2]
    positivity
  have := hm ⟨le_rfl, by norm_num⟩ ⟨h0, h1⟩ h0
  simp only [f] at this
  rw [Real.log_div (by linarith) (by linarith)]
  norm_num at this
  linarith

/-- `Re φ ≤ |b|²/(8u²)` on the real axis, and `Re φ ≥ 0`. -/
theorem phz_real {w b : ℂ → ℂ} (h : ScatData w b K) (hR : OuterRep w K g) {u : ℝ} (hu : u ≠ 0) :
    u ^ 2 * (phz g u).re ≤ ‖b u‖ ^ 2 / 8 := by
  obtain ⟨δ, C, hδ, -, -, -, hw⟩ := hR
  have hu' : (u : ℂ) ≠ 0 := by exact_mod_cast hu
  have e1 := exp_phz g (z := u) (by simp) hu'
  have n1 : ‖numK K u / denK K u‖ = 1 := by
    rw [numK, denK, ← Finset.prod_div_distrib, norm_prod]
    refine Finset.prod_eq_one fun κ hκ => ?_
    have : (u : ℂ) - κ * I = conj (u + κ * I) := by simp [sub_eq_add_neg]
    rw [norm_div, this, RCLike.norm_conj, div_self]
    exact norm_ne_zero_iff.2 (add_ne_of_im (by simpa using h.pos κ hκ))
  have e2 : ‖w u‖ = 2 * |u| * Real.exp (phz g u).re := by
    rw [hw u (by simpa using hδ), ← e1, norm_mul, n1, one_mul, norm_mul, Complex.norm_exp]
    simp
  have e3 := h.norm_sq u
  rw [e2, mul_pow, mul_pow, sq_abs, ← Real.exp_natCast_mul] at e3
  have e4 := Real.add_one_le_exp ((2 : ℕ) * (phz g u).re)
  push_cast at e3 e4
  have hu2 : 0 < u ^ 2 := by positivity
  nlinarith

/-- The lower bound for the outer factor. -/
theorem outer_lower {w b : ℂ → ℂ} (h : ScatData w b K) (hR : OuterRep w K g) {k : ℂ}
    (hk : 0 ≤ k.im) : 2 * ‖k‖ ≤ ‖W1 k * cexp (g k)‖ := by
  obtain ⟨δ, C, hδ, dg, -, hC, hw⟩ := hR
  set f : ℂ → ℂ := fun z => 2 * (I * z) / (W1 (I * z) * cexp (g (I * z)))
  have hW : ∀ z : ℂ, 0 ≤ z.im → ‖z‖ ≤ ‖W1 z‖ := fun z hz => by
    have h5 := norm_pos_iff.2 (add_ne_of_im (s := 5) (k := z) (by linarith))
    have h3 : ‖z‖ ≤ ‖z + (3 : ℝ) * I‖ := by
      refine (abs_le_of_sq_le_sq' ?_ (norm_nonneg _)).2
      rw [← normSq_eq_norm_sq, ← normSq_eq_norm_sq, normSq_apply, normSq_apply]
      simp; nlinarith
    have h4 : 1 ≤ ‖z + (4 : ℝ) * I‖ := by
      refine le_trans ?_ (abs_im_le_norm _)
      rw [abs_of_nonneg (by simp; linarith)]; simp; linarith
    have h45 : ‖z + (5 : ℝ) * I‖ ≤ 2 * ‖z + (4 : ℝ) * I‖ := by
      have : z + (5 : ℝ) * I = (z + (4 : ℝ) * I) + I := by push_cast; ring
      rw [this]
      refine (norm_add_le _ _).trans ?_
      rw [norm_I]; linarith
    push_cast at h3 h4 h45 h5
    rw [W1, norm_mul, norm_div, norm_mul, norm_mul, norm_I, norm_ofNat, mul_one, mul_div_assoc',
      le_div_iff₀ h5]
    nlinarith [norm_nonneg z, norm_nonneg (z + 3 * I), norm_nonneg (z + 4 * I)]
  have him : ∀ z : ℂ, (I * z).im = z.re := fun z => by simp
  have s1 : ∀ z : ℂ, 0 ≤ z.re → I * z ∈ {k : ℂ | -δ < k.im} := fun z hz => by
    show -δ < (I * z).im; rw [him]; linarith
  have df : DifferentiableOn ℂ f {z | 0 ≤ z.re} := by
    have m1 : MapsTo (fun z => I * z) {z : ℂ | 0 ≤ z.re} {k | -δ < k.im} := s1
    have m2 : MapsTo (fun z => I * z) {z : ℂ | 0 ≤ z.re} {k | -3 < k.im} := fun z hz => by
      have : 0 ≤ z.re := hz
      show -3 < (I * z).im; rw [him]; linarith
    have dI : DifferentiableOn ℂ (fun z => I * z) {z : ℂ | 0 ≤ z.re} := by fun_prop
    exact (by fun_prop : DifferentiableOn ℂ (fun z => 2 * (I * z)) {z : ℂ | 0 ≤ z.re}).div
      ((differentiableOn_W1.comp dI m2).mul (dg.comp dI m1).cexp) fun z hz =>
        mul_ne_zero (W1_ne (m2 hz)) (Complex.exp_ne_zero _)
  have hd : DiffContOnCl ℂ f {z | 0 < z.re} := by
    refine DifferentiableOn.diffContOnCl ?_
    rw [closure_setOfPred_lt_re]; exact df
  have C0 : 0 ≤ C := (norm_nonneg _).trans (hC 0 le_rfl).1
  have hb : ∀ z : ℂ, 0 ≤ z.re → ‖f z‖ ≤ 2 * Real.exp C := fun z hz => by
    have hz' : 0 ≤ (I * z).im := by rwa [him]
    have h1 := hW _ hz'
    have h2 : Real.exp (-C) ≤ ‖cexp (g (I * z))‖ := by
      rw [Complex.norm_exp]
      refine Real.exp_le_exp.2 ?_
      linarith [(abs_le.1 ((abs_re_le_norm _).trans (hC _ hz').1)).1]
    have h3 := norm_pos_iff.2 (W1_ne (k := I * z) (by linarith))
    simp only [f]
    have h4 : 0 < ‖cexp (g (I * z))‖ := norm_pos_iff.2 (Complex.exp_ne_zero _)
    rw [norm_div, norm_mul 2 (I * z), norm_ofNat, norm_mul (W1 _), div_le_iff₀ (mul_pos h3 h4)]
    calc 2 * ‖I * z‖ ≤ 2 * ‖W1 (I * z)‖ := by gcongr
      _ = 2 * Real.exp C * (‖W1 (I * z)‖ * Real.exp (-C)) := by
          rw [Real.exp_neg]; field_simp
      _ ≤ _ := by gcongr
  have key := PhragmenLindelof.right_half_plane_of_bounded_on_real (C := 1) (z := -I * k) hd
    ⟨1, one_lt_two, 0, by
      refine Asymptotics.IsBigO.of_bound (2 * Real.exp C) ?_
      filter_upwards [mem_inf_of_right (mem_principal_self _)] with z hz
      simpa using hb z (le_of_lt hz)⟩
    ⟨2 * Real.exp C, by
      rw [eventually_map]
      filter_upwards [eventually_ge_atTop 0] with x hx
      exact hb x (by simpa using hx)⟩
    (fun x => by
      have e : I * ((x : ℂ) * I) = ((-x : ℝ) : ℂ) := by push_cast; linear_combination (x : ℂ) * I_sq
      simp only [f]
      rw [e]
      have h1 := hw ((-x : ℝ) : ℂ) (by simpa using hδ)
      have h2 := h.norm_sq (-x)
      have h3 : ‖w ((-x : ℝ) : ℂ)‖ ≤ ‖W1 ((-x : ℝ) : ℂ) * cexp (g ((-x : ℝ) : ℂ))‖ := by
        rw [h1, norm_mul]
        exact mul_le_of_le_one_left (norm_nonneg _) (norm_numK_le (by simp) h.pos)
      have h4 : 0 < ‖W1 ((-x : ℝ) : ℂ) * cexp (g ((-x : ℝ) : ℂ))‖ :=
        norm_pos_iff.2 (mul_ne_zero (W1_ne (by simp)) (Complex.exp_ne_zero _))
      rw [norm_div, div_le_one h4]
      refine le_trans ?_ h3
      refine (abs_le_of_sq_le_sq' ?_ (norm_nonneg _)).2
      rw [h2, norm_mul, norm_ofNat, norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
      nlinarith [sq_nonneg ‖b ((-x : ℝ) : ℂ)‖])
    (by simpa using hk)
  have e : I * (-I * k) = k := by linear_combination (-k) * I_sq
  simp only [f] at key
  rw [e, norm_div, div_le_one (norm_pos_iff.2 (mul_ne_zero (W1_ne (by linarith))
    (Complex.exp_ne_zero _))), norm_mul, norm_ofNat] at key
  exact key

/-- The square norm of the potential in terms of the data. -/
theorem trace_data (hV : EM V) (hc : Continuous V) (h0 : Tendsto V atBot (𝓝 0)) {B : ℝ}
    (hB : ∀ x, |V x| ≤ B) (h : ScatData (wJ (cpx V)) (bJ (cpx V)) K)
    (hR : OuterRep (wJ (cpx V)) K g) (hi : Integrable fun u : ℝ => ‖bJ (cpx V) u‖ ^ 2) :
    Integrable (fun x => V x ^ 2) ∧
      ∫ x, V x ^ 2 ≤ (∫ u : ℝ, ‖bJ (cpx V) u‖ ^ 2) / Real.pi + 8 * ∑ κ ∈ K, κ ^ 3 := by
  have hpi := Real.pi_pos
  refine trace_le hV hc h0 hB ?_
  filter_upwards [eventually_ge_atTop (1 + 2 * ∑ κ ∈ K, κ)] with y hy
  have hKy : ∀ κ ∈ K, 2 * κ ≤ y := fun κ hκ => by
    have := Finset.single_le_sum (f := fun κ : ℝ => κ) (fun κ h' => (h.pos κ h').le) hκ
    linarith
  have hy0 : 0 < y := by
    have : 0 ≤ ∑ κ ∈ K, κ := Finset.sum_nonneg fun κ h' => (h.pos κ h').le
    linarith
  have hP := phz_poisson hV h.pos hR hy0
  set Q := ∫ u : ℝ, ‖bJ (cpx V) u‖ ^ 2
  -- the integral
  have b1 : ∫ u : ℝ, u ^ 2 * (phz g u).re * (u ^ 2 + y ^ 2)⁻¹ ≤ Q / (8 * y ^ 2) := by
    have hQ : Q / (8 * y ^ 2) = ∫ u : ℝ, ‖bJ (cpx V) u‖ ^ 2 / (8 * y ^ 2) := (integral_div _ _).symm
    rw [hQ]
    by_cases hint : Integrable fun u : ℝ => u ^ 2 * (phz g u).re * (u ^ 2 + y ^ 2)⁻¹
    · refine integral_mono hint (hi.div_const _) fun u => ?_
      rcases eq_or_ne u 0 with rfl | hu
      · simp; positivity
      · have h1 := phz_real h hR hu
        have h2 : (u ^ 2 + y ^ 2)⁻¹ ≤ (y ^ 2)⁻¹ := by gcongr; nlinarith
        calc _ ≤ ‖bJ (cpx V) u‖ ^ 2 / 8 * (u ^ 2 + y ^ 2)⁻¹ := by gcongr
          _ ≤ ‖bJ (cpx V) u‖ ^ 2 / 8 * (y ^ 2)⁻¹ := by gcongr
          _ = _ := by field_simp
    · rw [integral_undef hint]; positivity
  rw [hP] at b1
  -- the logarithm
  obtain ⟨δ, C, hδ, -, sg, -, hw⟩ := hR
  have hyI : (0 : ℝ) ≤ ((y : ℂ) * I).im := by simp [hy0.le]
  have hyI0 : (y : ℂ) * I ≠ 0 := by simp [hy0.ne']
  have w1 := hw (y * I) (by linarith)
  have e1 := exp_phz g hyI hyI0
  obtain ⟨p₁, hp₁, a₁⟩ := W1_im (y := y) (by linarith)
  obtain ⟨p₂, hp₂, a₂⟩ := exp_im sg y
  have n1 := numK_im K y
  have n2 := denK_im K y
  set P := ∏ κ ∈ K, (y - κ)
  set P' := ∏ κ ∈ K, (y + κ)
  have hPp : 0 < P := Finset.prod_pos fun κ hκ => by linarith [hKy κ hκ, h.pos κ hκ]
  have hPp' : 0 < P' := Finset.prod_pos fun κ hκ => by linarith [h.pos κ hκ]
  have e2 : p₁ * p₂ = 2 * y * Real.exp (phz g (y * I)).re := by
    have := congrArg norm e1
    have e0 : ‖(-p₁ * p₂ : ℂ)‖ = p₁ * p₂ := by
      rw [norm_mul, norm_neg, norm_real, norm_real, Real.norm_of_nonneg hp₁.le,
        Real.norm_of_nonneg hp₂.le]
    rw [a₁, a₂, e0, norm_mul, Complex.norm_exp] at this
    rw [← this]; simp [abs_of_pos hy0]
  have e3 : -(wJ (cpx V) (y * I)).re / (2 * y) = P / P' * Real.exp (phz g (y * I)).re := by
    rw [n1, n2, a₁, a₂, mul_div_mul_right _ _ (pow_ne_zero _ I_ne_zero)] at w1
    have : wJ (cpx V) (y * I) = ((-(P / P' * (p₁ * p₂)) : ℝ) : ℂ) := by rw [w1]; push_cast; ring
    rw [this, ofReal_re, e2]; field_simp
  have e4 : Real.log (P / P') = ∑ κ ∈ K, Real.log ((y - κ) / (y + κ)) := by
    rw [← Real.log_prod]
    · rw [Finset.prod_div_distrib]
    · intro κ hκ
      have h1 := hKy κ hκ
      have h2 := h.pos κ hκ
      exact (div_pos (by linarith) (by linarith)).ne'
  have b2 : -(∑ κ ∈ K, (2 * κ / y + κ ^ 3 / y ^ 3)) ≤ Real.log (P / P') := by
    rw [e4, ← Finset.sum_neg_distrib]
    refine Finset.sum_le_sum fun κ hκ => ?_
    have h1 := hKy κ hκ
    have h2 := h.pos κ hκ
    have := log_quot_ge (x := κ / y) (by positivity) (by rw [div_le_iff₀ hy0]; linarith)
    have e : (1 - κ / y) / (1 + κ / y) = (y - κ) / (y + κ) := by field_simp
    rw [e] at this
    refine le_trans (le_of_eq ?_) this
    field_simp
  rw [e3, Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_exp]
  rw [Finset.sum_add_distrib, ← Finset.sum_div, ← Finset.sum_div, ← Finset.mul_sum] at b2
  set s := ∑ κ ∈ K, κ
  set t := ∑ κ ∈ K, κ ^ 3
  set l := Real.log (P / P')
  set r := (phz g (y * I)).re
  set v := ∫ x, V x
  have b1' : 4 * y ^ 2 * (v + 4 * s - 2 * y * r) ≤ Q / Real.pi := by
    rw [le_div_iff₀ hpi]
    have := mul_le_mul_of_nonneg_left b1 (by positivity : 0 ≤ 8 * y ^ 2)
    have e : 8 * y ^ 2 * (Q / (8 * y ^ 2)) = Q := by field_simp
    rw [e] at this
    linarith
  have b2' : 4 * y ^ 2 * (-(4 * s) - 2 * y * l) ≤ 8 * t := by
    have := mul_le_mul_of_nonneg_left b2 (by positivity : 0 ≤ 8 * y ^ 3)
    have e : 8 * y ^ 3 * -(2 * s / y + t / y ^ 3) = -(16 * y ^ 2 * s) - 8 * t := by
      field_simp; ring
    rw [e] at this
    linarith
  linarith

end RapidDecay
