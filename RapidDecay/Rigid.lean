module

public import RapidDecay.RigidQuotient
public import RapidDecay.SmallData

/-!
# Finite changes of the resonance set

Theorem 1.7: for Jost functions of finite order, a finite change of the resonance set multiplies the
Jost function by an explicit rational function, and the sums of squares agree.
-/

@[expose] public section

noncomputable section

open scoped ComplexConjugate
open MeasureTheory Filter Topology Complex Set

namespace RapidDecay

variable {V W : ℝ → ℝ} {A B : Multiset ℂ}

/-- `∏_{a ∈ A} (1 - a² X)`. -/
def sqPoly (A : Multiset ℂ) : Polynomial ℂ :=
  (A.map fun a => 1 - Polynomial.C (a ^ 2) * Polynomial.X).prod

theorem sqPoly_cons (a : ℂ) (A : Multiset ℂ) :
    sqPoly (a ::ₘ A) = (1 - Polynomial.C (a ^ 2) * Polynomial.X) * sqPoly A := by simp [sqPoly]

theorem sqPoly_coeff_zero (A : Multiset ℂ) : (sqPoly A).coeff 0 = 1 := by
  induction A using Multiset.induction_on with
  | empty => simp [sqPoly]
  | cons a A ih => rw [sqPoly_cons, Polynomial.mul_coeff_zero, ih]; simp

theorem sqPoly_coeff_succ (a : ℂ) (A : Multiset ℂ) (n : ℕ) : (sqPoly (a ::ₘ A)).coeff (n + 1) =
    (sqPoly A).coeff (n + 1) - a ^ 2 * (sqPoly A).coeff n := by
  rw [sqPoly_cons, sub_mul, one_mul, Polynomial.coeff_sub, mul_assoc, Polynomial.coeff_C_mul,
    Polynomial.coeff_X_mul]

theorem sqPoly_coeff_one (A : Multiset ℂ) : (sqPoly A).coeff 1 = -(A.map (· ^ 2)).sum := by
  induction A using Multiset.induction_on with
  | empty => simp [sqPoly, Polynomial.coeff_one]
  | cons a A ih => rw [sqPoly_coeff_succ, ih, sqPoly_coeff_zero]; simp; ring

theorem sqPoly_coeff_two (A : Multiset ℂ) :
    2 * (sqPoly A).coeff 2 = (A.map (· ^ 2)).sum ^ 2 - (A.map (· ^ 4)).sum := by
  induction A using Multiset.induction_on with
  | empty => simp [sqPoly, Polynomial.coeff_one]
  | cons a A ih =>
    rw [sqPoly_coeff_succ, mul_sub, ih, sqPoly_coeff_one]
    simp only [Multiset.map_cons, Multiset.sum_cons]
    ring

theorem sqPoly_eval (A : Multiset ℂ) (s : ℂ) :
    (sqPoly A).eval s = (A.map fun a => 1 - a ^ 2 * s).prod := by
  simp [sqPoly, Polynomial.eval_multiset_prod]

theorem prod_mul_prod_neg (A : Multiset ℂ) (k : ℂ) :
    (A.map fun a => 1 - a / k).prod * (A.map fun a => 1 - a / -k).prod =
      (sqPoly A).eval ((k ^ 2)⁻¹) := by
  rw [sqPoly_eval, ← Multiset.prod_map_mul]
  congr 1
  refine Multiset.map_congr rfl fun a _ => ?_
  rw [div_neg, div_eq_mul_inv, ← inv_pow]; ring

/-- A polynomial that is small along `u^{-2}` has vanishing lower coefficients. -/
theorem coeff_eq_zero_of_tendsto {P : Polynomial ℂ} {n : ℕ}
    (h : Tendsto (fun u : ℝ => (u : ℂ) ^ (2 * n) * P.eval (((u : ℂ) ^ 2)⁻¹)) atTop (𝓝 0)) :
    Polynomial.X ^ (n + 1) ∣ P := by
  suffices H : ∀ j ≤ n + 1, Polynomial.X ^ j ∣ P from H _ le_rfl
  intro j hj
  induction j with
  | zero => simp
  | succ j ih =>
    obtain ⟨Q, hQ⟩ := ih (by omega)
    have h1 : Tendsto (fun u : ℝ => Q.eval (((u : ℂ) ^ 2)⁻¹)) atTop (𝓝 0) := by
      refine squeeze_zero_norm' ?_ (tendsto_zero_iff_norm_tendsto_zero.1 h)
      filter_upwards [eventually_ge_atTop 1] with u hu
      have hu0 : (u : ℂ) ≠ 0 := by exact_mod_cast (by linarith : u ≠ 0)
      have hn : ‖(u : ℂ)‖ = u := by rw [norm_real, Real.norm_of_nonneg (by linarith)]
      have e : (u : ℂ) ^ (2 * n) * P.eval (((u : ℂ) ^ 2)⁻¹) =
          (u : ℂ) ^ (2 * (n - j)) * Q.eval (((u : ℂ) ^ 2)⁻¹) := by
        rw [hQ, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X,
          show 2 * n = 2 * (n - j) + 2 * j by omega, pow_add, pow_mul (u : ℂ) 2 j, inv_pow]
        field_simp
      rw [e, norm_mul, norm_pow, hn]
      exact le_mul_of_one_le_left (norm_nonneg _) (one_le_pow₀ hu)
    have h2 : Tendsto (fun u : ℝ => Q.eval (((u : ℂ) ^ 2)⁻¹)) atTop (𝓝 (Q.eval 0)) := by
      refine (Q.continuous.tendsto 0).comp ?_
      rw [tendsto_zero_iff_norm_tendsto_zero]
      have : Tendsto (fun u : ℝ => (u ^ 2)⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp (tendsto_pow_atTop two_ne_zero)
      refine this.congr fun u => ?_
      simp
    have h3 : Q.eval 0 = 0 := tendsto_nhds_unique h2 h1
    have h4 : Polynomial.X ∣ Q :=
      Polynomial.X_dvd_iff.2 (by rwa [Polynomial.coeff_zero_eq_eval_zero])
    obtain ⟨R, hR⟩ := h4
    exact ⟨R, by rw [hQ, hR]; ring⟩

/-- The quotient formula in Theorem 1.7. -/
theorem quotient_formula (hV : EM V) (hW : EM W) (oV : entireOrder (jostFunction V) < ⊤)
    (oW : entireOrder (jostFunction W) < ⊤) (hA : 0 ∉ A) (hB : 0 ∉ B) (h : IsChange V W A B) :
    ordZero V + A.card = ordZero W + B.card ∧ ∀ k : ℂ, k ≠ 0 →
      wJ (cpx W) k * (A.map fun a => 1 - a / k).prod =
        wJ (cpx V) k * (B.map fun b => 1 - b / k).prod := by
  obtain ⟨K, -, sV⟩ := exists_scatData hV
  obtain ⟨K', -, sW⟩ := exists_scatData hW
  have oV' := analyticOrderAt_wJ_ne_top hV
  have oW' := analyticOrderAt_wJ_ne_top hW
  have cV : ((ordZero V : ℕ) : ℕ∞) = analyticOrderAt (wJ (cpx V)) 0 := by
    rw [ordZero, jostFunction_eq hV]; exact ENat.natCast_toNat (oV' 0)
  have cW : ((ordZero W : ℕ) : ℕ∞) = analyticOrderAt (wJ (cpx W)) 0 := by
    rw [ordZero, jostFunction_eq hW]; exact ENat.natCast_toNat (oW' 0)
  set F : ℂ → ℂ := fun k => k ^ ordZero V * wJ (cpx W) k * msProd A k with hF
  set G : ℂ → ℂ := fun k => k ^ ordZero W * wJ (cpx V) k * msProd B k with hG
  have dF : Differentiable ℂ F :=
    ((differentiable_id.pow _).mul sW.dw).mul (differentiable_msProd A)
  have dG : Differentiable ℂ G :=
    ((differentiable_id.pow _).mul sV.dw).mul (differentiable_msProd B)
  have eF : ∀ z, analyticOrderAt F z = _ := order_product sW.dw (ordZero V) A
  have eG : ∀ z, analyticOrderAt G z = _ := order_product sV.dw (ordZero W) B
  have he : ∀ z, analyticOrderAt F z = analyticOrderAt G z := fun z => by
    rw [eF, eG]
    rcases eq_or_ne z 0 with rfl | hz
    · rw [Multiset.count_eq_zero_of_notMem hA, Multiset.count_eq_zero_of_notMem hB]
      simp only [ite_true, ← cV, ← cW]
      rw [add_comm (ordZero V : ℕ∞)]
    · have h1 := h z
      rw [res_eq hV hz, res_eq hW hz] at h1
      rw [ite_eq_right hz, ite_eq_right hz, zero_add, zero_add, ← ENat.natCast_toNat (oV' z),
        ← ENat.natCast_toNat (oW' z)]
      exact_mod_cast h1
  have h0 : ∀ z, analyticOrderAt G z ≠ ⊤ := fun z => by
    rw [eG, ← ENat.natCast_toNat (oV' z)]
    split_ifs <;> exact_mod_cast ENat.natCast_ne_top _
  -- growth
  have growth : ∀ {w : ℂ → ℂ}, Differentiable ℂ w → entireOrder w < ⊤ → ∀ (m : ℕ) (A : Multiset ℂ),
      ∃ (N : ℕ) (C : ℝ), 0 ≤ C ∧ ∀ k : ℂ, ‖k ^ m * w k * msProd A k‖ ≤
        Real.exp (C * (1 + ‖k‖) ^ N) := by
    intro w dw ow m A
    obtain ⟨N, C, hC, h1⟩ := expGrowth_nat dw.continuous ow
    obtain ⟨C', hC', h2⟩ := norm_msProd_le A
    refine ⟨N + 1, m + C + C', by positivity, fun k => ?_⟩
    have h3 : 1 ≤ 1 + ‖k‖ := by linarith [norm_nonneg k]
    have h4 : (1 + ‖k‖) ^ N ≤ (1 + ‖k‖) ^ (N + 1) := pow_le_pow_right₀ h3 (by omega)
    have h5 : 1 + ‖k‖ ≤ (1 + ‖k‖) ^ (N + 1) := le_self_pow₀ h3 (by omega)
    rw [norm_mul, norm_mul, add_mul, add_mul, Real.exp_add, Real.exp_add]
    gcongr
    · rw [norm_pow, Real.exp_natCast_mul]
      gcongr
      linarith [Real.add_one_le_exp ((1 + ‖k‖) ^ (N + 1))]
    · exact (h1 k).trans (by gcongr)
    · exact (h2 k).trans (by gcongr)
  obtain ⟨N₁, C₁, hC₁, g₁⟩ := growth sW.dw (by rwa [← jostFunction_eq hW]) (ordZero V) A
  obtain ⟨N₂, C₂, hC₂, g₂⟩ := growth sV.dw (by rwa [← jostFunction_eq hV]) (ordZero W) B
  have mono : ∀ {C : ℝ} {N : ℕ} (k : ℂ), 0 ≤ C → C ≤ C₁ + C₂ → N ≤ N₁ + N₂ →
      Real.exp (C * (1 + ‖k‖) ^ N) ≤ Real.exp ((C₁ + C₂) * (1 + ‖k‖) ^ (N₁ + N₂)) :=
    fun k h1 h2 h3 => by
      have : 1 ≤ 1 + ‖k‖ := by linarith [norm_nonneg k]
      gcongr
  obtain ⟨D₁, R₁, l₁⟩ := sW.logDeriv_product (ordZero V) A
  obtain ⟨D₂, R₂, l₂⟩ := sV.logDeriv_product (ordZero W) B
  have lim : ∀ {H : ℂ → ℂ} {D R : ℝ}, (∀ y : ℝ, R ≤ y → ‖logDeriv H (y * I)‖ ≤ D / y) →
      Tendsto (fun y : ℝ => logDeriv H (y * I)) atTop (𝓝 0) := fun {H D R} h1 => by
    refine squeeze_zero_norm' ?_ ((tendsto_const_nhds (x := D)).div_atTop tendsto_id)
    filter_upwards [eventually_ge_atTop R] with y hy using h1 y hy
  obtain ⟨c, hc, hFG⟩ := proportional dF dG h0 he (add_nonneg hC₁ hC₂)
    (fun k => (g₁ k).trans (mono k hC₁ (by linarith) (by omega)))
    (fun k => (g₂ k).trans (mono k hC₂ (by linarith) (by omega)))
    (lim fun y hy => (l₁ y hy).2) (lim fun y hy => (l₂ y hy).2)
    ((eventually_ge_atTop R₂).mono fun y hy => (l₂ y hy).1)
  -- asymptotics on the imaginary axis
  have key : ∀ k : ℂ, k ≠ 0 → k ^ (ordZero V + A.card) * (wJ (cpx W) k *
      (A.map fun a => 1 - a / k).prod) = c * (k ^ (ordZero W + B.card) * (wJ (cpx V) k *
        (B.map fun b => 1 - b / k).prod)) := fun k hk => by
    have := hFG k
    simp only [hF, hG, msProd_eq_mul hk] at this
    rw [pow_add, pow_add]
    linear_combination this
  have tl : ∀ {w b : ℂ → ℂ} {K : Finset ℝ}, ScatData w b K → ∀ A : Multiset ℂ,
      Tendsto (fun y : ℝ => w (y * I) / ((y : ℂ) * I) *
        (A.map fun a => 1 - a / ((y : ℂ) * I)).prod) atTop (𝓝 (2 * I)) := fun s A => by
    simpa using s.tendsto_div.mul (tendsto_prod_one_sub A)
  have h2I : (2 * I : ℂ) ≠ 0 := by simp
  have t1 := (tl sW A).norm.div (tl sV B).norm (norm_ne_zero_iff.2 h2I)
  rw [div_self (norm_ne_zero_iff.2 h2I)] at t1
  obtain ⟨R, hR, hw⟩ := sV.norm_w_ge
  have nz : ∀ᶠ y : ℝ in atTop, wJ (cpx V) (y * I) / ((y : ℂ) * I) *
      (B.map fun b => 1 - b / ((y : ℂ) * I)).prod ≠ 0 :=
    (tl sV B).eventually_ne h2I
  have t2 := (tl sW A).div (tl sV B) h2I
  rw [div_self h2I] at t2
  have kq : ∀ᶠ y : ℝ in atTop, wJ (cpx W) (y * I) / ((y : ℂ) * I) *
      (A.map fun a => 1 - a / ((y : ℂ) * I)).prod / (wJ (cpx V) (y * I) / ((y : ℂ) * I) *
      (B.map fun b => 1 - b / ((y : ℂ) * I)).prod) * ((y : ℂ) * I) ^ (ordZero V + A.card) =
        c * ((y : ℂ) * I) ^ (ordZero W + B.card) := by
    filter_upwards [nz, eventually_gt_atTop 0] with y h1 h2
    have hk : (y : ℂ) * I ≠ 0 := by simp [h2.ne']
    have := key _ hk
    rw [div_mul_eq_mul_div, div_eq_iff h1]
    linear_combination this / ((y : ℂ) * I)
  have hcard : ordZero V + A.card = ordZero W + B.card := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · -- `c (iy)^n → 1` is impossible
      obtain ⟨n, hn, e⟩ : ∃ n : ℕ, n ≠ 0 ∧ ordZero W + B.card = ordZero V + A.card + n :=
        ⟨_, Nat.sub_ne_zero_of_lt hlt, (Nat.add_sub_cancel' hlt.le).symm⟩
      have t3 : Tendsto (fun y : ℝ => ‖c‖ * y ^ n) atTop (𝓝 1) := by
        have := t2.norm
        rw [norm_one] at this
        refine this.congr' ?_
        filter_upwards [kq, eventually_gt_atTop 0] with y h1 h2
        have hk : ((y : ℂ) * I) ^ (ordZero V + A.card) ≠ 0 := pow_ne_zero _ (by simp [h2.ne'])
        have h3 := mul_right_cancel₀ (c := c * ((y : ℂ) * I) ^ n) hk
          (h1.trans (by rw [e, pow_add]; ring))
        rw [Pi.div_apply, h3]
        simp [abs_of_pos h2]
      exact not_tendsto_nhds_of_tendsto_atTop
        ((tendsto_pow_atTop hn).const_mul_atTop (norm_pos_iff.2 hc)) _ t3
    · obtain ⟨n, hn, e⟩ : ∃ n : ℕ, n ≠ 0 ∧ ordZero V + A.card = ordZero W + B.card + n :=
        ⟨_, Nat.sub_ne_zero_of_lt hlt, (Nat.add_sub_cancel' hlt.le).symm⟩
      have t3 : Tendsto (fun y : ℝ => ‖c‖ * (y ^ n)⁻¹) atTop (𝓝 1) := by
        have := t2.norm
        rw [norm_one] at this
        refine this.congr' ?_
        filter_upwards [kq, eventually_gt_atTop 0] with y h1 h2
        have hk : ((y : ℂ) * I) ^ (ordZero W + B.card) ≠ 0 := pow_ne_zero _ (by simp [h2.ne'])
        have hk' : ((y : ℂ) * I) ^ n ≠ 0 := pow_ne_zero _ (by simp [h2.ne'])
        rw [e, pow_add, mul_comm (((y : ℂ) * I) ^ (ordZero W + B.card)), ← mul_assoc] at h1
        rw [Pi.div_apply, eq_div_of_mul_eq hk' (mul_right_cancel₀ hk h1)]
        simp [abs_of_pos h2, div_eq_mul_inv]
      have t4 : Tendsto (fun y : ℝ => ‖c‖ * (y ^ n)⁻¹) atTop (𝓝 0) := by
        simpa using (tendsto_inv_atTop_zero.comp (tendsto_pow_atTop hn)).const_mul ‖c‖
      exact one_ne_zero (tendsto_nhds_unique t3 t4)
  have hc1 : c = 1 := by
    refine tendsto_nhds_unique (tendsto_const_nhds.congr' ?_) t2
    filter_upwards [kq, eventually_gt_atTop 0] with y h1 h2
    have hk : ((y : ℂ) * I) ^ (ordZero W + B.card) ≠ 0 := pow_ne_zero _ (by simp [h2.ne'])
    rw [hcard] at h1
    rw [Pi.div_apply]
    exact (mul_right_cancel₀ hk h1).symm
  refine ⟨hcard, fun k hk => ?_⟩
  have := key k hk
  rw [hcard, hc1, one_mul] at this
  exact mul_left_cancel₀ (pow_ne_zero _ hk) this

/-- The quotient formula for the products `w(k) w(-k)`. -/
theorem quotient_even (h : ∀ k : ℂ, k ≠ 0 → wJ (cpx W) k * (A.map fun a => 1 - a / k).prod =
    wJ (cpx V) k * (B.map fun b => 1 - b / k).prod) {k : ℂ} (hk : k ≠ 0) :
    wJ (cpx W) k * wJ (cpx W) (-k) * (sqPoly A).eval ((k ^ 2)⁻¹) =
      wJ (cpx V) k * wJ (cpx V) (-k) * (sqPoly B).eval ((k ^ 2)⁻¹) := by
  rw [← prod_mul_prod_neg, ← prod_mul_prod_neg]
  linear_combination (wJ (cpx W) (-k) * (A.map fun a => 1 - a / -k).prod) * h k hk +
    (wJ (cpx V) k * (B.map fun b => 1 - b / k).prod) * h (-k) (neg_ne_zero.2 hk)

/-- If `u^n b(u) → 0` for both potentials, then the first `n + 1` coefficients agree. -/
theorem sqPoly_dvd (hV : EM V) (hW : EM W)
    (h : ∀ k : ℂ, k ≠ 0 → wJ (cpx W) k * (A.map fun a => 1 - a / k).prod =
      wJ (cpx V) k * (B.map fun b => 1 - b / k).prod) {n : ℕ}
    (tV : Tendsto (fun u : ℝ => (u : ℂ) ^ n * bJ (cpx V) u) atTop (𝓝 0))
    (tW : Tendsto (fun u : ℝ => (u : ℂ) ^ n * bJ (cpx W) u) atTop (𝓝 0)) :
    Polynomial.X ^ (n + 2) ∣ sqPoly A - sqPoly B := by
  refine coeff_eq_zero_of_tendsto (n := n + 1) ?_
  have hs : Tendsto (fun u : ℝ => ((u : ℂ) ^ 2)⁻¹) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have : Tendsto (fun u : ℝ => (u ^ 2)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_pow_atTop two_ne_zero)
    exact this.congr fun u => by simp
  have hp : ∀ P : Polynomial ℂ, Tendsto (fun u : ℝ => P.eval (((u : ℂ) ^ 2)⁻¹)) atTop
      (𝓝 (P.eval 0)) := fun P => (P.continuous.tendsto 0).comp hs
  have sq : ∀ {V : ℝ → ℝ}, EM V → Tendsto (fun u : ℝ => (u : ℂ) ^ n * bJ (cpx V) u) atTop (𝓝 0) →
      Tendsto (fun u : ℝ => (u : ℂ) ^ (2 * n) * (bJ (cpx V) u * bJ (cpx V) (-u))) atTop (𝓝 0) := by
    intro V hV t
    rw [tendsto_zero_iff_norm_tendsto_zero] at t ⊢
    have := t.pow 2
    rw [zero_pow two_ne_zero] at this
    refine this.congr fun u => ?_
    have h1 := bJ_conj V u
    rw [conj_ofReal] at h1
    rw [h1]
    simp only [norm_mul, norm_pow, RCLike.norm_conj]
    ring
  have t := (((sq hV tV).mul (hp (sqPoly B))).sub ((sq hW tW).mul (hp (sqPoly A)))).div_const 4
  simp only [zero_mul, sub_zero, zero_div] at t
  refine t.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with u hu
  have hu0 : (u : ℂ) ≠ 0 := by exact_mod_cast hu.ne'
  have h1 := quotient_even h hu0
  have h2 := wJ_unit hV.ofReal u
  have h3 := wJ_unit hW.ofReal u
  rw [Polynomial.eval_sub, show 2 * (n + 1) = 2 * n + 2 by ring, pow_add]
  linear_combination (-(u : ℂ) ^ (2 * n) / 4) * (h1 - (sqPoly A).eval (((u : ℂ) ^ 2)⁻¹) * h3 +
    (sqPoly B).eval (((u : ℂ) ^ 2)⁻¹) * h2)

/-- **Theorem 1.7.** -/
theorem rigid' (hV : EM V) (hW : EM W) (oV : entireOrder (jostFunction V) < ⊤)
    (oW : entireOrder (jostFunction W) < ⊤) (hA : 0 ∉ A) (hB : 0 ∉ B) (h : IsChange V W A B) :
    (∀ k : ℂ, k ≠ 0 → jostFunction W k * (A.map fun a => 1 - a / k).prod =
      jostFunction V k * (B.map fun b => 1 - b / k).prod) ∧
    powerDiff A B 2 = 0 ∧ (A = 0 ↔ B = 0) := by
  obtain ⟨h1, h2⟩ := quotient_formula hV hW oV oW hA hB h
  have h3 : powerDiff A B 2 = 0 := by
    have h4 := sqPoly_dvd hV hW h2 (n := 0) (by simpa using bJ_tendsto hV.ofReal)
      (by simpa using bJ_tendsto hW.ofReal)
    have h5 := Polynomial.X_pow_dvd_iff.1 h4 1 (by norm_num)
    rw [Polynomial.coeff_sub, sqPoly_coeff_one, sqPoly_coeff_one] at h5
    rw [powerDiff]
    linear_combination h5
  refine ⟨by rwa [jostFunction_eq hV, jostFunction_eq hW], h3, ?_⟩
  have oV1 := ordZero_le_one hV
  have oW1 := ordZero_le_one hW
  constructor
  · rintro rfl
    rw [Multiset.card_zero, add_zero] at h1
    rcases Nat.lt_or_ge B.card 1 with h4 | h4
    · exact Multiset.card_eq_zero.1 (by omega)
    · obtain ⟨b, rfl⟩ := Multiset.card_eq_one.1 (show B.card = 1 by omega)
      have h5 : b = 0 := by simpa [powerDiff] using h3
      exact absurd (by simp [h5]) hB
  · rintro rfl
    rw [Multiset.card_zero, add_zero] at h1
    rcases Nat.lt_or_ge A.card 1 with h4 | h4
    · exact Multiset.card_eq_zero.1 (by omega)
    · obtain ⟨b, rfl⟩ := Multiset.card_eq_one.1 (show A.card = 1 by omega)
      have h5 : b = 0 := by simpa [powerDiff] using h3
      exact absurd (by simp [h5]) hA

end RapidDecay
