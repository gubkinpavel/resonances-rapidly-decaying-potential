module

public import RapidDecay.LogBounds
public import RapidDecay.FullSmooth

/-!
# The derivatives of `𝒰 - 4k²` far from the origin

`𝒰 - 4k² = 4k²(e^g - 1)`; the weighted integrals of the Taylor coefficients of `e^g` bound the
integrals of the derivatives.
-/

@[expose] public section

noncomputable section

open scoped ComplexConjugate ENNReal
open MeasureTheory Filter Topology Complex Set Metric

namespace RapidDecay

variable {S : ℂ → ℕ} {q m n : ℕ} {Q : Polynomial ℝ} {δ σ : ℝ}

theorem tc_congr {f g : ℂ → ℂ} {x : ℂ} (h : f =ᶠ[𝓝 x] g) (l : ℕ) : tc f l x = tc g l x := by
  rw [tc, tc, h.iteratedDeriv_eq l]

theorem tc_const_mul (c : ℂ) (f : ℂ → ℂ) (l : ℕ) (x : ℂ) : tc (fun k => c * f k) l x = c * tc f l x := by
  rw [tc, iteratedDeriv_const_mul_field, tc, mul_div_assoc]

theorem tc_id_mul {G : ℂ → ℂ} {x : ℂ} (hG : AnalyticAt ℂ G x) (l : ℕ) :
    tc (fun k => k * G k) (l + 1) x = x * tc G (l + 1) x + tc G l x := by
  have h1 : ∀ j : ℕ, tc (fun k => k) (j + 2) x = 0 := fun j => by
    have := iteratedDeriv_poly_zero (P := Polynomial.X) (n := j + 2)
      (by rw [Polynomial.natDegree_X]; omega) x
    simp only [Polynomial.eval_X] at this
    rw [tc, this, zero_div]
  have h2 : tc (fun k => k) 1 x = 1 := by simp [tc]
  rw [tc_mul (f := fun k => k) analyticAt_id hG, Finset.sum_range_succ', Finset.sum_range_succ',
    Finset.sum_eq_zero fun j _ => by rw [h1, zero_mul], zero_add, h2, tc_zero, one_mul]
  simp [add_comm]

theorem tc_sub_one (E : ℂ → ℂ) (x : ℂ) (l : ℕ) :
    tc (fun k => E k - 1) (l + 1) x = tc E (l + 1) x := by
  rw [tc, tc, iteratedDeriv_succ', iteratedDeriv_succ']
  congr 2
  funext k
  exact deriv_sub_const 1

/-- The coefficients of `4k²F(k)`. -/
theorem norm_tc_sq_mul {F : ℂ → ℂ} {x : ℝ} (hx : 1 ≤ x) (hF : AnalyticAt ℂ F x) :
    ‖tc (fun k => 4 * (k * (k * F k))) 1 x‖ ≤ 8 * (x ^ 2 * ‖tc F 1 x‖ + x ^ 2 * ‖tc F 0 x‖) ∧
    ∀ l : ℕ, ‖tc (fun k => 4 * (k * (k * F k))) (l + 2) x‖ ≤
      8 * (x ^ 2 * ‖tc F (l + 2) x‖ + x ^ 2 * ‖tc F (l + 1) x‖ + x ^ 2 * ‖tc F l x‖) := by
  have h1 : AnalyticAt ℂ (fun k => k * F k) x := analyticAt_id.mul hF
  have hx0 : 0 ≤ x := by linarith
  have hx2 : x ≤ x ^ 2 := by nlinarith
  have hx1 : 1 ≤ x ^ 2 := one_le_pow₀ hx
  have nx : ‖(x : ℂ)‖ = x := by rw [norm_real, Real.norm_of_nonneg hx0]
  constructor
  · rw [tc_const_mul, tc_id_mul h1, tc_id_mul hF, tc_zero (fun k => k * F k), ← tc_zero F, norm_mul,
      norm_ofNat]
    have e : (x : ℂ) * (x * tc F (0 + 1) x + tc F 0 x) + x * tc F 0 x =
        x ^ 2 * tc F 1 x + 2 * x * tc F 0 x := by ring
    rw [e]
    have h2 := norm_add_le ((x : ℂ) ^ 2 * tc F 1 x) (2 * x * tc F 0 x)
    rw [norm_mul, norm_mul, norm_mul, norm_pow, nx, norm_ofNat] at h2
    nlinarith [norm_nonneg (tc F 0 x), norm_nonneg (tc F 1 x),
      mul_nonneg (sub_nonneg.2 hx2) (norm_nonneg (tc F 0 x))]
  · intro l
    rw [tc_const_mul, tc_id_mul h1, tc_id_mul hF, tc_id_mul hF, norm_mul, norm_ofNat]
    have e : (x : ℂ) * (x * tc F (l + 1 + 1) x + tc F (l + 1) x) + (x * tc F (l + 1) x + tc F l x) =
        x ^ 2 * tc F (l + 2) x + 2 * x * tc F (l + 1) x + tc F l x := by ring
    rw [e]
    have h2 := (norm_add_le ((x : ℂ) ^ 2 * tc F (l + 2) x + 2 * x * tc F (l + 1) x) (tc F l x)).trans
      (add_le_add_left (norm_add_le _ _) _)
    rw [norm_mul, norm_mul, norm_mul, norm_pow, nx, norm_ofNat] at h2
    nlinarith [norm_nonneg (tc F l x), norm_nonneg (tc F (l + 1) x), norm_nonneg (tc F (l + 2) x),
      mul_nonneg (sub_nonneg.2 hx2) (norm_nonneg (tc F (l + 1) x)),
      mul_nonneg (sub_nonneg.2 hx1) (norm_nonneg (tc F l x)),
      mul_nonneg (sq_nonneg x) (norm_nonneg (tc F (l + 2) x))]

/-- The function `𝒰(k)/(4k²) = e^g`. -/
def Ex (S : ℂ → ℕ) (δ : ℝ) (m : ℕ) (Q : Polynomial ℝ) (k : ℂ) : ℂ :=
  calU S ⌊rho δ / 2⌋₊ m Q k / (4 * k ^ 2)

/-- The function `ℋ = 𝒰 - 4k²`. -/
abbrev Hm (S : ℂ → ℕ) (δ : ℝ) (m : ℕ) (Q : Polynomial ℝ) (k : ℂ) : ℂ :=
  calU S ⌊rho δ / 2⌋₊ m Q k - 4 * k ^ 2

theorem Hm_eq {k : ℂ} (hk : k ≠ 0) : Hm S δ m Q k = 4 * (k * (k * (Ex S δ m Q k - 1))) := by
  rw [Hm, Ex]; field_simp

theorem FullData.Ex_analytic (h : FullData S δ m Q) {x : ℝ} (hx : 0 < x) :
    AnalyticAt ℂ (Ex S δ m Q) x := by
  have hx0 : (x : ℂ) ≠ 0 := ofReal_ne_zero.2 hx.ne'
  exact ((differentiable_calU h.gen m Q).analyticAt _).div (by fun_prop) (by positivity)

theorem FullData.Ex_ode (h : FullData S δ m Q) {x : ℝ} (hx : 0 < x) :
    deriv (Ex S δ m Q) =ᶠ[𝓝 (x : ℂ)] fun k => Lm S δ m Q k * Ex S δ m Q k := by
  have hx0 : (x : ℂ) ≠ 0 := ofReal_ne_zero.2 hx.ne'
  have hU := differentiable_calU h.gen m Q
  filter_upwards [isOpen_ne.mem_nhds hx0,
    hU.continuous.continuousAt.eventually_ne (calU_ne_zero h.gen h.im h.mle Q hx)] with k h1 h2
  have h1' : k ≠ 0 := h1
  have h3 : HasDerivAt (fun k : ℂ => 4 * k ^ 2) (4 * (2 * k)) k := by
    simpa using (hasDerivAt_pow 2 k).const_mul 4
  have h4 : HasDerivAt (Ex S δ m Q) _ k := (hU k).hasDerivAt.div h3 (by positivity)
  rw [h4.deriv, Lm, lamU, logDeriv_apply, Ex]
  field_simp

theorem FullData.norm_Ex (h : FullData S δ m Q) {x : ℝ} (hx : 0 < x) :
    ‖Ex S δ m Q x‖ = Real.exp (logPot S ⌊rho δ / 2⌋₊ m Q x) := by
  rw [Ex, norm_div, ← exp_logPot h.gen h.im h.mle Q hx, norm_mul, norm_pow, norm_real, norm_ofNat,
    Real.norm_of_nonneg hx.le, mul_div_cancel_left₀ _ (by positivity)]

theorem bw_step (hσ : 1 ≤ σ) (l : ℕ) : bw σ l ≤ 4 ^ l * bw σ (l + 1) := by
  rcases Nat.eq_zero_or_pos l with rfl | hl
  · simp [bw]
  have hl' : (1 : ℝ) ≤ l := by exact_mod_cast hl
  have hl0 : (0 : ℝ) < l := by linarith
  have h1 : ((l + 1 : ℕ) : ℝ) ^ (l + 1) ≤ 4 ^ l * (l : ℝ) ^ l := by
    have h2 : ((l + 1 : ℕ) : ℝ) ≤ 2 ^ l := by exact_mod_cast Nat.lt_two_pow_self (n := l)
    have h3 : ((l + 1 : ℕ) : ℝ) ≤ 2 * l := by push_cast; linarith
    calc _ = ((l + 1 : ℕ) : ℝ) ^ l * ((l + 1 : ℕ) : ℝ) := pow_succ _ _
      _ ≤ (2 * l) ^ l * 2 ^ l := by gcongr
      _ = _ := by rw [mul_pow, show (4 : ℝ) = 2 * 2 by norm_num, mul_pow]; ring
  have e : ∀ j : ℕ, 0 < j → bw σ j = (((j : ℝ) ^ j) ^ (1 / σ))⁻¹ := fun j hj => by
    have : (0 : ℝ) < j := by exact_mod_cast hj
    rw [bw, Real.rpow_neg this.le, ← Real.rpow_natCast, ← Real.rpow_mul this.le]
    congr 2; ring
  rw [e l hl, e (l + 1) l.succ_pos, ← div_eq_mul_inv, inv_eq_one_div, div_le_div_iff₀ (by positivity)
    (by positivity), one_mul]
  have hs : 1 / σ ≤ 1 := by rw [div_le_one (by linarith)]; exact hσ
  calc _ ≤ (4 ^ l * (l : ℝ) ^ l) ^ (1 / σ) := Real.rpow_le_rpow (by positivity) h1 (by positivity)
    _ = (4 ^ l) ^ (1 / σ) * ((l : ℝ) ^ l) ^ (1 / σ) := Real.mul_rpow (by positivity) (by positivity)
    _ ≤ _ := by
        gcongr
        calc ((4 : ℝ) ^ l) ^ (1 / σ) ≤ (4 ^ l) ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le (one_le_pow₀ (by norm_num)) hs
          _ = _ := Real.rpow_one _

/-- The integrals of the derivatives over the half-line `(e^{n+1},∞)`. -/
theorem FullData.tail (h : FullData S δ m Q) (hc : CoeffBounds δ (Lm S δ m Q))
    (hi : IntegrableOn (fun x => x ^ 2 * logPot S ⌊rho δ / 2⌋₊ m Q x) (Ioi 1))
    (hH : Integrable fun x : ℝ => Hm S δ m Q x) {M : ℝ} (hM : 0 ≤ M)
    (hg : ∀ x : ℝ, 1 < x → Real.exp (logPot S ⌊rho δ / 2⌋₊ m Q x) ≤ M) :
    ∃ (N : ℕ) (K : ℝ), 3 < N ∧ 1 ≤ K ∧
      (∀ n, N ≤ n → ∫⁻ x in Ioi (Real.exp (n + 1)), ENNReal.ofReal ‖tc (Hm S δ m Q) n x‖ ≤
        ENNReal.ofReal (K ^ n * bw (rho δ) n)) ∧
      ∀ n ≤ N, ∫⁻ x in Ioi (Real.exp (N + 1)), ENNReal.ofReal ‖tc (Hm S δ m Q) n x‖ < ⊤ := by
  obtain ⟨N, D, hN, hNr, hD, hb⟩ := h.coeff_bounds hc hi
  have hρ := one_le_rho h.pos
  have hbw := fun l => (bw_pos (rho δ) l).le
  set F : ℂ → ℂ := fun k => Ex S δ m Q k - 1
  have hF : ∀ x : ℝ, 0 < x → AnalyticAt ℂ F x := fun x hx => (h.Ex_analytic hx).sub analyticAt_const
  have e : ∀ x : ℝ, 0 < x → ∀ l, tc (Hm S δ m Q) l x = tc (fun k => 4 * (k * (k * F k))) l x :=
    fun x hx l => tc_congr (by
      filter_upwards [isOpen_ne.mem_nhds (ofReal_ne_zero.2 hx.ne' : (x : ℂ) ≠ 0)] with k hk
      exact Hm_eq hk) l
  have hX1 : ∀ n : ℕ, 1 ≤ Real.exp ((n : ℝ) + 1) := fun n => Real.one_le_exp (by positivity)
  -- integrals of the coefficients
  have hint : ∀ n, N ≤ n → ∀ l < n, ∫⁻ x in Ioi (Real.exp (n + 1)),
      ENNReal.ofReal (x ^ 2 * ‖tc F (l + 1) x‖) ≤
        ENNReal.ofReal (M * (8 * D ^ 2) ^ (l + 1) * bw (rho δ) (l + 1)) := fun n hn l hl => by
    have hp : ∀ x : ℝ, Real.exp (n + 1) < x → 0 < x := fun x hx => (Real.exp_pos _).trans hx
    have h1 := exp_coeff_integral (n := n) (E := Ex S δ m Q) (L := Lm S δ m Q) hρ hD hM
      (X := Real.exp (n + 1)) (by
        have : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp 1]
        calc (2 : ℝ) ^ n ≤ Real.exp 1 ^ n := by gcongr
          _ = Real.exp n := by rw [← Real.exp_natCast_mul, mul_one]
          _ ≤ _ := Real.exp_le_exp.2 (by linarith)) (fun x hx => h.Ex_analytic (hp x hx))
      (fun x hx => h.analytic (hp x hx)) (fun x hx => h.Ex_ode (hp x hx))
      (fun x hx => by rw [h.norm_Ex (hp x hx)]; exact hg x ((hX1 n).trans_lt hx))
      (fun j hj => (hb n hn j hj).1) (fun j hj => (hb n hn j hj).2) hl
    refine le_trans (setLIntegral_mono_ae' measurableSet_Ioi (Eventually.of_forall fun x hx => ?_)) h1
    rw [tc_sub_one]
  have hm : ∀ (n l : ℕ), AEMeasurable (fun x : ℝ => ENNReal.ofReal (x ^ 2 * ‖tc F l x‖))
      (volume.restrict (Ioi (Real.exp ((n : ℝ) + 1)))) := fun n l => by
    have h1 : ContinuousOn (fun x : ℝ => x ^ 2 * ‖tc F l x‖) (Ioi (Real.exp ((n : ℝ) + 1))) :=
      (continuous_pow 2).continuousOn.mul (continuousOn_tc (fun x hx => hF x ((Real.exp_pos _).trans hx)) l).norm
    exact (h1.aemeasurable measurableSet_Ioi).ennreal_ofReal
  have h8 : ENNReal.ofReal 8 ≠ ⊤ := ENNReal.ofReal_ne_top
  have hsum : ∀ (n l : ℕ), ∫⁻ x in Ioi (Real.exp ((n : ℝ) + 1)), ENNReal.ofReal ‖tc (Hm S δ m Q) (l + 2) x‖ ≤
      ENNReal.ofReal 8 * ((∫⁻ x in Ioi (Real.exp ((n : ℝ) + 1)), ENNReal.ofReal (x ^ 2 * ‖tc F (l + 2) x‖)) +
        (∫⁻ x in Ioi (Real.exp ((n : ℝ) + 1)), ENNReal.ofReal (x ^ 2 * ‖tc F (l + 1) x‖)) +
        ∫⁻ x in Ioi (Real.exp ((n : ℝ) + 1)), ENNReal.ofReal (x ^ 2 * ‖tc F l x‖)) := fun n l => by
    rw [← lintegral_add_left' (hm n _), ← lintegral_add_left' (by exact (hm n _).add (hm n _)),
      ← lintegral_const_mul' _ _ h8]
    refine setLIntegral_mono_ae' measurableSet_Ioi (Eventually.of_forall fun x hx => ?_)
    have hx1 : 1 < x := (hX1 n).trans_lt hx
    rw [← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_mul (by norm_num),
      e x (by linarith)]
    exact ENNReal.ofReal_le_ofReal ((norm_tc_sq_mul hx1.le (hF x (by linarith))).2 l)
  -- the zeroth coefficient
  have hzero : ∀ n : ℕ, ∫⁻ x in Ioi (Real.exp ((n : ℝ) + 1)), ENNReal.ofReal (x ^ 2 * ‖tc F 0 x‖) < ⊤ := fun n => by
    refine lt_of_le_of_lt ?_ (hasFiniteIntegral_iff_norm _ |>.1 hH.2)
    refine (setLIntegral_mono_ae' measurableSet_Ioi (Eventually.of_forall fun x hx => ?_)).trans
      (setLIntegral_le_lintegral _ _)
    have hx0 : 0 < x := (Real.exp_pos _).trans hx
    refine ENNReal.ofReal_le_ofReal ?_
    rw [Hm_eq (ofReal_ne_zero.2 hx0.ne'), tc_zero, norm_mul, norm_mul, norm_mul, norm_real, norm_ofNat,
      Real.norm_of_nonneg hx0.le]
    have : 0 ≤ x ^ 2 * ‖F x‖ := by positivity
    change _ ≤ 4 * (x * (x * ‖F x‖))
    nlinarith
  have hfin : ∀ l ≤ N, ∫⁻ x in Ioi (Real.exp ((N : ℝ) + 1)), ENNReal.ofReal (x ^ 2 * ‖tc F l x‖) < ⊤ :=
    fun l hl => by
      rcases l with _ | l
      · exact hzero N
      · exact (hint N le_rfl l hl).trans_lt ENNReal.ofReal_lt_top
  refine ⟨N, 24 * (1 + M) * (8 * D ^ 2) * 16, hN, ?_, fun n hn => ?_, fun n hn => ?_⟩
  · nlinarith [one_le_pow₀ hD (n := 2), mul_nonneg hM (sq_nonneg D)]
  · -- high derivatives
    obtain ⟨l, rfl⟩ : ∃ l, n = l + 3 := ⟨n - 3, by omega⟩
    refine (hsum (l + 3) (l + 1)).trans ?_
    set A := 8 * D ^ 2
    have hA : 1 ≤ A := by simp only [A]; nlinarith [one_le_pow₀ hD (n := 2)]
    have b1 := bw_step hρ (l + 1)
    have b2 := bw_step hρ (l + 2)
    have key : ∀ j, j ≤ l + 2 → l ≤ j → M * A ^ (j + 1) * bw (rho δ) (j + 1) ≤
        M * A ^ (l + 3) * (16 ^ (l + 3) * bw (rho δ) (l + 3)) := fun j hj hj' => by
      have h3 : bw (rho δ) (j + 1) ≤ 16 ^ (l + 3) * bw (rho δ) (l + 3) := by
        have hb3 := hbw (l + 3)
        have h4 : (4 : ℝ) ^ (l + 2) * bw (rho δ) (l + 3) ≤ 16 ^ (l + 3) * bw (rho δ) (l + 3) := by
          gcongr
          calc (4 : ℝ) ^ (l + 2) ≤ 4 ^ (l + 3) := pow_le_pow_right₀ (by norm_num) (by omega)
            _ ≤ _ := by gcongr; norm_num
        obtain rfl | rfl | rfl : j = l ∨ j = l + 1 ∨ j = l + 2 := by omega
        · calc _ ≤ 4 ^ (j + 1) * (4 ^ (j + 2) * bw (rho δ) (j + 3)) := b1.trans (by gcongr)
            _ ≤ 4 ^ (j + 3) * (4 ^ (j + 3) * bw (rho δ) (j + 3)) := by gcongr <;> norm_num
            _ = _ := by rw [← mul_assoc, ← mul_pow]; norm_num
        · exact b2.trans h4
        · exact le_mul_of_one_le_left hb3 (one_le_pow₀ (by norm_num))
      have : A ^ (j + 1) ≤ A ^ (l + 3) := pow_le_pow_right₀ hA (by omega)
      have := hbw (j + 1)
      gcongr
    set T := M * A ^ (l + 3) * (16 ^ (l + 3) * bw (rho δ) (l + 3))
    have hT : 0 ≤ T := by have := hbw (l + 3); positivity
    calc _ ≤ ENNReal.ofReal 8 * (ENNReal.ofReal T + ENNReal.ofReal T + ENNReal.ofReal T) := by
          gcongr
          · exact (hint _ hn (l + 2) (by omega)).trans (ENNReal.ofReal_le_ofReal (key _ le_rfl (by omega)))
          · exact (hint _ hn (l + 1) (by omega)).trans (ENNReal.ofReal_le_ofReal (key _ (by omega) (by omega)))
          · exact (hint _ hn l (by omega)).trans (ENNReal.ofReal_le_ofReal (key _ (by omega) le_rfl))
      _ = ENNReal.ofReal (24 * T) := by
          rw [← ENNReal.ofReal_add hT hT, ← ENNReal.ofReal_add (by positivity) hT,
            ← ENNReal.ofReal_mul (by norm_num)]
          congr 1; ring
      _ ≤ _ := by
          refine ENNReal.ofReal_le_ofReal ?_
          have h5 : 24 * M ≤ (24 * (1 + M)) ^ (l + 3) := by
            calc 24 * M ≤ 24 * (1 + M) := by linarith
              _ ≤ _ := le_self_pow₀ (by linarith) (by omega)
          have := hbw (l + 3)
          calc 24 * T = 24 * M * (A ^ (l + 3) * 16 ^ (l + 3) * bw (rho δ) (l + 3)) := by
                simp only [T]; ring
            _ ≤ (24 * (1 + M)) ^ (l + 3) * (A ^ (l + 3) * 16 ^ (l + 3) * bw (rho δ) (l + 3)) := by gcongr
            _ = _ := by rw [mul_pow _ (16 : ℝ), mul_pow _ A]; ring
  · -- low derivatives
    rcases n with _ | _ | l
    · refine lt_of_le_of_lt (setLIntegral_le_lintegral _ _) ?_
      simp only [tc_zero]
      exact hasFiniteIntegral_iff_norm _ |>.1 hH.2
    · refine lt_of_le_of_lt (b := ENNReal.ofReal 8 * ((∫⁻ x in Ioi (Real.exp ((N : ℝ) + 1)),
        ENNReal.ofReal (x ^ 2 * ‖tc F 1 x‖)) + ∫⁻ x in Ioi (Real.exp ((N : ℝ) + 1)),
          ENNReal.ofReal (x ^ 2 * ‖tc F 0 x‖))) ?_
        (ENNReal.mul_lt_top h8.lt_top (ENNReal.add_lt_top.2 ⟨hfin 1 (by omega), hfin 0 (by omega)⟩))
      rw [← lintegral_add_left' (hm N _), ← lintegral_const_mul' _ _ h8]
      refine setLIntegral_mono_ae' measurableSet_Ioi (Eventually.of_forall fun x hx => ?_)
      have hx1 : 1 < x := (hX1 N).trans_lt hx
      rw [← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_mul (by norm_num),
        e x (by linarith)]
      exact ENNReal.ofReal_le_ofReal (norm_tc_sq_mul hx1.le (hF x (by linarith))).1
    · exact (hsum N l).trans_lt (ENNReal.mul_lt_top h8.lt_top (ENNReal.add_lt_top.2
        ⟨ENNReal.add_lt_top.2 ⟨hfin _ hn, hfin _ (by omega)⟩, hfin _ (by omega)⟩))

end RapidDecay
