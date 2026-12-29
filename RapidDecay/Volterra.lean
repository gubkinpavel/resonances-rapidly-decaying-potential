module

public import RapidDecay.HolomorphicIntegral
public import RapidDecay.Moments

/-!
# The Volterra operator of the Jost equation

`a = 1 + volt q k a`, where `volt q k f x = ∫_x^∞ κ(y-x) q(y) f(y) dy` and
`κ(s) = ∫_0^s e^{2ikv} dv`, is the integral equation for `a(x) = e^{-ikx} f₊(x,k)`. The iterates
`voltIt q k n` of the operator, applied to the constant one, satisfy a factorial bound.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology Complex Set

namespace RapidDecay

/-- The Volterra kernel `∫_0^s e^{2ikv} dv`. -/
def kap (k : ℂ) (s : ℝ) : ℂ := ∫ v in (0 : ℝ)..s, cexp (2 * I * k * v)

theorem isPrim_kap (k : ℂ) : IsPrim (kap k) (fun s : ℝ => cexp (2 * I * k * s)) := by
  have hc : Continuous fun s : ℝ => cexp (2 * I * k * s) := by fun_prop
  exact ⟨hc.locallyIntegrable, fun a b => intervalIntegral.integral_interval_sub_left
    (hc.intervalIntegrable _ _) (hc.intervalIntegrable _ _)⟩

@[fun_prop]
theorem continuous_kap (k : ℂ) : Continuous (kap k) := (isPrim_kap k).continuous

theorem kap_eq {k : ℂ} (hk : k ≠ 0) (s : ℝ) : kap k s = (cexp (2 * I * k * s) - 1) / (2 * I * k) := by
  rw [kap, integral_exp_mul_complex (by simp [hk])]
  simp

theorem kap_sub (k : ℂ) (x y : ℝ) :
    kap k (y - x) = cexp (-(2 * I * k * x)) * (kap k y - kap k x) := by
  rw [(isPrim_kap k).eq, ← intervalIntegral.integral_const_mul, kap]
  have := intervalIntegral.integral_comp_sub_right (a := x) (b := y)
    (fun v : ℝ => cexp (2 * I * k * v)) x
  rw [sub_self] at this
  rw [← this]
  congr 1; ext v
  rw [← Complex.exp_add]; push_cast; ring_nf

theorem norm_cexp_le (k : ℂ) (v : ℝ) : ‖cexp (2 * I * k * v)‖ = Real.exp (-2 * k.im * v) := by
  rw [Complex.norm_exp]; congr 1; simp

theorem norm_kap_le_mul {k : ℂ} {c : ℝ} (hc : 0 ≤ c) (hk : -2 * k.im ≤ c) {s : ℝ} (hs : 0 ≤ s) :
    ‖kap k s‖ ≤ s * Real.exp (c * s) := by
  have := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := s)
    (f := fun v : ℝ => cexp (2 * I * k * v)) (C := Real.exp (c * s)) fun v hv => by
      rw [uIoc_of_le hs] at hv
      rw [norm_cexp_le]
      apply Real.exp_le_exp.2
      nlinarith [hv.1, hv.2]
  rw [sub_zero, abs_of_nonneg hs] at this
  exact this.trans_eq (mul_comm _ _)

theorem norm_kap_le_one {k : ℂ} {c : ℝ} (hc : 0 ≤ c) (hk : -2 * k.im ≤ c) {s : ℝ} (hs : 0 ≤ s) :
    ‖kap k s‖ ≤ 1 * Real.exp ((c + 1) * s) := by
  refine (norm_kap_le_mul hc hk hs).trans ?_
  rw [one_mul, add_mul, Real.exp_add, mul_comm, one_mul]
  gcongr
  linarith [Real.add_one_le_exp s]

theorem norm_kap_le_inv {k : ℂ} (h0 : k ≠ 0) {c : ℝ} (hc : 0 ≤ c) (hk : -2 * k.im ≤ c) {s : ℝ}
    (hs : 0 ≤ s) : ‖kap k s‖ ≤ ‖k‖⁻¹ * Real.exp (c * s) := by
  have h1 : ‖cexp (2 * I * k * s)‖ ≤ Real.exp (c * s) := by
    rw [norm_cexp_le]; gcongr
  have h2 : 1 ≤ Real.exp (c * s) := Real.one_le_exp (by positivity)
  have h3 := norm_sub_le (cexp (2 * I * k * s)) 1
  rw [norm_one] at h3
  have h4 : 0 < ‖k‖ := norm_pos_iff.2 h0
  rw [kap_eq h0, norm_div, norm_mul, norm_mul, norm_I, norm_ofNat, div_le_iff₀ (by positivity)]
  field_simp
  linarith

theorem norm_kap_le (k : ℂ) (s : ℝ) : ‖kap k s‖ ≤ Real.exp ((2 * ‖k‖ + 1) * |s|) := by
  have := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := s)
    (f := fun v : ℝ => cexp (2 * I * k * v)) (C := Real.exp (2 * ‖k‖ * |s|)) fun v hv => by
      rw [norm_cexp_le]
      apply Real.exp_le_exp.2
      have h1 : |v| ≤ |s| := by
        have := abs_sub_left_of_mem_uIcc (uIoc_subset_uIcc hv)
        simpa using this
      calc -2 * k.im * v ≤ |-2 * k.im * v| := le_abs_self _
        _ = 2 * |k.im| * |v| := by simp [abs_mul]
        _ ≤ _ := by gcongr; exact abs_im_le_norm k
  refine this.trans ?_
  rw [sub_zero, add_mul, Real.exp_add, one_mul]
  gcongr
  linarith [Real.add_one_le_exp |s|]

theorem differentiable_kap (s : ℝ) : Differentiable ℂ fun k => kap k s := by
  have h : (fun k => kap k s) = fun k : ℂ => (s : ℂ) *
      ∫ v in Ioc (0 : ℝ) 1, cexp (2 * I * k * (s * v)) := by
    ext k
    have := intervalIntegral.smul_integral_comp_mul_left (a := 0) (b := 1)
      (fun v : ℝ => cexp (2 * I * k * v)) s
    simp only [mul_zero, mul_one, real_smul] at this
    rw [kap, ← this, intervalIntegral.integral_of_le zero_le_one]
    simp
  rw [h]
  refine Differentiable.const_mul ?_ _
  rw [← differentiableOn_univ]
  refine differentiableOn_integral isOpen_univ (fun z _ => by fun_prop) (fun a => by fun_prop)
    fun z₀ _ => ⟨1, one_pos, fun v => Real.exp (2 * (‖z₀‖ + 1) * (|s| * |v|)), ?_, ?_⟩
  · exact (Continuous.integrableOn_Ioc (by fun_prop))
  · intro z hz v
    have h1 : ‖z‖ ≤ ‖z₀‖ + 1 := by
      have := norm_sub_norm_le z z₀
      rw [mem_ball_iff_norm] at hz; linarith
    refine (Complex.norm_exp_le_exp_norm _).trans (Real.exp_le_exp.2 ?_)
    simp only [norm_mul, norm_ofNat, norm_I, mul_one, norm_real, Real.norm_eq_abs]
    gcongr

/-- The Volterra operator. -/
def volt (q : ℝ → ℂ) (k : ℂ) (f : ℝ → ℂ) (x : ℝ) : ℂ :=
  ∫ y in Ioi x, kap k (y - x) * (q y * f y)

variable {q : ℝ → ℂ}

theorem volt_eq {f : ℝ → ℂ} (h : EM fun y => q y * f y) (k : ℂ) (x : ℝ) :
    volt q k f x = cexp (-(2 * I * k * x)) *
      (tail (fun y => kap k y * (q y * f y)) x - kap k x * tail (fun y => q y * f y) x) := by
  have h1 : Integrable fun y => kap k y * (q y * f y) := by
    simpa only [mul_comm] using
      (h.mul_bdd (continuous_kap k).aestronglyMeasurable (C := 1) (by
        simpa using norm_kap_le k)).integrable
  rw [tail, tail, ← integral_const_mul, ← integral_sub h1.integrableOn
    (h.integrable.const_mul _).integrableOn, ← integral_const_mul, volt]
  congr 1; ext y
  rw [kap_sub]; ring

/-- `volt q k f` is absolutely continuous, and its derivative is
`-2ik volt q k f - ∫_x^∞ q f`. -/
theorem isPrim_volt {f : ℝ → ℂ} (h : EM fun y => q y * f y) (k : ℂ) :
    IsPrim (volt q k f) (fun x => -(2 * I * k) * volt q k f x - tail (fun y => q y * f y) x) := by
  have h1 : Integrable fun y => kap k y * (q y * f y) := by
    simpa only [mul_comm] using
      (h.mul_bdd (continuous_kap k).aestronglyMeasurable (C := 1) (by
        simpa using norm_kap_le k)).integrable
  have he : ∀ x : ℝ, HasDerivAt (fun x : ℝ => cexp (-(2 * I * k * x)))
      (-(2 * I * k) * cexp (-(2 * I * k * x))) x := by
    intro x
    have := ((hasDerivAt_id (x : ℂ)).const_mul (2 * I * k)).neg.cexp.comp_ofReal
    refine this.congr_deriv ?_
    simp; ring
  have hp := (IsPrim.of_hasDerivAt he (by fun_prop)).mul ((isPrim_tail h1).sub
    ((isPrim_kap k).mul (isPrim_tail h.integrable)))
  rw [show volt q k f = _ from funext (volt_eq h k)]
  refine hp.congr (Eventually.of_forall fun x => ?_)
  have : cexp (-(2 * I * k * x)) * cexp (2 * I * k * x) = 1 := by
    rw [← Complex.exp_add]; simp
  simp only
  linear_combination -(tail (fun y => q y * f y) x) * this

/-! ### Iterates -/

/-- The iterates `(volt q k)^n 1`. -/
def voltIt (q : ℝ → ℂ) (k : ℂ) : ℕ → ℝ → ℂ
  | 0 => fun _ => 1
  | n + 1 => volt q k (voltIt q k n)

/-- The weighted tail `∫_x^∞ |q(y)| e^{cy} dy`. -/
def wtail (q : ℝ → ℂ) (c x : ℝ) : ℝ := tail (fun y => ‖q y‖ * Real.exp (c * y)) x

theorem wtail_nonneg (q : ℝ → ℂ) (c x : ℝ) : 0 ≤ wtail q c x :=
  tail_nonneg (fun _ => by positivity) x

theorem wtail_anti (hq : EM q) (c : ℝ) : Antitone (wtail q c) :=
  tail_anti (fun _ => by positivity) (hq.mul_exp c)

theorem wtail_le (hq : EM q) (c x : ℝ) : wtail q c x ≤ ∫ y, ‖q y‖ * Real.exp (|c| * |y|) :=
  (tail_le (fun _ => by positivity) (hq.mul_exp c) x).trans
    (integral_mono (hq.mul_exp c) (hq.2 |c|) fun y => by
      simp only
      gcongr ‖q y‖ * Real.exp ?_
      exact (le_abs_self _).trans (abs_mul c y).le)

/-- One step of the estimate for the iterates. -/
theorem volt_bound (hq : EM q) {k : ℂ} {K c : ℝ}
    (hk : ∀ s, 0 ≤ s → ‖kap k s‖ ≤ K * Real.exp (c * s)) {f : ℝ → ℂ} {A : ℝ} {n : ℕ} {X : ℝ}
    (hf : ∀ y, X < y → ‖f y‖ ≤ A * Real.exp (-c * y) * wtail q c y * wtail q 0 y ^ n)
    (hA : 0 ≤ A) {x : ℝ} (hx : X ≤ x) :
    ‖volt q k f x‖ ≤ K * A / (n + 1) * Real.exp (-c * x) * wtail q c x * wtail q 0 x ^ (n + 1) := by
  have hK : 0 ≤ K := by simpa using (norm_nonneg _).trans (hk 0 le_rfl)
  have hi : Integrable fun y => ‖q y‖ := hq.integrable.norm
  obtain ⟨h1, h2⟩ := integral_mul_tail_pow (fun y => norm_nonneg (q y)) hi n x
  have h0 : ∀ y, wtail q 0 y = tail (fun y => ‖q y‖) y := fun y => by simp [wtail]
  refine (norm_integral_le_of_norm_le
    (h1.const_mul (K * A * Real.exp (-c * x) * wtail q c x))
    ((ae_restrict_mem measurableSet_Ioi).mono fun y hy => ?_)).trans ?_
  · have hy' : x < y := hy
    rw [norm_mul, norm_mul]
    calc ‖kap k (y - x)‖ * (‖q y‖ * ‖f y‖)
        ≤ (K * Real.exp (c * (y - x))) * (‖q y‖ *
          (A * Real.exp (-c * y) * wtail q c x * wtail q 0 y ^ n)) := by
          gcongr
          · exact hk _ (by linarith)
          · refine (hf y (hx.trans_lt hy')).trans ?_
            have := wtail_anti hq c hy'.le
            have := wtail_nonneg q 0 y
            gcongr
      _ = K * A * (Real.exp (c * (y - x)) * Real.exp (-c * y)) * wtail q c x *
            (‖q y‖ * wtail q 0 y ^ n) := by ring
      _ = _ := by rw [← Real.exp_add, h0]; ring_nf
  · rw [integral_const_mul, h2, ← h0]
    exact le_of_eq (by ring)

theorem voltIt_bound (hq : EM q) {k : ℂ} {K c : ℝ}
    (hk : ∀ s, 0 ≤ s → ‖kap k s‖ ≤ K * Real.exp (c * s)) (n : ℕ) (x : ℝ) :
    ‖voltIt q k (n + 1) x‖ ≤
      K ^ (n + 1) / n.factorial * Real.exp (-c * x) * wtail q c x * wtail q 0 x ^ n := by
  have hK : 0 ≤ K := by simpa using (norm_nonneg _).trans (hk 0 le_rfl)
  induction n generalizing x with
  | zero =>
    have hi := (hq.mul_exp c).integrableOn (s := Ioi x)
    refine (norm_integral_le_of_norm_le (hi.const_mul (K * Real.exp (-c * x)))
      ((ae_restrict_mem measurableSet_Ioi).mono fun y hy => ?_)).trans ?_
    · have hy' : x < y := hy
      rw [norm_mul, voltIt, mul_one]
      calc _ ≤ K * Real.exp (c * (y - x)) * ‖q y‖ := by gcongr; exact hk _ (by linarith)
        _ = K * (Real.exp (-c * x) * Real.exp (c * y)) * ‖q y‖ := by
            rw [← Real.exp_add]; ring_nf
        _ = _ := by ring
    · rw [integral_const_mul]
      simp [wtail, tail]
  | succ n ih =>
    refine (volt_bound hq hk (X := x) (fun y _ => ih y) (by positivity) le_rfl).trans (le_of_eq ?_)
    rw [Nat.factorial_succ]; push_cast; field_simp; ring

/-- A bound that is uniform in `x` and locally uniform in `k`. -/
theorem voltIt_bound' (hq : EM q) {k : ℂ} {R : ℝ} (hR : ‖k‖ ≤ R) (n : ℕ) (x : ℝ) :
    ‖voltIt q k n x‖ ≤ (1 + (∫ y, ‖q y‖ * Real.exp ((2 * R + 1) * |y|))) ^ n /
      (n - 1).factorial * Real.exp ((2 * R + 1) * |x|) := by
  have hR0 : 0 ≤ R := (norm_nonneg k).trans hR
  set M := ∫ y, ‖q y‖ * Real.exp ((2 * R + 1) * |y|)
  have hM : 0 ≤ M := integral_nonneg fun y => by positivity
  have h1 : 1 ≤ Real.exp ((2 * R + 1) * |x|) := Real.one_le_exp (by positivity)
  rcases n with _ | n
  · simpa [voltIt] using h1
  have hk : ∀ s, 0 ≤ s → ‖kap k s‖ ≤ 1 * Real.exp ((2 * R + 1) * s) := fun s hs => by
    refine (norm_kap_le k s).trans ?_
    rw [one_mul, abs_of_nonneg hs]; gcongr
  refine (voltIt_bound hq hk n x).trans ?_
  have h2 : wtail q (2 * R + 1) x ≤ M := by
    have := wtail_le hq (2 * R + 1) x
    rwa [abs_of_nonneg (by positivity : 0 ≤ 2 * R + 1)] at this
  have h3 : wtail q 0 x ≤ M := (wtail_le hq 0 x).trans
    (integral_mono (hq.2 _) (hq.2 _) fun y => by
      simp only [abs_zero]
      gcongr ‖q y‖ * Real.exp (?_ * |y|)
      positivity)
  have h4 : Real.exp (-(2 * R + 1) * x) ≤ Real.exp ((2 * R + 1) * |x|) := by
    apply Real.exp_le_exp.2
    have := neg_abs_le x
    nlinarith
  have h5 := wtail_nonneg q 0 x
  have h6 := wtail_nonneg q (2 * R + 1) x
  calc _ ≤ 1 ^ (n + 1) / n.factorial * Real.exp ((2 * R + 1) * |x|) * M * M ^ n := by gcongr
    _ = M ^ (n + 1) / n.factorial * Real.exp ((2 * R + 1) * |x|) := by ring
    _ ≤ _ := by
      rw [Nat.add_sub_cancel]
      gcongr
      linarith

theorem summable_bound (M : ℝ) : Summable fun n : ℕ => M ^ n / (n - 1).factorial := by
  rw [← summable_nat_add_iff 1]
  have := (Real.summable_pow_div_factorial M).mul_left M
  refine this.congr fun n => ?_
  rw [Nat.add_sub_cancel, pow_succ]; ring

theorem voltIt_growth (hq : EM q) (k : ℂ) (n : ℕ) :
    ∃ C a : ℝ, ∀ x, ‖voltIt q k n x‖ ≤ C * Real.exp (a * |x|) :=
  ⟨_, _, voltIt_bound' hq le_rfl n⟩

theorem continuous_voltIt (hq : EM q) (k : ℂ) (n : ℕ) : Continuous (voltIt q k n) := by
  induction n with
  | zero => exact continuous_const
  | succ n ih =>
    obtain ⟨C, a, h⟩ := voltIt_growth hq k n
    exact (isPrim_volt (hq.mul_bdd ih.aestronglyMeasurable h) k).continuous

theorem differentiable_voltIt (hq : EM q) (n : ℕ) (x : ℝ) :
    Differentiable ℂ fun k => voltIt q k n x := by
  induction n generalizing x with
  | zero => exact differentiable_const _
  | succ n ih =>
    rw [← differentiableOn_univ]
    refine differentiableOn_integral isOpen_univ (fun z _ => ?_)
      (fun y => ((differentiable_kap _).mul ((ih y).const_mul _)).differentiableOn)
      fun z₀ _ => ?_
    · have := (continuous_kap z).comp (continuous_sub_right x)
      exact (this.aestronglyMeasurable.mul
        (hq.1.mul (continuous_voltIt hq z n).aestronglyMeasurable)).restrict
    set R := ‖z₀‖ + 1
    set C := (1 + (∫ y, ‖q y‖ * Real.exp ((2 * R + 1) * |y|))) ^ n / (n - 1).factorial
    have hC : 0 ≤ C := by
      have : 0 ≤ ∫ y, ‖q y‖ * Real.exp ((2 * R + 1) * |y|) :=
        integral_nonneg fun y => by positivity
      positivity
    refine ⟨1, one_pos, fun y => Real.exp ((2 * R + 1) * |x|) * C *
      (‖q y‖ * Real.exp ((2 * R + 1 + (2 * R + 1)) * |y|)),
      ((hq.2 _).const_mul _).restrict, fun z hz y => ?_⟩
    have hz' : ‖z‖ ≤ R := by
      have := norm_sub_norm_le z z₀
      rw [mem_ball_iff_norm] at hz; linarith
    have h1 : ‖kap z (y - x)‖ ≤ Real.exp ((2 * R + 1) * |x|) * Real.exp ((2 * R + 1) * |y|) := by
      refine (norm_kap_le z _).trans ?_
      rw [← Real.exp_add, ← mul_add, add_comm |x|]
      have := abs_sub y x
      gcongr
    rw [norm_mul, norm_mul]
    calc _ ≤ (Real.exp ((2 * R + 1) * |x|) * Real.exp ((2 * R + 1) * |y|)) *
          (‖q y‖ * (C * Real.exp ((2 * R + 1) * |y|))) := by
          gcongr
          exact voltIt_bound' hq hz' n y
      _ = _ := by simp only; rw [add_mul (2 * R + 1), Real.exp_add]; ring

end RapidDecay
