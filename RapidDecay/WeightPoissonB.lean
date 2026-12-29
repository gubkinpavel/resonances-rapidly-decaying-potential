module

public import RapidDecay.WeightPoisson

/-!
# The weights for compactly supported potentials: bounds by the Poisson kernel
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Complex Set Topology Metric
open scoped ComplexConjugate

namespace RapidDecay

variable {δ₀ a c e d ε c₀ η : ℝ} {ζ : ℂ}

theorem poisK_nonneg (ζ : ℂ) (x : ℝ) : 0 ≤ poisK ζ x := by rw [poisK]; positivity

theorem poisK_neg (ζ : ℂ) (x : ℝ) : poisK (-conj ζ) (-x) = poisK ζ x := by
  simp only [poisK, neg_re, conj_re, neg_im, conj_im, neg_neg]
  rw [show (-x - -ζ.re) ^ 2 = (x - ζ.re) ^ 2 by ring]

/-- One logarithm near the real axis. -/
theorem abs_lapl_logPart_le {D : ℝ} (hP : ∀ k, 0 < argP δ₀ a c e k) (he : 0 ≤ e) (hd : 0 < d)
    {k : ℂ} (h1 : |deriv (foldY δ₀) k.im| ≤ D) (h2 : |deriv (deriv (foldY δ₀)) k.im| ≤ D)
    (h3 : |foldY δ₀ k.im - c| ≤ 5 / 4 * d)
    (h4 : 9 / 16 * ((k.re - a) ^ 2 + d ^ 2) ≤ argP δ₀ a c e k) :
    |lapl (logPart δ₀ a c e) k| ≤
      16 / 9 * (6 + 6 * D ^ 2 + 5 / 2 * d * D) / ((k.re - a) ^ 2 + d ^ 2) := by
  have p := hP k
  have D0 : 0 ≤ D := (abs_nonneg _).trans h1
  have h5 : deriv (foldY δ₀) k.im ^ 2 ≤ D ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h1 2
  rw [lapl_logPart hP]
  set P := argP δ₀ a c e k with hPd
  set s1 := deriv (foldY δ₀) k.im
  set s2 := deriv (deriv (foldY δ₀)) k.im
  set m := foldY δ₀ k.im - c with hm
  have hPe : P = (k.re - a) ^ 2 + m ^ 2 + e := rfl
  have b1 : |-(4 * (k.re - a) ^ 2 + 4 * m ^ 2 * s1 ^ 2) / P ^ 2| ≤ 4 * (1 + D ^ 2) / P := by
    rw [neg_div, abs_neg, abs_of_nonneg (by positivity), div_le_div_iff₀ (by positivity) p]
    have : 4 * (k.re - a) ^ 2 + 4 * m ^ 2 * s1 ^ 2 ≤ 4 * (1 + D ^ 2) * P := by
      rw [hPe]
      nlinarith [mul_le_mul_of_nonneg_left h5 (sq_nonneg m), sq_nonneg (k.re - a), sq_nonneg m,
        mul_nonneg (sq_nonneg D) (sq_nonneg (k.re - a)), mul_nonneg (sq_nonneg D) he]
    calc _ ≤ 4 * (1 + D ^ 2) * P * P := mul_le_mul_of_nonneg_right this p.le
      _ = _ := by ring
  have b2 : |(2 + 2 * s1 ^ 2 + 2 * m * s2) / P| ≤ (2 + 2 * D ^ 2 + 5 / 2 * d * D) / P := by
    rw [abs_div, abs_of_pos p]
    refine div_le_div_of_nonneg_right ?_ p.le
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_of_nonneg (by positivity)]; linarith
    · rw [abs_mul, abs_mul, abs_two]
      calc 2 * |m| * |s2| ≤ 2 * (5 / 4 * d) * D := by gcongr
        _ = _ := by ring
  refine (abs_add_le _ _).trans ((add_le_add b1 b2).trans ?_)
  rw [← add_div, div_le_div_iff₀ p (by positivity)]
  have q : 0 ≤ 6 + 6 * D ^ 2 + 5 / 2 * d * D := by positivity
  calc _ = (6 + 6 * D ^ 2 + 5 / 2 * d * D) * ((k.re - a) ^ 2 + d ^ 2) := by ring
    _ ≤ (6 + 6 * D ^ 2 + 5 / 2 * d * D) * (16 / 9 * P) :=
        mul_le_mul_of_nonneg_left (by linarith) q
    _ = _ := by ring

/-- The Laplacian near the real axis. -/
theorem lapl_nodeP_ge (h : 0 < δ₀) (hc : 0 < c₀) (hδ : δ₀ ≤ c₀ / 4) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (ε : ℝ) (ζ k : ℂ), 0 < ε → c₀ ≤ |ζ.im| → |k.im| ≤ δ₀ →
      -(C * poisK ζ k.re) ≤ lapl (nodeP δ₀ ε ζ) k := by
  obtain ⟨D, D0, hD, -⟩ := foldY_bounds h
  refine ⟨2 * (16 / 9 * ((6 + 6 * D ^ 2) / c₀ + 5 / 2 * D)), by positivity,
    fun ε ζ k hε hζ hk => ?_⟩
  obtain ⟨h1, h2⟩ := hD _ hk
  have d0 : 0 < |ζ.im| := hc.trans_le hζ
  have z0 : ζ.im ≠ 0 := abs_pos.1 d0
  have f0 := foldY_nonneg h k.im
  have f1 := (foldY_le δ₀ k.im).trans hk
  have e : lapl (nodeP δ₀ ε ζ) k = _ := lapl_sub (logPart_contDiff (argP_pos hε))
    (logPart_contDiff (argP_pos' h z0)) k
  have b1 := abs_lapl_logPart_le (a := ζ.re) (c := |ζ.im|) (d := |ζ.im|) (argP_pos hε) hε.le d0 h1 h2
    (by rw [abs_le]; constructor <;> linarith)
    (by
      rw [argP]
      have : (3 / 4 * |ζ.im|) ^ 2 ≤ (|ζ.im| - foldY δ₀ k.im) ^ 2 :=
        pow_le_pow_left₀ (by positivity) (by linarith) 2
      nlinarith [sq_nonneg (k.re - ζ.re)])
  have b2 := abs_lapl_logPart_le (a := ζ.re) (c := -|ζ.im|) (d := |ζ.im|) (argP_pos' h z0) le_rfl d0
    h1 h2 (by rw [abs_le]; constructor <;> linarith)
    (by
      have := argP_ge h ζ k
      rw [← sq_abs ζ.im] at this
      nlinarith [sq_nonneg (k.re - ζ.re), sq_nonneg |ζ.im|])
  have b3 : 16 / 9 * (6 + 6 * D ^ 2 + 5 / 2 * |ζ.im| * D) / ((k.re - ζ.re) ^ 2 + |ζ.im| ^ 2) ≤
      16 / 9 * ((6 + 6 * D ^ 2) / c₀ + 5 / 2 * D) * poisK ζ k.re := by
    rw [poisK, sq_abs, ← mul_div_assoc]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    have : 6 + 6 * D ^ 2 ≤ (6 + 6 * D ^ 2) / c₀ * |ζ.im| := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hc]
      exact mul_le_mul_of_nonneg_left hζ (by positivity)
    nlinarith
  rw [e]
  linarith [neg_abs_le (lapl (logPart δ₀ ζ.re |ζ.im| ε) k),
    le_abs_self (lapl (logPart δ₀ ζ.re (-|ζ.im|) 0) k)]

/-- The upper bound. -/
theorem nodeP_le (h : 0 < δ₀) (hc : 0 < c₀) (hε : 0 < ε) (hε1 : ε ≤ 1) (hζ : c₀ ≤ |ζ.im|) (k : ℂ) :
    nodeP δ₀ ε ζ k ≤ 1 / c₀ * poisK ζ k.re := by
  have d0 : 0 < |ζ.im| := hc.trans_le hζ
  have z0 : ζ.im ≠ 0 := abs_pos.1 d0
  have p1 := argP_pos (δ₀ := δ₀) (a := ζ.re) (c := |ζ.im|) hε k
  have p2 := argP_pos' h z0 k
  have p3 := argP_ge h ζ k
  have h1 : nodeP δ₀ ε ζ k = Real.log (argP δ₀ ζ.re |ζ.im| ε k / argP δ₀ ζ.re (-|ζ.im|) 0 k) :=
    (Real.log_div p1.ne' p2.ne').symm
  rw [h1]
  refine (Real.log_le_sub_one_of_pos (by positivity)).trans ?_
  have h2 : argP δ₀ ζ.re |ζ.im| ε k ≤ argP δ₀ ζ.re (-|ζ.im|) 0 k + 1 := by
    rw [argP, argP]
    nlinarith [mul_nonneg (foldY_nonneg h k.im) d0.le]
  have X0 : 0 < (k.re - ζ.re) ^ 2 + ζ.im ^ 2 := by positivity
  calc _ ≤ (argP δ₀ ζ.re (-|ζ.im|) 0 k + 1) / argP δ₀ ζ.re (-|ζ.im|) 0 k - 1 := by gcongr
    _ = 1 / argP δ₀ ζ.re (-|ζ.im|) 0 k := by field_simp; ring
    _ ≤ 1 / ((k.re - ζ.re) ^ 2 + ζ.im ^ 2) := one_div_le_one_div_of_le X0 p3
    _ ≤ _ := by
      rw [poisK, div_mul_div_comm, one_mul, div_le_div_iff₀ X0 (by positivity)]
      nlinarith

/-- The upper bound near the nodes. -/
theorem nodeP_le_log (h : 0 < δ₀) (hζ : ζ.im ≠ 0) (k : ℂ) :
    nodeP δ₀ ε ζ k ≤ Real.log ((k.re - ζ.re) ^ 2 + (foldY δ₀ k.im - |ζ.im|) ^ 2 + ε) -
      Real.log (ζ.im ^ 2) := by
  have h1 : ζ.im ^ 2 ≤ argP δ₀ ζ.re (-|ζ.im|) 0 k := by
    linarith [argP_ge h ζ k, sq_nonneg (k.re - ζ.re)]
  exact sub_le_sub_left (Real.log_le_log (by positivity) h1) _

/-- The lower bound at a definite distance from the nodes. -/
theorem nodeP_ge (h : 0 < δ₀) (hε : 0 < ε) (hζ : ζ.im ≠ 0) {k : ℂ}
    (hk : argP δ₀ ζ.re (-|ζ.im|) 0 k ≤
      50 * ((k.re - ζ.re) ^ 2 + (foldY δ₀ k.im - |ζ.im|) ^ 2)) :
    -(200 * |k.im| * poisK ζ k.re) ≤ nodeP δ₀ ε ζ k := by
  have d0 : 0 < |ζ.im| := abs_pos.2 hζ
  set q := (k.re - ζ.re) ^ 2 + (foldY δ₀ k.im - |ζ.im|) ^ 2 with hq
  set P := argP δ₀ ζ.re (-|ζ.im|) 0 k with hP
  have p2 : 0 < P := argP_pos' h hζ k
  have p3 := argP_ge h ζ k
  have q0 : 0 < q := by linarith
  have h1 : Real.log q - Real.log P ≤ nodeP δ₀ ε ζ k :=
    sub_le_sub_right (Real.log_le_log q0 (by linarith)) _
  have h2 : Real.log P - Real.log q ≤ P / q - 1 := by
    rw [← Real.log_div p2.ne' q0.ne']; exact Real.log_le_sub_one_of_pos (by positivity)
  have h3 : P - q = 4 * foldY δ₀ k.im * |ζ.im| := by rw [hP, argP, hq]; ring
  have X0 : 0 < (k.re - ζ.re) ^ 2 + ζ.im ^ 2 := by positivity
  have h4 : P / q - 1 ≤ 200 * |k.im| * poisK ζ k.re := by
    rw [poisK, div_sub_one q0.ne', h3, ← mul_div_assoc]
    have f1 := foldY_le δ₀ k.im
    have f0 := foldY_nonneg h k.im
    calc _ ≤ 4 * |k.im| * |ζ.im| / q := by gcongr
      _ ≤ 4 * |k.im| * |ζ.im| / (((k.re - ζ.re) ^ 2 + ζ.im ^ 2) / 50) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)
      _ = _ := by field_simp; ring
  linarith

/-- The support of the data is at a definite distance from the nodes. -/
theorem argP_le (h : 0 < δ₀) (hη : 0 < η) (hη4 : η ≤ 1 / 4) {r : ℝ} (hrη : 4 * r ≤ η)
    (hd : hgt η 1 ζ.re ≤ |ζ.im|) {k : ℂ}
    (hk : (1 / 2 * hgt η 1 k.re ≤ |k.im| ∧ |k.im| ≤ 7 / 10 * hgt η 1 k.re) ∨
      (r ≤ ‖k‖ ∧ ‖k‖ ≤ 2 * r)) : argP δ₀ ζ.re (-|ζ.im|) 0 k ≤
      50 * ((k.re - ζ.re) ^ 2 + (foldY δ₀ k.im - |ζ.im|) ^ 2) := by
  have d1 : η ≤ |ζ.im| := (le_hgt hη.le zero_le_one _).trans hd
  have f0 := foldY_nonneg h k.im
  have f1 := foldY_le δ₀ k.im
  rw [argP, sub_neg_eq_add, add_zero, ← sq_abs (k.re - ζ.re)]
  set s := foldY δ₀ k.im
  set D := |ζ.im|
  set x := |k.re - ζ.re| with hx
  have x0 : 0 ≤ x := abs_nonneg _
  have h1 : s ≤ 7 / 10 * (D + 1 / 4 * x) := by
    rcases hk with hk | hk
    · have h5 := (abs_le.1 (hgt_lipschitz hη.le zero_le_one le_rfl k.re ζ.re)).2
      have h6 : η * x ≤ 1 / 4 * x := mul_le_mul_of_nonneg_right hη4 x0
      linarith [hk.2]
    · linarith [abs_im_le_norm k, hk.2]
  rcases le_total x (D / 4) with h2 | h2
  · have h3 : 1 / 4 * D ≤ D - s := by linarith
    have h4 : (1 / 4 * D) ^ 2 ≤ (D - s) ^ 2 := pow_le_pow_left₀ (by linarith) h3 2
    have h5 : (s + D) ^ 2 ≤ (7 / 4 * D) ^ 2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
    nlinarith [sq_nonneg x]
  · have h5 : (s + D) ^ 2 ≤ (7 * x) ^ 2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
    nlinarith [sq_nonneg (s - D)]

end RapidDecay
