module

public import RapidDecay.WeightPoissonB

/-!
# The weights for compactly supported potentials: assembly
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Complex Set Topology Metric
open scoped ComplexConjugate

namespace RapidDecay

variable {η r M A δ₀ ε : ℝ} {S : ℂ → ℕ} {F : ℕ → Finset ℂ} {G : Finset ℂ}

/-- The part of the weight which is singular at the nodes. -/
def poisW (S : ℂ → ℕ) (G : Finset ℂ) (δ₀ ε : ℝ) (k : ℂ) : ℝ := ∑ ζ ∈ G, (S ζ : ℝ) * nodeP δ₀ ε ζ k

/-- The weights. -/
def compW (S : ℂ → ℕ) (F : ℕ → Finset ℂ) (δ₀ r A : ℝ) (n : ℕ) (k : ℂ) : ℝ :=
  poisW S (F n) δ₀ (epsN n) k + (locW (epsN n) (r ^ 2) 0 k +
    (A * (1 + k.im ^ 2) ^ ((1 : ℝ) / 2) + -4 * Real.log (1 + ‖k‖ ^ 2)))

theorem epsN_le (n : ℕ) : epsN n ≤ 1 := by
  rw [epsN, div_le_one (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) n]

theorem foldY_node (h : 0 < δ₀) {ξ c k : ℂ} (h1 : c.re = ξ.re) (h2 : |c.im| = |ξ.im|)
    (hδ : δ₀ ≤ |ξ.im| / 4) (hk : ‖k - c‖ ≤ |ξ.im| / 4) :
    (k.re - ξ.re) ^ 2 + (foldY δ₀ k.im - |ξ.im|) ^ 2 = ‖k - c‖ ^ 2 := by
  have h3 : |k.im - c.im| ≤ |ξ.im| / 4 := by simpa using (abs_im_le_norm (k - c)).trans hk
  have h4 : 3 / 4 * |ξ.im| ≤ |k.im| := by
    have := abs_sub_abs_le_abs_sub c.im k.im
    rw [abs_sub_comm, h2] at this
    linarith
  rw [foldY_abs h (by linarith), norm_sub_sq_sep, h1, ← h2]
  rw [← h2] at h3 h4
  congr 1
  rcases le_total 0 c.im with h5 | h5
  · rw [abs_of_nonneg h5] at h3 h4 ⊢
    have := (abs_le.1 h3).1
    rw [abs_of_nonneg (by linarith)]
  · rw [abs_of_nonpos h5] at h3 h4 ⊢
    have := (abs_le.1 h3).2
    rw [abs_of_nonpos (by linarith : k.im ≤ 0)]; ring

section

variable (hP : ∀ (G : Finset ℂ) (x : ℝ), ∑ ζ ∈ G, (S ζ : ℝ) * poisK ζ x ≤ M)
  (hη : 0 < η) (hG : ∀ ζ ∈ G, η ≤ |ζ.im|) (hδ : 0 < δ₀)
include hη hG hδ

theorem poisW_contDiff (hε : 0 < ε) : ContDiff ℝ 2 (poisW S G δ₀ ε) :=
  ContDiff.sum fun ζ hζ => contDiff_const.mul
    (nodeP_contDiff hδ hε (abs_pos.1 (hη.trans_le (hG ζ hζ))))

theorem lapl_poisW (hε : 0 < ε) (k : ℂ) :
    lapl (poisW S G δ₀ ε) k = ∑ ζ ∈ G, (S ζ : ℝ) * lapl (nodeP δ₀ ε ζ) k := by
  have h1 : poisW S G δ₀ ε = fun k => ∑ ζ ∈ G, (fun (ζ k : ℂ) => if ζ ∈ G then
      (S ζ : ℝ) * nodeP δ₀ ε ζ k else 0) ζ k := funext fun k =>
    Finset.sum_congr rfl fun ζ hζ => by simp only [hζ, ite_true]
  rw [h1, lapl_sum _ fun ζ => ?_]
  · refine Finset.sum_congr rfl fun ζ hζ => ?_
    simp only [hζ, ite_true]
    rw [lapl_const_mul]
  · by_cases hζ : ζ ∈ G
    · simp only [hζ, ite_true]
      exact contDiff_const.mul (nodeP_contDiff hδ hε (abs_pos.1 (hη.trans_le (hG ζ hζ))))
    · simp only [hζ, ite_false]; exact contDiff_const

include hP

theorem poisW_le (hε : 0 < ε) (hε1 : ε ≤ 1) (k : ℂ) : poisW S G δ₀ ε k ≤ 1 / η * M := by
  refine (Finset.sum_le_sum fun ζ hζ => mul_le_mul_of_nonneg_left
    (nodeP_le hδ hη hε hε1 (hG ζ hζ) k) (Nat.cast_nonneg _)).trans ?_
  calc _ = 1 / η * ∑ ζ ∈ G, (S ζ : ℝ) * poisK ζ k.re := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun ζ _ => by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (hP G k.re) (by positivity)

theorem poisW_node (hε : 0 < ε) (hε1 : ε ≤ 1) (hδη : δ₀ ≤ η / 4) {ξ c k : ℂ} (hξ : ξ ∈ G)
    (h1 : c.re = ξ.re) (h2 : |c.im| = |ξ.im|) (hk : ‖k - c‖ ≤ |ξ.im| / 4) :
    poisW S G δ₀ ε k ≤ S ξ * (Real.log (‖k - c‖ ^ 2 + ε) - Real.log (ξ.im ^ 2)) + 1 / η * M := by
  have h3 := hG ξ hξ
  rw [poisW, ← Finset.add_sum_erase _ _ hξ]
  refine add_le_add (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)) ?_
  · rw [← foldY_node hδ h1 h2 (by linarith) hk]
    exact nodeP_le_log hδ (abs_pos.1 (hη.trans_le h3)) k
  · exact poisW_le (G := G.erase ξ) hP hη (fun ζ hζ => hG ζ (Finset.mem_of_mem_erase hζ)) hδ hε hε1 k

end

/-- The behaviour of the weights at the nodes. -/
theorem compW_node (hP : ∀ (G : Finset ℂ) (x : ℝ), ∑ ζ ∈ G, (S ζ : ℝ) * poisK ζ x ≤ M)
    (hη : 0 < η) (hF : ∀ n, ∀ ζ ∈ F n, η ≤ |ζ.im|) (hF' : ∀ ζ, S ζ ≠ 0 → ∀ᶠ n in atTop, ζ ∈ F n)
    (hi : ∀ ζ, S ζ ≠ 0 → η ≤ |ζ.im|)
    (hδ : 0 < δ₀) (hδη : δ₀ ≤ η / 4) (hs : IsSymmetric S) (hr : 0 < r) (hA : 0 ≤ A) :
    Node (compW S F δ₀ r A) 0 1 ∧ ∀ ζ, S ζ ≠ 0 →
      Node (compW S F δ₀ r A) ζ (S ζ) ∧ Node (compW S F δ₀ r A) (-ζ) (S ζ) := by
  have reg : ∀ (c : ℂ) (ρ : ℝ), 0 < ρ → ∃ M : ℝ, ∀ k ∈ ball c ρ,
      A * (1 + k.im ^ 2) ^ ((1 : ℝ) / 2) + -4 * Real.log (1 + ‖k‖ ^ 2) ≤ M := fun c ρ hρ => by
    refine ⟨A * (1 + (‖c‖ + ρ) ^ 2) ^ ((1 : ℝ) / 2), fun k hk => ?_⟩
    have h1 : |k.im| ≤ ‖c‖ + ρ := by
      refine (abs_im_le_norm k).trans ?_
      have : ‖k - c‖ < ρ := by rwa [mem_ball, dist_eq_norm] at hk
      calc ‖k‖ = ‖c + (k - c)‖ := by congr 1; ring
        _ ≤ _ := (norm_add_le _ _).trans (by linarith)
    have h2 : k.im ^ 2 ≤ (‖c‖ + ρ) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h1 2
    have h3 : A * (1 + k.im ^ 2) ^ ((1 : ℝ) / 2) ≤ A * (1 + (‖c‖ + ρ) ^ 2) ^ ((1 : ℝ) / 2) := by
      gcongr
    linarith [Real.log_nonneg (show 1 ≤ 1 + ‖k‖ ^ 2 by nlinarith [sq_nonneg ‖k‖])]
  have gen : ∀ (ξ c : ℂ), S ξ ≠ 0 → c.re = ξ.re → |c.im| = |ξ.im| →
      Node (compW S F δ₀ r A) c (S ξ) := fun ξ c hξ h1 h2 => by
    have d0 := hη.trans_le (hi ξ hξ)
    obtain ⟨M', hM'⟩ := reg c (|ξ.im| / 4) (by positivity)
    refine ⟨|ξ.im| / 4, M' + 1 / η * M - S ξ * Real.log (ξ.im ^ 2), epsN, by positivity, epsN_pos,
      by simpa using epsN_tendsto 1, ?_⟩
    filter_upwards [hF' ξ hξ] with n hn k hk
    have h3 := poisW_node hP hη (hF n) hδ (epsN_pos n) (epsN_le n) hδη hn h1 h2
      (by rw [mem_ball, dist_eq_norm] at hk; exact hk.le)
    have h4 := locW_nonpos (ζ := 0) (k := k) (epsN_pos n) (by positivity : 0 < r ^ 2)
    rw [compW]
    linarith [hM' k hk]
  refine ⟨?_, fun ζ hζ => ⟨gen ζ ζ hζ rfl rfl, ?_⟩⟩
  · obtain ⟨M', hM'⟩ := reg 0 (r / 2) (by positivity)
    refine ⟨r / 2, M' + 1 / η * M - Real.log (r ^ 2), fun n => r ^ 2 * epsN n, by positivity,
      fun n => mul_pos (by positivity) (epsN_pos n), epsN_tendsto _, .of_forall fun n k hk => ?_⟩
    have h1 : ‖k - 0‖ ^ 2 ≤ r ^ 2 / 4 := by
      rw [mem_ball, dist_eq_norm] at hk
      calc _ ≤ (r / 2) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hk.le 2
        _ = _ := by ring
    have h2 := locW_le_log (epsN_pos n) (by positivity : 0 < r ^ 2) h1
    have h3 := poisW_le hP hη (hF n) hδ (epsN_pos n) (epsN_le n) k
    rw [compW, Nat.cast_one, one_mul]
    linarith [hM' k hk]
  · rw [← hs ζ]
    exact gen (-conj ζ) (-ζ) (by rwa [hs ζ]) (by simp) (by simp)

/-- The weights for the multisets with bounded Poisson sums. -/
theorem exists_weight_compact (hη : 0 < η) (hη4 : η ≤ 1 / 4) (hr : 0 < r) (hrη : 4 * r ≤ η)
    (hP : ∀ (G : Finset ℂ) (x : ℝ), ∑ ζ ∈ G, (S ζ : ℝ) * poisK ζ x ≤ M) (hs : IsSymmetric S)
    (hd : ∀ z, S z ≠ 0 → hgt η 1 z.re ≤ |z.im|) (hF : ∀ n, ∀ ζ ∈ F n, S ζ ≠ 0)
    (hF' : ∀ ζ, S ζ ≠ 0 → ∀ᶠ n in atTop, ζ ∈ F n) :
    ∃ (A C : ℝ) (φ : ℕ → ℂ → ℝ), 0 ≤ A ∧ IsWeight η 1 r 1 C A S φ := by
  have hi : ∀ z, S z ≠ 0 → η ≤ |z.im| := fun z hz => (le_hgt hη.le zero_le_one _).trans (hd z hz)
  have hG : ∀ n, ∀ ζ ∈ F n, η ≤ |ζ.im| := fun n ζ hζ => hi ζ (hF n ζ hζ)
  have M0 : 0 ≤ M := by simpa using hP ∅ 0
  have hδ : 0 < η / 4 := by positivity
  obtain ⟨C0, C00, hC0⟩ := lapl_locW_ge
  obtain ⟨C1, C10, hC1⟩ := lapl_nodeP_ge hδ hη le_rfl
  obtain ⟨A2, C2, A20, C20, h2⟩ := log_le_on_support (a := 1) hη le_rfl (one_mul 1) r
  set A := max (A2 + 200 * M) (2 * (2 * (C1 * M) + 2 * (C0 / r ^ 2)) + 17) with hA
  have A0 : 0 ≤ A := le_trans (by positivity) (le_max_left _ _)
  have hAm : 2 * (2 * (C1 * M) + 2 * (C0 / r ^ 2)) + 17 ≤ A := le_max_right _ _
  have r1 : r ≤ 1 := by linarith
  have cP : ContDiff ℝ 2 fun k : ℂ => A * (1 + k.im ^ 2) ^ ((1 : ℝ) / 2) :=
    contDiff_const.mul (pow_contDiff 1)
  have cL : ContDiff ℝ 2 fun k : ℂ => -4 * Real.log (1 + ‖k‖ ^ 2) := contDiff_const.mul log_contDiff
  have cO := fun n => locW_contDiff (epsN_pos n) (by positivity : 0 < r ^ 2) 0
  have cN := fun n => poisW_contDiff (S := S) hη (hG n) hδ (epsN_pos n)
  have nodes := compW_node hP hη hG hF' hi hδ le_rfl hs hr A0
  refine ⟨A, C2 + 1 / η * M, compW S F (η / 4) r A, A0,
    fun n => (cN n).add ((cO n).add (cP.add cL)),
    fun n k => ?_, fun n k => ?_, fun n k hk => ?_, nodes.1, nodes.2⟩
  · have e : lapl (compW S F (η / 4) r A n) k = lapl (poisW S (F n) (η / 4) (epsN n)) k +
        (lapl (locW (epsN n) (r ^ 2) 0) k + (A * lapl (fun k => (1 + k.im ^ 2) ^ ((1 : ℝ) / 2)) k +
          -4 * (4 * ((1 + ‖k‖ ^ 2) ^ 2)⁻¹))) := by
      rw [← lapl_log, ← lapl_const_mul, ← lapl_const_mul, ← lapl_add cP cL,
        ← lapl_add (cO n) (cP.add cL), ← lapl_add (cN n) ((cO n).add (cP.add cL))]
      rfl
    set X := (1 + k.im ^ 2) ^ ((1 : ℝ) / 2 - 2) with hX
    have X0 : 0 ≤ X := by positivity
    have h6 : lapl (fun k => (1 + k.im ^ 2) ^ ((1 : ℝ) / 2)) k = X := by
      rw [lapl_pow]; simp [hX]
    have x1 : 1 ≤ 1 + k.im ^ 2 := by nlinarith [sq_nonneg k.im]
    have h7 : ((1 + k.im ^ 2) ^ 2)⁻¹ ≤ X := by
      rw [← Real.rpow_natCast, ← Real.rpow_neg (by linarith)]
      exact Real.rpow_le_rpow_of_exponent_le x1 (by norm_num)
    have h8 : k.im ^ 2 ≤ ‖k‖ ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (abs_im_le_norm k) 2
    have h9 : ((1 + ‖k‖ ^ 2) ^ 2)⁻¹ ≤ X :=
      le_trans (inv_anti₀ (by positivity) (pow_le_pow_left₀ (by positivity) (by linarith) 2)) h7
    have small : k.im ^ 2 ≤ 1 / 16 → 1 / 2 ≤ X := fun h => by
      refine le_trans ?_ h7
      rw [one_div]
      exact inv_anti₀ (by positivity) (by nlinarith [sq_nonneg k.im])
    have h10 : -(2 * (C0 / r ^ 2) * X) ≤ lapl (locW (epsN n) (r ^ 2) 0) k := by
      have q0 : 0 ≤ C0 / r ^ 2 := by positivity
      have h := hC0 (epsN n) (r ^ 2) 0 k (epsN_pos n) (by positivity)
      rcases le_or_gt (‖k - 0‖ ^ 2) (r ^ 2) with h' | h'
      · refine le_trans ?_ (h.1 h')
        rw [sub_zero] at h'
        have := small (by nlinarith)
        nlinarith
      · exact le_trans (by rw [neg_nonpos]; positivity) (h.2 h')
    have h11 : -(2 * (C1 * M) * X) ≤ lapl (poisW S (F n) (η / 4) (epsN n)) k := by
      rw [lapl_poisW hη (hG n) hδ (epsN_pos n)]
      rcases le_or_gt |k.im| (η / 4) with h' | h'
      · have h12 : -(C1 * M) ≤ ∑ ζ ∈ F n, (S ζ : ℝ) * lapl (nodeP (η / 4) (epsN n) ζ) k := by
          calc -(C1 * M) ≤ -(C1 * ∑ ζ ∈ F n, (S ζ : ℝ) * poisK ζ k.re) :=
                neg_le_neg (mul_le_mul_of_nonneg_left (hP _ _) C10)
            _ = ∑ ζ ∈ F n, (S ζ : ℝ) * -(C1 * poisK ζ k.re) := by
                rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
                exact Finset.sum_congr rfl fun ζ _ => by ring
            _ ≤ _ := Finset.sum_le_sum fun ζ hζ => mul_le_mul_of_nonneg_left
                (hC1 _ ζ k (epsN_pos n) (hG n ζ hζ) h') (Nat.cast_nonneg _)
        have := small (by rw [← sq_abs]; nlinarith [abs_nonneg k.im])
        have : 0 ≤ C1 * M := by positivity
        nlinarith
      · refine le_trans (by rw [neg_nonpos]; positivity) (Finset.sum_nonneg fun ζ hζ =>
          mul_nonneg (Nat.cast_nonneg _) (lapl_nodeP_nonneg hδ (epsN_pos n)
            (abs_pos.1 (hη.trans_le (hG n ζ hζ))) h'))
    rw [e, h6]
    have q1 : 0 ≤ C1 * M := by positivity
    have q2 : 0 ≤ C0 / r ^ 2 := by positivity
    nlinarith [mul_le_mul_of_nonneg_right hAm X0, mul_nonneg q1 X0, mul_nonneg q2 X0]
  · have h3 := poisW_le hP hη (hG n) hδ (epsN_pos n) (epsN_le n) k
    have h4 := locW_nonpos (ζ := 0) (k := k) (epsN_pos n) (by positivity : 0 < r ^ 2)
    rw [compW]; linarith
  · set X := (1 + k.im ^ 2) ^ ((1 : ℝ) / 2) with hX
    have hyX : |k.im| ≤ X := by
      rw [hX, ← Real.sqrt_eq_rpow]; exact Real.abs_le_sqrt (by linarith)
    have h3 : -(200 * M * X) ≤ poisW S (F n) (η / 4) (epsN n) k := by
      calc -(200 * M * X) ≤ -(200 * |k.im| * ∑ ζ ∈ F n, (S ζ : ℝ) * poisK ζ k.re) := by
            refine neg_le_neg ?_
            calc _ ≤ 200 * |k.im| * M := mul_le_mul_of_nonneg_left (hP _ _) (by positivity)
              _ ≤ _ := by nlinarith
        _ = ∑ ζ ∈ F n, (S ζ : ℝ) * -(200 * |k.im| * poisK ζ k.re) := by
            rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
            exact Finset.sum_congr rfl fun ζ _ => by ring
        _ ≤ _ := Finset.sum_le_sum fun ζ hζ => mul_le_mul_of_nonneg_left
            (nodeP_ge hδ (epsN_pos n) (abs_pos.1 (hη.trans_le (hG n ζ hζ)))
              (argP_le hδ hη hη4 hrη (hd ζ (hF n ζ hζ)) hk)) (Nat.cast_nonneg _)
    have h4 : r ≤ ‖k‖ := by
      rcases hk with hk | hk
      · linarith [le_hgt hη.le zero_le_one k.re, abs_im_le_norm k, hk.1]
      · exact hk.1
    have h5 : locW (epsN n) (r ^ 2) 0 k = 0 := locW_zero (by positivity)
      (by rw [sub_zero]; exact pow_le_pow_left₀ hr.le h4 2)
    have h6 := h2 k hk
    have h7 : (A2 + 200 * M) * X ≤ A * X :=
      mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
    have h8 : 0 ≤ 1 / η * M := by positivity
    rw [compW, h5]; linarith

end RapidDecay
