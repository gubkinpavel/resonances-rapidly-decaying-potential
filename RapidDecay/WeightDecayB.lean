module

public import RapidDecay.WeightDecay

/-!
# The weights for the class of superexponentially decaying potentials: assembly
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Complex Set Topology Metric
open scoped ComplexConjugate

namespace RapidDecay

variable {η a r σ C A : ℝ} {S : ℂ → ℕ}

/-- The regularisation parameter. -/
def epsN (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)

theorem epsN_pos (n : ℕ) : 0 < epsN n := by rw [epsN]; positivity

theorem epsN_tendsto (s : ℝ) : Tendsto (fun n => s * epsN n) atTop (𝓝 0) := by
  simpa [epsN] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul s

/-- The part of the weight which is singular at the nodes. -/
def nodeW (S : ℂ → ℕ) (F : Finset ℂ) (ε : ℝ) (k : ℂ) : ℝ :=
  ∑ ζ ∈ F, (S ζ : ℝ) * (locW ε (sqr ζ) ζ k + locW ε (sqr ζ) (-ζ) k)

/-- The weights. -/
def decayW (S : ℂ → ℕ) (F : ℕ → Finset ℂ) (r σ A : ℝ) (n : ℕ) (k : ℂ) : ℝ :=
  nodeW S (F n) (epsN n) k + (locW (epsN n) (r ^ 2) 0 k +
    (A * (1 + k.im ^ 2) ^ (σ / 2) + -4 * Real.log (1 + ‖k‖ ^ 2)))

variable {F : ℕ → Finset ℂ}

theorem sqr_pos {ζ : ℂ} (h : ζ.im ≠ 0) : 0 < sqr ζ := by
  rw [sqr]; positivity

theorem sqr_neg (ζ : ℂ) : sqr (-ζ) = sqr ζ := by rw [sqr, sqr, neg_im]; ring

section

variable {G : Finset ℂ} {ε : ℝ} (hG : ∀ ζ ∈ G, ζ.im ≠ 0) (hε : 0 < ε)
include hG hε

theorem nodeW_contDiff : ContDiff ℝ 2 (nodeW S G ε) :=
  ContDiff.sum fun ζ hζ => contDiff_const.mul
    ((locW_contDiff hε (sqr_pos (hG ζ hζ)) _).add (locW_contDiff hε (sqr_pos (hG ζ hζ)) _))

theorem nodeW_nonpos (k : ℂ) : nodeW S G ε k ≤ 0 :=
  Finset.sum_nonpos fun ζ hζ => mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _)
    (add_nonpos (locW_nonpos hε (sqr_pos (hG ζ hζ))) (locW_nonpos hε (sqr_pos (hG ζ hζ))))

theorem nodeW_le {ζ : ℂ} (hζ : ζ ∈ G) (k : ℂ) : nodeW S G ε k ≤ S ζ * locW ε (sqr ζ) ζ k ∧
    nodeW S G ε k ≤ S ζ * locW ε (sqr ζ) (-ζ) k := by
  have n1 := fun ξ (hξ : ξ ∈ G) c => locW_nonpos (ζ := c) (k := k) hε (sqr_pos (hG ξ hξ))
  have h1 : nodeW S G ε k ≤ (S ζ : ℝ) * (locW ε (sqr ζ) ζ k + locW ε (sqr ζ) (-ζ) k) := by
    rw [nodeW, ← Finset.add_sum_erase _ _ hζ]
    have : ∑ ξ ∈ G.erase ζ, (S ξ : ℝ) * (locW ε (sqr ξ) ξ k + locW ε (sqr ξ) (-ξ) k) ≤ 0 :=
      Finset.sum_nonpos fun ξ hξ => mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _)
        (add_nonpos (n1 ξ (Finset.mem_of_mem_erase hξ) _) (n1 ξ (Finset.mem_of_mem_erase hξ) _))
    linarith
  exact ⟨h1.trans (mul_le_mul_of_nonneg_left (by linarith [n1 ζ hζ (-ζ)]) (Nat.cast_nonneg _)),
    h1.trans (mul_le_mul_of_nonneg_left (by linarith [n1 ζ hζ ζ]) (Nat.cast_nonneg _))⟩

theorem lapl_nodeW {C0 : ℝ} (hC : ∀ (ε s : ℝ) (ζ k : ℂ), 0 < ε → 0 < s →
    (‖k - ζ‖ ^ 2 ≤ s → -(C0 / s) ≤ lapl (locW ε s ζ) k) ∧
    (s < ‖k - ζ‖ ^ 2 → 0 ≤ lapl (locW ε s ζ) k)) (k : ℂ) :
    -(∑ ζ ∈ G, (S ζ : ℝ) * (if ‖k - ζ‖ ^ 2 ≤ sqr ζ then C0 / sqr ζ else 0)) -
      ∑ ζ ∈ G, (S ζ : ℝ) * (if ‖-k - ζ‖ ^ 2 ≤ sqr ζ then C0 / sqr ζ else 0) ≤
      lapl (nodeW S G ε) k := by
  have d : ∀ ζ ∈ G, ∀ c, ContDiff ℝ 2 (locW ε (sqr ζ) c) := fun ζ hζ c =>
    locW_contDiff hε (sqr_pos (hG ζ hζ)) c
  have e : lapl (nodeW S G ε) k = ∑ ζ ∈ G, (S ζ : ℝ) *
      (lapl (locW ε (sqr ζ) ζ) k + lapl (locW ε (sqr ζ) (-ζ)) k) := by
    have h1 : nodeW S G ε = fun k => ∑ ζ ∈ G, (fun (ζ k : ℂ) => if ζ ∈ G then
        (S ζ : ℝ) * (locW ε (sqr ζ) ζ k + locW ε (sqr ζ) (-ζ) k) else 0) ζ k := funext fun k =>
      Finset.sum_congr rfl fun ζ hζ => by simp only [hζ, ite_true]
    rw [h1, lapl_sum _ fun ζ => ?_]
    · refine Finset.sum_congr rfl fun ζ hζ => ?_
      simp only [hζ, ite_true]
      rw [lapl_const_mul, lapl_add (d ζ hζ _) (d ζ hζ _)]
    · by_cases hζ : ζ ∈ G
      · simp only [hζ, ite_true]
        exact contDiff_const.mul ((d ζ hζ _).add (d ζ hζ _))
      · simp only [hζ, ite_false]; exact contDiff_const
  rw [e, ← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun ζ hζ => ?_
  have low : ∀ c, -(if ‖k - c‖ ^ 2 ≤ sqr ζ then C0 / sqr ζ else 0) ≤
      lapl (locW ε (sqr ζ) c) k := fun c => by
    have := hC ε (sqr ζ) c k hε (sqr_pos (hG ζ hζ))
    split_ifs with h
    · exact this.1 h
    · rw [neg_zero]; exact this.2 (lt_of_not_ge h)
  have h1 := low ζ
  have h2 := low (-ζ)
  rw [show ‖k - -ζ‖ = ‖-k - ζ‖ by rw [← norm_neg]; congr 1; ring] at h2
  rw [← mul_neg, ← mul_sub]
  exact mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)

end

variable (hF : ∀ n ζ, ζ ∈ F n ↔ ‖ζ‖ ≤ n ∧ S ζ ≠ 0) (hi : ∀ ζ, S ζ ≠ 0 → ζ.im ≠ 0)
include hF hi

/-- An upper bound of the weight by any of its singular terms. -/
theorem decayW_node (hr : 0 < r) (hA : 0 ≤ A) (hσ : 0 ≤ σ) :
    Node (decayW S F r σ A) 0 1 ∧ ∀ ζ, S ζ ≠ 0 →
      Node (decayW S F r σ A) ζ (S ζ) ∧ Node (decayW S F r σ A) (-ζ) (S ζ) := by
  have hG : ∀ n, ∀ ζ ∈ F n, ζ.im ≠ 0 := fun n ζ hζ => hi ζ ((hF n ζ).1 hζ).2
  -- the regular part is bounded near every point
  have reg : ∀ (c : ℂ) (ρ : ℝ), 0 < ρ → ∃ M : ℝ, ∀ k ∈ ball c ρ,
      A * (1 + k.im ^ 2) ^ (σ / 2) + -4 * Real.log (1 + ‖k‖ ^ 2) ≤ M := fun c ρ hρ => by
    refine ⟨A * (1 + (‖c‖ + ρ) ^ 2) ^ (σ / 2), fun k hk => ?_⟩
    have h1 : |k.im| ≤ ‖c‖ + ρ := by
      refine (abs_im_le_norm k).trans ?_
      have : ‖k - c‖ < ρ := by rwa [mem_ball, dist_eq_norm] at hk
      calc ‖k‖ = ‖c + (k - c)‖ := by congr 1; ring
        _ ≤ _ := (norm_add_le _ _).trans (by linarith)
    have h2 : k.im ^ 2 ≤ (‖c‖ + ρ) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h1 2
    have h3 : A * (1 + k.im ^ 2) ^ (σ / 2) ≤ A * (1 + (‖c‖ + ρ) ^ 2) ^ (σ / 2) := by gcongr
    linarith [Real.log_nonneg (show 1 ≤ 1 + ‖k‖ ^ 2 by nlinarith [sq_nonneg ‖k‖])]
  -- the general step
  have gen : ∀ (c : ℂ) (s : ℝ) (m : ℕ), 0 < s → (∀ᶠ n in atTop, ∀ k,
      nodeW S (F n) (epsN n) k + locW (epsN n) (r ^ 2) 0 k ≤ m * locW (epsN n) s c k) →
      Node (decayW S F r σ A) c m := fun c s m hs h => by
    obtain ⟨M, hM⟩ := reg c (√s / 2) (by positivity)
    refine ⟨√s / 2, M - m * Real.log s, fun n => s * epsN n, by positivity,
      fun n => mul_pos hs (epsN_pos n), epsN_tendsto s, ?_⟩
    filter_upwards [h] with n hn k hk
    have h1 : ‖k - c‖ ^ 2 ≤ s / 4 := by
      rw [mem_ball, dist_eq_norm] at hk
      calc _ ≤ (√s / 2) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hk.le 2
        _ = _ := by rw [div_pow, Real.sq_sqrt hs.le]; norm_num
    have h2 := mul_le_mul_of_nonneg_left (locW_le_log (epsN_pos n) hs h1) (Nat.cast_nonneg (α := ℝ) m)
    rw [decayW, ← add_assoc]
    linarith [hM k hk, hn k]
  have l0 : ∀ n k, locW (epsN n) (r ^ 2) 0 k ≤ 0 := fun n k => locW_nonpos (epsN_pos n) (by positivity)
  refine ⟨gen 0 (r ^ 2) 1 (by positivity) (.of_forall fun n k => ?_), fun ζ hζ => ?_⟩
  · rw [Nat.cast_one, one_mul]
    linarith [nodeW_nonpos (S := S) (hG n) (epsN_pos n) k]
  · have ev : ∀ᶠ n in atTop, ζ ∈ F n := by
      filter_upwards [eventually_ge_atTop ⌈‖ζ‖⌉₊] with n hn
      exact (hF n ζ).2 ⟨(Nat.le_ceil _).trans (by exact_mod_cast hn), hζ⟩
    constructor
    · refine gen ζ (sqr ζ) _ (sqr_pos (hi ζ hζ)) ?_
      filter_upwards [ev] with n hn k
      linarith [(nodeW_le (S := S) (hG n) (epsN_pos n) hn k).1, l0 n k]
    · refine gen (-ζ) (sqr ζ) _ (sqr_pos (hi ζ hζ)) ?_
      filter_upwards [ev] with n hn k
      linarith [(nodeW_le (S := S) (hG n) (epsN_pos n) hn k).2, l0 n k]

end RapidDecay
