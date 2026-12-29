module

public import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.Calculus.FDeriv.Pow
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex

/-!
# The basic identity for the weighted `∂̄`-problem

For a function `ψ` of class `C²` and a function `β` of class `C²` with compact support
`∫ |(∂₁ - ψ₁)β - i(∂₂ - ψ₂)β|² = ∫ |(∂₁ + ψ₁)β + i(∂₂ + ψ₂)β|² + 2 ∫ Δψ |β|²`.
The first integral is the square of the norm of the adjoint of `∂̄` in the weighted space.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Complex Set Topology
open scoped ComplexConjugate

namespace RapidDecay

/-- The derivative of `f` in the direction `v`. -/
def Dv {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (v : ℂ) (f : ℂ → F) (k : ℂ) : F :=
  fderiv ℝ f k v

section

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : ℂ → F} {v : ℂ}

theorem Dv_contDiff {n m : ℕ} (h : ContDiff ℝ n f) (hm : m + 1 ≤ n) (v : ℂ) :
    ContDiff ℝ m (Dv v f) :=
  (h.fderiv_right (by exact_mod_cast hm)).clm_apply contDiff_const

theorem Dv_continuous (h : ContDiff ℝ 1 f) (v : ℂ) : Continuous (Dv v f) :=
  (Dv_contDiff (n := 1) (m := 0) (by exact_mod_cast h) le_rfl v).continuous

theorem Dv_support (h : HasCompactSupport f) (v : ℂ) : HasCompactSupport (Dv v f) :=
  h.fderiv_apply (𝕜 := ℝ) v

/-- Computation of `Dv` along a line. -/
theorem Dv_eq {f' : F} {k : ℂ} (hf : DifferentiableAt ℝ f k)
    (h : HasDerivAt (fun t : ℝ => f (k + t * v)) f' 0) : Dv v f k = f' := by
  have h1 : HasDerivAt (fun t : ℝ => k + t * v) v 0 := by
    have := (ofRealCLM.hasDerivAt (x := (0 : ℝ))).mul_const v
    simpa using this.const_add k
  have h2 : HasFDerivAt f (fderiv ℝ f k) (k + ((0 : ℝ) : ℂ) * v) := by simpa using hf.hasFDerivAt
  exact (h2.comp_hasDerivAt (0 : ℝ) h1).unique h

theorem Dv_comm {f : ℂ → ℝ} (h : ContDiff ℝ 2 f) (v w : ℂ) (k : ℂ) :
    Dv v (Dv w f) k = Dv w (Dv v f) k := by
  have h1 : ContDiff ℝ 1 (fderiv ℝ f) := h.fderiv_right (by norm_num)
  have h2 : ∀ k, HasFDerivAt (fderiv ℝ f) (fderiv ℝ (fderiv ℝ f) k) k := fun k =>
    ((h1.differentiable (by norm_num)) k).hasFDerivAt
  have h3 : ∀ v w, Dv v (Dv w f) k = fderiv ℝ (fderiv ℝ f) k v w := fun v w => by
    have := ((h2 k).clm_apply (hasFDerivAt_const w k)).fderiv
    rw [Dv, show Dv w f = fun y => fderiv ℝ f y w from rfl, this]
    simp
  rw [h3, h3]
  exact second_derivative_symmetric (fun y => ((h.differentiable (by norm_num)) y).hasFDerivAt)
    (h2 k) v w

/-- Integration by parts. -/
theorem Dv_parts {f g : ℂ → ℝ} (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g)
    (hc : HasCompactSupport g) (v : ℂ) : ∫ k, f k * Dv v g k = -∫ k, Dv v f k * g k := by
  have cg := Dv_support hc v
  refine integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    (((Dv_continuous hf v).mul hg.continuous).integrable_of_hasCompactSupport hc.mul_left)
    ((hf.continuous.mul (Dv_continuous hg v)).integrable_of_hasCompactSupport cg.mul_left)
    ((hf.continuous.mul hg.continuous).integrable_of_hasCompactSupport hc.mul_left)
    (fun x _ => (hf.differentiable (by norm_num)) x) fun x _ => (hg.differentiable (by norm_num)) x

end

/-- The Laplacian. -/
def lapl (ψ : ℂ → ℝ) (k : ℂ) : ℝ := Dv 1 (Dv 1 ψ) k + Dv I (Dv I ψ) k

theorem lapl_continuous {ψ : ℂ → ℝ} (h : ContDiff ℝ 2 ψ) : Continuous (lapl ψ) :=
  (Dv_continuous (Dv_contDiff (n := 2) (m := 1) h le_rfl 1) 1).add
    (Dv_continuous (Dv_contDiff (n := 2) (m := 1) h le_rfl I) I)

/-- The basic identity. -/
theorem weighted_identity {ψ p q : ℂ → ℝ} (hψ : ContDiff ℝ 2 ψ) (hp : ContDiff ℝ 2 p)
    (hq : ContDiff ℝ 2 q) (cp : HasCompactSupport p) (cq : HasCompactSupport q) :
    ∫ k, ((Dv 1 p k - Dv 1 ψ k * p k + (Dv I q k - Dv I ψ k * q k)) ^ 2 +
        (Dv 1 q k - Dv 1 ψ k * q k - (Dv I p k - Dv I ψ k * p k)) ^ 2) =
      (∫ k, ((Dv 1 p k + Dv 1 ψ k * p k - (Dv I q k + Dv I ψ k * q k)) ^ 2 +
        (Dv 1 q k + Dv 1 ψ k * q k + (Dv I p k + Dv I ψ k * p k)) ^ 2)) +
      2 * ∫ k, lapl ψ k * (p k ^ 2 + q k ^ 2) := by
  have p1 : ContDiff ℝ 1 p := hp.of_le (by norm_num)
  have q1 : ContDiff ℝ 1 q := hq.of_le (by norm_num)
  have ψ1 : ∀ v, ContDiff ℝ 1 (Dv v ψ) := Dv_contDiff (n := 2) (m := 1) hψ le_rfl
  have q2 : ∀ v, ContDiff ℝ 1 (Dv v q) := Dv_contDiff (n := 2) (m := 1) hq le_rfl
  have P := fun v => Dv_continuous p1 v
  have Q := fun v => Dv_continuous q1 v
  have ΨC := fun v => (ψ1 v).continuous
  have P0 := hp.continuous
  have Q0 := hq.continuous
  have L := lapl_continuous hψ
  have sp := fun v => Dv_support cp v
  have sq := fun v => Dv_support cq v
  -- the mixed terms
  have m1 : ∫ k, (Dv 1 p k * Dv I q k - Dv I p k * Dv 1 q k) = 0 := by
    have a1 := Dv_parts (q2 I) p1 cp 1
    have a2 := Dv_parts (q2 1) p1 cp I
    have b1 : Integrable fun k => Dv 1 p k * Dv I q k :=
      ((P 1).mul (Q I)).integrable_of_hasCompactSupport (sp 1).mul_right
    have b2 : Integrable fun k => Dv I p k * Dv 1 q k :=
      ((P I).mul (Q 1)).integrable_of_hasCompactSupport (sp I).mul_right
    rw [integral_sub b1 b2]
    simp only [mul_comm (Dv _ p _)]
    rw [a1, a2]
    simp only [Dv_comm hq 1 I]
    ring
  have m2 : ∀ v, ∫ k, Dv v ψ k * (2 * (p k * Dv v p k + q k * Dv v q k)) =
      -∫ k, Dv v (Dv v ψ) k * (p k ^ 2 + q k ^ 2) := fun v => by
    have h1 : ContDiff ℝ 1 fun k => p k ^ 2 + q k ^ 2 := (p1.pow 2).add (q1.pow 2)
    have h2 : HasCompactSupport fun k => p k ^ 2 + q k ^ 2 := by
      refine (cp.union cq).of_isClosed_subset (isClosed_tsupport _) ?_
      refine closure_minimal (fun k hk => ?_) ((isClosed_tsupport _).union (isClosed_tsupport _))
      by_contra h3
      rw [mem_union, not_or] at h3
      exact hk (by simp [image_eq_zero_of_notMem_tsupport h3.1,
        image_eq_zero_of_notMem_tsupport h3.2])
    rw [← Dv_parts (ψ1 v) h1 h2 v]
    refine integral_congr_ae (.of_forall fun k => ?_)
    have h3 : Dv v (fun k => p k ^ 2 + q k ^ 2) k = 2 * (p k * Dv v p k + q k * Dv v q k) := by
      have a := ((p1.differentiable (by norm_num)) k).hasFDerivAt
      have b := ((q1.differentiable (by norm_num)) k).hasFDerivAt
      have := ((a.pow 2).add (b.pow 2)).fderiv
      rw [Dv]
      change fderiv ℝ (fun k => p k ^ 2 + q k ^ 2) k = _ at this
      rw [this]
      simp [Dv]; ring
    simp only [h3]
  set f : ℂ → ℝ := fun k => Dv 1 p k * Dv I q k - Dv I p k * Dv 1 q k
  set g : ℂ → ℂ → ℝ := fun v k => Dv v ψ k * (2 * (p k * Dv v p k + q k * Dv v q k))
  have cs : ∀ {F : ℂ → ℝ}, Continuous F → (∀ k, p k = 0 → q k = 0 → Dv 1 p k = 0 → Dv I p k = 0 →
      Dv 1 q k = 0 → Dv I q k = 0 → F k = 0) → Integrable F := fun {F} hF h => by
    refine hF.integrable_of_hasCompactSupport ?_
    refine (cp.union cq).of_isClosed_subset (isClosed_tsupport _) ?_
    refine closure_minimal (fun k hk => ?_) ((isClosed_tsupport _).union (isClosed_tsupport _))
    by_contra h3
    rw [mem_union, not_or] at h3
    have d : ∀ {p : ℂ → ℝ} {v}, k ∉ tsupport p → Dv v p k = 0 := fun h => by
      rw [Dv, image_eq_zero_of_notMem_tsupport fun h' => h (tsupport_fderiv_subset ℝ h')]
      rfl
    exact hk (h k (image_eq_zero_of_notMem_tsupport h3.1) (image_eq_zero_of_notMem_tsupport h3.2)
      (d h3.1) (d h3.1) (d h3.2) (d h3.2))
  have i1 : Integrable f := cs (by fun_prop) fun k _ _ h1 h2 h3 h4 => by simp [f, h1, h2]
  have i2 : ∀ v, Integrable (g v) := fun v => cs (by fun_prop) fun k h1 h2 _ _ _ _ => by
    simp [g, h1, h2]
  have i3 : Integrable fun k => ((Dv 1 p k + Dv 1 ψ k * p k - (Dv I q k + Dv I ψ k * q k)) ^ 2 +
      (Dv 1 q k + Dv 1 ψ k * q k + (Dv I p k + Dv I ψ k * p k)) ^ 2) :=
    cs (by fun_prop) fun k h1 h2 h3 h4 h5 h6 => by simp [h1, h2, h3, h4, h5, h6]
  have j : ∀ v, Integrable fun k => Dv v (Dv v ψ) k * (p k ^ 2 + q k ^ 2) := fun v =>
    cs ((Dv_continuous (ψ1 v) v).mul (by fun_prop)) fun k h1 h2 _ _ _ _ => by simp [h1, h2]
  have e : ∀ k, ((Dv 1 p k - Dv 1 ψ k * p k + (Dv I q k - Dv I ψ k * q k)) ^ 2 +
        (Dv 1 q k - Dv 1 ψ k * q k - (Dv I p k - Dv I ψ k * p k)) ^ 2) =
      ((Dv 1 p k + Dv 1 ψ k * p k - (Dv I q k + Dv I ψ k * q k)) ^ 2 +
        (Dv 1 q k + Dv 1 ψ k * q k + (Dv I p k + Dv I ψ k * p k)) ^ 2) +
      (4 * f k - 2 * (g 1 k + g I k)) := fun k => by simp only [f, g]; ring
  simp only [e]
  have i4 : Integrable fun k => 2 * (g 1 k + g I k) := ((i2 1).add (i2 I)).const_mul 2
  have i5 : Integrable fun k => 4 * f k - 2 * (g 1 k + g I k) := (i1.const_mul 4).sub i4
  rw [integral_add i3 i5, integral_sub (i1.const_mul 4) i4, integral_const_mul,
    integral_const_mul, m1, integral_add (i2 1) (i2 I), m2, m2]
  simp only [lapl, add_mul]
  rw [integral_add (j 1) (j I)]
  ring

end RapidDecay
