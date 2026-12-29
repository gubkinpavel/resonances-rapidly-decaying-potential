module

public import Mathlib

/-!
# Plancherel's identity for functions in `L¹ ∩ L²`

Mathlib defines the Fourier transform on `L²` by continuity. For an integrable function it agrees
with the integral, and the norms are equal.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology Complex Set FourierTransform
open scoped SchwartzMap

namespace RapidDecay

variable {f : ℝ → ℂ}

theorem continuous_fourier_of_integrable (h1 : Integrable f) : Continuous (𝓕 f) :=
  VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
    (by exact continuous_inner) h1

theorem fourier_toLp_ae (h1 : Integrable f) (h2 : MemLp f 2) :
    (𝓕 (h2.toLp f) : Lp ℂ 2) =ᵐ[volume] 𝓕 f := by
  refine ae_eq_of_integral_contDiff_smul_eq
    ((Lp.memLp _).locallyIntegrable (by norm_num))
    (continuous_fourier_of_integrable h1).locallyIntegrable fun g hg hgs => ?_
  have hs : HasCompactSupport fun x => (g x : ℂ) := hgs.comp_left (g := fun x : ℝ => (x : ℂ)) rfl
  set G : 𝓢(ℝ, ℂ) := hs.toSchwartzMap (ofRealCLM.contDiff.comp hg)
  have eG : ∀ x, G x = g x := fun x => rfl
  have e1 := congrArg (fun T : 𝓢'(ℝ, ℂ) => T G)
    (Lp.fourier_toTemperedDistribution_eq (h2.toLp f))
  simp only [TemperedDistribution.fourier_apply, Lp.toTemperedDistribution_apply, eG] at e1
  simp only [smul_eq_mul, real_smul] at e1 ⊢
  rw [← e1]
  have e2 := VectorFourier.integral_fourierIntegral_smul_eq_flip (μ := (volume : Measure ℝ))
    (ν := (volume : Measure ℝ)) (L := innerₗ ℝ) (f := G) (g := f) Real.continuous_fourierChar
    continuous_inner G.integrable h1
  have e3 : ∫ x, (𝓕 G) x * (h2.toLp f) x = ∫ x, (𝓕 G) x * f x :=
    integral_congr_ae (by filter_upwards [h2.coeFn_toLp] with x hx; rw [hx])
  rw [e3]
  refine Eq.trans ?_ (e2.trans ?_)
  · rfl
  · simp only [smul_eq_mul, eG]
    congr 1; ext x; congr 1
    have : (innerₗ ℝ : ℝ →ₗ[ℝ] ℝ →ₗ[ℝ] ℝ).flip = innerₗ ℝ := by
      ext; simp
    rw [this]; rfl

theorem memLp_fourier (h1 : Integrable f) (h2 : MemLp f 2) : MemLp (𝓕 f) 2 :=
  (memLp_congr_ae (fourier_toLp_ae h1 h2)).1 (Lp.memLp _)

theorem integral_norm_sq_eq_of_memLp (h2 : MemLp f 2) : ∫ x, ‖f x‖ ^ 2 = ‖h2.toLp f‖ ^ 2 := by
  rw [Lp.norm_toLp, h2.eLpNorm_eq_integral_rpow_norm (by norm_num) (by norm_num)]
  rw [ENNReal.toReal_ofReal (by positivity), ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
  simp

/-- Plancherel's identity. -/
theorem integral_norm_sq_fourier (h1 : Integrable f) (h2 : MemLp f 2) :
    ∫ x, ‖(𝓕 f) x‖ ^ 2 = ∫ x, ‖f x‖ ^ 2 := by
  rw [integral_norm_sq_eq_of_memLp h2, integral_norm_sq_eq_of_memLp (memLp_fourier h1 h2),
    ← Lp.norm_fourier_eq (h2.toLp f)]
  congr 2
  exact Lp.ext ((MemLp.coeFn_toLp _).trans (fourier_toLp_ae h1 h2).symm)

/-- The Fourier integral `∫ f(u) e^{2iux} du`. -/
def ft2 (f : ℝ → ℂ) (x : ℝ) : ℂ := ∫ u, f u * cexp (2 * I * u * x)

theorem ft2_eq (f : ℝ → ℂ) (x : ℝ) : ft2 f x = (𝓕 f) (x * (-Real.pi)⁻¹) := by
  rw [ft2, Real.fourier_real_eq_integral_exp_smul]
  congr 1; ext u
  rw [smul_eq_mul, mul_comm]
  congr 2
  push_cast
  have : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  field_simp

theorem continuous_ft2 (h1 : Integrable f) : Continuous (ft2 f) := by
  rw [show ft2 f = _ from funext (ft2_eq f)]
  exact (continuous_fourier_of_integrable h1).comp (by fun_prop)

theorem integrable_ft2_sq (h1 : Integrable f) (h2 : MemLp f 2) :
    Integrable fun x => ‖ft2 f x‖ ^ 2 := by
  simp only [ft2_eq]
  exact ((memLp_fourier h1 h2).integrable_norm_pow (by norm_num)).comp_mul_right'
    (R := (-Real.pi)⁻¹) (by simp [Real.pi_ne_zero])

theorem integral_ft2_sq (h1 : Integrable f) (h2 : MemLp f 2) :
    ∫ x, ‖ft2 f x‖ ^ 2 = Real.pi * ∫ x, ‖f x‖ ^ 2 := by
  simp only [ft2_eq]
  refine (Measure.integral_comp_mul_right (fun x => ‖(𝓕 f) x‖ ^ 2) (-Real.pi)⁻¹).trans ?_
  rw [integral_norm_sq_fourier h1 h2]
  simp [abs_of_pos Real.pi_pos]

end RapidDecay
