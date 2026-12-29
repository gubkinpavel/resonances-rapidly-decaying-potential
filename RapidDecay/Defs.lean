module

public import Mathlib

/-!
# Definitions used in the statements

This file is generated from `scripts/Statements.lean.in` by `scripts/generate-statements.py`.
It contains exactly the definitions of `Challenge.lean`.
-/

@[expose] public section

noncomputable section

open scoped ENNReal ComplexConjugate
open MeasureTheory Filter Topology Complex

namespace RapidDecay
/-! ### Classes of potentials -/

/-- `ρ_δ = 1 + 1/δ`. -/
def rho (δ : ℝ) : ℝ := 1 + 1 / δ

/-- `V` vanishes almost everywhere outside a bounded interval. -/
def EssCompactSupport (V : ℝ → ℝ) : Prop := ∃ R : ℝ, ∀ᵐ x : ℝ, R ≤ |x| → V x = 0

/-- The class `𝒦` of compactly supported potentials in `L²(ℝ)`. -/
def CompactClass (V : ℝ → ℝ) : Prop := MemLp V 2 ∧ EssCompactSupport V

/-- The class `𝒲_δ`, (1.3): `V ∈ L²(ℝ)` and `∫ V(x)² e^{c|x|^{1+δ}} dx < ∞` for some `c > 0`. -/
def DecayClass (δ : ℝ) (V : ℝ → ℝ) : Prop :=
  MemLp V 2 ∧ ∃ c : ℝ, 0 < c ∧ Integrable fun x : ℝ => V x ^ 2 * Real.exp (c * |x| ^ (1 + δ))

/-- `𝒞` is one of the classes `𝒦`, `𝒲_δ`. -/
def IsClass (𝒞 : (ℝ → ℝ) → Prop) : Prop := 𝒞 = CompactClass ∨ ∃ δ : ℝ, 0 < δ ∧ 𝒞 = DecayClass δ

/-- Condition (1.5): `∫ |V(t)| e^{v|t|} dt < ∞` for every `v > 0`. -/
def ExpMoments (V : ℝ → ℝ) : Prop :=
  ∀ v : ℝ, 0 < v → Integrable fun t : ℝ => V t * Real.exp (v * |t|)

/-- The pointwise bound (1.4), `|V(x)| ≤ C exp(-ν|x|^{1+δ})` for `|x| ≥ x₀`, with `C, ν, x₀ > 0`. -/
def PointwiseDecay (δ : ℝ) (V : ℝ → ℝ) : Prop :=
  ∃ C ν x₀ : ℝ, 0 < ν ∧ ∀ x : ℝ, x₀ ≤ |x| → |V x| ≤ C * Real.exp (-ν * |x| ^ (1 + δ))

/-- `V ∈ H^ε(ℝ)`: `V ∈ L²(ℝ)` and `∫ (1+ξ²)^ε |V̂(ξ)|² dξ < ∞`, `V̂(ξ) = ∫ V(t) e^{-iξt} dt`. It is used
for `V ∈ L¹(ℝ)` only, where the integral converges. -/
def InSobolev (ε : ℝ) (V : ℝ → ℝ) : Prop :=
  MemLp V 2 ∧ Integrable fun ξ : ℝ =>
    (1 + ξ ^ 2) ^ ε * ‖∫ t : ℝ, (V t : ℂ) * cexp (-I * ξ * t)‖ ^ 2

/-- The length of the convex hull of the essential support of a compactly supported `V`: the least
`L ≥ 0` such that `V = 0` almost everywhere outside an interval of length `L`. -/
def hullLength (V : ℝ → ℝ) : ℝ :=
  sInf {L | 0 ≤ L ∧ ∃ a : ℝ, ∀ᵐ x : ℝ, x ∉ Set.Icc a (a + L) → V x = 0}

/-! ### Jost solutions and resonances -/

/-- `f` solves `-f'' + V f = E f`: it is continuously differentiable and `f'` is an antiderivative
of `(V - E) f`. -/
def IsSolution (V : ℝ → ℝ) (E : ℂ) (f : ℝ → ℂ) : Prop :=
  ContDiff ℝ 1 f ∧ ∀ a b : ℝ, deriv f b - deriv f a = ∫ x in a..b, ((V x : ℂ) - E) * f x

/-- `E` is an eigenvalue of `-d²/dx² + V` in `L²(ℝ)`. -/
def IsEigenvalue (V : ℝ → ℝ) (E : ℝ) : Prop :=
  ∃ f : ℝ → ℂ, f ≠ 0 ∧ IsSolution V E f ∧ MemLp f 2

/-- The operator `-d²/dx² + V` in `L²(ℝ)` has no eigenvalues. -/
def NoEigenvalues (V : ℝ → ℝ) : Prop := ∀ E : ℝ, ¬ IsEigenvalue V E

/-- `f = f₊(·,k)`: the solution of (1.1) with `f(x) = e^{ikx} (1 + o(1))` as `x → +∞`. -/
def IsJostPlus (V : ℝ → ℝ) (k : ℂ) (f : ℝ → ℂ) : Prop :=
  IsSolution V (k ^ 2) f ∧ Tendsto (fun x : ℝ => f x * cexp (-I * k * x)) atTop (𝓝 1)

/-- `f = f₋(·,k)`: the solution of (1.1) with `f(x) = e^{-ikx} (1 + o(1))` as `x → -∞`. -/
def IsJostMinus (V : ℝ → ℝ) (k : ℂ) (f : ℝ → ℂ) : Prop :=
  IsSolution V (k ^ 2) f ∧ Tendsto (fun x : ℝ => f x * cexp (I * k * x)) atBot (𝓝 1)

/-- The Wronskian `W(u,v) = u v' - u' v` at the point `0`. For two solutions of the same equation
it does not depend on the point. -/
def wronskian (u v : ℝ → ℂ) : ℂ := u 0 * deriv v 0 - deriv u 0 * v 0

/-- `w` is the Jost function of `V`: the entire function with `w(k) = W(f₋(·,k), f₊(·,k))` for
`Im k ≥ 0`, where the Jost solutions are determined by their asymptotics. -/
def IsJostFunction (V : ℝ → ℝ) (w : ℂ → ℂ) : Prop :=
  Differentiable ℂ w ∧ ∀ k : ℂ, 0 ≤ k.im → ∃ fm fp : ℝ → ℂ,
    IsJostMinus V k fm ∧ IsJostPlus V k fp ∧ w k = wronskian fm fp

/-- The Jost function `w_V`. By `jostFunction_spec` there is exactly one function with the defining
property if `V` satisfies (1.5), so the choice is immaterial. -/
def jostFunction (V : ℝ → ℝ) : ℂ → ℂ := Classical.epsilon (IsJostFunction V)

/-- The multiset `Res(V)` of the nonzero zeros of the Jost function. If there are no eigenvalues, all
of them lie in the open lower half-plane; otherwise the points `iκ` with the eigenvalues `-κ²` are
included, as in Appendix A. The multiplicities are finite by `jostFunction_spec`. -/
def res (V : ℝ → ℝ) (k : ℂ) : ℕ := if k = 0 then 0 else (analyticOrderAt (jostFunction V) k).toNat

/-- The part `Λ₋ = Res(V) ∩ ℂ₋`. -/
def resLow (V : ℝ → ℝ) (k : ℂ) : ℕ := if k.im < 0 then res V k else 0

/-- `ord₀ w_V`. -/
def ordZero (V : ℝ → ℝ) : ℕ := (analyticOrderAt (jostFunction V) 0).toNat

/-! ### Multisets -/

/-- The multiset `S` lies in the open lower half-plane. -/
def InLowerHalfPlane (S : ℂ → ℕ) : Prop := ∀ z : ℂ, S z ≠ 0 → z.im < 0

/-- The multiset `S` is invariant under `λ ↦ -λ̄`. -/
def IsSymmetric (S : ℂ → ℕ) : Prop := ∀ z : ℂ, S (-conj z) = S z

/-- The number of points of `S` in the set `A`, with multiplicities. -/
def countIn (S : ℂ → ℕ) (A : Set ℂ) : ℝ≥0∞ := ∑' z : A, (S z : ℝ≥0∞)

/-- `n_S(r) = O(r^a)` as `r → ∞`, where `n_S(r) = #{λ ∈ S : |λ| ≤ r}`. Since `n_S` is monotone, one
may take all `r ≥ 1`. -/
def DiscGrowth (S : ℂ → ℕ) (a : ℝ) : Prop :=
  ∃ C : ℝ, ∀ r : ℝ, 1 ≤ r → countIn S {z | ‖z‖ ≤ r} ≤ ENNReal.ofReal (C * r ^ a)

/-- `N_S(Y) ≤ C Y^a` for `Y ≥ 1`, where `N_S(Y) = sup_x #{λ ∈ S : |Re λ - x| ≤ Y, |Im λ| ≤ Y}`. -/
def RectGrowth (S : ℂ → ℕ) (a : ℝ) : Prop :=
  ∃ C : ℝ, ∀ Y : ℝ, 1 ≤ Y → ∀ x : ℝ,
    countIn S {z | |z.re - x| ≤ Y ∧ |z.im| ≤ Y} ≤ ENNReal.ofReal (C * Y ^ a)

/-- `|Im λ| ≥ c log^a(e + |λ|)` on `S` for some `c > 0`: conditions (1.7), `a = 1`, and (1.11). -/
def LogDepth (S : ℂ → ℕ) (a : ℝ) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ z : ℂ, S z ≠ 0 → c * Real.log (Real.exp 1 + ‖z‖) ^ a ≤ |z.im|

/-- Condition (1.6): `sup_x ∑_{λ ∈ S} |Im λ| / |x - λ|² < ∞`. -/
def PoissonBounded (S : ℂ → ℕ) : Prop :=
  ⨆ x : ℝ, ∑' z : ℂ, (S z : ℝ≥0∞) * ENNReal.ofReal (|z.im| / ‖(x : ℂ) - z‖ ^ 2) < ⊤

/-- The convergence exponent `ρ(S) = inf {a > 0 : ∑_{λ ∈ S} |λ|^{-a} < ∞}`, with `inf ∅ = ∞`. -/
def convExponent (S : ℂ → ℕ) : EReal :=
  sInf ((fun a : ℝ => (a : EReal)) '' {a | 0 < a ∧ Summable fun z : ℂ => (S z : ℝ) * ‖z‖ ^ (-a)})

/-! ### Entire functions -/

/-- The order `limsup log log (e + max_{|k| = r} |F(k)|) / log r` of an entire function. -/
def entireOrder (F : ℂ → ℂ) : EReal :=
  limsup (fun r : ℝ => ((Real.log (Real.log (Real.exp 1 +
    sSup ((fun z => ‖F z‖) '' Metric.sphere 0 r))) / Real.log r : ℝ) : EReal)) atTop

/-- `F` has (finite) exponential type. -/
def ExpType (F : ℂ → ℂ) : Prop := ∃ C A : ℝ, ∀ k : ℂ, ‖F k‖ ≤ C * Real.exp (A * ‖k‖)

/-- The function `g` in (1.14), and in (1.8) for `q = 0`:
`g(x) = ∑_{λ ∈ S} (log|1 - x²/λ²| + ∑_{j=1}^q (x^{2j}/j) Re λ^{-2j}) + Q(x²) - 2(1-m) log x`. In the
theorems a growth condition on `S` makes the series absolutely convergent. -/
def logPot (S : ℂ → ℕ) (q m : ℕ) (Q : Polynomial ℝ) (x : ℝ) : ℝ :=
  ∑' z : ℂ, (S z : ℝ) * (Real.log ‖1 - (x : ℂ) ^ 2 / z ^ 2‖ +
    ∑ j ∈ Finset.Icc 1 q, x ^ (2 * j) / j * ((z ^ (2 * j))⁻¹).re) +
  Q.eval (x ^ 2) - 2 * (1 - (m : ℝ)) * Real.log x

/-- The parameters `m ∈ {0,1}` and `Q`, `deg Q ≤ q`, are admissible with the weight `h`: `g(x) ≥ 0`
for `x > 0` and `∫_1^∞ h(x) g(x) dx < ∞`. -/
def Admissible (S : ℂ → ℕ) (q m : ℕ) (Q : Polynomial ℝ) (h : ℝ → ℝ) : Prop :=
  m ≤ 1 ∧ Q.natDegree ≤ q ∧ (∀ x : ℝ, 0 < x → 0 ≤ logPot S q m Q x) ∧
    IntegrableOn (fun x => h x * logPot S q m Q x) (Set.Ioi 1)

/-- The entire function (8.1), `𝒰(k) = 4 k^{2m} e^{Q(k²)} ∏_{λ ∈ S} E_q(k²/λ²)`, with the primary
factors `E_q(v) = (1 - v) exp(∑_{j=1}^q v^j/j)`; `𝒰(x) = 4x² e^{g(x)}` for `x > 0`. -/
def calU (S : ℂ → ℕ) (q m : ℕ) (Q : Polynomial ℝ) (k : ℂ) : ℂ :=
  4 * k ^ (2 * m) * cexp (Polynomial.aeval (k ^ 2) Q) *
    ∏' z : ℂ, ((1 - k ^ 2 / z ^ 2) *
      cexp (∑ j ∈ Finset.Icc 1 q, (k ^ 2 / z ^ 2) ^ j / j)) ^ S z

/-- The bounds (1.16) on the sums of inverse powers: for some `C > 0` and all `n > max(3, ρ_δ)`,
`∫_{e^n}^∞ x² |Re ∑_{λ ∈ S} (x-λ)^{-n}| dx ≤ (C n^{-1/ρ_δ})^n`. -/
def PowerSumBounds (δ : ℝ) (S : ℂ → ℕ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 3 < n → rho δ < n →
    ∫⁻ x in Set.Ioi (Real.exp n),
      ENNReal.ofReal (x ^ 2 * |(∑' z : ℂ, (S z : ℂ) / ((x : ℂ) - z) ^ n).re|) ≤
        ENNReal.ofReal ((C / (n : ℝ) ^ (1 / rho δ)) ^ n)

/-- The bounds (9.7) on the derivatives of `ℋ(k) = 𝒰(k) - 4k²` on the real axis:
`∫ |ℋ^{(n)}(x)| dx ≤ C^{n+1} n^{n/(1+δ)}` for all `n ≥ 0`, with `0⁰ = 1`. -/
def DerivBounds (δ : ℝ) (S : ℂ → ℕ) (q m : ℕ) (Q : Polynomial ℝ) : Prop :=
  ∃ C : ℝ, ∀ n : ℕ,
    Integrable (iteratedDeriv n fun x : ℝ => calU S q m Q x - 4 * (x : ℂ) ^ 2) ∧
    ∫ x : ℝ, ‖iteratedDeriv n (fun x : ℝ => calU S q m Q x - 4 * (x : ℂ) ^ 2) x‖ ≤
      C ^ (n + 1) * (n : ℝ) ^ ((n : ℝ) / (1 + δ))

/-! ### Finite changes -/

/-- The finite multiset `A` is invariant under `λ ↦ -λ̄`. -/
def SymmFin (A : Multiset ℂ) : Prop := A.map (fun z => -conj z) = A

/-- `Res(W) ⊔ A = Res(V) ⊔ B`. If `A` and `B` have no common points, this means that
`A ⊂ Res(V)` and `Res(W) = (Res(V) ∖ A) ⊔ B`. -/
def IsChange (V W : ℝ → ℝ) (A B : Multiset ℂ) : Prop :=
  ∀ z : ℂ, res W z + A.count z = res V z + B.count z

/-- `R(k) = k^{#A-#B} ∏_{b ∈ B} (k-b) / ∏_{a ∈ A} (k-a)`. -/
def changeR (A B : Multiset ℂ) (k : ℂ) : ℂ :=
  k ^ ((A.card : ℤ) - B.card) * (B.map fun b => k - b).prod / (A.map fun a => k - a).prod

/-- The function (1.20), `ϱ(k) = R(k) R(-k)`. -/
def changeRho (A B : Multiset ℂ) (k : ℂ) : ℂ := changeR A B k * changeR A B (-k)

/-- `∑_{b ∈ B} b^n - ∑_{a ∈ A} a^n`. -/
def powerDiff (A B : Multiset ℂ) (n : ℕ) : ℂ := (B.map (· ^ n)).sum - (A.map (· ^ n)).sum

/-- Conditions (1.21) and (1.22): `m + #A - #B ∈ {0,1}` with `m = ord₀ w_V`, `∑ a² = ∑ b²`, and
`ϱ(x) |w_V(x)|² ≥ 4x²` for `x > 0`. For symmetric multisets `ϱ` is real on `ℝ`. -/
def ChangeCondition (V : ℝ → ℝ) (A B : Multiset ℂ) : Prop :=
  ((ordZero V : ℤ) + A.card - B.card = 0 ∨ (ordZero V : ℤ) + A.card - B.card = 1) ∧
    powerDiff A B 2 = 0 ∧
    ∀ x : ℝ, 0 < x → 4 * x ^ 2 ≤ (changeRho A B x).re * ‖jostFunction V x‖ ^ 2

/-! ### Eigenvalues -/

/-- The multiset `S ⊔ {iκ : κ ∈ K}`. -/
def addEigen (S : ℂ → ℕ) (K : Finset ℝ) (z : ℂ) : ℕ :=
  S z + if z.re = 0 ∧ z.im ∈ K then 1 else 0

/-- Between any two neighbouring points `κ' < κ` of `K` there is `y` with the property `P`. -/
def Interlaced (K : Finset ℝ) (P : ℝ → Prop) : Prop :=
  ∀ κ' ∈ K, ∀ κ ∈ K, κ' < κ → (∀ t ∈ K, ¬ (κ' < t ∧ t < κ)) → ∃ y : ℝ, κ' < y ∧ y < κ ∧ P y

/-- Condition (10.1): `y ↦ 𝒰(iy) + 4y²` has a root between neighbouring points of `K`. -/
def GapCondition (S : ℂ → ℕ) (K : Finset ℝ) (q m : ℕ) (Q : Polynomial ℝ) : Prop :=
  Interlaced K fun y => calU (addEigen S K) q m Q (y * I) + 4 * (y : ℂ) ^ 2 = 0

/-- Condition (A.1): the points of `(Res(V) ∖ A) ⊔ B` in the open upper half-plane are simple points
`iκ`, and `y ↦ ϱ(iy) 𝒰(iy) + 4y²`, `𝒰(k) = w_V(k) w_V(-k)`, has a root between neighbouring ones. The
poles of `ϱ` are cancelled by the zeros of `𝒰`; the value at such a point is the limit. -/
def ChangeGap (V : ℝ → ℝ) (A B : Multiset ℂ) : Prop :=
  ∃ K : Finset ℝ, (∀ κ ∈ K, 0 < κ) ∧
    (∀ z : ℂ, 0 < z.im →
      res V z + B.count z = A.count z + if z.re = 0 ∧ z.im ∈ K then 1 else 0) ∧
    Interlaced K fun y => Tendsto (fun t : ℝ => changeRho A B (t * I) *
      (jostFunction V (t * I) * jostFunction V (-(t * I))) + 4 * (t : ℂ) ^ 2) (𝓝[≠] y) (𝓝 0)

end RapidDecay
