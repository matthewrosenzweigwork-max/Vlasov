module
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.Analysis.Normed.Lp.PiLp
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.MeasureTheory.Function.LpSeminorm.Defs
public import Mathlib.Topology.EMetricSpace.Lipschitz
public import Mathlib.Topology.Order.ProjIcc
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.TotalVariation.Defs
public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import Mathlib.Topology.ContinuousMap.Bounded.Basic
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.Analysis.Calculus.Deriv.Basic
/-! Statement surface reconstructed from the independently reviewed frozen declarations of the released kinetic Riesz development. Deliberate proof holes occur only at the explicitly compared theorem declarations. Definitions are taken verbatim from the release; Solution imports the unchanged proved declarations. -/
section
set_option autoImplicit false
public section
namespace KineticRiesz.Exponents
/-- `α = d/2 + e` (l.1137, after the increase of the exponent; `α = 1 + s`). -/
@[expose] noncomputable def alpha (d : ℕ) (e : ℝ) : ℝ := (d : ℝ) / 2 + e
/-- `x_* = 1/2 - e` (l.1139). -/
@[expose] noncomputable def xStar (e : ℝ) : ℝ := 1 / 2 - e
/-- `ρ = d - α` (l.1139). -/
@[expose] noncomputable def rho (d : ℕ) (e : ℝ) : ℝ := (d : ℝ) - alpha d e
/-- `η = ρ/d` (l.1140). Only used with `d ≥ 2`. -/
@[expose] noncomputable def eta (d : ℕ) (e : ℝ) : ℝ := rho d e / (d : ℝ)
/-- `θ = α/d` (l.1140). Only used with `d ≥ 2`. -/
@[expose] noncomputable def theta (d : ℕ) (e : ℝ) : ℝ := alpha d e / (d : ℝ)
/-- `β = 1 + 2e` (eq:floor, l.1231-1234; `β` at l.1233). -/
@[expose] noncomputable def beta (e : ℝ) : ℝ := 1 + 2 * e
/-- `c_b = (3β/2 + α - 1)⁻¹` (l.8431). -/
@[expose] noncomputable def cb (d : ℕ) (e : ℝ) : ℝ := (3 / 2 * beta e + alpha d e - 1)⁻¹
/-- `z(c) = min{βc, (2/3)(1-(α-1)c)}` (l.8430-8431), the exponent of `b⁻¹` at `κ = 0`. -/
@[expose] noncomputable def zExp (d : ℕ) (e c : ℝ) : ℝ :=
  min (beta e * c) (2 / 3 * (1 - (alpha d e - 1) * c))
/-- eq:bpowers (l.8438). -/
@[expose] noncomputable def bPowers (d : ℕ) (e a c : ℝ) : Fin 2 → ℝ :=
  ![-1 / 2 + zExp d e c - (xStar e + a / 2) * c,
    3 * theta d e - 2 + (theta d e - 1 - a * theta d e) * c
      + (2 - 5 * theta d e / 2) * zExp d e c]
/-- eq:basepowers (l.8453); the case split `d = 3` / `d ≠ 3` is the source's. -/
@[expose] noncomputable def basePower (d : ℕ) (e a c : ℝ) : ℝ :=
  if d = 3 then 2 * theta d e - 3 / 2 + c * (1 - xStar e - 3 * a / 2)
  else 3 * theta d e - 2 + c * (theta d e - (1 + theta d e) * a)
/-- `u, v, w` (l.8508). -/
@[expose] noncomputable def uExp (d : ℕ) (e c : ℝ) : ℝ := 1 - rho d e * c
@[expose] noncomputable def vExp (d : ℕ) (e a c : ℝ) : ℝ := (rho d e - 1 + 2 * a) * c
@[expose] noncomputable def wExp (d : ℕ) (e a q c : ℝ) : ℝ := 1 / 2 - vExp d e a c + e * q
/-- eq:commonpowers (l.8514-8517). -/
@[expose] noncomputable def commonPowers (d : ℕ) (e a etaStar q m0 c : ℝ) : Fin 7 → ℝ :=
  ![-q, q - m0, -1 - q + alpha d e * m0, alpha d e * q - 1,
    -((d : ℝ) - 1) + (((d : ℝ) - 1) * alpha d e - rho d e) * m0 - ((d : ℝ) - 2) * q,
    1 - vExp d e a c - rho d e * m0, 1 - etaStar - vExp d e a c - 2 * q]
/-- eq:midpowers (l.8539-8542). -/
@[expose] noncomputable def midPowers (d : ℕ) (e a q c : ℝ) : Fin 4 → ℝ :=
  ![a * c - q, 2 * theta d e - 1 - (rho d e + a) * c, 1 / 2 - (rho d e + 2 * a) * c,
    theta d e - (rho d e + a) * c + 2 * eta d e * ((1 - a) * c - 1 / 2 - (1 - e) * q)]
/-- eq:gradpowers (l.8554-8557). -/
@[expose] noncomputable def gradPowers (d : ℕ) (e a q m0 c : ℝ) : Fin 6 → ℝ :=
  ![wExp d e a q c - 1 + ((d : ℝ) - 1 + a) * c / 2, wExp d e a q c - 1 / 2,
    wExp d e a q c + ((1 - a) * c - 1 - q) / 2,
    wExp d e a q c - 1 / 2 - 3 * q / 2 + (1 - xStar e) * m0,
    wExp d e a q c - c - e * q, wExp d e a q c - 1 / 2 - (1 - e) * q]
/-- eq:clippowers (l.8560-8561). -/
@[expose] noncomputable def clipPowers (d : ℕ) (e a q c : ℝ) : Fin 3 → ℝ :=
  ![uExp d e c + wExp d e a q c - 1 / 2 - (2 - e) * q, uExp d e c - 2 * q,
    uExp d e c - vExp d e a c - q]
/-- eq:finepowers (l.8564-8565). -/
@[expose] noncomputable def finePowers (d : ℕ) (e a c : ℝ) : Fin 5 → ℝ :=
  ![theta d e - (rho d e + a) * c, 1 - (rho d e + 2 * a) * c, 1 / 2 - rho d e * c,
    1 - (2 * rho d e - 1 + 2 * a) * c, 1 - (rho d e + 3 * beta e / 2) * c]
/-- Affine interpolation of eq:params (l.1834-1835) between `(c₀, y₀)` and `(c₁, y₁)`. -/
@[expose] noncomputable def interp (c₀ c₁ y₀ y₁ c : ℝ) : ℝ :=
  y₀ + (c - c₀) / (c₁ - c₀) * (y₁ - y₀)
/-- The `d = 2` list for the two-body flow and the projections (l.8465-8467). -/
@[expose] noncomputable def twoBodyPowersD2 (e a c₀ c : ℝ) : Fin 5 → ℝ :=
  ![0.46 * (alpha 2 e + 1) - 2 * a - 1 / c₀, 0.46 * alpha 2 e - a - (alpha 2 e - 1),
    (1 - rho 2 e) - 0.46 * rho 2 e, 0.46 * alpha 2 e - rho 2 e - a,
    -1 / 2 + (0.46 * alpha 2 e - rho 2 e - a) * c + max ((1 - a) * c) (zExp 2 e c)]
/-- Literal form of eq:range (l.241-246); `s ≥ 0` (l.240) and `d ≥ 2` (l.234) are separate premises
of thm:main. -/
@[expose] def EqRange (d : ℕ) (s : ℝ) : Prop :=
  (d = 2 ∧ s < 5 - Real.sqrt 22) ∨ (d = 3 ∧ s ≤ 0.902) ∨ (d = 4 ∧ s ≤ 1.455) ∨
    (5 ≤ d ∧ s < ((d : ℝ) - 1) / 2)
/-- eq:table (l.1186-1195), literal, as a relation. Free inputs: `e₂` (the `e` of the `d = 2` row,
l.1196), `xs` (the `x_*` of the `d ≥ 5` rows, l.1197), `ε` (l.1198). Output `(e, a, c₀, c₁, c₂)`.
Dimensions `d < 2` have no row (the relation is `False`). Definitionally equal to lane C v2
`KineticRiesz.LaneC.Sec2.IsTableRow`. -/
@[expose] def IsTableRow (d : ℕ) (e₂ xs ε : ℝ) (e a c₀ c₁ c₂ : ℝ) : Prop :=
  (d = 2 ∧ e = e₂ ∧ a = 2 * xStar e₂ - ε ∧ c₀ = 1 / rho d e₂ + ε ∧ c₁ = c₀ ∧ c₂ = c₀) ∨
  (d = 3 ∧ e = 0.402 ∧ a = 0.19598 ∧ c₀ = 0.38 ∧ c₁ = 0.703 ∧ c₂ = 0.915) ∨
  (d = 4 ∧ e = 0.455 ∧ a = 0.08998 ∧ c₀ = 0.338 ∧ c₁ = 0.58 ∧ c₂ = 0.65) ∨
  (d = 5 ∧ e = 1 / 2 - xs ∧ a = xs ∧ c₀ = 1 / 3 ∧ c₁ = 1 / 2 ∧ c₂ = 1 / 2) ∨
  (6 ≤ d ∧ e = 1 / 2 - xs ∧ a = xs ∧ c₀ = 1 / rho d (1 / 2 - xs) + ε ∧ c₁ = c₀ ∧ c₂ = c₀)
/-- eq:params (l.1837-1844), literal: `(q, m₀)` at scale exponent `c` in the second range (affine
interpolation between the `c = c₀` and `c = c₁` columns), and `m₀` in the third range.
Definitionally equal to lane C v2 `KineticRiesz.LaneC.Sec2.IsParamsRow`. -/
@[expose] def IsParamsRow (d : ℕ) (xs c₀ c₁ c : ℝ) (q m₀ : ℝ) : Prop :=
  (c₀ ≤ c ∧ c ≤ c₁ ∧
    ((d = 3 ∧ q = interp c₀ c₁ 0.441 0.178 c ∧ m₀ = interp c₀ c₁ 0.742 0.598 c) ∨
     (d = 4 ∧ q = interp c₀ c₁ 0.24 0.05265 c ∧ m₀ = interp c₀ c₁ 0.489 0.3754 c) ∨
     (d = 5 ∧ q = interp c₀ c₁ (1 / 4 + xs / 3) (0.6 * xs) c ∧
        m₀ = interp c₀ c₁ (1 / 3) (1 / 4) c))) ∨
  (c₁ < c ∧ ((d = 3 ∧ m₀ = 0.598) ∨ (d = 4 ∧ m₀ = 0.3754)))
/-- `λ = N⁻¹ r^{1-α-κ}` (eq:floor, l.1232). -/
@[expose] noncomputable def lam (d : ℕ) (e κ : ℝ) (N r : ℝ) : ℝ := N⁻¹ * r ^ (1 - alpha d e - κ)
/-- `b = max{r^β, λ^{2/3}}` (eq:floor, l.1233). -/
@[expose] noncomputable def bb (d : ℕ) (e κ : ℝ) (N r : ℝ) : ℝ :=
  max (r ^ beta e) (lam d e κ N r ^ (2 / 3 : ℝ))
/-- `𝒜 = N r^ρ` (eq:floor, l.1232). -/
@[expose] noncomputable def Acal (d : ℕ) (e : ℝ) (N r : ℝ) : ℝ := N * r ^ rho d e
/-- `z_κ(c) = min{βc, (2/3)(1-(α-1+κ)c)}`: `b⁻¹ ≤ N^{z_κ(c)}` with `λ` of l.1232. At `κ = 0` this is
`zExp` (theorem `zExpK_zero`). -/
@[expose] noncomputable def zExpK (d : ℕ) (e κ c : ℝ) : ℝ :=
  min (beta e * c) (2 / 3 * (1 - (alpha d e - 1 + κ) * c))
theorem zExpK_zero (d : ℕ) (e c : ℝ) : zExpK d e 0 c = zExp d e c := by
  simp [zExpK, zExp]
end KineticRiesz.Exponents
end
end
section
set_option autoImplicit false
public section
namespace KineticRiesz
open MeasureTheory
/-- `eq:range` (L241-246), lane D's literal form. `d ≥ 2` (L234) and `s ≥ 0` (L240) are separate
premises at every use; for `d < 2` this predicate is `False`. -/
@[expose] def EqRange (d : ℕ) (s : ℝ) : Prop :=
  (d = 2 ∧ s < 5 - Real.sqrt 22) ∨ (d = 3 ∧ s ≤ 0.902) ∨ (d = 4 ∧ s ≤ 1.455) ∨
    (5 ≤ d ∧ s < ((d : ℝ) - 1) / 2)
end KineticRiesz
end
end
section
set_option autoImplicit false
public section
namespace KineticRiesz
open MeasureTheory
/-- Position space `ℝ^d` (R-1). -/
abbrev Pos (d : ℕ) := EuclideanSpace ℝ (Fin d)
end KineticRiesz
end
end
section
set_option autoImplicit false
public section
namespace KineticRiesz
open MeasureTheory
/-- Phase space `𝔻 = ℝ^d × ℝ^d`, `z = (x, v)` (L119). Product (max) norm, R-2 / W-2. -/
abbrev Phase (d : ℕ) := Pos d × Pos d
end KineticRiesz
end
end
section
set_option autoImplicit false
public section
namespace KineticRiesz
open MeasureTheory Set
open scoped ENNReal NNReal
/-- `eq:weight` (L183-188): positive `C²` weight, `|∇w| + |∇²w| ≤ C w`, `∫ (1+|v|²) w < ∞`. -/
@[expose] def IsAdmissibleWeight {d : ℕ} (w : Phase d → ℝ) : Prop :=
  (∀ z, 0 < w z) ∧ ContDiff ℝ 2 w ∧
  (∃ C : ℝ, ∀ z, ‖fderiv ℝ w z‖ + ‖iteratedFDeriv ℝ 2 w z‖ ≤ C * w z) ∧
  Integrable (fun z : Phase d => (1 + ‖z.2‖ ^ 2) * w z)
end KineticRiesz
end
end
section
set_option autoImplicit false
public section
namespace KineticRiesz
open MeasureTheory
/-- Probability density on phase space. -/
@[expose] def IsProbDensity {d : ℕ} (f₀ : Phase d → ℝ) : Prop :=
  (∀ z, 0 ≤ f₀ z) ∧ Integrable f₀ ∧ ∫ z, f₀ z = 1
end KineticRiesz
end
end
section
set_option autoImplicit false
public section
namespace KineticRiesz
open MeasureTheory Set
open scoped ENNReal NNReal
/-- `eq:length` (L211-218): `f₀` is a `C^{1,1}_loc` probability density (L210-211, R-E6), second
derivatives a.e. -/
@[expose] def IsLengthAdmissible {d : ℕ} (w f₀ : Phase d → ℝ) : Prop :=
  IsProbDensity f₀ ∧ ContDiff ℝ 1 f₀ ∧ LocallyLipschitz (fderiv ℝ f₀) ∧
  ∃ a₀ : Phase d → ℝ, ∃ C : ℝ, (∃ L : ℝ≥0, LipschitzWith L a₀) ∧
    (∀ z, a₀ z ∈ Icc (0 : ℝ) 1) ∧ (∀ z, 0 < a₀ z ↔ 0 < f₀ z) ∧
    (∀ z, 0 < f₀ z → f₀ z ≤ C * w z * a₀ z ^ 2) ∧
    (∀ᵐ z, 0 < f₀ z →
      a₀ z * ‖fderiv ℝ f₀ z‖ + a₀ z ^ 2 * ‖fderiv ℝ (fderiv ℝ f₀) z‖ ≤ C * f₀ z) ∧
    IntegrableOn (fun z => f₀ z * a₀ z ^ (-(5 / 2 : ℝ))) {z | 0 < f₀ z}
end KineticRiesz
end
end
section
set_option autoImplicit false
public section
namespace KineticRiesz
open MeasureTheory Set
open scoped ENNReal NNReal
/-- `eq:vlasov` (L162-164): `F(x) = ∫_𝔻 K(x - y) f(y, w) dy dw`. -/
@[expose] noncomputable def vlasovForce {d : ℕ} (K : Pos d → Pos d) (f : Phase d → ℝ)
    (x : Pos d) : Pos d :=
  ∫ p, f p • K (x - p.1)
end KineticRiesz
end
end
section
set_option autoImplicit false
public section
namespace KineticRiesz
open MeasureTheory Set
open scoped ENNReal NNReal
/-- Two-time flow `Z_{u,t}` (`u, t ∈ [0,T]`, phase at time `u` of the characteristic through `z` at
time `t`) of the field `(v, K * ρ_{f_r}(x))`, for a solution `f` given on `[0,T]` (L902, L1277). -/
@[expose] def IsVlasovTwoTimeFlowOn {d : ℕ} (K : Pos d → Pos d) (T : ℝ≥0)
    (f : Icc (0 : ℝ) T → Phase d → ℝ) (Z : Icc (0 : ℝ) T → Icc (0 : ℝ) T → Phase d → Phase d) :
    Prop :=
  ∀ t : Icc (0 : ℝ) T, ∀ z : Phase d, Z t t z = z ∧
    ∀ u : Icc (0 : ℝ) T, HasDerivWithinAt (fun r : ℝ => Z (projIcc 0 (T : ℝ) T.2 r) t z)
      ((Z u t z).2, vlasovForce K (f u) (Z u t z).1) (Icc 0 (T : ℝ)) u
end KineticRiesz
end
end
section
set_option autoImplicit false
public section
namespace KineticRiesz
open MeasureTheory Set
open scoped ENNReal NNReal
/-- Sheared weight `w_t(x, v) = w(x - t v, v)` (L228). -/
@[expose] def shearWeight {d : ℕ} (w : Phase d → ℝ) (t : ℝ) (z : Phase d) : ℝ :=
  w (z.1 - t • z.2, z.2)
end KineticRiesz
end
end
section
set_option autoImplicit false
public section
namespace KineticRiesz
open MeasureTheory Set
open scoped ENNReal NNReal
/-- The `T_*` class (L228-232) on `[0,T]`: characteristic solution of eq:vlasov with
`(f_t, ∇f_t, ∇²f_t)` bounded by a constant times `w_t`. -/
structure IsWeightedCharSol {d : ℕ} (K : Pos d → Pos d) (w f₀ : Phase d → ℝ) (T : ℝ)
    (f : ℝ → Phase d → ℝ) (Φ : ℝ → Phase d → Phase d) : Prop where
  force_integrable : ∀ t ∈ Icc 0 T, ∀ x, Integrable (fun p : Phase d => f t p • K (x - p.1))
  flow_zero : ∀ z, Φ 0 z = z
  flow_continuous : ∀ t ∈ Icc 0 T, Continuous (Φ t)
  flow_ode : ∀ z, ∀ t ∈ Icc 0 T, HasDerivWithinAt (fun u => Φ u z)
    ((Φ t z).2, vlasovForce K (f t) (Φ t z).1) (Icc 0 T) t
  nonneg : ∀ t ∈ Icc 0 T, ∀ z, 0 ≤ f t z
  pushforward : ∀ t ∈ Icc 0 T,
    (volume.withDensity (fun z => ENNReal.ofReal (f₀ z))).map (Φ t) =
      volume.withDensity (fun z => ENNReal.ofReal (f t z))
  regular : ∀ t ∈ Icc 0 T, ContDiff ℝ 1 (f t) ∧ LocallyLipschitz (fderiv ℝ (f t))
  weighted : ∃ C : ℝ, ∀ t ∈ Icc 0 T,
    (∀ z, f t z ≤ C * shearWeight w t z) ∧
    (∀ z, ‖fderiv ℝ (f t) z‖ ≤ C * shearWeight w t z) ∧
    (∀ᵐ z, ‖fderiv ℝ (fderiv ℝ (f t)) z‖ ≤ C * shearWeight w t z)
end KineticRiesz
end
end
section
set_option autoImplicit false
public section
namespace KineticRiesz
open MeasureTheory
/-- `eq:K` (L236-239): for `j = 0,1,2`, `|∇^j K(y)| ≤ C_K |y|^{-1-s-j}` for `0 < |y| ≤ 1`, and
`sup_{|y| ≥ 1} |∇^j K(y)| ≤ C_K`. The regularity `K ∈ C²(ℝ^d∖{0})` is a separate premise. -/
@[expose] def KernelBounds {d : ℕ} (s CK : ℝ) (K : Pos d → Pos d) : Prop :=
  ∀ j : ℕ, j ≤ 2 →
    (∀ y : Pos d, 0 < ‖y‖ → ‖y‖ ≤ 1 →
      ‖iteratedFDeriv ℝ j K y‖ ≤ CK * ‖y‖ ^ (-(1 + s + j))) ∧
    (∀ y : Pos d, 1 ≤ ‖y‖ → ‖iteratedFDeriv ℝ j K y‖ ≤ CK)
end KineticRiesz
end
end
section
set_option autoImplicit false
public section
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal ContDiff
namespace KineticRiesz.LaneC.Sec2
open KineticRiesz KineticRiesz.Exponents
variable {d : ℕ}
/-- `K^{[R]}(y) = K(y)(1 - χ(y/R))` in dimension two, `0` in other dimensions (eq:partner,
l.1278-1283). -/
@[expose] noncomputable def KR (K : Pos d → Pos d) (χ : Pos d → ℝ) (R : ℝ) (y : Pos d) : Pos d :=
  if d = 2 then (1 - χ (R⁻¹ • y)) • K y else 0
end KineticRiesz.LaneC.Sec2
end
end
section
set_option autoImplicit false
public section
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal ContDiff
namespace KineticRiesz.LaneC.Sec2
open KineticRiesz KineticRiesz.Exponents
variable {d : ℕ}
/-- The pair of characteristics on `[u₀,t]` with prescribed endpoint at `t` (l.1278-1285):
accelerations `F_u(x_i) + K^{[R]}(x_i - x_j)/(N-1)`, `{i,j} = {1,2}`. For `d ≥ 3`, `K^{[R]} = 0` and
these are the Vlasov characteristics `Z_{u,t}(z_i)`. -/
@[expose] def IsPairPath (K : Pos d → Pos d) (χ : Pos d → ℝ) (f : ℝ → Phase d → ℝ) (N : ℕ)
    (R u₀ t : ℝ) (P : Phase d × Phase d → ℝ → Phase d × Phase d) : Prop :=
  ∀ zz : Phase d × Phase d, P zz t = zz ∧ ∀ u ∈ Icc u₀ t,
    HasDerivWithinAt (P zz)
      (((P zz u).1.2, vlasovForce K (f u) (P zz u).1.1 +
          ((N : ℝ) - 1)⁻¹ • KR K χ R ((P zz u).1.1 - (P zz u).2.1)),
       ((P zz u).2.2, vlasovForce K (f u) (P zz u).2.1 +
          ((N : ℝ) - 1)⁻¹ • KR K χ R ((P zz u).2.1 - (P zz u).1.1)))
      (Icc u₀ t) u
end KineticRiesz.LaneC.Sec2
end
end
section
set_option autoImplicit false
public section
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal ContDiff
namespace KineticRiesz.LaneC.Sec2
open KineticRiesz KineticRiesz.Exponents
variable {d : ℕ}
/-- `χ` (l.1171-1172): smooth radial nonincreasing cutoff, one in the unit ball, zero outside the
ball of radius two. -/
@[expose] def IsRadialCutoff (χ : Pos d → ℝ) : Prop :=
  ContDiff ℝ ∞ χ ∧ (∀ x y : Pos d, ‖x‖ = ‖y‖ → χ x = χ y) ∧
    (∀ x y : Pos d, ‖x‖ ≤ ‖y‖ → χ y ≤ χ x) ∧ (∀ x : Pos d, ‖x‖ < 1 → χ x = 1) ∧
    (∀ x : Pos d, 2 < ‖x‖ → χ x = 0)
end KineticRiesz.LaneC.Sec2
end
end
section
set_option autoImplicit false
public section
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal ContDiff
namespace KineticRiesz.LaneC.Sec2
open KineticRiesz KineticRiesz.Exponents
variable {d : ℕ}
/-- `ψ` (l.917-918): smooth nondecreasing on `[0,∞)`, zero on `[0,1]`, one on `[2,∞)`. -/
@[expose] def IsScoreCutoff (ψ : ℝ → ℝ) : Prop :=
  ContDiffOn ℝ ∞ ψ (Ici 0) ∧ MonotoneOn ψ (Ici 0) ∧ (∀ x ∈ Icc (0 : ℝ) 1, ψ x = 0) ∧
    (∀ x : ℝ, 2 ≤ x → ψ x = 1)
end KineticRiesz.LaneC.Sec2
end
end
section
set_option autoImplicit false
public section
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal ContDiff
namespace KineticRiesz.LaneC.Sec2
open KineticRiesz KineticRiesz.Exponents
variable {d : ℕ}
/-- `K_r = K (χ(·/r) - χ(2·/r))`, extended by zero at zero (l.1172-1174). -/
@[expose] noncomputable def Kr (K : Pos d → Pos d) (χ : Pos d → ℝ) (r : ℝ) (y : Pos d) : Pos d :=
  if y = 0 then 0 else (χ (r⁻¹ • y) - χ ((2 / r) • y)) • K y
end KineticRiesz.LaneC.Sec2
end
end
section
set_option autoImplicit false
public section
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal ContDiff
namespace KineticRiesz.LaneC.Sec2
open KineticRiesz KineticRiesz.Exponents
variable {d : ℕ}
/-- `a_u = a₀ ∘ Z_{0,u}` (l.903), for `u` read in `[0,T]` through `projIcc`. -/
@[expose] noncomputable def aAt (a₀ : Phase d → ℝ) {T : ℝ≥0}
    (Z : Icc (0 : ℝ) T → Icc (0 : ℝ) T → Phase d → Phase d) (u : ℝ) (z : Phase d) : ℝ :=
  a₀ (Z ⟨0, left_mem_Icc.2 T.2⟩ (projIcc 0 (T : ℝ) T.2 u) z)
end KineticRiesz.LaneC.Sec2
end
end
section
set_option autoImplicit false
public section
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal ContDiff
namespace KineticRiesz.LaneC.Sec2
open KineticRiesz KineticRiesz.Exponents
variable {d : ℕ}
open Classical in
/-- Phase-space measure `f_t dz`. -/
@[expose] noncomputable def densAt (f : ℝ → Phase d → ℝ) (t : ℝ) : Measure (Phase d) :=
  volume.withDensity fun z => ENNReal.ofReal (f t z)
end KineticRiesz.LaneC.Sec2
end
end
section
set_option autoImplicit false
public section
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal ContDiff
namespace KineticRiesz.LaneC.Sec2
open KineticRiesz KineticRiesz.Exponents
variable {d : ℕ}
open Classical in
/-- First range indicator `c ≤ c₀`, i.e. `N^{-c₀} ≤ r` (C-2: stated through `r`, `N ≥ 2`). -/
@[expose] noncomputable def inRange1 (N : ℕ) (c₀ r : ℝ) : Bool := decide ((N : ℝ) ^ (-c₀) ≤ r)
end KineticRiesz.LaneC.Sec2
end
end
section
set_option autoImplicit false
public section
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal ContDiff
namespace KineticRiesz.LaneC.Sec2
open KineticRiesz KineticRiesz.Exponents
variable {d : ℕ}
/-- Velocity score `ℓ = ∇_v g / g` on `{g > 0}`, zero elsewhere (l.908-910). -/
@[expose] noncomputable def velScore (g : Phase d → ℝ) (z : Phase d) : Pos d :=
  if 0 < g z then (g z)⁻¹ • gradient (fun v : Pos d => g (z.1, v)) z.2 else 0
end KineticRiesz.LaneC.Sec2
end
end
section
set_option autoImplicit false
public section
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal ContDiff
namespace KineticRiesz.LaneC.Sec2
open KineticRiesz KineticRiesz.Exponents
variable {d : ℕ}
/-- `G_u` (eq:G, l.1288-1291): with the velocity cutoff if `cutoff` (first range), without it
otherwise (second range). `ℓ_u[b] = ℓ_u ψ(a_u/b)` and `σ_u[b] = (a_u + b)⁻¹` (eq:regscore). -/
@[expose] noncomputable def pairG (K : Pos d → Pos d) (χ : Pos d → ℝ) (ψ : ℝ → ℝ) (r b lam : ℝ)
    (cutoff : Bool) (g a : Phase d → ℝ) (z₁ z₂ : Phase d) : ℝ :=
  inner ℝ (Kr K χ r (z₁.1 - z₂.1)) (ψ (a z₁ / b) • velScore g z₁) *
    (if cutoff then 1 - χ ((lam * (a z₁ + b)⁻¹)⁻¹ • (z₁.2 - z₂.2)) else 1)
end KineticRiesz.LaneC.Sec2
end
end
section
set_option autoImplicit false
public section
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal ContDiff
namespace KineticRiesz.LaneC.Sec2
open KineticRiesz KineticRiesz.Exponents
variable {d : ℕ}
/-- `A_t` (eq:BA, l.1295). -/
@[expose] noncomputable def pairA (K : Pos d → Pos d) (χ : Pos d → ℝ) (ψ : ℝ → ℝ)
    (f a : ℝ → Phase d → ℝ) (r b lam h u₀ t : ℝ) (cutoff : Bool)
    (P : Phase d × Phase d → ℝ → Phase d × Phase d) (zz : Phase d × Phase d) : ℝ :=
  h⁻¹ * ∫ u in u₀..t, pairG K χ ψ r b lam cutoff (f u) (a u) (P zz u).1 (P zz u).2
end KineticRiesz.LaneC.Sec2
end
end
section
set_option autoImplicit false
public section
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal ContDiff
namespace KineticRiesz.LaneC.Sec2
open KineticRiesz KineticRiesz.Exponents
variable {d : ℕ}
/-- `B_t` (eq:BA, l.1293-1296). -/
@[expose] noncomputable def pairB (K : Pos d → Pos d) (χ : Pos d → ℝ) (ψ : ℝ → ℝ)
    (f a : ℝ → Phase d → ℝ) (r b lam h u₀ t : ℝ) (cutoff : Bool)
    (P : Phase d × Phase d → ℝ → Phase d × Phase d) (zz : Phase d × Phase d) : ℝ :=
  ∫ u in u₀..t, (1 - (t - u) / h) * pairG K χ ψ r b lam cutoff (f u) (a u) (P zz u).1 (P zz u).2
end KineticRiesz.LaneC.Sec2
end
end
section
set_option autoImplicit false
public section
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal ContDiff
namespace KineticRiesz.LaneC.Sec2
open KineticRiesz KineticRiesz.Exponents
variable {d : ℕ}
/-- Endpoint velocities replaced by `vv` (positions kept). -/
@[expose] def withVel (zz : Phase d × Phase d) (vv : Pos d × Pos d) : Phase d × Phase d :=
  ((zz.1.1, vv.1), (zz.2.1, vv.2))
end KineticRiesz.LaneC.Sec2
end
end
section
set_option autoImplicit false
public section
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal ContDiff
namespace KineticRiesz.LaneC.Sec2
open KineticRiesz KineticRiesz.Exponents
variable {d : ℕ}
/-- "only differentiating the score" (l.1317-1318, second range, no cutoff): the endpoint-velocity
derivative applied to the factor `ℓ_u[b](z₁(u))` alone; the force factor is frozen at `zz`. -/
@[expose] noncomputable def pairBScoreDeriv (K : Pos d → Pos d) (χ : Pos d → ℝ) (ψ : ℝ → ℝ)
    (f a : ℝ → Phase d → ℝ) (r b h u₀ t : ℝ)
    (P : Phase d × Phase d → ℝ → Phase d × Phase d) (zz : Phase d × Phase d) :
    Pos d × Pos d →L[ℝ] ℝ :=
  fderiv ℝ (fun vv => ∫ u in u₀..t, (1 - (t - u) / h) *
      inner ℝ (Kr K χ r ((P zz u).1.1 - (P zz u).2.1))
        (ψ (a u (P (withVel zz vv) u).1 / b) • velScore (f u) (P (withVel zz vv) u).1))
    (zz.1.2, zz.2.2)
end KineticRiesz.LaneC.Sec2
end
end
section
set_option autoImplicit false
public section
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal ContDiff
namespace KineticRiesz.LaneC.Sec2
open KineticRiesz KineticRiesz.Exponents
variable {d : ℕ}
/-- `∇_{v₁,v₂} B_t` at `zz` (l.1314). -/
@[expose] noncomputable def pairBVelDeriv (K : Pos d → Pos d) (χ : Pos d → ℝ) (ψ : ℝ → ℝ)
    (f a : ℝ → Phase d → ℝ) (r b lam h u₀ t : ℝ) (cutoff : Bool)
    (P : Phase d × Phase d → ℝ → Phase d × Phase d) (zz : Phase d × Phase d) :
    Pos d × Pos d →L[ℝ] ℝ :=
  fderiv ℝ (fun vv => pairB K χ ψ f a r b lam h u₀ t cutoff P (withVel zz vv)) (zz.1.2, zz.2.2)
end KineticRiesz.LaneC.Sec2
end
end
section
set_option autoImplicit false
public section
namespace KineticRiesz
open MeasureTheory Set
open scoped ENNReal NNReal
/-- `T_*` (L228-232): sup of the horizons `T` carrying a class solution on `[0,T]`.
The supremum ranges over solutions `IsWeightedCharSol` with these initial data. -/
@[expose] noncomputable def vlasovTStar {d : ℕ} (K : Pos d → Pos d) (w f₀ : Phase d → ℝ) :
    ℝ≥0∞ :=
  ⨆ (T : ℝ≥0) (_ : ∃ f Φ, IsWeightedCharSol K w f₀ T f Φ), (T : ℝ≥0∞)
end KineticRiesz
end
end
section
set_option autoImplicit false
public section
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal ContDiff
namespace KineticRiesz.LaneC.Sec2
open KineticRiesz KineticRiesz.Exponents
variable {d : ℕ}
open Classical in
/-- lem:pair (l.1308-1321). Standing hypotheses: those of thm:main (l.233-252) with the witness
`a₀` of eq:length; `f, Φ` any class solution on `[0,T]` and `Z` its two-time flow (A's
`vlasovTwoTimeFlowOn_existsUnique_of_class`). Parameter order of choice: eq:table (l.1196-1198),
`κ` (l.1234), `h₀` and `r₀` (l.1200-1201), large `N` (C-1). -/
theorem lem_pair (hd : 2 ≤ d) (K : Pos d → Pos d) (s : ℝ) (hs0 : 0 ≤ s)
    (hKreg : ContDiffOn ℝ 2 K {0}ᶜ) (CK : ℝ) (hK : KernelBounds s CK K) (hrange : EqRange d s)
    (w f₀ : Phase d → ℝ) (hw : IsAdmissibleWeight w) (hf₀ : IsLengthAdmissible w f₀)
    (a₀ : Phase d → ℝ) (Ca : ℝ)
    (ha₀ : (∃ L : ℝ≥0, LipschitzWith L a₀) ∧ (∀ z, a₀ z ∈ Icc (0 : ℝ) 1) ∧
      (∀ z, 0 < a₀ z ↔ 0 < f₀ z) ∧ (∀ z, 0 < f₀ z → f₀ z ≤ Ca * w z * a₀ z ^ 2) ∧
      (∀ᵐ z, 0 < f₀ z →
        a₀ z * ‖fderiv ℝ f₀ z‖ + a₀ z ^ 2 * ‖fderiv ℝ (fderiv ℝ f₀) z‖ ≤ Ca * f₀ z) ∧
      IntegrableOn (fun z => f₀ z * a₀ z ^ (-(5 / 2 : ℝ))) {z | 0 < f₀ z})
    (T : ℝ≥0) (hT0 : 0 < (T : ℝ)) (hT : ENNReal.ofReal T < vlasovTStar K w f₀)
    (χ : Pos d → ℝ) (hχ : IsRadialCutoff χ) (ψ : ℝ → ℝ) (hψ : IsScoreCutoff ψ)
    (f : ℝ → Phase d → ℝ) (Φ : ℝ → Phase d → Phase d) (hf : IsWeightedCharSol K w f₀ T f Φ)
    (Z : Icc (0 : ℝ) T → Icc (0 : ℝ) T → Phase d → Phase d)
    (hZ : IsVlasovTwoTimeFlowOn K T (fun t : Icc (0 : ℝ) T => f t) Z) :
    ∃ θ₁ > 0, ∀ e₂ xs : ℝ,
      (d = 2 → s ≤ e₂ ∧ 5 - Real.sqrt 22 - θ₁ < e₂ ∧ e₂ < 5 - Real.sqrt 22) →
      (5 ≤ d → 0 < xs ∧ xs < θ₁ ∧ s ≤ ((d : ℝ) - 1) / 2 - xs) →
    ∃ ε₁ > 0, ∀ ε ∈ Ioo (0 : ℝ) ε₁, ∀ e a c₀ c₁ c₂ : ℝ, IsTableRow d e₂ xs ε e a c₀ c₁ c₂ →
    ∃ κ₁ > 0, ∀ κ ∈ Ioo (0 : ℝ) κ₁,
    ∃ C : ℝ, ∃ Cp : ℝ → ℝ,
    ∃ h0bar > 0, ∀ h₀ ∈ Ioc (0 : ℝ) h0bar,
    ∃ rbar > 0, ∃ N₀ : ℕ,
    ∀ N : ℕ, N₀ ≤ N → 2 ≤ N → ∀ n : ℕ, (2 : ℝ) ^ (-(n : ℝ)) ≤ rbar →
      (N : ℝ) ^ (-c₁) ≤ (2 : ℝ) ^ (-(n : ℝ)) →
      ∀ t ∈ Icc (0 : ℝ) T,
      ∃ P : Phase d × Phase d → ℝ → Phase d × Phase d,
        IsPairPath K χ f N (((2 : ℝ) ^ (-(n : ℝ))) ^ (0.46 : ℝ))
          (max (t - h₀ * ((2 : ℝ) ^ (-(n : ℝ))) ^ a) 0) t P ∧
        (∀ P', IsPairPath K χ f N (((2 : ℝ) ^ (-(n : ℝ))) ^ (0.46 : ℝ))
          (max (t - h₀ * ((2 : ℝ) ^ (-(n : ℝ))) ^ a) 0) t P' →
          ∀ zz, ∀ u ∈ Icc (max (t - h₀ * ((2 : ℝ) ^ (-(n : ℝ))) ^ a) 0) t, P' zz u = P zz u) ∧
        -- eq:B2
        eLpNorm (pairB K χ ψ f (aAt a₀ Z) ((2 : ℝ) ^ (-(n : ℝ))) (bb d e κ N ((2 : ℝ) ^ (-(n : ℝ))))
            (lam d e κ N ((2 : ℝ) ^ (-(n : ℝ)))) (h₀ * ((2 : ℝ) ^ (-(n : ℝ))) ^ a)
            (max (t - h₀ * ((2 : ℝ) ^ (-(n : ℝ))) ^ a) 0) t
            (inRange1 N c₀ ((2 : ℝ) ^ (-(n : ℝ)))) P) 2 ((densAt f t).prod (densAt f t)) +
          ENNReal.ofReal (h₀ * ((2 : ℝ) ^ (-(n : ℝ))) ^ a) *
          eLpNorm (pairA K χ ψ f (aAt a₀ Z) ((2 : ℝ) ^ (-(n : ℝ))) (bb d e κ N ((2 : ℝ) ^ (-(n : ℝ))))
            (lam d e κ N ((2 : ℝ) ^ (-(n : ℝ)))) (h₀ * ((2 : ℝ) ^ (-(n : ℝ))) ^ a)
            (max (t - h₀ * ((2 : ℝ) ^ (-(n : ℝ))) ^ a) 0) t
            (inRange1 N c₀ ((2 : ℝ) ^ (-(n : ℝ)))) P) 2 ((densAt f t).prod (densAt f t)) ≤
          ENNReal.ofReal (C * ((2 : ℝ) ^ (-(n : ℝ))) ^ xStar e *
            Real.sqrt (h₀ * ((2 : ℝ) ^ (-(n : ℝ))) ^ a)) ∧
        -- eq:rows
        (∀ z : Phase d,
          eLpNorm (fun z' => pairB K χ ψ f (aAt a₀ Z) ((2 : ℝ) ^ (-(n : ℝ)))
            (bb d e κ N ((2 : ℝ) ^ (-(n : ℝ)))) (lam d e κ N ((2 : ℝ) ^ (-(n : ℝ))))
            (h₀ * ((2 : ℝ) ^ (-(n : ℝ))) ^ a) (max (t - h₀ * ((2 : ℝ) ^ (-(n : ℝ))) ^ a) 0) t
            (inRange1 N c₀ ((2 : ℝ) ^ (-(n : ℝ)))) P (z, z')) 2 (densAt f t) +
          eLpNorm (fun z' => pairB K χ ψ f (aAt a₀ Z) ((2 : ℝ) ^ (-(n : ℝ)))
            (bb d e κ N ((2 : ℝ) ^ (-(n : ℝ)))) (lam d e κ N ((2 : ℝ) ^ (-(n : ℝ))))
            (h₀ * ((2 : ℝ) ^ (-(n : ℝ))) ^ a) (max (t - h₀ * ((2 : ℝ) ^ (-(n : ℝ))) ^ a) 0) t
            (inRange1 N c₀ ((2 : ℝ) ^ (-(n : ℝ)))) P (z', z)) 2 (densAt f t) ≤
          ENNReal.ofReal (C * (aAt a₀ Z t z + bb d e κ N ((2 : ℝ) ^ (-(n : ℝ))))⁻¹ *
            ((2 : ℝ) ^ (-(n : ℝ))) ^ xStar e * Real.sqrt (h₀ * ((2 : ℝ) ^ (-(n : ℝ))) ^ a))) ∧
        -- supremum bound with the velocity cutoff (first range)
        ((N : ℝ) ^ (-c₀) ≤ (2 : ℝ) ^ (-(n : ℝ)) → ∀ zz : Phase d × Phase d,
          |pairB K χ ψ f (aAt a₀ Z) ((2 : ℝ) ^ (-(n : ℝ))) (bb d e κ N ((2 : ℝ) ^ (-(n : ℝ))))
            (lam d e κ N ((2 : ℝ) ^ (-(n : ℝ)))) (h₀ * ((2 : ℝ) ^ (-(n : ℝ))) ^ a)
            (max (t - h₀ * ((2 : ℝ) ^ (-(n : ℝ))) ^ a) 0) t true P zz| ≤
          C * ((2 : ℝ) ^ (-(n : ℝ))) ^ (1 - alpha d e) / lam d e κ N ((2 : ℝ) ^ (-(n : ℝ)))) ∧
        -- a.e. differentiability in the endpoint velocities (meaning of ∇_{v₁,v₂} in eq:Bp)
        (∀ᵐ zz ∂((densAt f t).prod (densAt f t)), DifferentiableAt ℝ (fun vv =>
          pairB K χ ψ f (aAt a₀ Z) ((2 : ℝ) ^ (-(n : ℝ))) (bb d e κ N ((2 : ℝ) ^ (-(n : ℝ))))
            (lam d e κ N ((2 : ℝ) ^ (-(n : ℝ)))) (h₀ * ((2 : ℝ) ^ (-(n : ℝ))) ^ a)
            (max (t - h₀ * ((2 : ℝ) ^ (-(n : ℝ))) ^ a) 0) t
            (inRange1 N c₀ ((2 : ℝ) ^ (-(n : ℝ)))) P (withVel zz vv)) (zz.1.2, zz.2.2)) ∧
        -- eq:Bp
        (∀ p ∈ Ioo (1 : ℝ) 2,
          eLpNorm (fun zz => ‖pairBVelDeriv K χ ψ f (aAt a₀ Z) ((2 : ℝ) ^ (-(n : ℝ)))
            (bb d e κ N ((2 : ℝ) ^ (-(n : ℝ)))) (lam d e κ N ((2 : ℝ) ^ (-(n : ℝ))))
            (h₀ * ((2 : ℝ) ^ (-(n : ℝ))) ^ a) (max (t - h₀ * ((2 : ℝ) ^ (-(n : ℝ))) ^ a) 0) t
            (inRange1 N c₀ ((2 : ℝ) ^ (-(n : ℝ)))) P zz‖) (ENNReal.ofReal p)
            ((densAt f t).prod (densAt f t)) ≤
          ENNReal.ofReal (Cp p * ((2 : ℝ) ^ (-(n : ℝ))) ^ (((d : ℝ) - 1) / p + 1 - alpha d e) *
            (h₀ * ((2 : ℝ) ^ (-(n : ℝ))) ^ a) ^ (1 / p) *
            ((h₀ * ((2 : ℝ) ^ (-(n : ℝ))) ^ a) / (2 : ℝ) ^ (-(n : ℝ)) +
              bb d e κ N ((2 : ℝ) ^ (-(n : ℝ))) ^ (-(max (2 - 5 / (2 * p)) 0))))) ∧
        -- eq:Bp without h/r when only differentiating the score (second range)
        ((2 : ℝ) ^ (-(n : ℝ)) < (N : ℝ) ^ (-c₀) → ∀ p ∈ Ioo (1 : ℝ) 2,
          (∀ᵐ zz ∂((densAt f t).prod (densAt f t)), DifferentiableAt ℝ (fun vv =>
            ∫ u in (max (t - h₀ * ((2 : ℝ) ^ (-(n : ℝ))) ^ a) 0)..t,
              (1 - (t - u) / (h₀ * ((2 : ℝ) ^ (-(n : ℝ))) ^ a)) *
              inner ℝ (Kr K χ ((2 : ℝ) ^ (-(n : ℝ))) ((P zz u).1.1 - (P zz u).2.1))
                (ψ (aAt a₀ Z u (P (withVel zz vv) u).1 / bb d e κ N ((2 : ℝ) ^ (-(n : ℝ)))) •
                  velScore (f u) (P (withVel zz vv) u).1)) (zz.1.2, zz.2.2)) ∧
          eLpNorm (fun zz => ‖pairBScoreDeriv K χ ψ f (aAt a₀ Z) ((2 : ℝ) ^ (-(n : ℝ)))
            (bb d e κ N ((2 : ℝ) ^ (-(n : ℝ)))) (h₀ * ((2 : ℝ) ^ (-(n : ℝ))) ^ a)
            (max (t - h₀ * ((2 : ℝ) ^ (-(n : ℝ))) ^ a) 0) t P zz‖) (ENNReal.ofReal p)
            ((densAt f t).prod (densAt f t)) ≤
          ENNReal.ofReal (Cp p * ((2 : ℝ) ^ (-(n : ℝ))) ^ (((d : ℝ) - 1) / p + 1 - alpha d e) *
            (h₀ * ((2 : ℝ) ^ (-(n : ℝ))) ^ a) ^ (1 / p) *
            bb d e κ N ((2 : ℝ) ^ (-(n : ℝ))) ^ (-(max (2 - 5 / (2 * p)) 0)))) :=
  by sorry
end KineticRiesz.LaneC.Sec2
end
end
