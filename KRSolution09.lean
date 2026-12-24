module
public import KineticRiesz.Frozen.LaneC.Sec2.PropGradient
public import KineticRiesz.Frozen.LaneC.Sec2.LemFieldderV2
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.Analysis.Normed.Lp.PiLp
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.TotalVariation.Defs
public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import Mathlib.Topology.ContinuousMap.Bounded.Basic
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Topology.EMetricSpace.Lipschitz
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.MeasureTheory.Function.LpSeminorm.Defs
public import Mathlib.Topology.Order.ProjIcc
/-! Statement surface reconstructed from the independently reviewed frozen declarations of the released kinetic Riesz development. Deliberate proof holes occur only at the explicitly compared theorem declarations. Definitions are taken verbatim from the release; Solution imports the unchanged proved declarations. -/
section
set_option autoImplicit false
public section
namespace PalomarKR09.Exponents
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
`PalomarKR09.LaneC.Sec2.IsTableRow`. -/
@[expose] def IsTableRow (d : ℕ) (e₂ xs ε : ℝ) (e a c₀ c₁ c₂ : ℝ) : Prop :=
  (d = 2 ∧ e = e₂ ∧ a = 2 * xStar e₂ - ε ∧ c₀ = 1 / rho d e₂ + ε ∧ c₁ = c₀ ∧ c₂ = c₀) ∨
  (d = 3 ∧ e = 0.402 ∧ a = 0.19598 ∧ c₀ = 0.38 ∧ c₁ = 0.703 ∧ c₂ = 0.915) ∨
  (d = 4 ∧ e = 0.455 ∧ a = 0.08998 ∧ c₀ = 0.338 ∧ c₁ = 0.58 ∧ c₂ = 0.65) ∨
  (d = 5 ∧ e = 1 / 2 - xs ∧ a = xs ∧ c₀ = 1 / 3 ∧ c₁ = 1 / 2 ∧ c₂ = 1 / 2) ∨
  (6 ≤ d ∧ e = 1 / 2 - xs ∧ a = xs ∧ c₀ = 1 / rho d (1 / 2 - xs) + ε ∧ c₁ = c₀ ∧ c₂ = c₀)
/-- eq:params (l.1837-1844), literal: `(q, m₀)` at scale exponent `c` in the second range (affine
interpolation between the `c = c₀` and `c = c₁` columns), and `m₀` in the third range.
Definitionally equal to lane C v2 `PalomarKR09.LaneC.Sec2.IsParamsRow`. -/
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
end PalomarKR09.Exponents
end
end
section
set_option autoImplicit false
public section
namespace PalomarKR09
open MeasureTheory
/-- Position space `ℝ^d` (R-1). -/
abbrev Pos (d : ℕ) := EuclideanSpace ℝ (Fin d)
end PalomarKR09
end
end
section
set_option autoImplicit false
public section
namespace PalomarKR09
open MeasureTheory
/-- Phase space `𝔻 = ℝ^d × ℝ^d`, `z = (x, v)` (L119). Product (max) norm, R-2 / W-2. -/
abbrev Phase (d : ℕ) := Pos d × Pos d
end PalomarKR09
end
end
section
set_option autoImplicit false
@[expose] public section
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal
namespace PalomarKR09
/-- Configurations `𝐙 = (Z_1, …, Z_N) ∈ 𝔻^N` (𝔻 at l.119). -/
abbrev Config (d N : ℕ) := Fin N → Phase d
end PalomarKR09
end
end
section
set_option autoImplicit false
public section
namespace PalomarKR09
open MeasureTheory
/-- `eq:range` (L241-246), lane D's literal form. `d ≥ 2` (L234) and `s ≥ 0` (L240) are separate
premises at every use; for `d < 2` this predicate is `False`. -/
@[expose] def EqRange (d : ℕ) (s : ℝ) : Prop :=
  (d = 2 ∧ s < 5 - Real.sqrt 22) ∨ (d = 3 ∧ s ≤ 0.902) ∨ (d = 4 ∧ s ≤ 1.455) ∨
    (5 ≤ d ∧ s < ((d : ℝ) - 1) / 2)
end PalomarKR09
end
end
section
set_option autoImplicit false
public section
namespace PalomarKR09
open MeasureTheory Set
open scoped ENNReal NNReal
/-- `eq:weight` (L183-188): positive `C²` weight, `|∇w| + |∇²w| ≤ C w`, `∫ (1+|v|²) w < ∞`. -/
@[expose] def IsAdmissibleWeight {d : ℕ} (w : Phase d → ℝ) : Prop :=
  (∀ z, 0 < w z) ∧ ContDiff ℝ 2 w ∧
  (∃ C : ℝ, ∀ z, ‖fderiv ℝ w z‖ + ‖iteratedFDeriv ℝ 2 w z‖ ≤ C * w z) ∧
  Integrable (fun z : Phase d => (1 + ‖z.2‖ ^ 2) * w z)
end PalomarKR09
end
end
section
set_option autoImplicit false
public section
namespace PalomarKR09
open MeasureTheory
/-- Probability density on phase space. -/
@[expose] def IsProbDensity {d : ℕ} (f₀ : Phase d → ℝ) : Prop :=
  (∀ z, 0 ≤ f₀ z) ∧ Integrable f₀ ∧ ∫ z, f₀ z = 1
end PalomarKR09
end
end
section
set_option autoImplicit false
public section
namespace PalomarKR09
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
end PalomarKR09
end
end
section
set_option autoImplicit false
public section
namespace PalomarKR09
open MeasureTheory Set
open scoped ENNReal NNReal
/-- `eq:vlasov` (L162-164): `F(x) = ∫_𝔻 K(x - y) f(y, w) dy dw`. -/
@[expose] noncomputable def vlasovForce {d : ℕ} (K : Pos d → Pos d) (f : Phase d → ℝ)
    (x : Pos d) : Pos d :=
  ∫ p, f p • K (x - p.1)
end PalomarKR09
end
end
section
set_option autoImplicit false
public section
namespace PalomarKR09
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
end PalomarKR09
end
end
section
set_option autoImplicit false
public section
namespace PalomarKR09
open MeasureTheory Set
open scoped ENNReal NNReal
/-- Sheared weight `w_t(x, v) = w(x - t v, v)` (L228). -/
@[expose] def shearWeight {d : ℕ} (w : Phase d → ℝ) (t : ℝ) (z : Phase d) : ℝ :=
  w (z.1 - t • z.2, z.2)
end PalomarKR09
end
end
section
set_option autoImplicit false
public section
namespace PalomarKR09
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
end PalomarKR09
end
end
section
set_option autoImplicit false
public section
namespace PalomarKR09
open MeasureTheory
/-- `eq:K` (L236-239): for `j = 0,1,2`, `|∇^j K(y)| ≤ C_K |y|^{-1-s-j}` for `0 < |y| ≤ 1`, and
`sup_{|y| ≥ 1} |∇^j K(y)| ≤ C_K`. The regularity `K ∈ C²(ℝ^d∖{0})` is a separate premise. -/
@[expose] def KernelBounds {d : ℕ} (s CK : ℝ) (K : Pos d → Pos d) : Prop :=
  ∀ j : ℕ, j ≤ 2 →
    (∀ y : Pos d, 0 < ‖y‖ → ‖y‖ ≤ 1 →
      ‖iteratedFDeriv ℝ j K y‖ ≤ CK * ‖y‖ ^ (-(1 + s + j))) ∧
    (∀ y : Pos d, 1 ≤ ‖y‖ → ‖iteratedFDeriv ℝ j K y‖ ≤ CK)
end PalomarKR09
end
end
section
set_option autoImplicit false
public section
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal ContDiff
namespace PalomarKR09.LaneC.Sec2
open PalomarKR09 PalomarKR09.Exponents
variable {d : ℕ}
/-- `χ` (l.1171-1172): smooth radial nonincreasing cutoff, one in the unit ball, zero outside the
ball of radius two. -/
@[expose] def IsRadialCutoff (χ : Pos d → ℝ) : Prop :=
  ContDiff ℝ ∞ χ ∧ (∀ x y : Pos d, ‖x‖ = ‖y‖ → χ x = χ y) ∧
    (∀ x y : Pos d, ‖x‖ ≤ ‖y‖ → χ y ≤ χ x) ∧ (∀ x : Pos d, ‖x‖ < 1 → χ x = 1) ∧
    (∀ x : Pos d, 2 < ‖x‖ → χ x = 0)
end PalomarKR09.LaneC.Sec2
end
end
section
set_option autoImplicit false
public section
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal ContDiff
namespace PalomarKR09.LaneC.Sec2
open PalomarKR09 PalomarKR09.Exponents
variable {d : ℕ}
/-- `ψ` (l.917-918): smooth nondecreasing on `[0,∞)`, zero on `[0,1]`, one on `[2,∞)`. -/
@[expose] def IsScoreCutoff (ψ : ℝ → ℝ) : Prop :=
  ContDiffOn ℝ ∞ ψ (Ici 0) ∧ MonotoneOn ψ (Ici 0) ∧ (∀ x ∈ Icc (0 : ℝ) 1, ψ x = 0) ∧
    (∀ x : ℝ, 2 ≤ x → ψ x = 1)
end PalomarKR09.LaneC.Sec2
end
end
section
set_option autoImplicit false
public section
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal ContDiff
namespace PalomarKR09.LaneC.Sec2
open PalomarKR09 PalomarKR09.Exponents
variable {d : ℕ}
/-- `K_r = K (χ(·/r) - χ(2·/r))`, extended by zero at zero (l.1172-1174). -/
@[expose] noncomputable def Kr (K : Pos d → Pos d) (χ : Pos d → ℝ) (r : ℝ) (y : Pos d) : Pos d :=
  if y = 0 then 0 else (χ (r⁻¹ • y) - χ ((2 / r) • y)) • K y
end PalomarKR09.LaneC.Sec2
end
end
section
set_option autoImplicit false
public section
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal ContDiff
namespace PalomarKR09.LaneC.Sec2
open PalomarKR09 PalomarKR09.Exponents
variable {d : ℕ}
open Classical in
/-- `K_far = K (1 - χ(·/r₀))`, extended by zero at zero (l.1173-1174). -/
@[expose] noncomputable def Kfar (K : Pos d → Pos d) (χ : Pos d → ℝ) (r₀ : ℝ) (y : Pos d) : Pos d :=
  if y = 0 then 0 else (1 - χ (r₀⁻¹ • y)) • K y
end PalomarKR09.LaneC.Sec2
end
end
section
set_option autoImplicit false
public section
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal ContDiff
namespace PalomarKR09.LaneC.Sec2
open PalomarKR09 PalomarKR09.Exponents
variable {d : ℕ}
open Classical in
/-- `δ_L = N^{-1+δ} H L^{-α}` (eq:trunc, l.1848). -/
@[expose] noncomputable def deltaL (N δ H α L : ℝ) : ℝ := N ^ (-1 + δ) * H * L ^ (-α)
end PalomarKR09.LaneC.Sec2
end
end
section
set_option autoImplicit false
public section
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal ContDiff
namespace PalomarKR09.LaneC.Sec2
open PalomarKR09 PalomarKR09.Exponents
variable {d : ℕ}
open Classical in
/-- `K^♮(z,z') = K_far(x-x') + Σ_{L ≥ M} K_L(x-x')(1 - χ((v-v')/δ_L))`, dyadic `L ≤ r₀`
(eq:trunc, l.1849-1850; "The sum uses our dyadic pieces"). The sum has finitely many nonzero terms. -/
@[expose] noncomputable def Ksharp (K : Pos d → Pos d) (χ : Pos d → ℝ) (r₀ M N δ H α : ℝ)
    (z z' : Phase d) : Pos d :=
  Kfar K χ r₀ (z.1 - z'.1) +
    ∑' m : ℕ, if M ≤ (2 : ℝ) ^ (-(m : ℝ)) ∧ (2 : ℝ) ^ (-(m : ℝ)) ≤ r₀ then
      (1 - χ ((deltaL N δ H α ((2 : ℝ) ^ (-(m : ℝ))))⁻¹ • (z.2 - z'.2))) •
        Kr K χ ((2 : ℝ) ^ (-(m : ℝ))) (z.1 - z'.1) else 0
end PalomarKR09.LaneC.Sec2
end
end
section
set_option autoImplicit false
public section
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal ContDiff
namespace PalomarKR09.LaneC.Sec2
open PalomarKR09 PalomarKR09.Exponents
variable {d : ℕ}
open Classical in
/-- `L^♮_w(z,z') = K^♮(z,z') - ∫ K^♮(z,y) f_w(y) dy` (eq:trunc, l.1851). -/
@[expose] noncomputable def Lsharp (K : Pos d → Pos d) (χ : Pos d → ℝ) (r₀ M N δ H α : ℝ)
    (g : Phase d → ℝ) (z z' : Phase d) : Pos d :=
  Ksharp K χ r₀ M N δ H α z z' - ∫ y, g y • Ksharp K χ r₀ M N δ H α z y
end PalomarKR09.LaneC.Sec2
end
end
section
set_option autoImplicit false
public section
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal ContDiff
namespace PalomarKR09.LaneC.Sec2
open PalomarKR09 PalomarKR09.Exponents
variable {d : ℕ}
open Classical in
/-- Two-time flow read at real times through `projIcc`. -/
@[expose] noncomputable def flowAt {T : ℝ≥0}
    (Zf : Icc (0 : ℝ) T → Icc (0 : ℝ) T → Phase d → Phase d) (u t : ℝ) (z : Phase d) : Phase d :=
  Zf (projIcc 0 (T : ℝ) T.2 u) (projIcc 0 (T : ℝ) T.2 t) z
end PalomarKR09.LaneC.Sec2
end
end
section
set_option autoImplicit false
public section
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal ContDiff
namespace PalomarKR09.LaneC.Sec2
open PalomarKR09 PalomarKR09.Exponents
variable {d : ℕ}
open Classical in
/-- `B_i^{ij}(w)` (eq:field, l.1856-1858), with sources restricted to `src` (all labels for the
lemma; `src` smaller for label deletion in prop:gradient). `z_k(w) = Z_{w,t}(z_k)`. -/
@[expose] noncomputable def Bfield (K : Pos d → Pos d) (χ : Pos d → ℝ) (r₀ M δ H α : ℝ)
    (f : ℝ → Phase d → ℝ) {T : ℝ≥0} (Zf : Icc (0 : ℝ) T → Icc (0 : ℝ) T → Phase d → Phase d)
    {N : ℕ} (src : Finset (Fin N)) (Z : Config d N) (i j : Fin N) (t w : ℝ) : Pos d :=
  ((N : ℝ) - 1)⁻¹ • ∑ k ∈ src.filter (fun k => k ≠ i ∧ k ≠ j),
    Lsharp K χ r₀ M N δ H α (f w) (flowAt Zf w t (Z i)) (flowAt Zf w t (Z k))
end PalomarKR09.LaneC.Sec2
end
end
section
set_option autoImplicit false
public section
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal ContDiff
namespace PalomarKR09.LaneC.Sec2
open PalomarKR09 PalomarKR09.Exponents
variable {d : ℕ}
open Classical in
/-- `U_i^{ij}` (eq:vel, l.1861), `t₀ = (t-H) ∨ 0`. -/
@[expose] noncomputable def Ushift (K : Pos d → Pos d) (χ : Pos d → ℝ) (r₀ M δ H α : ℝ)
    (f : ℝ → Phase d → ℝ) {T : ℝ≥0} (Zf : Icc (0 : ℝ) T → Icc (0 : ℝ) T → Phase d → Phase d)
    {N : ℕ} (src : Finset (Fin N)) (Z : Config d N) (i j : Fin N) (t : ℝ) : Pos d :=
  ∫ w in (max (t - H) 0)..t, (1 - (t - w) / H) • Bfield K χ r₀ M δ H α f Zf src Z i j t w
end PalomarKR09.LaneC.Sec2
end
end
section
set_option autoImplicit false
public section
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal ContDiff
namespace PalomarKR09.LaneC.Sec2
open PalomarKR09 PalomarKR09.Exponents
variable {d : ℕ}
open Classical in
/-- `V_i^{ij}` (eq:vel, l.1861). -/
@[expose] noncomputable def Vshift (K : Pos d → Pos d) (χ : Pos d → ℝ) (r₀ M δ H α : ℝ)
    (f : ℝ → Phase d → ℝ) {T : ℝ≥0} (Zf : Icc (0 : ℝ) T → Icc (0 : ℝ) T → Phase d → Phase d)
    {N : ℕ} (src : Finset (Fin N)) (Z : Config d N) (i j : Fin N) (t : ℝ) : Pos d :=
  H⁻¹ • ∫ w in (max (t - H) 0)..t, Bfield K χ r₀ M δ H α f Zf src Z i j t w
end PalomarKR09.LaneC.Sec2
end
end
section
set_option autoImplicit false
public section
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal ContDiff
namespace PalomarKR09.LaneC.Sec2
open PalomarKR09 PalomarKR09.Exponents
variable {d : ℕ}
open Classical in
/-- `X̃_i(u) = X_{u,t}(x_i, v_i - ζ U_i^{ij})` (eq:vel, l.1862). -/
@[expose] noncomputable def Xtilde (K : Pos d → Pos d) (χ : Pos d → ℝ) (r₀ M δ H α : ℝ)
    (f : ℝ → Phase d → ℝ) {T : ℝ≥0} (Zf : Icc (0 : ℝ) T → Icc (0 : ℝ) T → Phase d → Phase d)
    {N : ℕ} (src : Finset (Fin N)) (Z : Config d N) (i j : Fin N) (ζ t u : ℝ) : Pos d :=
  (flowAt Zf u t ((Z i).1, (Z i).2 - ζ • Ushift K χ r₀ M δ H α f Zf src Z i j t)).1
end PalomarKR09.LaneC.Sec2
end
end
section
set_option autoImplicit false
public section
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal ContDiff
namespace PalomarKR09.LaneC.Sec2
open PalomarKR09 PalomarKR09.Exponents
variable {d : ℕ}
/-- `a_u = a₀ ∘ Z_{0,u}` (l.903), for `u` read in `[0,T]` through `projIcc`. -/
@[expose] noncomputable def aAt (a₀ : Phase d → ℝ) {T : ℝ≥0}
    (Z : Icc (0 : ℝ) T → Icc (0 : ℝ) T → Phase d → Phase d) (u : ℝ) (z : Phase d) : ℝ :=
  a₀ (Z ⟨0, left_mem_Icc.2 T.2⟩ (projIcc 0 (T : ℝ) T.2 u) z)
end PalomarKR09.LaneC.Sec2
end
end
section
set_option autoImplicit false
public section
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal ContDiff
namespace PalomarKR09.LaneC.Sec2
open PalomarKR09 PalomarKR09.Exponents
variable {d : ℕ}
/-- Velocity score `ℓ = ∇_v g / g` on `{g > 0}`, zero elsewhere (l.908-910). -/
@[expose] noncomputable def velScore (g : Phase d → ℝ) (z : Phase d) : Pos d :=
  if 0 < g z then (g z)⁻¹ • gradient (fun v : Pos d => g (z.1, v)) z.2 else 0
end PalomarKR09.LaneC.Sec2
end
end
section
set_option autoImplicit false
public section
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal ContDiff
namespace PalomarKR09.LaneC.Sec2
open PalomarKR09 PalomarKR09.Exponents
variable {d : ℕ}
open Classical in
/-- `Q` (eq:Qgrad, l.2483-2486), second range, with pair labels and shift sources in `keep`.
`Achoice`: `A_i^{ij} = V_i^{ij}` (true) or `U_i^{ij}/H` (false); `scoreAt`: score at `z_i(u)` (true)
or `z_j(u)` (false); `orient`: force argument `Ỹ_{ij}` (true) or `Ỹ_{ji}` (false). -/
@[expose] noncomputable def Qgrad (K : Pos d → Pos d) (χ : Pos d → ℝ) (ψ : ℝ → ℝ)
    (r₀ M δ H α r b h u₀ t ζ : ℝ) (f : ℝ → Phase d → ℝ) (a₀ : Phase d → ℝ) {T : ℝ≥0}
    (Zf : Icc (0 : ℝ) T → Icc (0 : ℝ) T → Phase d → Phase d) {N : ℕ} (keep : Finset (Fin N))
    (ξ : ℝ → ℝ) (P : ℝ → Phase d → Pos d →L[ℝ] Pos d) (Achoice scoreAt orient : Bool)
    (Z : Config d N) : ℝ :=
  h / ((N : ℝ) - 1) * ∑ i ∈ keep, ∑ j ∈ keep.filter (fun j => j ≠ i),
    ∫ u in u₀..t, ξ u *
      inner ℝ
        (ψ (aAt a₀ Zf u (flowAt Zf u t (Z (if scoreAt then i else j))) / b) •
          velScore (f u) (flowAt Zf u t (Z (if scoreAt then i else j))))
        ((fderiv ℝ (Kr K χ r)
            (if orient then
              Xtilde K χ r₀ M δ H α f Zf keep Z i j ζ t u - Xtilde K χ r₀ M δ H α f Zf keep Z j i ζ t u
            else
              Xtilde K χ r₀ M δ H α f Zf keep Z j i ζ t u - Xtilde K χ r₀ M δ H α f Zf keep Z i j ζ t u))
          (P u (Z i) (if Achoice then Vshift K χ r₀ M δ H α f Zf keep Z i j t
            else H⁻¹ • Ushift K χ r₀ M δ H α f Zf keep Z i j t)))
end PalomarKR09.LaneC.Sec2
end
end
section
set_option autoImplicit false
public section
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal ContDiff
namespace PalomarKR09.LaneC.Sec2
open PalomarKR09 PalomarKR09.Exponents
variable {d : ℕ}
open Classical in
/-- `E_i^{ij}(u) = -∫_u^t ∂_v X_{u,w}(z_i(w)) B_i^{ij}(w) dw` (eq:pos, l.1866). -/
@[expose] noncomputable def Eshift (K : Pos d → Pos d) (χ : Pos d → ℝ) (r₀ M δ H α : ℝ)
    (f : ℝ → Phase d → ℝ) {T : ℝ≥0} (Zf : Icc (0 : ℝ) T → Icc (0 : ℝ) T → Phase d → Phase d)
    {N : ℕ} (src : Finset (Fin N)) (Z : Config d N) (i j : Fin N) (t u : ℝ) : Pos d :=
  -∫ w in u..t, (fderiv ℝ (fun v : Pos d => (flowAt Zf u w ((flowAt Zf w t (Z i)).1, v)).1)
      (flowAt Zf w t (Z i)).2) (Bfield K χ r₀ M δ H α f Zf src Z i j t w)
end PalomarKR09.LaneC.Sec2
end
end
section
set_option autoImplicit false
public section
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal ContDiff
namespace PalomarKR09.LaneC.Sec2
open PalomarKR09 PalomarKR09.Exponents
variable {d : ℕ}
open Classical in
/-- `X̂_i(u) = X_{u,t}(z_i) + E_i^{ij}(u)` (eq:pos, l.1867). -/
@[expose] noncomputable def Xhat (K : Pos d → Pos d) (χ : Pos d → ℝ) (r₀ M δ H α : ℝ)
    (f : ℝ → Phase d → ℝ) {T : ℝ≥0} (Zf : Icc (0 : ℝ) T → Icc (0 : ℝ) T → Phase d → Phase d)
    {N : ℕ} (src : Finset (Fin N)) (Z : Config d N) (i j : Fin N) (t u : ℝ) : Pos d :=
  (flowAt Zf u t (Z i)).1 + Eshift K χ r₀ M δ H α f Zf src Z i j t u
end PalomarKR09.LaneC.Sec2
end
end
section
set_option autoImplicit false
public section
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal ContDiff
namespace PalomarKR09.LaneC.Sec2
open PalomarKR09 PalomarKR09.Exponents
variable {d : ℕ}
open Classical in
/-- `T_ξ` (eq:Tfine, l.2474-2476), third range: pairs in `keep`, shift sources in `src`. -/
@[expose] noncomputable def Tfine (K : Pos d → Pos d) (χ : Pos d → ℝ) (ψ : ℝ → ℝ)
    (r₀ M δ H α r b h u₀ t : ℝ) (f : ℝ → Phase d → ℝ) (a₀ : Phase d → ℝ) {T : ℝ≥0}
    (Zf : Icc (0 : ℝ) T → Icc (0 : ℝ) T → Phase d → Phase d) {N : ℕ}
    (keep src : Finset (Fin N)) (ξ : ℝ → ℝ) (Z : Config d N) : ℝ :=
  ((N : ℝ) - 1)⁻¹ * ∑ i ∈ keep, ∑ j ∈ keep.filter (fun j => j ≠ i),
    h⁻¹ * ∫ u in u₀..t, ξ u *
      inner ℝ (ψ (aAt a₀ Zf u (flowAt Zf u t (Z i)) / b) • velScore (f u) (flowAt Zf u t (Z i)))
        (Kr K χ r (Xhat K χ r₀ M δ H α f Zf src Z i j t u - Xhat K χ r₀ M δ H α f Zf src Z j i t u))
end PalomarKR09.LaneC.Sec2
end
end
section
set_option autoImplicit false
public section
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal ContDiff
namespace PalomarKR09.LaneC.Sec2
open PalomarKR09 PalomarKR09.Exponents
variable {d : ℕ}
open Classical in
/-- Phase-space measure `f_t dz`. -/
@[expose] noncomputable def densAt (f : ℝ → Phase d → ℝ) (t : ℝ) : Measure (Phase d) :=
  volume.withDensity fun z => ENNReal.ofReal (f t z)
end PalomarKR09.LaneC.Sec2
end
end
section
set_option autoImplicit false
public section
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal ContDiff
namespace PalomarKR09.LaneC.Sec2
open PalomarKR09 PalomarKR09.Exponents
variable {d : ℕ}
open Classical in
/-- `N`-particle law `P_t = f_t^{⊗N}`. -/
@[expose] noncomputable def densAtN (f : ℝ → Phase d → ℝ) (t : ℝ) (N : ℕ) :
    Measure (Config d N) :=
  Measure.pi fun _ : Fin N => densAt f t
end PalomarKR09.LaneC.Sec2
end
end
section
set_option autoImplicit false
public section
namespace PalomarKR09
open MeasureTheory Set
open scoped ENNReal NNReal
/-- `T_*` (L228-232): sup of the horizons `T` carrying a class solution on `[0,T]`.
The supremum ranges over solutions `IsWeightedCharSol` with these initial data. -/
@[expose] noncomputable def vlasovTStar {d : ℕ} (K : Pos d → Pos d) (w f₀ : Phase d → ℝ) :
    ℝ≥0∞ :=
  ⨆ (T : ℝ≥0) (_ : ∃ f Φ, IsWeightedCharSol K w f₀ T f Φ), (T : ℝ≥0∞)
end PalomarKR09
end
end
@[expose] public section
noncomputable section
open MeasureTheory Set
open scoped ENNReal NNReal
namespace PalomarKR09
private theorem weighted_iff {d : ℕ} (K : Pos d → Pos d) (w f₀ : Phase d → ℝ) (T : ℝ)
    (f : ℝ → Phase d → ℝ) (Φ : ℝ → Phase d → Phase d) :
    IsWeightedCharSol K w f₀ T f Φ ↔ KineticRiesz.IsWeightedCharSol K w f₀ T f Φ := by
  constructor
  · rintro ⟨ha,hb,hc,hd,he,hf,hg,hh⟩; exact ⟨ha,hb,hc,hd,he,hf,hg,hh⟩
  · rintro ⟨ha,hb,hc,hd,he,hf,hg,hh⟩; exact ⟨ha,hb,hc,hd,he,hf,hg,hh⟩
private theorem tstar_eq {d : ℕ} (K : Pos d → Pos d) (w f₀ : Phase d → ℝ) :
    vlasovTStar K w f₀ = KineticRiesz.vlasovTStar K w f₀ := by
  simp only [vlasovTStar, KineticRiesz.vlasovTStar, weighted_iff]
end PalomarKR09
end
end


section
set_option autoImplicit false
public section
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal ContDiff
namespace PalomarKR09.LaneC.Sec2
open PalomarKR09 PalomarKR09.Exponents
variable {d : ℕ}
open Classical in
/-- prop:gradient (l.2478-2503). `del` = the deleted labels (at most two, normalizations kept); in the
third range the deleted labels may instead be retained as arbitrary fixed sources `Zfix` in the
shifts (`retain`). `P` deterministic bounded (normalized `‖P‖ ≤ 1`; `Q` is linear in `P`). -/
theorem prop_gradient (hd : 2 ≤ d) (hd35 : 3 ≤ d ∧ d ≤ 5) (K : Pos d → Pos d) (s : ℝ) (hs0 : 0 ≤ s)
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
    (Zf : Icc (0 : ℝ) T → Icc (0 : ℝ) T → Phase d → Phase d)
    (hZ : IsVlasovTwoTimeFlowOn K T (fun t : Icc (0 : ℝ) T => f t) Zf) :
    ∃ θ₁ > 0, ∀ e₂ xs : ℝ,
      (d = 2 → s ≤ e₂ ∧ 5 - Real.sqrt 22 - θ₁ < e₂ ∧ e₂ < 5 - Real.sqrt 22) →
      (5 ≤ d → 0 < xs ∧ xs < θ₁ ∧ s ≤ ((d : ℝ) - 1) / 2 - xs) →
    ∃ ε₁ > 0, ∀ ε ∈ Ioo (0 : ℝ) ε₁, ∀ e a c₀ c₁ c₂ : ℝ, IsTableRow d e₂ xs ε e a c₀ c₁ c₂ →
    ∃ κ₁ > 0, ∀ κ ∈ Ioo (0 : ℝ) κ₁,
    ∃ δ₁ > 0, ∀ δ ∈ Ioo (0 : ℝ) δ₁,
    ∃ h0bar > 0, ∀ h₀ ∈ Ioc (0 : ℝ) h0bar,
    ∃ rbar > 0, ∀ n₀ : ℕ, (2 : ℝ) ^ (-(n₀ : ℝ)) ≤ rbar →
    ∃ N₀ : ℕ, ∃ C : ℝ, ∃ γ > (0 : ℝ),
    ∀ N : ℕ, N₀ ≤ N → 2 ≤ N → ∀ n : ℕ, n₀ ≤ n →
      (N : ℝ) ^ (-c₂) ≤ (2 : ℝ) ^ (-(n : ℝ)) → (2 : ℝ) ^ (-(n : ℝ)) < (N : ℝ) ^ (-c₀) →
      ∀ q m₀ : ℝ,
        IsParamsRow d xs c₀ c₁ (-Real.log ((2 : ℝ) ^ (-(n : ℝ))) / Real.log N) q m₀ →
      ∀ t ∈ Icc (0 : ℝ) T,
      ∀ del : Finset (Fin N), del.card ≤ 2 →
      ∀ ξ : ℝ → ℝ, Measurable ξ → (∀ u, |ξ u| ≤ 1) →
        let r : ℝ := (2 : ℝ) ^ (-(n : ℝ))
        let r₀ : ℝ := (2 : ℝ) ^ (-(n₀ : ℝ))
        let h : ℝ := h₀ * r ^ a
        let b : ℝ := bb d e κ N r
        let H : ℝ := if (N : ℝ) ^ (-c₁) ≤ r then (N : ℝ) ^ (-q) else h
        let M : ℝ := (N : ℝ) ^ (-m₀)
        let α : ℝ := alpha d e
        let u₀ : ℝ := max (t - h) 0
        let keep : Finset (Fin N) := Finset.univ \ del
        let Λ : ℝ := 1 / (N * r ^ (((d : ℝ) - 1) / 2) * Real.sqrt h) + 1 / Real.sqrt N +
          Real.sqrt (h * H / (N * r))
        let Zp : ℝ := (N : ℝ) ^ (-(1 / 2 : ℝ)) * H ^ (-e)
        let Bp : ℝ := (N : ℝ) ^ (-(1 / 2 : ℝ)) * H ^ (3 / 2 : ℝ) * M ^ (-(1 - xStar e))
        let Dp : ℝ := Acal d e N r * h ^ 2 * Zp / r
        ((N : ℝ) ^ (-c₁) ≤ r →
          ∀ P : ℝ → Phase d → Pos d →L[ℝ] Pos d, StronglyMeasurable (Function.uncurry P) →
            (∀ u z, ‖P u z‖ ≤ 1) → ∀ Achoice scoreAt orient : Bool, ∀ ζ ∈ Icc (0 : ℝ) 1,
            eLpNorm (Qgrad K χ ψ r₀ M δ H α r b h u₀ t ζ f a₀ Zf keep ξ P Achoice scoreAt orient) 2
                (densAtN f t N) ≤ ENNReal.ofReal (C * Dp * (Λ + Bp + r * H ^ e)) ∧
              C * Dp * (Λ + Bp + r * H ^ e) ≤ C * (N : ℝ) ^ (-γ)) ∧
        (r < (N : ℝ) ^ (-c₁) → ∀ retain : Bool, ∀ Zfix : Config d N,
            eLpNorm (fun Z => Tfine K χ ψ r₀ M δ H α r b h u₀ t f a₀ Zf keep
                (if retain then Finset.univ else keep) ξ (fun k => if k ∈ del then Zfix k else Z k)) 2
                (densAtN f t N) ≤
              ENNReal.ofReal (C * Acal d e N r * (Λ + h ^ 2 + b ^ (3 / 2 : ℝ))) ∧
            C * Acal d e N r * (Λ + h ^ 2 + b ^ (3 / 2 : ℝ)) ≤ C * (N : ℝ) ^ (-γ)) :=
  by
    first | exact KineticRiesz.LaneC.Sec2.prop_gradient | (apply KineticRiesz.LaneC.Sec2.prop_gradient <;> assumption) | (simp only [PalomarKR09.weighted_iff, PalomarKR09.tstar_eq] at *; apply KineticRiesz.LaneC.Sec2.prop_gradient <;> assumption)
end PalomarKR09.LaneC.Sec2
end
end
section
set_option autoImplicit false
public section
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal ContDiff
namespace PalomarKR09.LaneC.Sec2
open PalomarKR09 PalomarKR09.Exponents
variable {d : ℕ}
open Classical in
/-- `Δ_k = (N-1)⁻¹ Σ_{n≠k} L_t(z_k,z_n)`, `L_t(z,z') = K(x-x') - F_t(x)` (l.1051-1052). -/
@[expose] noncomputable def DeltaK (K : Pos d → Pos d) (g : Phase d → ℝ) {N : ℕ} (Z : Config d N)
    (k : Fin N) : Pos d :=
  ((N : ℝ) - 1)⁻¹ • ∑ n ∈ Finset.univ.filter (fun n => n ≠ k),
    (K ((Z k).1 - (Z n).1) - vlasovForce K g (Z k).1)
end PalomarKR09.LaneC.Sec2
end
end
section
set_option autoImplicit false
public section
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal ContDiff
namespace PalomarKR09.LaneC.Sec2
open PalomarKR09 PalomarKR09.Exponents
variable {d : ℕ}
open Classical in
/-- The three position differences of l.2028: unshifted, velocity-shifted (`ζ`), position-shifted.
v3.2 (FREEZE-3c, no `inductive`): `Sum.inl ()` is plain, `Sum.inr (Sum.inl ζ)` is the velocity
shift by `ζ`, `Sum.inr (Sum.inr ())` is the position shift. -/
@[expose] abbrev HitKind : Type := Unit ⊕ ℝ ⊕ Unit
end PalomarKR09.LaneC.Sec2
end
end
section
set_option autoImplicit false
public section
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal ContDiff
namespace PalomarKR09.LaneC.Sec2
open PalomarKR09 PalomarKR09.Exponents
variable {d : ℕ}
open Classical in
/-- `η_*` (l.2147-2148), dimensions three through five. -/
@[expose] noncomputable def etaStar (d : ℕ) : ℝ := if d = 3 then 0.39 else 1 / 2
end PalomarKR09.LaneC.Sec2
end
end
section
set_option autoImplicit false
public section
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal ContDiff
namespace PalomarKR09.LaneC.Sec2
open PalomarKR09 PalomarKR09.Exponents
variable {d : ℕ}
open Classical in
/-- The position difference `Y_{ij}(u)`, `Ỹ_{ij}(u)` or `Ŷ_{ij}(u)` of the given kind. -/
@[expose] noncomputable def hitDiff (K : Pos d → Pos d) (χ : Pos d → ℝ) (r₀ M δ H α : ℝ)
    (f : ℝ → Phase d → ℝ) {T : ℝ≥0} (Zf : Icc (0 : ℝ) T → Icc (0 : ℝ) T → Phase d → Phase d)
    {N : ℕ} (src : Finset (Fin N)) (kind : HitKind) (Z : Config d N) (i j : Fin N) (t u : ℝ) :
    Pos d :=
  match kind with
  | Sum.inl _ => (flowAt Zf u t (Z i)).1 - (flowAt Zf u t (Z j)).1
  | Sum.inr (Sum.inl ζ) => Xtilde K χ r₀ M δ H α f Zf src Z i j ζ t u -
      Xtilde K χ r₀ M δ H α f Zf src Z j i ζ t u
  | Sum.inr (Sum.inr _) => Xhat K χ r₀ M δ H α f Zf src Z i j t u -
      Xhat K χ r₀ M δ H α f Zf src Z j i t u
end PalomarKR09.LaneC.Sec2
end
end
section
set_option autoImplicit false
public section
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal ContDiff
namespace PalomarKR09.LaneC.Sec2
open PalomarKR09 PalomarKR09.Exponents
variable {d : ℕ}
open Classical in
/-- Velocity derivative in label `k` of a configuration functional. -/
@[expose] noncomputable def vDeriv {N : ℕ} (P : Config d N → Pos d) (Z : Config d N) (k : Fin N) :
    Pos d →L[ℝ] Pos d :=
  fderiv ℝ (fun v : Pos d => P (Function.update Z k ((Z k).1, v))) (Z k).2
end PalomarKR09.LaneC.Sec2
end
end
section
set_option autoImplicit false
public section
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal ContDiff
namespace PalomarKR09.LaneC.Sec2
open PalomarKR09 PalomarKR09.Exponents
variable {d : ℕ}
open Classical in
/-- lem:fieldder v2 (FREEZE-9, Q-F30 fidelity re-freeze: position shift only in the third range) (l.2189-2197). `P_i = U_i^{ij}` in the second range, `E_i^{ij}(u)/τ`, `τ = t-u > 0`,
in the third. `I` is any hit (l.2140), `S_{ij} = σ_t[b](z_i)^{l_i} σ_t[b](z_j)^{l_j}` with
`0 ≤ l_i, l_j ≤ 2` (`l = 0` is the choice `S = 1`). Expectation under `P_t` (l.1216). -/
theorem lem_fieldder_v2 (hd : 2 ≤ d) (hd35 : 3 ≤ d ∧ d ≤ 5) (K : Pos d → Pos d) (s : ℝ) (hs0 : 0 ≤ s)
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
    (Zf : Icc (0 : ℝ) T → Icc (0 : ℝ) T → Phase d → Phase d)
    (hZ : IsVlasovTwoTimeFlowOn K T (fun t : Icc (0 : ℝ) T => f t) Zf) :
    ∃ θ₁ > 0, ∀ e₂ xs : ℝ,
      (d = 2 → s ≤ e₂ ∧ 5 - Real.sqrt 22 - θ₁ < e₂ ∧ e₂ < 5 - Real.sqrt 22) →
      (5 ≤ d → 0 < xs ∧ xs < θ₁ ∧ s ≤ ((d : ℝ) - 1) / 2 - xs) →
    ∃ ε₁ > 0, ∀ ε ∈ Ioo (0 : ℝ) ε₁, ∀ e a c₀ c₁ c₂ : ℝ, IsTableRow d e₂ xs ε e a c₀ c₁ c₂ →
    ∃ κ₁ > 0, ∀ κ ∈ Ioo (0 : ℝ) κ₁,
    ∃ δ₁ > 0, ∀ δ ∈ Ioo (0 : ℝ) δ₁,
    ∃ h0bar > 0, ∀ h₀ ∈ Ioc (0 : ℝ) h0bar,
    ∃ rbar > 0, ∀ n₀ : ℕ, (2 : ℝ) ^ (-(n₀ : ℝ)) ≤ rbar →
    ∃ N₀ : ℕ, ∃ C : ℝ,
    ∀ N : ℕ, N₀ ≤ N → 2 ≤ N → ∀ n : ℕ, n₀ ≤ n →
      (N : ℝ) ^ (-c₂) ≤ (2 : ℝ) ^ (-(n : ℝ)) → (2 : ℝ) ^ (-(n : ℝ)) < (N : ℝ) ^ (-c₀) →
      ∀ q m₀ : ℝ,
        IsParamsRow d xs c₀ c₁ (-Real.log ((2 : ℝ) ^ (-(n : ℝ))) / Real.log N) q m₀ →
      ∀ t ∈ Icc (0 : ℝ) T,
      ∀ u ∈ Icc (max (t - h₀ * ((2 : ℝ) ^ (-(n : ℝ))) ^ a) 0) t,
        ((2 : ℝ) ^ (-(n : ℝ)) < (N : ℝ) ^ (-c₁) → u < t) →
      ∀ i j : Fin N, i ≠ j → ∀ kind : HitKind,
        (∀ ζ : ℝ, kind = (Sum.inr (Sum.inl ζ) : HitKind) → ζ ∈ Icc (0 : ℝ) 1) →
        (kind = (Sum.inr (Sum.inr ()) : HitKind) → (2 : ℝ) ^ (-(n : ℝ)) < (N : ℝ) ^ (-c₁)) →
      ∀ li lj : ℕ, li ≤ 2 → lj ≤ 2 →
        let r : ℝ := (2 : ℝ) ^ (-(n : ℝ))
        let r₀ : ℝ := (2 : ℝ) ^ (-(n₀ : ℝ))
        let h : ℝ := h₀ * r ^ a
        let b : ℝ := bb d e κ N r
        let H : ℝ := if (N : ℝ) ^ (-c₁) ≤ r then (N : ℝ) ^ (-q) else h
        let M : ℝ := (N : ℝ) ^ (-m₀)
        let α : ℝ := alpha d e
        let Pf : Config d N → Pos d := fun Z =>
          if (N : ℝ) ^ (-c₁) ≤ r then Ushift K χ r₀ M δ H α f Zf Finset.univ Z i j t
          else (t - u)⁻¹ • Eshift K χ r₀ M δ H α f Zf Finset.univ Z i j t u
        (∀ᵐ Z ∂(densAtN f t N), ∀ k : Fin N,
          DifferentiableAt ℝ (fun v : Pos d => Pf (Function.update Z k ((Z k).1, v))) (Z k).2) ∧
        ∫⁻ Z, ENNReal.ofReal
            ((if ‖hitDiff K χ r₀ M δ H α f Zf Finset.univ kind Z i j t u‖ ≤ 2 * r then 1 else 0) *
              (aAt a₀ Zf t (Z i) + b)⁻¹ ^ li * (aAt a₀ Zf t (Z j) + b)⁻¹ ^ lj *
              ‖∑ k : Fin N, vDeriv Pf Z k (DeltaK K (f t) Z k)‖) ∂(densAtN f t N) ≤
          ENNReal.ofReal (C * r ^ d * (H ^ 2 * (N : ℝ) ^ (-etaStar d) +
            H ^ 2 / N * (r + (t - u)) ^ (-α) + 1 / N)) :=
  by
    first | exact KineticRiesz.LaneC.Sec2.lem_fieldder_v2 | (apply KineticRiesz.LaneC.Sec2.lem_fieldder_v2 <;> assumption) | (simp only [PalomarKR09.weighted_iff, PalomarKR09.tstar_eq] at *; apply KineticRiesz.LaneC.Sec2.lem_fieldder_v2 <;> assumption)
end PalomarKR09.LaneC.Sec2
end
end
