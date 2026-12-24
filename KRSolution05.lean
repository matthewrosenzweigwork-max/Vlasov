module
public import KineticRiesz.Frozen.LaneH.LemGavgV3
public import KineticRiesz.Frozen.LaneH.LemGavgLiteralV3
public import KineticRiesz.Frozen.LaneH.LemGavgLiteralOfForallV3
public import KineticRiesz.Frozen.LaneH.LemPacket
public import KineticRiesz.Frozen.LaneA.LemLocal
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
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
public import Mathlib.Probability.Moments.Covariance
public import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
public import Mathlib.Probability.ConditionalProbability
public import Mathlib.MeasureTheory.Measure.GiryMonad
/-! Statement surface reconstructed from the independently reviewed frozen declarations of the released kinetic Riesz development. Deliberate proof holes occur only at the explicitly compared theorem declarations. Definitions are taken verbatim from the release; Solution imports the unchanged proved declarations. -/
section
set_option autoImplicit false
public section
namespace PalomarKR05
open MeasureTheory
/-- Position space `ℝ^d` (R-1). -/
abbrev Pos (d : ℕ) := EuclideanSpace ℝ (Fin d)
end PalomarKR05
end
end
section
set_option autoImplicit false
public section
namespace PalomarKR05
open MeasureTheory
/-- Phase space `𝔻 = ℝ^d × ℝ^d`, `z = (x, v)` (L119). Product (max) norm, R-2 / W-2. -/
abbrev Phase (d : ℕ) := Pos d × Pos d
end PalomarKR05
end
end
section
set_option autoImplicit false
public section
namespace PalomarKR05
open MeasureTheory
/-- Probability density on phase space. -/
@[expose] def IsProbDensity {d : ℕ} (f₀ : Phase d → ℝ) : Prop :=
  (∀ z, 0 ≤ f₀ z) ∧ Integrable f₀ ∧ ∫ z, f₀ z = 1
end PalomarKR05
end
end
section
set_option autoImplicit false
public section
namespace PalomarKR05
open MeasureTheory
/-- `eq:potential` (L87-89): `g_s(x) = |x|^{-s}/s` (`s > 0`), `-log |x|` (`s = 0`).
Consumers carry `0 ≤ s` (R-7). The value at `x = 0` is Mathlib's (`0`), watch W-1 (R-3). -/
@[expose] noncomputable def rieszPotential {d : ℕ} (s : ℝ) (x : Pos d) : ℝ :=
  if s = 0 then -Real.log ‖x‖ else ‖x‖ ^ (-s) / s
end PalomarKR05
end
end
section
set_option autoImplicit false
public section
namespace PalomarKR05
open MeasureTheory Set
open scoped ENNReal NNReal
/-- Spatial density `ρ(x) = ∫ f(x, v) dv`. -/
@[expose] noncomputable def spatialDensity {d : ℕ} (f : Phase d → ℝ) (x : Pos d) : ℝ :=
  ∫ v, f (x, v)
end PalomarKR05
end
end
section
set_option autoImplicit false
public section
namespace PalomarKR05
open MeasureTheory Set
open scoped ENNReal NNReal
/-- eq:vp force `F = -g_s * ∇ρ`, derivative on the density (L97-101). -/
@[expose] noncomputable def rieszFieldSmooth {d : ℕ} (s : ℝ) (f : Phase d → ℝ) (x : Pos d) :
    Pos d :=
  -∫ y, rieszPotential s y • gradient (spatialDensity f) (x - y)
end PalomarKR05
end
end
section
set_option autoImplicit false
public section
namespace PalomarKR05
open MeasureTheory Set
open scoped ENNReal NNReal
/-- Characteristic flow from time zero on `[a,b]` of a smooth solution (with external field `G`). -/
@[expose] def IsSmoothCharFlowExt {d : ℕ} (s κ : ℝ) (G : ℝ → Pos d → Pos d)
    (f : ℝ → Phase d → ℝ) (a b : ℝ) (Φ : ℝ → Phase d → Phase d) : Prop :=
  (∀ z, Φ 0 z = z) ∧ ∀ z, ∀ t ∈ Icc a b, HasDerivWithinAt (fun u => Φ u z)
    ((Φ t z).2, κ • rieszFieldSmooth s (f t) (Φ t z).1 + G t (Φ t z).1) (Icc a b) t
end PalomarKR05
end
end
section
set_option autoImplicit false
public section
namespace PalomarKR05
open MeasureTheory Set
open scoped ENNReal NNReal
/-- lem:local's characteristic flow (no external field). -/
@[expose] def IsSmoothCharFlow {d : ℕ} (s κ : ℝ) (f : ℝ → Phase d → ℝ) (a b : ℝ)
    (Φ : ℝ → Phase d → Phase d) : Prop :=
  IsSmoothCharFlowExt s κ (fun _ _ => 0) f a b Φ
end PalomarKR05
end
end
section
set_option autoImplicit false
@[expose] public section
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal
namespace PalomarKR05
/-- Configurations `𝐙 = (Z_1, …, Z_N) ∈ 𝔻^N` (𝔻 at l.119). -/
abbrev Config (d N : ℕ) := Fin N → Phase d
end PalomarKR05
end
end
section
set_option autoImplicit false
public section
noncomputable section
namespace PalomarKR05.LaneG
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal BoundedContinuousFunction
/-- The time `1 ∈ [0,1]`. -/
@[expose] def timeOne : Icc (0 : ℝ) 1 := ⟨1, Set.right_mem_Icc.mpr zero_le_one⟩
end PalomarKR05.LaneG
end
end
end
section
set_option autoImplicit false
@[expose] public section
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal
namespace PalomarKR05
/-- Pair field `𝐙 ↦ (v_i, c ∑_{j ≠ i} K(x_i - x_j))_i`. -/
noncomputable def pairField {d N : ℕ} (c : ℝ) (K : Pos d → Pos d) (Z : Config d N) : Config d N :=
  fun i => ((Z i).2, c • ∑ j ∈ Finset.univ.filter (· ≠ i), K ((Z i).1 - (Z j).1))
end PalomarKR05
end
end
section
set_option autoImplicit false
public section
namespace PalomarKR05
open MeasureTheory
/-- `eq:potential` (L88-89): `K_s(x) = x / |x|^{s+2}`. Value at `0` is `0`, watch W-1. -/
@[expose] noncomputable def rieszForce {d : ℕ} (s : ℝ) (x : Pos d) : Pos d :=
  (‖x‖ ^ (s + 2))⁻¹ • x
end PalomarKR05
end
end
section
set_option autoImplicit false
@[expose] public section
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal
namespace PalomarKR05
/-- eq:ode (l.92-95) with coupling `κ` (l.5773; `κ = 1` is eq:ode): normalization `κ/N`,
Riesz force `K_s`. -/
noncomputable def odeField {d N : ℕ} (s : ℝ) (κ : ℝ) : Config d N → Config d N :=
  pairField (κ / N) (rieszForce s)
end PalomarKR05
end
end
section
set_option autoImplicit false
@[expose] public section
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal
namespace PalomarKR05
/-- Distinct positions (`Ω_N`, l.971). -/
def NoCollision {d N : ℕ} (Z : Config d N) : Prop :=
  ∀ i j, i ≠ j → (Z i).1 ≠ (Z j).1
end PalomarKR05
end
end
section
set_option autoImplicit false
@[expose] public section
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal
namespace PalomarKR05
/-- `z` is a classical collision-free solution of `ż = F(z)` on `[0,T]` with `z 0 = Z₀`. -/
def IsCFSolution {d N : ℕ} (F : Config d N → Config d N) (T : ℝ) (Z₀ : Config d N)
    (z : ℝ → Config d N) : Prop :=
  z 0 = Z₀ ∧ (∀ t ∈ Icc (0 : ℝ) T, NoCollision (z t)) ∧
    ∀ t ∈ Icc (0 : ℝ) T, HasDerivWithinAt z (F (z t)) (Icc 0 T) t
end PalomarKR05
end
end
section
set_option autoImplicit false
@[expose] public section
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal
namespace PalomarKR05
/-- Existence together with uniqueness on `[0,T]` (the guard of `particlePath`).
For fields locally Lipschitz on `Ω_N` it is equivalent to `SurvivesOn`
(admission obligation `survivesUniquelyOn_iff_survivesOn`). -/
def SurvivesUniquelyOn {d N : ℕ} (F : Config d N → Config d N) (T : ℝ) (Z₀ : Config d N) : Prop :=
  ∃ z, IsCFSolution F T Z₀ z ∧ ∀ z', IsCFSolution F T Z₀ z' → EqOn z z' (Icc 0 T)
end PalomarKR05
end
end
section
set_option autoImplicit false
@[expose] public section
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal
namespace PalomarKR05
/-- The particle path on `[0,T]`: the unique collision-free solution, and the whole path equal to
zero otherwise (l.268, ruling R-B1). -/
noncomputable def particlePath {d N : ℕ} (F : Config d N → Config d N) (T : ℝ)
    (Z₀ : Config d N) : Icc (0 : ℝ) T → Config d N :=
  open Classical in
  if h : SurvivesUniquelyOn F T Z₀ then fun t => Classical.choose h t else fun _ => 0
end PalomarKR05
end
end
section
set_option autoImplicit false
public section
noncomputable section
namespace PalomarKR05.LaneG
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal BoundedContinuousFunction
/-- `𝔼_μ[φ(x_1(1))]` for the eq:ode particle path (normalization `1/N`, R-5). -/
@[expose] def expectFirstAtOne {d M : ℕ} (s : ℝ) (φ : Pos d → ℝ) (μ : Measure (Config d (M + 1))) :
    ℝ :=
  ∫ Z, φ ((particlePath (odeField s 1) 1 Z timeOne) 0).1 ∂μ
end PalomarKR05.LaneG
end
end
end
section
set_option autoImplicit false
public section
noncomputable section
namespace PalomarKR05.LaneG
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal BoundedContinuousFunction
/-- `q` is a probability density in `C_c^∞` (l.136, l.480-482). -/
@[expose] def IsCcProbDensity {α : Type*} [NormedAddCommGroup α] [NormedSpace ℝ α]
    [MeasureSpace α] (q : α → ℝ) : Prop :=
  ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) q ∧ HasCompactSupport q ∧ (∀ z, 0 ≤ q z) ∧ ∫ z, q z = 1
end PalomarKR05.LaneG
end
end
end
section
set_option autoImplicit false
public section
noncomputable section
namespace PalomarKR05.LaneG
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal BoundedContinuousFunction
/-- Law with density `q` with respect to Lebesgue measure (l.119 identification), on configuration
space `Config d N = (Phase d)^N`. The shared `PalomarKR05.densMeas` has the same body but is typed on
`Phase d` only, so it cannot carry `Q_N : Config d N → ℝ`; on `Phase d` the two agree
(`densLaw_eq_densMeas`, by `rfl`). -/
@[expose] def densLaw {α : Type*} [MeasureSpace α] (q : α → ℝ) : Measure α :=
  volume.withDensity fun z => ENNReal.ofReal (q z)
end PalomarKR05.LaneG
end
end
end
section
set_option autoImplicit false
public section
namespace PalomarKR05.LaneH
open MeasureTheory Filter Topology InformationTheory PalomarKR05
open PalomarKR05.LaneG (densLaw IsCcProbDensity timeOne expectFirstAtOne)
open scoped ENNReal NNReal ContDiff
open PalomarKR05.LaneG (densLaw IsCcProbDensity timeOne expectFirstAtOne)
/-- Probability density on a measure space. KEPT lane-local in v4.2: the frozen `PalomarKR05.IsProbDensity` is
stated on `Phase d` only, and this predicate is applied on `Config d N` and `Pos d`, so it cannot be replaced
(same body as `IsProbDensity`). -/
@[expose] def IsProbDens {α : Type*} [MeasureSpace α] (f : α → ℝ) : Prop :=
  (∀ z, 0 ≤ f z) ∧ Integrable f ∧ ∫ z, f z = 1
end PalomarKR05.LaneH
end
end
section
set_option autoImplicit false
public section
namespace PalomarKR05
open MeasureTheory Set
open scoped ENNReal NNReal
/-- Smooth rapidly decreasing solution on `[a,b]` of
`∂_t f + v·∇_x f + (κ F[f_t] + G_t)·∇_v f = 0`, `F = -g_s * ∇ρ`, `f(0) = f₀`. -/
structure IsSmoothRieszSolExt {d : ℕ} (s κ : ℝ) (G : ℝ → Pos d → Pos d) (f₀ : Phase d → ℝ)
    (a b : ℝ) (f : ℝ → Phase d → ℝ) : Prop where
  smooth : ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (Function.uncurry f) (Icc a b ×ˢ univ)
  initial : f 0 = f₀
  decay : ∀ k L : ℕ, ∃ C : ℝ, ∀ t ∈ Icc a b, ∀ z, ∀ j ≤ k,
    ‖z‖ ^ L * ‖iteratedFDeriv ℝ j (f t) z‖ ≤ C
  density_integrable : ∀ t ∈ Icc a b, ∀ x, Integrable (fun v => f t (x, v))
  force_integrable : ∀ t ∈ Icc a b, ∀ x,
    Integrable (fun y => rieszPotential s y • gradient (spatialDensity (f t)) (x - y))
  equation : ∀ t ∈ Icc a b, ∀ z, HasDerivWithinAt (fun u => f u z)
    (-(fderiv ℝ (f t) z (z.2, κ • rieszFieldSmooth s (f t) z.1 + G t z.1))) (Icc a b) t
private theorem smooth_ext_iff {d : ℕ} (s κ : ℝ) (G : ℝ → Pos d → Pos d) (f₀ : Phase d → ℝ) (a b : ℝ) (f : ℝ → Phase d → ℝ) :
    IsSmoothRieszSolExt s κ G f₀ a b f ↔ KineticRiesz.IsSmoothRieszSolExt s κ G f₀ a b f := by
  constructor
  · rintro ⟨h0,h1,h2,h3,h4,h5⟩; exact ⟨h0,h1,h2,h3,h4,h5⟩
  · rintro ⟨h0,h1,h2,h3,h4,h5⟩; exact ⟨h0,h1,h2,h3,h4,h5⟩

end PalomarKR05
end
end
section
set_option autoImplicit false
public section
namespace PalomarKR05
open MeasureTheory Set
open scoped ENNReal NNReal
/-- lem:local's class: no external field. -/
@[expose] def IsSmoothRieszSol {d : ℕ} (s κ : ℝ) (f₀ : Phase d → ℝ) (a b : ℝ)
    (f : ℝ → Phase d → ℝ) : Prop :=
  IsSmoothRieszSolExt s κ (fun _ _ => 0) f₀ a b f
private theorem smooth_iff {d : ℕ} (s κ : ℝ) (f₀ : Phase d → ℝ) (a b : ℝ) (f : ℝ → Phase d → ℝ) :
    IsSmoothRieszSol s κ f₀ a b f ↔ KineticRiesz.IsSmoothRieszSol s κ f₀ a b f := by
  simp only [IsSmoothRieszSol, KineticRiesz.IsSmoothRieszSol, PalomarKR05.smooth_ext_iff]

end PalomarKR05
end
end
section
set_option autoImplicit false
public section
namespace PalomarKR05.LaneH
open MeasureTheory Filter Topology InformationTheory PalomarKR05
open PalomarKR05.LaneG (densLaw IsCcProbDensity timeOne expectFirstAtOne)
open scoped ENNReal NNReal ContDiff
open PalomarKR05.LaneG (densLaw IsCcProbDensity timeOne expectFirstAtOne)
/-- R-6b (amended) self-contained form for the smooth class on `[a,b]` at unit coupling: membership plus
uniqueness ON `Icc a b`. Every statement below reads `f` only at times in `Icc a b` (W-6b). -/
@[expose] def IsUniqueSmoothSol {d : ℕ} (s : ℝ) (f₀ : Phase d → ℝ) (a b : ℝ) (f : ℝ → Phase d → ℝ) :
    Prop :=
  IsSmoothRieszSol s 1 f₀ a b f ∧
    ∀ f' : ℝ → Phase d → ℝ, IsSmoothRieszSol s 1 f₀ a b f' → ∀ t ∈ Set.Icc a b, f' t = f t
private theorem unique_iff {d : ℕ} (s : ℝ) (f₀ : Phase d → ℝ) (a b : ℝ) (f : ℝ → Phase d → ℝ) :
    IsUniqueSmoothSol s f₀ a b f ↔ KineticRiesz.LaneH.IsUniqueSmoothSol s f₀ a b f := by
  simp only [IsUniqueSmoothSol, KineticRiesz.LaneH.IsUniqueSmoothSol, PalomarKR05.smooth_iff]

end PalomarKR05.LaneH
end
end
section
set_option autoImplicit false
public section
namespace PalomarKR05.LaneH
open MeasureTheory Filter Topology InformationTheory PalomarKR05
open PalomarKR05.LaneG (densLaw IsCcProbDensity timeOne expectFirstAtOne)
open scoped ENNReal NNReal ContDiff
open PalomarKR05.LaneG (densLaw IsCcProbDensity timeOne expectFirstAtOne)
/-- `f° = law(C, P + U₋)` (eq:targetslow, l.7660) -/
@[expose] noncomputable def fCirc {d : ℕ} (c p : Pos d → ℝ) (G0 : Phase d → ℝ)
    (Uminus : Phase d → Pos d) (z : Phase d) : ℝ :=
  c z.1 * ∫ w, p (z.2 - Uminus w) * G0 w
end PalomarKR05.LaneH
end
end
section
set_option autoImplicit false
public section
namespace PalomarKR05.LaneH
open MeasureTheory Filter Topology InformationTheory PalomarKR05
open PalomarKR05.LaneG (densLaw IsCcProbDensity timeOne expectFirstAtOne)
open scoped ENNReal NNReal ContDiff
open PalomarKR05.LaneG (densLaw IsCcProbDensity timeOne expectFirstAtOne)
/-- `g⁰`: equal mixture of the laws of `(c_j + ℓ Y(0), p_j + U(0))` (l.7723) -/
@[expose] noncomputable def gZero {d L : ℕ} (G0 : Phase d → ℝ) (ℓ : ℝ)
    (ϖ : Fin L → Pos d × Pos d) (z : Phase d) : ℝ :=
  (1 / (L : ℝ)) * ∑ j, ℓ ^ (-(d : ℝ)) * G0 (ℓ⁻¹ • (z.1 - (ϖ j).1), z.2 - (ϖ j).2)
end PalomarKR05.LaneH
end
end
section
set_option autoImplicit false
public section
namespace PalomarKR05.LaneH
open MeasureTheory Filter Topology InformationTheory PalomarKR05
open PalomarKR05.LaneG (densLaw IsCcProbDensity timeOne expectFirstAtOne)
open scoped ENNReal NNReal ContDiff
open PalomarKR05.LaneG (densLaw IsCcProbDensity timeOne expectFirstAtOne)
/-- separation `8B` and eq:count with `L` in place of `N` (l.7677-7678, 6180) -/
@[expose] def CenterEvent {d L : ℕ} (B C₀ R₀ : ℝ) (ϖ : Fin L → Pos d × Pos d) : Prop :=
  (∀ i j, i ≠ j → 8 * B < ‖(ϖ i).1 - (ϖ j).1‖) ∧
  ∀ i, ∀ R, B ≤ R → R ≤ R₀ →
    ((Finset.univ.filter (fun l => l ≠ i ∧ ‖(ϖ l).1 - (ϖ i).1‖ ≤ R)).card : ℝ) ≤
      C₀ * ((L : ℝ) * R ^ d + Real.log L)
end PalomarKR05.LaneH
end
end
section
set_option autoImplicit false
public section
namespace PalomarKR05.LaneH
open MeasureTheory Filter Topology InformationTheory PalomarKR05
open PalomarKR05.LaneG (densLaw IsCcProbDensity timeOne expectFirstAtOne)
open scoped ENNReal NNReal ContDiff
open PalomarKR05.LaneG (densLaw IsCcProbDensity timeOne expectFirstAtOne)
/-- `π`: `L` independent restricted (center, boost) pairs conditioned on the event. W-H1: every statement
asserts `IsProbabilityMeasure π` as a conclusion. -/
@[expose] noncomputable def paramLaw {d : ℕ} (L : ℕ) (cη pη : Pos d → ℝ) (B C₀ R₀ : ℝ) :
    Measure (Fin L → Pos d × Pos d) :=
  ProbabilityTheory.cond (Measure.pi (fun _ : Fin L => (densLaw cη).prod (densLaw pη)))
    {ϖ | CenterEvent B C₀ R₀ ϖ}
end PalomarKR05.LaneH
end
end
section
set_option autoImplicit false
public section
namespace PalomarKR05.LaneH
open MeasureTheory Filter Topology InformationTheory PalomarKR05
open PalomarKR05.LaneG (densLaw IsCcProbDensity timeOne expectFirstAtOne)
open scoped ENNReal NNReal ContDiff
open PalomarKR05.LaneG (densLaw IsCcProbDensity timeOne expectFirstAtOne)
/-- restricted, renormalized density (l.7671) -/
@[expose] noncomputable def restrictDensity {d : ℕ} (r : ℝ) (c : Pos d → ℝ) (x : Pos d) : ℝ :=
  by classical exact
    (if ‖x‖ ≤ r then c x else 0) / ∫ y, (if ‖y‖ ≤ r then c y else 0)
end PalomarKR05.LaneH
end
end
section
set_option autoImplicit false
public section
namespace PalomarKR05.LaneH
open MeasureTheory Filter Topology InformationTheory PalomarKR05
open PalomarKR05.LaneG (densLaw IsCcProbDensity timeOne expectFirstAtOne)
open scoped ENNReal NNReal ContDiff
open PalomarKR05.LaneG (densLaw IsCcProbDensity timeOne expectFirstAtOne)
/-- restriction radius `1-η` (compact kind) or `η⁻¹` (positive kind) (l.7671) -/
@[expose] noncomputable def restrictRadius (positiveKind : Bool) (η : ℝ) : ℝ :=
  if positiveKind then η⁻¹ else 1 - η
end PalomarKR05.LaneH
end
end
section
set_option autoImplicit false
public section
namespace PalomarKR05.LaneH
open MeasureTheory Filter Topology InformationTheory PalomarKR05
open PalomarKR05.LaneG (densLaw IsCcProbDensity timeOne expectFirstAtOne)
open scoped ENNReal NNReal ContDiff
open PalomarKR05.LaneG (densLaw IsCcProbDensity timeOne expectFirstAtOne)
/-- `S` interchanges the first two coordinates (l.7284) -/
@[expose] def swapFirstTwo {d : ℕ} (hd : 2 ≤ d) (v : Pos d) : Pos d :=
  WithLp.toLp 2 (fun j => v (Equiv.swap (⟨0, by omega⟩ : Fin d) ⟨1, by omega⟩ j))
end PalomarKR05.LaneH
end
end
section
set_option autoImplicit false
public section
namespace PalomarKR05.LaneH
open MeasureTheory Filter Topology InformationTheory PalomarKR05
open PalomarKR05.LaneG (densLaw IsCcProbDensity timeOne expectFirstAtOne)
open scoped ENNReal NNReal ContDiff
open PalomarKR05.LaneG (densLaw IsCcProbDensity timeOne expectFirstAtOne)
/-- `S` acting on phase, `(x,v) ↦ (Sx,Sv)` -/
@[expose] def swapPhase {d : ℕ} (hd : 2 ≤ d) (z : Phase d) : Phase d :=
  (swapFirstTwo hd z.1, swapFirstTwo hd z.2)
end PalomarKR05.LaneH
end
end
section
set_option autoImplicit false
@[expose] public section
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal
namespace PalomarKR05
/-- `ρ_f(x) = ∫ f(x,v) dv` as a lower integral. -/
noncomputable def spatialDensityL {d : ℕ} (f : Phase d → ℝ) (x : Pos d) : ℝ≥0∞ :=
  ∫⁻ v, ENNReal.ofReal (f (x, v))
end PalomarKR05
end
end
section
set_option autoImplicit false
@[expose] public section
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal
namespace PalomarKR05
/-- `∬ g_s(x-y)₋ ρ(x) ρ(y)`. -/
noncomputable def interactionNeg {d : ℕ} (s : ℝ) (f : Phase d → ℝ) : ℝ≥0∞ :=
  ∫⁻ p : Pos d × Pos d, ENNReal.ofReal (-rieszPotential s (p.1 - p.2)) *
    spatialDensityL f p.1 * spatialDensityL f p.2
end PalomarKR05
end
end
section
set_option autoImplicit false
@[expose] public section
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal
namespace PalomarKR05
/-- `∬ g_s(x-y)₊ ρ(x) ρ(y)`. -/
noncomputable def interactionPos {d : ℕ} (s : ℝ) (f : Phase d → ℝ) : ℝ≥0∞ :=
  ∫⁻ p : Pos d × Pos d, ENNReal.ofReal (rieszPotential s (p.1 - p.2)) *
    spatialDensityL f p.1 * spatialDensityL f p.2
end PalomarKR05
end
end
section
set_option autoImplicit false
@[expose] public section
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal
namespace PalomarKR05
/-- `∫ |v|² f`. -/
noncomputable def kineticPart {d : ℕ} (f : Phase d → ℝ) : ℝ≥0∞ :=
  ∫⁻ z, ENNReal.ofReal (‖z.2‖ ^ 2 * f z)
end PalomarKR05
end
end
section
set_option autoImplicit false
@[expose] public section
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal
namespace PalomarKR05
/-- "`H(f)` is finite" (l.389, l.411): all three parts are finite. -/
def VlasovEnergyFinite {d : ℕ} (s : ℝ) (f : Phase d → ℝ) : Prop :=
  kineticPart f < ⊤ ∧ interactionPos s f < ⊤ ∧ interactionNeg s f < ⊤
end PalomarKR05
end
end
section
set_option autoImplicit false
@[expose] public section
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal
namespace PalomarKR05
/-- The measure with density `f` (identification of l.119). -/
noncomputable def densMeas {d : ℕ} (f : Phase d → ℝ) : Measure (Phase d) :=
  volume.withDensity fun z => ENNReal.ofReal (f z)
end PalomarKR05
end
end
section
set_option autoImplicit false
@[expose] public section
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal
namespace PalomarKR05
/-- `f^{⊗N}` as a measure on `𝔻^N` (`P_t = f_t^{⊗N}`, l.166). -/
noncomputable def prodLaw {d : ℕ} (f : Phase d → ℝ) (N : ℕ) : Measure (Config d N) :=
  Measure.pi fun _ : Fin N => densMeas f
end PalomarKR05
end
end
section
set_option autoImplicit false
@[expose] public section
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal
namespace PalomarKR05
/-- `H(f)` (l.105). Meaningful only under `VlasovEnergyFinite`, which every predicate using it
carries (ruling R-4). -/
noncomputable def vlasovEnergy {d : ℕ} (s : ℝ) (f : Phase d → ℝ) : ℝ :=
  ((kineticPart f).toReal + ((interactionPos s f).toReal - (interactionNeg s f).toReal)) / 2
end PalomarKR05
end
end
section
set_option autoImplicit false
public section
namespace PalomarKR05.LaneH
open MeasureTheory Filter Topology InformationTheory PalomarKR05
open PalomarKR05.LaneG (densLaw IsCcProbDensity timeOne expectFirstAtOne)
open scoped ENNReal NNReal ContDiff
open PalomarKR05.LaneG (densLaw IsCcProbDensity timeOne expectFirstAtOne)
/-- lem:gavg, ∀-packet form (RULED strengthening admissible per C; helper, not the anchor) -/
theorem lem_gavg_v3 (d : ℕ) (hd : 2 ≤ d) (s : ℝ) (hs : 0 < s) (hsd : s < d)
    -- the packet of lem:packet (context, l.7656): exactly lem_packet's conclusion clauses (variance clause omitted)
    (G : ℝ → Phase d → ℝ) (Φ : ℝ → Phase d → Phase d) (Uplus Uminus : Phase d → Pos d)
    (hG0 : ContDiff ℝ ∞ (G 0) ∧ HasCompactSupport (G 0) ∧ IsProbDensity (G 0))
    (hG : ∀ a b : ℝ, a ≤ 0 → 0 ≤ b → IsUniqueSmoothSol s (G 0) a b G ∧ IsSmoothCharFlow s 1 G a b Φ)
    (hρ : ∃ C : ℝ, ∀ t x, |spatialDensity (G t) x| ≤ C * (1 + |t|) ^ (-(d : ℝ)))
    (hM : ∃ M : ℝ, ∀ z ∈ tsupport (G 0), ∀ t, ‖(Φ t z).2‖ ≤ M)
    (hUp : TendstoUniformlyOn (fun t z => (Φ t z).2) Uplus atTop (tsupport (G 0)))
    (hUm : TendstoUniformlyOn (fun t z => (Φ t z).2) Uminus atBot (tsupport (G 0)))
    (hUpm : AEMeasurable Uplus (densMeas (G 0))) (hUmi : Integrable Uminus (densMeas (G 0)))
    (hlaw : (densMeas (G 0)).map Uminus = (densMeas (G 0)).map (fun z => swapFirstTwo hd (Uplus z)))
    (hmean : ∫ z, Uminus z ∂(densMeas (G 0)) = 0)
    -- the radial densities c, p of one of the two kinds (l.7659-7660)
    (positiveKind : Bool) (c p : Pos d → ℝ)
    (hcp : (∀ q ∈ ({c, p} : Set (Pos d → ℝ)), IsProbDens q ∧
        (∀ x y : Pos d, ‖x‖ = ‖y‖ → q x = q y) ∧
        (positiveKind = false → ContDiff ℝ ∞ q ∧ (∀ x, ‖x‖ < 1 → 0 < q x) ∧
            ∀ x, 1 ≤ ‖x‖ → q x = 0) ∧
        (positiveKind = true → ∃ κ : ℝ, ∀ x, q x = κ * Real.exp (-Real.sqrt (1 + ‖x‖ ^ 2)))))
    -- the exponent D of B = L^{-D} (l.7676)
    (D : ℝ) (hD : 1 / (d : ℝ) < D ∧ D < 1 / s) :
    ∃ C₀ : ℝ → ℝ, (∀ η : ℝ, 0 < C₀ η) ∧
    -- (U) supports in a common compact K_η ⊆ {f° > 0} and the supremum bound C_{η,A} L^{d/s-1}
    (∀ η : ℝ, 0 < η → η < 1 → ∃ K : Set (Phase d), IsCompact K ∧
      K ⊆ {z | 0 < fCirc c p (G 0) Uminus z} ∧
      ∃ A₀ : ℝ, 1 < A₀ ∧ ∀ A : ℝ, A₀ ≤ A → ∃ CηA : ℝ, ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L →
        let ℓ : ℝ := (L : ℝ) ^ (-1 / s)
        let h : ℝ := A * ℓ
        let π := paramLaw L (restrictDensity (restrictRadius positiveKind η) c)
          (restrictDensity (restrictRadius positiveKind η) p) ((L : ℝ) ^ (-D)) (C₀ η)
          (2 * restrictRadius positiveKind η + 1)
        IsProbabilityMeasure π ∧
        ∃ sol : (Fin L → Pos d × Pos d) → ℝ → Phase d → ℝ,
          (∀ᵐ ϖ ∂π, IsUniqueSmoothSol s (gZero (G 0) ℓ ϖ) (-h) h (sol ϖ)) ∧
          Measurable (fun q : (Fin L → Pos d × Pos d) × Set.Icc (-h) h × Phase d =>
            sol q.1 q.2.1 q.2.2) ∧
          (∀ᵐ ϖ ∂π, tsupport (sol ϖ (-h)) ⊆ K ∧
             tsupport (fun z => sol ϖ h (swapPhase hd z)) ⊆ K) ∧
          (∀ᵐ ϖ ∂π, ∀ z, sol ϖ (-h) z ≤
              CηA * (L : ℝ) ^ ((d : ℝ) / s - 1) * fCirc c p (G 0) Uminus z ∧
            sol ϖ h (swapPhase hd z) ≤
              CηA * (L : ℝ) ^ ((d : ℝ) / s - 1) * fCirc c p (G 0) Uminus z)) ∧
    -- (L) the iterated limits: η ↓ 0, then A → ∞, then L → ∞
    (∀ k : ℕ, ∀ ε : ℝ, 0 < ε → ∃ η₀ : ℝ, 0 < η₀ ∧ ∀ η : ℝ, 0 < η → η < η₀ →
      ∃ A₀ : ℝ, 1 < A₀ ∧ ∀ A : ℝ, A₀ ≤ A → ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L →
        let ℓ : ℝ := (L : ℝ) ^ (-1 / s)
        let h : ℝ := A * ℓ
        let π := paramLaw L (restrictDensity (restrictRadius positiveKind η) c)
          (restrictDensity (restrictRadius positiveKind η) p) ((L : ℝ) ^ (-D)) (C₀ η)
          (2 * restrictRadius positiveKind η + 1)
        IsProbabilityMeasure π ∧
        ∃ sol : (Fin L → Pos d × Pos d) → ℝ → Phase d → ℝ,
          (∀ᵐ ϖ ∂π, IsUniqueSmoothSol s (gZero (G 0) ℓ ϖ) (-h) h (sol ϖ)) ∧
          Measurable (fun q : (Fin L → Pos d × Pos d) × Set.Icc (-h) h × Phase d =>
            sol q.1 q.2.1 q.2.2) ∧
          let g : (Fin L → Pos d × Pos d) × Bool → Phase d → ℝ := fun ϖ =>
            if ϖ.2 then (fun z => sol ϖ.1 h (swapPhase hd z)) else sol ϖ.1 (-h)
          let PL := π.prod (ProbabilityTheory.uniformOn (Set.univ : Set Bool))
          VlasovEnergyFinite s (fCirc c p (G 0) Uminus) ∧
          (∀ᵐ ϖ ∂PL, VlasovEnergyFinite s (g ϖ)) ∧
          Measurable (fun ϖ => vlasovEnergy s (g ϖ)) ∧
          Measurable (fun ϖ => Measure.pi fun _ : Fin k => densMeas (g ϖ)) ∧
          (∀ z, ∫⁻ ϖ, ENNReal.ofReal (g ϖ z) ∂PL ≤ ENNReal.ofReal ((1 + ε) * fCirc c p (G 0) Uminus z)) ∧
          klDiv (PL.bind (fun ϖ => Measure.pi fun _ : Fin k => densMeas (g ϖ)))
            (prodLaw (fCirc c p (G 0) Uminus) k) ≤ ENNReal.ofReal ε ∧
          ∫⁻ ϖ, ‖vlasovEnergy s (g ϖ) - vlasovEnergy s (fCirc c p (G 0) Uminus)‖ₑ ∂PL ≤
            ENNReal.ofReal ε) :=
  by
    first | exact KineticRiesz.LaneH.lem_gavg_v3 | (apply KineticRiesz.LaneH.lem_gavg_v3 <;> assumption) | (simp only [PalomarKR05.smooth_ext_iff, PalomarKR05.smooth_iff, PalomarKR05.LaneH.unique_iff] at *; apply KineticRiesz.LaneH.lem_gavg_v3 <;> assumption)
end PalomarKR05.LaneH
end
end
section
set_option autoImplicit false
public section
namespace PalomarKR05.LaneH
open MeasureTheory Filter Topology InformationTheory PalomarKR05
open PalomarKR05.LaneG (densLaw IsCcProbDensity timeOne expectFirstAtOne)
open scoped ENNReal NNReal ContDiff
open PalomarKR05.LaneG (densLaw IsCcProbDensity timeOne expectFirstAtOne)
/-- lem:gavg, literal contextual form (R-H5 default anchor): the packet is lem:packet's (same witnesses) -/
theorem lem_gavg_literal_v3 (d : ℕ) (hd : 2 ≤ d) (s : ℝ) (hs : 0 < s) (hsd : s < d) :
    ∃ G : ℝ → Phase d → ℝ, ∃ Φ : ℝ → Phase d → Phase d, ∃ Uplus Uminus : Phase d → Pos d,
      ContDiff ℝ ∞ (G 0) ∧ HasCompactSupport (G 0) ∧ IsProbDensity (G 0) ∧
      (∀ a b : ℝ, a ≤ 0 → 0 ≤ b → IsUniqueSmoothSol s (G 0) a b G ∧ IsSmoothCharFlow s 1 G a b Φ) ∧
      (∃ C : ℝ, ∀ t x, |spatialDensity (G t) x| ≤ C * (1 + |t|) ^ (-(d : ℝ))) ∧
      (∃ M : ℝ, ∀ z ∈ tsupport (G 0), ∀ t, ‖(Φ t z).2‖ ≤ M) ∧
      TendstoUniformlyOn (fun t z => (Φ t z).2) Uplus atTop (tsupport (G 0)) ∧
      TendstoUniformlyOn (fun t z => (Φ t z).2) Uminus atBot (tsupport (G 0)) ∧
      AEMeasurable Uplus (densMeas (G 0)) ∧ Integrable Uminus (densMeas (G 0)) ∧
      (densMeas (G 0)).map Uminus = (densMeas (G 0)).map (fun z => swapFirstTwo hd (Uplus z)) ∧
      ∫ z, Uminus z ∂(densMeas (G 0)) = 0 ∧
      Integrable (fun z => (Uminus z ⟨0, by omega⟩) ^ 2) (densMeas (G 0)) ∧
      Integrable (fun z => (Uminus z ⟨1, by omega⟩) ^ 2) (densMeas (G 0)) ∧
      ∫ z, (Uminus z ⟨0, by omega⟩) ^ 2 ∂(densMeas (G 0)) ≠
        ∫ z, (Uminus z ⟨1, by omega⟩) ^ 2 ∂(densMeas (G 0)) ∧
      ∀ positiveKind : Bool, ∀ c p : Pos d → ℝ,
      (∀ q ∈ ({c, p} : Set (Pos d → ℝ)), IsProbDens q ∧
        (∀ x y : Pos d, ‖x‖ = ‖y‖ → q x = q y) ∧
        (positiveKind = false → ContDiff ℝ ∞ q ∧ (∀ x, ‖x‖ < 1 → 0 < q x) ∧
            ∀ x, 1 ≤ ‖x‖ → q x = 0) ∧
        (positiveKind = true → ∃ κ : ℝ, ∀ x, q x = κ * Real.exp (-Real.sqrt (1 + ‖x‖ ^ 2)))) →
      ∀ D : ℝ, 1 / (d : ℝ) < D ∧ D < 1 / s →
      ∃ C₀ : ℝ → ℝ, (∀ η : ℝ, 0 < C₀ η) ∧
      -- (U) supports in a common compact K_η ⊆ {f° > 0} and the supremum bound C_{η,A} L^{d/s-1}
      (∀ η : ℝ, 0 < η → η < 1 → ∃ K : Set (Phase d), IsCompact K ∧
        K ⊆ {z | 0 < fCirc c p (G 0) Uminus z} ∧
        ∃ A₀ : ℝ, 1 < A₀ ∧ ∀ A : ℝ, A₀ ≤ A → ∃ CηA : ℝ, ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L →
          let ℓ : ℝ := (L : ℝ) ^ (-1 / s)
          let h : ℝ := A * ℓ
          let π := paramLaw L (restrictDensity (restrictRadius positiveKind η) c)
            (restrictDensity (restrictRadius positiveKind η) p) ((L : ℝ) ^ (-D)) (C₀ η)
            (2 * restrictRadius positiveKind η + 1)
          IsProbabilityMeasure π ∧
          ∃ sol : (Fin L → Pos d × Pos d) → ℝ → Phase d → ℝ,
            (∀ᵐ ϖ ∂π, IsUniqueSmoothSol s (gZero (G 0) ℓ ϖ) (-h) h (sol ϖ)) ∧
            Measurable (fun q : (Fin L → Pos d × Pos d) × Set.Icc (-h) h × Phase d =>
              sol q.1 q.2.1 q.2.2) ∧
            (∀ᵐ ϖ ∂π, tsupport (sol ϖ (-h)) ⊆ K ∧
               tsupport (fun z => sol ϖ h (swapPhase hd z)) ⊆ K) ∧
            (∀ᵐ ϖ ∂π, ∀ z, sol ϖ (-h) z ≤
                CηA * (L : ℝ) ^ ((d : ℝ) / s - 1) * fCirc c p (G 0) Uminus z ∧
              sol ϖ h (swapPhase hd z) ≤
                CηA * (L : ℝ) ^ ((d : ℝ) / s - 1) * fCirc c p (G 0) Uminus z)) ∧
      -- (L) the iterated limits: η ↓ 0, then A → ∞, then L → ∞
      (∀ k : ℕ, ∀ ε : ℝ, 0 < ε → ∃ η₀ : ℝ, 0 < η₀ ∧ ∀ η : ℝ, 0 < η → η < η₀ →
        ∃ A₀ : ℝ, 1 < A₀ ∧ ∀ A : ℝ, A₀ ≤ A → ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L →
          let ℓ : ℝ := (L : ℝ) ^ (-1 / s)
          let h : ℝ := A * ℓ
          let π := paramLaw L (restrictDensity (restrictRadius positiveKind η) c)
            (restrictDensity (restrictRadius positiveKind η) p) ((L : ℝ) ^ (-D)) (C₀ η)
            (2 * restrictRadius positiveKind η + 1)
          IsProbabilityMeasure π ∧
          ∃ sol : (Fin L → Pos d × Pos d) → ℝ → Phase d → ℝ,
            (∀ᵐ ϖ ∂π, IsUniqueSmoothSol s (gZero (G 0) ℓ ϖ) (-h) h (sol ϖ)) ∧
            Measurable (fun q : (Fin L → Pos d × Pos d) × Set.Icc (-h) h × Phase d =>
              sol q.1 q.2.1 q.2.2) ∧
            let g : (Fin L → Pos d × Pos d) × Bool → Phase d → ℝ := fun ϖ =>
              if ϖ.2 then (fun z => sol ϖ.1 h (swapPhase hd z)) else sol ϖ.1 (-h)
            let PL := π.prod (ProbabilityTheory.uniformOn (Set.univ : Set Bool))
            VlasovEnergyFinite s (fCirc c p (G 0) Uminus) ∧
            (∀ᵐ ϖ ∂PL, VlasovEnergyFinite s (g ϖ)) ∧
            Measurable (fun ϖ => vlasovEnergy s (g ϖ)) ∧
            Measurable (fun ϖ => Measure.pi fun _ : Fin k => densMeas (g ϖ)) ∧
            (∀ z, ∫⁻ ϖ, ENNReal.ofReal (g ϖ z) ∂PL ≤ ENNReal.ofReal ((1 + ε) * fCirc c p (G 0) Uminus z)) ∧
            klDiv (PL.bind (fun ϖ => Measure.pi fun _ : Fin k => densMeas (g ϖ)))
              (prodLaw (fCirc c p (G 0) Uminus) k) ≤ ENNReal.ofReal ε ∧
            ∫⁻ ϖ, ‖vlasovEnergy s (g ϖ) - vlasovEnergy s (fCirc c p (G 0) Uminus)‖ₑ ∂PL ≤
              ENNReal.ofReal ε) :=
  by
    first | exact KineticRiesz.LaneH.lem_gavg_literal_v3 | (apply KineticRiesz.LaneH.lem_gavg_literal_v3 <;> assumption) | (simp only [PalomarKR05.smooth_ext_iff, PalomarKR05.smooth_iff, PalomarKR05.LaneH.unique_iff] at *; apply KineticRiesz.LaneH.lem_gavg_literal_v3 <;> assumption)
end PalomarKR05.LaneH
end
end
section
set_option autoImplicit false
public section
namespace PalomarKR05.LaneH
open MeasureTheory Filter Topology InformationTheory PalomarKR05
open PalomarKR05.LaneG (densLaw IsCcProbDensity timeOne expectFirstAtOne)
open scoped ENNReal NNReal ContDiff
open PalomarKR05.LaneG (densLaw IsCcProbDensity timeOne expectFirstAtOne)
/-- composition witness: the ∀-packet form together with `lem_packet` yields the literal form (sorry-free body). -/
theorem lem_gavg_literal_of_forall_v3 (d : ℕ) (hd : 2 ≤ d) (s : ℝ) (hs : 0 < s) (hsd : s < d) :
    ∃ G : ℝ → Phase d → ℝ, ∃ Φ : ℝ → Phase d → Phase d, ∃ Uplus Uminus : Phase d → Pos d,
      ContDiff ℝ ∞ (G 0) ∧ HasCompactSupport (G 0) ∧ IsProbDensity (G 0) ∧
      (∀ a b : ℝ, a ≤ 0 → 0 ≤ b → IsUniqueSmoothSol s (G 0) a b G ∧ IsSmoothCharFlow s 1 G a b Φ) ∧
      (∃ C : ℝ, ∀ t x, |spatialDensity (G t) x| ≤ C * (1 + |t|) ^ (-(d : ℝ))) ∧
      (∃ M : ℝ, ∀ z ∈ tsupport (G 0), ∀ t, ‖(Φ t z).2‖ ≤ M) ∧
      TendstoUniformlyOn (fun t z => (Φ t z).2) Uplus atTop (tsupport (G 0)) ∧
      TendstoUniformlyOn (fun t z => (Φ t z).2) Uminus atBot (tsupport (G 0)) ∧
      AEMeasurable Uplus (densMeas (G 0)) ∧ Integrable Uminus (densMeas (G 0)) ∧
      (densMeas (G 0)).map Uminus = (densMeas (G 0)).map (fun z => swapFirstTwo hd (Uplus z)) ∧
      ∫ z, Uminus z ∂(densMeas (G 0)) = 0 ∧
      Integrable (fun z => (Uminus z ⟨0, by omega⟩) ^ 2) (densMeas (G 0)) ∧
      Integrable (fun z => (Uminus z ⟨1, by omega⟩) ^ 2) (densMeas (G 0)) ∧
      ∫ z, (Uminus z ⟨0, by omega⟩) ^ 2 ∂(densMeas (G 0)) ≠
        ∫ z, (Uminus z ⟨1, by omega⟩) ^ 2 ∂(densMeas (G 0)) ∧
      ∀ positiveKind : Bool, ∀ c p : Pos d → ℝ,
      (∀ q ∈ ({c, p} : Set (Pos d → ℝ)), IsProbDens q ∧
        (∀ x y : Pos d, ‖x‖ = ‖y‖ → q x = q y) ∧
        (positiveKind = false → ContDiff ℝ ∞ q ∧ (∀ x, ‖x‖ < 1 → 0 < q x) ∧
            ∀ x, 1 ≤ ‖x‖ → q x = 0) ∧
        (positiveKind = true → ∃ κ : ℝ, ∀ x, q x = κ * Real.exp (-Real.sqrt (1 + ‖x‖ ^ 2)))) →
      ∀ D : ℝ, 1 / (d : ℝ) < D ∧ D < 1 / s →
      ∃ C₀ : ℝ → ℝ, (∀ η : ℝ, 0 < C₀ η) ∧
      -- (U) supports in a common compact K_η ⊆ {f° > 0} and the supremum bound C_{η,A} L^{d/s-1}
      (∀ η : ℝ, 0 < η → η < 1 → ∃ K : Set (Phase d), IsCompact K ∧
        K ⊆ {z | 0 < fCirc c p (G 0) Uminus z} ∧
        ∃ A₀ : ℝ, 1 < A₀ ∧ ∀ A : ℝ, A₀ ≤ A → ∃ CηA : ℝ, ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L →
          let ℓ : ℝ := (L : ℝ) ^ (-1 / s)
          let h : ℝ := A * ℓ
          let π := paramLaw L (restrictDensity (restrictRadius positiveKind η) c)
            (restrictDensity (restrictRadius positiveKind η) p) ((L : ℝ) ^ (-D)) (C₀ η)
            (2 * restrictRadius positiveKind η + 1)
          IsProbabilityMeasure π ∧
          ∃ sol : (Fin L → Pos d × Pos d) → ℝ → Phase d → ℝ,
            (∀ᵐ ϖ ∂π, IsUniqueSmoothSol s (gZero (G 0) ℓ ϖ) (-h) h (sol ϖ)) ∧
            Measurable (fun q : (Fin L → Pos d × Pos d) × Set.Icc (-h) h × Phase d =>
              sol q.1 q.2.1 q.2.2) ∧
            (∀ᵐ ϖ ∂π, tsupport (sol ϖ (-h)) ⊆ K ∧
               tsupport (fun z => sol ϖ h (swapPhase hd z)) ⊆ K) ∧
            (∀ᵐ ϖ ∂π, ∀ z, sol ϖ (-h) z ≤
                CηA * (L : ℝ) ^ ((d : ℝ) / s - 1) * fCirc c p (G 0) Uminus z ∧
              sol ϖ h (swapPhase hd z) ≤
                CηA * (L : ℝ) ^ ((d : ℝ) / s - 1) * fCirc c p (G 0) Uminus z)) ∧
      -- (L) the iterated limits: η ↓ 0, then A → ∞, then L → ∞
      (∀ k : ℕ, ∀ ε : ℝ, 0 < ε → ∃ η₀ : ℝ, 0 < η₀ ∧ ∀ η : ℝ, 0 < η → η < η₀ →
        ∃ A₀ : ℝ, 1 < A₀ ∧ ∀ A : ℝ, A₀ ≤ A → ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L →
          let ℓ : ℝ := (L : ℝ) ^ (-1 / s)
          let h : ℝ := A * ℓ
          let π := paramLaw L (restrictDensity (restrictRadius positiveKind η) c)
            (restrictDensity (restrictRadius positiveKind η) p) ((L : ℝ) ^ (-D)) (C₀ η)
            (2 * restrictRadius positiveKind η + 1)
          IsProbabilityMeasure π ∧
          ∃ sol : (Fin L → Pos d × Pos d) → ℝ → Phase d → ℝ,
            (∀ᵐ ϖ ∂π, IsUniqueSmoothSol s (gZero (G 0) ℓ ϖ) (-h) h (sol ϖ)) ∧
            Measurable (fun q : (Fin L → Pos d × Pos d) × Set.Icc (-h) h × Phase d =>
              sol q.1 q.2.1 q.2.2) ∧
            let g : (Fin L → Pos d × Pos d) × Bool → Phase d → ℝ := fun ϖ =>
              if ϖ.2 then (fun z => sol ϖ.1 h (swapPhase hd z)) else sol ϖ.1 (-h)
            let PL := π.prod (ProbabilityTheory.uniformOn (Set.univ : Set Bool))
            VlasovEnergyFinite s (fCirc c p (G 0) Uminus) ∧
            (∀ᵐ ϖ ∂PL, VlasovEnergyFinite s (g ϖ)) ∧
            Measurable (fun ϖ => vlasovEnergy s (g ϖ)) ∧
            Measurable (fun ϖ => Measure.pi fun _ : Fin k => densMeas (g ϖ)) ∧
            (∀ z, ∫⁻ ϖ, ENNReal.ofReal (g ϖ z) ∂PL ≤ ENNReal.ofReal ((1 + ε) * fCirc c p (G 0) Uminus z)) ∧
            klDiv (PL.bind (fun ϖ => Measure.pi fun _ : Fin k => densMeas (g ϖ)))
              (prodLaw (fCirc c p (G 0) Uminus) k) ≤ ENNReal.ofReal ε ∧
            ∫⁻ ϖ, ‖vlasovEnergy s (g ϖ) - vlasovEnergy s (fCirc c p (G 0) Uminus)‖ₑ ∂PL ≤
              ENNReal.ofReal ε) :=
  by
    first | exact KineticRiesz.LaneH.lem_gavg_literal_of_forall_v3 | (apply KineticRiesz.LaneH.lem_gavg_literal_of_forall_v3 <;> assumption) | (simp only [PalomarKR05.smooth_ext_iff, PalomarKR05.smooth_iff, PalomarKR05.LaneH.unique_iff] at *; apply KineticRiesz.LaneH.lem_gavg_literal_of_forall_v3 <;> assumption)
end PalomarKR05.LaneH
end
end
section
set_option autoImplicit false
public section
namespace PalomarKR05.LaneH
open MeasureTheory Filter Topology InformationTheory PalomarKR05
open PalomarKR05.LaneG (densLaw IsCcProbDensity timeOne expectFirstAtOne)
open scoped ENNReal NNReal ContDiff
open PalomarKR05.LaneG (densLaw IsCcProbDensity timeOne expectFirstAtOne)
/-- lem:packet; "defined for all real times" = on every [a,b] ∋ 0, with R-6b uniqueness there -/
theorem lem_packet (d : ℕ) (hd : 2 ≤ d) (s : ℝ) (hs : 0 < s) (hsd : s < d) :
    ∃ G : ℝ → Phase d → ℝ, ∃ Φ : ℝ → Phase d → Phase d, ∃ Uplus Uminus : Phase d → Pos d,
      ContDiff ℝ ∞ (G 0) ∧ HasCompactSupport (G 0) ∧ IsProbDensity (G 0) ∧
      (∀ a b : ℝ, a ≤ 0 → 0 ≤ b → IsUniqueSmoothSol s (G 0) a b G ∧ IsSmoothCharFlow s 1 G a b Φ) ∧
      (∃ C : ℝ, ∀ t x, |spatialDensity (G t) x| ≤ C * (1 + |t|) ^ (-(d : ℝ))) ∧
      (∃ M : ℝ, ∀ z ∈ tsupport (G 0), ∀ t, ‖(Φ t z).2‖ ≤ M) ∧
      TendstoUniformlyOn (fun t z => (Φ t z).2) Uplus atTop (tsupport (G 0)) ∧
      TendstoUniformlyOn (fun t z => (Φ t z).2) Uminus atBot (tsupport (G 0)) ∧
      AEMeasurable Uplus (densMeas (G 0)) ∧ Integrable Uminus (densMeas (G 0)) ∧
      (densMeas (G 0)).map Uminus = (densMeas (G 0)).map (fun z => swapFirstTwo hd (Uplus z)) ∧
      ∫ z, Uminus z ∂(densMeas (G 0)) = 0 ∧
      Integrable (fun z => (Uminus z ⟨0, by omega⟩) ^ 2) (densMeas (G 0)) ∧
      Integrable (fun z => (Uminus z ⟨1, by omega⟩) ^ 2) (densMeas (G 0)) ∧
      ∫ z, (Uminus z ⟨0, by omega⟩) ^ 2 ∂(densMeas (G 0)) ≠
        ∫ z, (Uminus z ⟨1, by omega⟩) ^ 2 ∂(densMeas (G 0)) :=
  by
    first | exact KineticRiesz.LaneH.lem_packet | (apply KineticRiesz.LaneH.lem_packet <;> assumption) | (simp only [PalomarKR05.smooth_ext_iff, PalomarKR05.smooth_iff, PalomarKR05.LaneH.unique_iff] at *; apply KineticRiesz.LaneH.lem_packet <;> assumption)
end PalomarKR05.LaneH
end
end
section
set_option autoImplicit false
public section
namespace PalomarKR05
open MeasureTheory
/-- Free flow `(x, v) ↦ (x + t v, v)`. -/
@[expose] def freeFlow {d : ℕ} (t : ℝ) (z : Phase d) : Phase d := (z.1 + t • z.2, z.2)
end PalomarKR05
end
end
section
set_option autoImplicit false
public section
namespace PalomarKR05
open MeasureTheory Set
open scoped ENNReal NNReal
/-- Backward smooth lifespan: sup of `a ≥ 0` with a smooth solution on `[-a,0]`. -/
@[expose] noncomputable def smoothLifespanBwd {d : ℕ} (s κ : ℝ) (f₀ : Phase d → ℝ) : ℝ≥0∞ :=
  ⨆ (a : ℝ≥0) (_ : ∃ f, IsSmoothRieszSol s κ f₀ (-(a : ℝ)) 0 f), (a : ℝ≥0∞)
private theorem bwd_eq {d : ℕ} (s κ : ℝ) (f₀ : Phase d → ℝ) :
    smoothLifespanBwd s κ f₀ = KineticRiesz.smoothLifespanBwd s κ f₀ := by
  simp only [smoothLifespanBwd, KineticRiesz.smoothLifespanBwd, PalomarKR05.smooth_iff]

end PalomarKR05
end
end
section
set_option autoImplicit false
public section
namespace PalomarKR05
open MeasureTheory Set
open scoped ENNReal NNReal
/-- Forward smooth lifespan: sup of `b ≥ 0` with a smooth solution on `[0,b]`. -/
@[expose] noncomputable def smoothLifespanFwd {d : ℕ} (s κ : ℝ) (f₀ : Phase d → ℝ) : ℝ≥0∞ :=
  ⨆ (b : ℝ≥0) (_ : ∃ f, IsSmoothRieszSol s κ f₀ 0 b f), (b : ℝ≥0∞)
private theorem fwd_eq {d : ℕ} (s κ : ℝ) (f₀ : Phase d → ℝ) :
    smoothLifespanFwd s κ f₀ = KineticRiesz.smoothLifespanFwd s κ f₀ := by
  simp only [smoothLifespanFwd, KineticRiesz.smoothLifespanFwd, PalomarKR05.smooth_iff]

end PalomarKR05
end
end
section
set_option autoImplicit false
public section
namespace PalomarKR05
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal SchwartzMap
/-- lem:local (source l.9599-9607; proof l.9608-9838), candidate v3 for freezing.
Rulings: R-A1 (literal "fixed finite interval containing zero": `[a,b]` with `a ≤ 0 ≤ b`),
R-A2 (`d = 1` allowed for `s > 0`), R-A3 (every coupling `κ`), R-A8 (two-sided local existence
on `[-τ,τ]` and backward lifespan, a ruled strengthening), R-A13 ("divergence" = unboundedness
on the lifespan), D-1 fix (clauses (1b) and (2) take `a ≤ 0 → 0 ≤ b`), R-6b amended template
for (1a), (3b) and (4). CONCL reads `f`, `Φ` only at times in the class interval (W-6b).
R-A14 concerns rem:stability only; R-A15 (`s < d - 1` standing) concerns App. B.1-B.2 only;
lem:local has its own range (l.9594, l.9600). The body is a candidate `sorry`. -/
theorem lem_local {d : ℕ} (s : ℝ) (hs : (0 < s ∧ s < d) ∨ (s = 0 ∧ 2 ≤ d))
    (f₀ : Phase d → ℝ) (hf₀ : IsProbDensity f₀)
    (hreg : (ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f₀ ∧ HasCompactSupport f₀) ∨
      ∃ φ : 𝓢(Phase d, ℝ), ⇑φ = f₀) :
    -- (1) unique local smooth rapidly decreasing solution, every fixed coupling
    (∀ κ : ℝ, (∃ τ : ℝ, 0 < τ ∧ ∃ f, IsSmoothRieszSol s κ f₀ (-τ) τ f ∧
        ∀ f', IsSmoothRieszSol s κ f₀ (-τ) τ f' → ∀ t ∈ Icc (-τ) τ, f' t = f t) ∧
      ∀ (a b : ℝ), a ≤ 0 → 0 ≤ b → ∀ (f f' : ℝ → Phase d → ℝ), IsSmoothRieszSol s κ f₀ a b f →
        IsSmoothRieszSol s κ f₀ a b f' → ∀ t ∈ Icc a b, f t = f' t) ∧
    -- (2) compact support locally uniformly in time
    (HasCompactSupport f₀ → ∀ (κ a b : ℝ), a ≤ 0 → 0 ≤ b →
      ∀ (f : ℝ → Phase d → ℝ), IsSmoothRieszSol s κ f₀ a b f → ∃ R : ℝ, ∀ t ∈ Icc a b, tsupport (f t) ⊆ Metric.closedBall 0 R) ∧
    -- (3),(4) any fixed finite interval [a,b] ∋ 0, small coupling
    (∀ a b : ℝ, a ≤ 0 → 0 ≤ b →
      (∃ κ₀ : ℝ, 0 < κ₀ ∧ ∀ κ : ℝ, |κ| < κ₀ → ∃ f, IsSmoothRieszSol s κ f₀ a b f) ∧
      (∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ κ : ℝ, |κ| < δ →
        ∃ (f : ℝ → Phase d → ℝ) (Φ : ℝ → Phase d → Phase d),
          IsSmoothRieszSol s κ f₀ a b f ∧ IsSmoothCharFlow s κ f a b Φ ∧
          (∀ (f' : ℝ → Phase d → ℝ) (Φ' : ℝ → Phase d → Phase d), IsSmoothRieszSol s κ f₀ a b f' →
            IsSmoothCharFlow s κ f' a b Φ' → ∀ t ∈ Icc a b, f' t = f t ∧ Φ' t = Φ t) ∧
          ∀ t ∈ Icc a b, ∀ z, ‖Φ t z - freeFlow t z‖ < ε) ∧
      (∀ (k : ℕ) (C : Set (Phase d)), IsCompact C → ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
        ∀ κ : ℝ, |κ| < δ → ∃ f : ℝ → Phase d → ℝ, IsSmoothRieszSol s κ f₀ a b f ∧
          (∀ f' : ℝ → Phase d → ℝ, IsSmoothRieszSol s κ f₀ a b f' → ∀ t ∈ Icc a b, f' t = f t) ∧
          ∀ t ∈ Icc a b, ∀ z ∈ C, ∀ j ≤ k,
            ‖iteratedFDeriv ℝ j (f t) z -
              iteratedFDeriv ℝ j (fun z' => f₀ (freeFlow (-t) z')) z‖ < ε)) ∧
    -- (5) continuation criterion at a finite endpoint (forward and backward); "divergence" read as
    -- unboundedness on [0, lifespan) (R-A13), not as tending to infinity
    (HasCompactSupport f₀ → ∀ κ : ℝ,
      (smoothLifespanFwd s κ f₀ < ⊤ →
        ¬ ∃ R B : ℝ, ∀ b : ℝ≥0, (b : ℝ≥0∞) < smoothLifespanFwd s κ f₀ →
          ∀ f : ℝ → Phase d → ℝ, IsSmoothRieszSol s κ f₀ 0 b f → ∀ t ∈ Icc 0 (b : ℝ),
            tsupport (f t) ⊆ Metric.closedBall 0 R ∧
            ∀ j ≤ 6, ∀ x, ‖iteratedFDeriv ℝ j (rieszFieldSmooth s (f t)) x‖ ≤ B) ∧
      (smoothLifespanBwd s κ f₀ < ⊤ →
        ¬ ∃ R B : ℝ, ∀ a : ℝ≥0, (a : ℝ≥0∞) < smoothLifespanBwd s κ f₀ →
          ∀ f : ℝ → Phase d → ℝ, IsSmoothRieszSol s κ f₀ (-(a : ℝ)) 0 f →
            ∀ t ∈ Icc (-(a : ℝ)) 0,
            tsupport (f t) ⊆ Metric.closedBall 0 R ∧
            ∀ j ≤ 6, ∀ x, ‖iteratedFDeriv ℝ j (rieszFieldSmooth s (f t)) x‖ ≤ B)) :=
  by
    first | exact KineticRiesz.lem_local | (apply KineticRiesz.lem_local <;> assumption) | (simp only [PalomarKR05.smooth_ext_iff, PalomarKR05.smooth_iff, PalomarKR05.LaneH.unique_iff, PalomarKR05.bwd_eq, PalomarKR05.fwd_eq] at *; apply KineticRiesz.lem_local <;> assumption)
end PalomarKR05
end
end
