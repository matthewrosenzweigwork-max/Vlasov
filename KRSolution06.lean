module
public import KineticRiesz.Frozen.LaneG.CorCov
public import KineticRiesz.Frozen.LaneG.ThContrast
public import KineticRiesz.Frozen.LaneB.LemStats
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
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
public import Mathlib.Probability.Moments.Covariance
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Function.EssSup
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
/-! Statement surface reconstructed from the independently reviewed frozen declarations of the released kinetic Riesz development. Deliberate proof holes occur only at the explicitly compared theorem declarations. Definitions are taken verbatim from the release; Solution imports the unchanged proved declarations. -/
section
set_option autoImplicit false
public section
namespace PalomarKR06
open MeasureTheory
/-- Position space `ℝ^d` (R-1). -/
abbrev Pos (d : ℕ) := EuclideanSpace ℝ (Fin d)
end PalomarKR06
end
end
section
set_option autoImplicit false
public section
namespace PalomarKR06
open MeasureTheory
/-- Phase space `𝔻 = ℝ^d × ℝ^d`, `z = (x, v)` (L119). Product (max) norm, R-2 / W-2. -/
abbrev Phase (d : ℕ) := Pos d × Pos d
end PalomarKR06
end
end
section
set_option autoImplicit false
@[expose] public section
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal
namespace PalomarKR06
/-- Configurations `𝐙 = (Z_1, …, Z_N) ∈ 𝔻^N` (𝔻 at l.119). -/
abbrev Config (d N : ℕ) := Fin N → Phase d
end PalomarKR06
end
end
section
set_option autoImplicit false
@[expose] public section
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal
namespace PalomarKR06
/-- Distinct positions (`Ω_N`, l.971). -/
def NoCollision {d N : ℕ} (Z : Config d N) : Prop :=
  ∀ i j, i ≠ j → (Z i).1 ≠ (Z j).1
end PalomarKR06
end
end
section
set_option autoImplicit false
public section
namespace PalomarKR06
open MeasureTheory
/-- `eq:potential` (L87-89): `g_s(x) = |x|^{-s}/s` (`s > 0`), `-log |x|` (`s = 0`).
Consumers carry `0 ≤ s` (R-7). The value at `x = 0` is Mathlib's (`0`), watch W-1 (R-3). -/
@[expose] noncomputable def rieszPotential {d : ℕ} (s : ℝ) (x : Pos d) : ℝ :=
  if s = 0 then -Real.log ‖x‖ else ‖x‖ ^ (-s) / s
end PalomarKR06
end
end
section
set_option autoImplicit false
@[expose] public section
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal
namespace PalomarKR06
/-- `ρ_f(x) = ∫ f(x,v) dv` as a lower integral. -/
noncomputable def spatialDensityL {d : ℕ} (f : Phase d → ℝ) (x : Pos d) : ℝ≥0∞ :=
  ∫⁻ v, ENNReal.ofReal (f (x, v))
end PalomarKR06
end
end
section
set_option autoImplicit false
@[expose] public section
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal
namespace PalomarKR06
/-- `∬ g_s(x-y)₋ ρ(x) ρ(y)`. -/
noncomputable def interactionNeg {d : ℕ} (s : ℝ) (f : Phase d → ℝ) : ℝ≥0∞ :=
  ∫⁻ p : Pos d × Pos d, ENNReal.ofReal (-rieszPotential s (p.1 - p.2)) *
    spatialDensityL f p.1 * spatialDensityL f p.2
end PalomarKR06
end
end
section
set_option autoImplicit false
@[expose] public section
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal
namespace PalomarKR06
/-- `∬ g_s(x-y)₊ ρ(x) ρ(y)`. -/
noncomputable def interactionPos {d : ℕ} (s : ℝ) (f : Phase d → ℝ) : ℝ≥0∞ :=
  ∫⁻ p : Pos d × Pos d, ENNReal.ofReal (rieszPotential s (p.1 - p.2)) *
    spatialDensityL f p.1 * spatialDensityL f p.2
end PalomarKR06
end
end
section
set_option autoImplicit false
@[expose] public section
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal
namespace PalomarKR06
/-- `∫ |v|² f`. -/
noncomputable def kineticPart {d : ℕ} (f : Phase d → ℝ) : ℝ≥0∞ :=
  ∫⁻ z, ENNReal.ofReal (‖z.2‖ ^ 2 * f z)
end PalomarKR06
end
end
section
set_option autoImplicit false
@[expose] public section
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal
namespace PalomarKR06
/-- "`H(f)` is finite" (l.389, l.411): all three parts are finite. -/
def VlasovEnergyFinite {d : ℕ} (s : ℝ) (f : Phase d → ℝ) : Prop :=
  kineticPart f < ⊤ ∧ interactionPos s f < ⊤ ∧ interactionNeg s f < ⊤
end PalomarKR06
end
end
section
set_option autoImplicit false
@[expose] public section
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal
namespace PalomarKR06
/-- `H_N(𝐙)` (l.103). -/
noncomputable def particleEnergy {d N : ℕ} (s : ℝ) (Z : Config d N) : ℝ :=
  (2 * (N : ℝ))⁻¹ * ∑ i, ‖(Z i).2‖ ^ 2 +
    ((N : ℝ) ^ 2)⁻¹ * ∑ p ∈ (Finset.univ : Finset (Fin N × Fin N)).filter (fun p => p.1 < p.2),
      rieszPotential s ((Z p.1).1 - (Z p.2).1)
end PalomarKR06
end
end
section
set_option autoImplicit false
@[expose] public section
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal
namespace PalomarKR06
/-- `H(f)` (l.105). Meaningful only under `VlasovEnergyFinite`, which every predicate using it
carries (ruling R-4). -/
noncomputable def vlasovEnergy {d : ℕ} (s : ℝ) (f : Phase d → ℝ) : ℝ :=
  ((kineticPart f).toReal + ((interactionPos s f).toReal - (interactionNeg s f).toReal)) / 2
end PalomarKR06
end
end
section
set_option autoImplicit false
@[expose] public section
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal
namespace PalomarKR06
/-- eq:energy (l.130): `𝔼_{Q_N}|H_N - H(f₀)| → 0`, with `H(f₀)` finite and laws not charging the
collision set (watch W-1; for `s > 0` and `s = 0` the source energy is `+∞` there). -/
def EnergyCond {d : ℕ} (s : ℝ) (f₀ : Phase d → ℝ) (Q : (N : ℕ) → Measure (Config d N)) : Prop :=
  VlasovEnergyFinite s f₀ ∧ (∀ N, Q N {Z | ¬ NoCollision Z} = 0) ∧
    Tendsto (fun N => ∫⁻ Z, ENNReal.ofReal |particleEnergy s Z - vlasovEnergy s f₀| ∂(Q N))
      atTop (𝓝 0)
end PalomarKR06
end
end
section
set_option autoImplicit false
public section
namespace PalomarKR06
open MeasureTheory
/-- `eq:range` (L241-246), lane D's literal form. `d ≥ 2` (L234) and `s ≥ 0` (L240) are separate
premises at every use; for `d < 2` this predicate is `False`. -/
@[expose] def EqRange (d : ℕ) (s : ℝ) : Prop :=
  (d = 2 ∧ s < 5 - Real.sqrt 22) ∨ (d = 3 ∧ s ≤ 0.902) ∨ (d = 4 ∧ s ≤ 1.455) ∨
    (5 ≤ d ∧ s < ((d : ℝ) - 1) / 2)
end PalomarKR06
end
end
section
set_option autoImplicit false
@[expose] public section
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal
namespace PalomarKR06
/-- Law of the first `k` of `k + n` particles (`Q_{N,k}` with `N = k + n`). -/
noncomputable def marg {d : ℕ} (k n : ℕ) (μ : Measure (Config d (k + n))) :
    Measure (Config d k) :=
  μ.map fun Z i => Z (Fin.castAdd n i)
end PalomarKR06
end
end
section
set_option autoImplicit false
@[expose] public section
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal
namespace PalomarKR06
/-- The measure with density `f` (identification of l.119). -/
noncomputable def densMeas {d : ℕ} (f : Phase d → ℝ) : Measure (Phase d) :=
  volume.withDensity fun z => ENNReal.ofReal (f z)
end PalomarKR06
end
end
section
set_option autoImplicit false
@[expose] public section
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal
namespace PalomarKR06
/-- `f^{⊗N}` as a measure on `𝔻^N` (`P_t = f_t^{⊗N}`, l.166). -/
noncomputable def prodLaw {d : ℕ} (f : Phase d → ℝ) (N : ℕ) : Measure (Config d N) :=
  Measure.pi fun _ : Fin N => densMeas f
end PalomarKR06
end
end
section
set_option autoImplicit false
@[expose] public section
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal
namespace PalomarKR06
/-- eq:init (l.126-129). -/
def InitCond {d : ℕ} (f₀ : Phase d → ℝ) (Q : (N : ℕ) → Measure (Config d N)) : Prop :=
  (∀ n, marg 1 n (Q (1 + n)) = prodLaw f₀ 1) ∧
    ∀ k, 1 ≤ k → Tendsto (fun n => InformationTheory.klDiv (marg k n (Q (k + n))) (prodLaw f₀ k))
      atTop (𝓝 0)
end PalomarKR06
end
end
section
set_option autoImplicit false
public section
namespace PalomarKR06
open MeasureTheory
/-- Probability density on phase space. -/
@[expose] def IsProbDensity {d : ℕ} (f₀ : Phase d → ℝ) : Prop :=
  (∀ z, 0 ≤ f₀ z) ∧ Integrable f₀ ∧ ∫ z, f₀ z = 1
end PalomarKR06
end
end
section
set_option autoImplicit false
public section
namespace PalomarKR06
open MeasureTheory Set
open scoped ENNReal NNReal
/-- Pushforward of `f₀ dz` by `Φ t` (L357-358). -/
@[expose] noncomputable def pushDensity {d : ℕ} (f₀ : Phase d → ℝ) (Φ : ℝ → Phase d → Phase d)
    (t : ℝ) : Measure (Phase d) :=
  (volume.withDensity (fun z => ENNReal.ofReal (f₀ z))).map (Φ t)
end PalomarKR06
end
end
section
set_option autoImplicit false
public section
namespace PalomarKR06
open MeasureTheory
/-- `eq:potential` (L88-89): `K_s(x) = x / |x|^{s+2}`. Value at `0` is `0`, watch W-1. -/
@[expose] noncomputable def rieszForce {d : ℕ} (s : ℝ) (x : Pos d) : Pos d :=
  (‖x‖ ^ (s + 2))⁻¹ • x
end PalomarKR06
end
end
section
set_option autoImplicit false
public section
namespace PalomarKR06
open MeasureTheory Set
open scoped ENNReal NNReal
/-- Riesz field `(K_s * μ)(x)` of a spatial measure (eq:vp, `s < d - 1`, L101). -/
@[expose] noncomputable def rieszField {d : ℕ} (s : ℝ) (μ : Measure (Pos d)) (x : Pos d) : Pos d :=
  ∫ y, rieszForce s (x - y) ∂μ
end PalomarKR06
end
end
section
set_option autoImplicit false
public section
namespace PalomarKR06
open MeasureTheory Set
open scoped ENNReal NNReal
/-- The `T_max` class (L357-363) on `[0,T]`. -/
structure IsRieszCharSol {d : ℕ} (s : ℝ) (f₀ : Phase d → ℝ) (T : ℝ)
    (Φ : ℝ → Phase d → Phase d) : Prop where
  flow_continuous : ContinuousOn (Function.uncurry Φ) (Icc 0 T ×ˢ univ)
  force_integrable : ∀ t ∈ Icc 0 T, ∀ x,
    Integrable (fun y => rieszForce s (x - y)) ((pushDensity f₀ Φ t).map Prod.fst)
  field_integrable : ∀ z, ∀ t ∈ Icc 0 T, IntervalIntegrable
    (fun u => ((Φ u z).2, rieszField s ((pushDensity f₀ Φ u).map Prod.fst) (Φ u z).1))
    volume 0 t
  flow_eq : ∀ z, ∀ t ∈ Icc 0 T, Φ t z = z + ∫ u in (0 : ℝ)..t,
    ((Φ u z).2, rieszField s ((pushDensity f₀ Φ u).map Prod.fst) (Φ u z).1)
  density_bound : ∃ R : ℝ≥0, ∀ t ∈ Icc 0 T,
    (pushDensity f₀ Φ t).map Prod.fst ≤ (R : ℝ≥0∞) • volume
  lip_force : (d : ℝ) - 2 < s → ∃ L : ℝ≥0, ∀ t ∈ Icc 0 T,
    LipschitzWith L (rieszField s ((pushDensity f₀ Φ t).map Prod.fst))
private theorem riesz_iff {d : ℕ} (s : ℝ) (f₀ : Phase d → ℝ) (T : ℝ) (Φ : ℝ → Phase d → Phase d) :
    IsRieszCharSol s f₀ T Φ ↔ KineticRiesz.IsRieszCharSol s f₀ T Φ := by
  constructor
  · rintro ⟨h0,h1,h2,h3,h4,h5⟩; exact ⟨h0,h1,h2,h3,h4,h5⟩
  · rintro ⟨h0,h1,h2,h3,h4,h5⟩; exact ⟨h0,h1,h2,h3,h4,h5⟩

end PalomarKR06
end
end
section
set_option autoImplicit false
public section
namespace PalomarKR06
open MeasureTheory Set
open scoped ENNReal NNReal
/-- Spatial density `ρ(x) = ∫ f(x, v) dv`. -/
@[expose] noncomputable def spatialDensity {d : ℕ} (f : Phase d → ℝ) (x : Pos d) : ℝ :=
  ∫ v, f (x, v)
end PalomarKR06
end
end
section
set_option autoImplicit false
public section
namespace PalomarKR06
open MeasureTheory Set
open scoped ENNReal NNReal
/-- eq:vp force `F = -g_s * ∇ρ`, derivative on the density (L97-101). -/
@[expose] noncomputable def rieszFieldSmooth {d : ℕ} (s : ℝ) (f : Phase d → ℝ) (x : Pos d) :
    Pos d :=
  -∫ y, rieszPotential s y • gradient (spatialDensity f) (x - y)
end PalomarKR06
end
end
section
set_option autoImplicit false
public section
namespace PalomarKR06
open MeasureTheory Set
open scoped ENNReal NNReal
/-- Characteristic flow from time zero on `[a,b]` of a smooth solution (with external field `G`). -/
@[expose] def IsSmoothCharFlowExt {d : ℕ} (s κ : ℝ) (G : ℝ → Pos d → Pos d)
    (f : ℝ → Phase d → ℝ) (a b : ℝ) (Φ : ℝ → Phase d → Phase d) : Prop :=
  (∀ z, Φ 0 z = z) ∧ ∀ z, ∀ t ∈ Icc a b, HasDerivWithinAt (fun u => Φ u z)
    ((Φ t z).2, κ • rieszFieldSmooth s (f t) (Φ t z).1 + G t (Φ t z).1) (Icc a b) t
end PalomarKR06
end
end
section
set_option autoImplicit false
public section
namespace PalomarKR06
open MeasureTheory Set
open scoped ENNReal NNReal
/-- lem:local's characteristic flow (no external field). -/
@[expose] def IsSmoothCharFlow {d : ℕ} (s κ : ℝ) (f : ℝ → Phase d → ℝ) (a b : ℝ)
    (Φ : ℝ → Phase d → Phase d) : Prop :=
  IsSmoothCharFlowExt s κ (fun _ _ => 0) f a b Φ
end PalomarKR06
end
end
section
set_option autoImplicit false
public section
namespace PalomarKR06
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

end PalomarKR06
end
end
section
set_option autoImplicit false
public section
namespace PalomarKR06
open MeasureTheory Set
open scoped ENNReal NNReal
/-- lem:local's class: no external field. -/
@[expose] def IsSmoothRieszSol {d : ℕ} (s κ : ℝ) (f₀ : Phase d → ℝ) (a b : ℝ)
    (f : ℝ → Phase d → ℝ) : Prop :=
  IsSmoothRieszSolExt s κ (fun _ _ => 0) f₀ a b f
private theorem smooth_iff {d : ℕ} (s κ : ℝ) (f₀ : Phase d → ℝ) (a b : ℝ) (f : ℝ → Phase d → ℝ) :
    IsSmoothRieszSol s κ f₀ a b f ↔ KineticRiesz.IsSmoothRieszSol s κ f₀ a b f := by
  simp only [IsSmoothRieszSol, KineticRiesz.IsSmoothRieszSol, PalomarKR06.smooth_ext_iff]

end PalomarKR06
end
end
section
set_option autoImplicit false
@[expose] public section
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal
namespace PalomarKR06
/-- Symmetric law. -/
def IsSymmetric {d N : ℕ} (μ : Measure (Config d N)) : Prop :=
  ∀ σ : Equiv.Perm (Fin N), μ.map (fun Z => Z ∘ σ) = μ
end PalomarKR06
end
end
section
set_option autoImplicit false
public section
noncomputable section
namespace PalomarKR06.LaneG
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal BoundedContinuousFunction
/-- `e` of eq:orbits (l.373). -/
@[expose] def orbitExp (d : ℕ) (s : ℝ) (q : ℕ) : ℝ := max (s + 1 - ((d : ℝ) + q) / 2) 0
end PalomarKR06.LaneG
end
end
end
section
set_option autoImplicit false
public section
noncomputable section
namespace PalomarKR06.LaneG
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal BoundedContinuousFunction
/-- eq:extra (l.376-378), `p = d - q`. -/
@[expose] def Extra (d : ℕ) (s : ℝ) (q : ℕ) : Prop :=
  (1 + orbitExp d s q) / ((d : ℝ) - q) <
    (1 - 2 * orbitExp d s q / ((d : ℝ) - q - 2)) / ((d : ℝ) - q - 2 + 2 * orbitExp d s q)
end PalomarKR06.LaneG
end
end
end
section
set_option autoImplicit false
public section
noncomputable section
namespace PalomarKR06.LaneG
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal BoundedContinuousFunction
/-- `q` is a probability density in `C_c^∞` (l.136, l.480-482). -/
@[expose] def IsCcProbDensity {α : Type*} [NormedAddCommGroup α] [NormedSpace ℝ α]
    [MeasureSpace α] (q : α → ℝ) : Prop :=
  ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) q ∧ HasCompactSupport q ∧ (∀ z, 0 ≤ q z) ∧ ∫ z, q z = 1
end PalomarKR06.LaneG
end
end
end
section
set_option autoImplicit false
public section
noncomputable section
namespace PalomarKR06.LaneG
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal BoundedContinuousFunction
/-- The time `1 ∈ [0,1]`. -/
@[expose] def timeOne : Icc (0 : ℝ) 1 := ⟨1, Set.right_mem_Icc.mpr zero_le_one⟩
end PalomarKR06.LaneG
end
end
end
section
set_option autoImplicit false
@[expose] public section
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal
namespace PalomarKR06
/-- Pair field `𝐙 ↦ (v_i, c ∑_{j ≠ i} K(x_i - x_j))_i`. -/
noncomputable def pairField {d N : ℕ} (c : ℝ) (K : Pos d → Pos d) (Z : Config d N) : Config d N :=
  fun i => ((Z i).2, c • ∑ j ∈ Finset.univ.filter (· ≠ i), K ((Z i).1 - (Z j).1))
end PalomarKR06
end
end
section
set_option autoImplicit false
@[expose] public section
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal
namespace PalomarKR06
/-- eq:ode (l.92-95) with coupling `κ` (l.5773; `κ = 1` is eq:ode): normalization `κ/N`,
Riesz force `K_s`. -/
noncomputable def odeField {d N : ℕ} (s : ℝ) (κ : ℝ) : Config d N → Config d N :=
  pairField (κ / N) (rieszForce s)
end PalomarKR06
end
end
section
set_option autoImplicit false
@[expose] public section
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal
namespace PalomarKR06
/-- `z` is a classical collision-free solution of `ż = F(z)` on `[0,T]` with `z 0 = Z₀`. -/
def IsCFSolution {d N : ℕ} (F : Config d N → Config d N) (T : ℝ) (Z₀ : Config d N)
    (z : ℝ → Config d N) : Prop :=
  z 0 = Z₀ ∧ (∀ t ∈ Icc (0 : ℝ) T, NoCollision (z t)) ∧
    ∀ t ∈ Icc (0 : ℝ) T, HasDerivWithinAt z (F (z t)) (Icc 0 T) t
end PalomarKR06
end
end
section
set_option autoImplicit false
@[expose] public section
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal
namespace PalomarKR06
/-- Existence together with uniqueness on `[0,T]` (the guard of `particlePath`).
For fields locally Lipschitz on `Ω_N` it is equivalent to `SurvivesOn`
(admission obligation `survivesUniquelyOn_iff_survivesOn`). -/
def SurvivesUniquelyOn {d N : ℕ} (F : Config d N → Config d N) (T : ℝ) (Z₀ : Config d N) : Prop :=
  ∃ z, IsCFSolution F T Z₀ z ∧ ∀ z', IsCFSolution F T Z₀ z' → EqOn z z' (Icc 0 T)
end PalomarKR06
end
end
section
set_option autoImplicit false
@[expose] public section
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal
namespace PalomarKR06
/-- The particle path on `[0,T]`: the unique collision-free solution, and the whole path equal to
zero otherwise (l.268, ruling R-B1). -/
noncomputable def particlePath {d N : ℕ} (F : Config d N → Config d N) (T : ℝ)
    (Z₀ : Config d N) : Icc (0 : ℝ) T → Config d N :=
  open Classical in
  if h : SurvivesUniquelyOn F T Z₀ then fun t => Classical.choose h t else fun _ => 0
end PalomarKR06
end
end
section
set_option autoImplicit false
public section
noncomputable section
namespace PalomarKR06.LaneG
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal BoundedContinuousFunction
/-- `Cov_μ(φ(x_1(1)), φ(x_2(1)))` for the eq:ode particle path (R-5). -/
@[expose] def covFirstTwoAtOne {d M : ℕ} (s : ℝ) (φ : Pos d → ℝ) (μ : Measure (Config d (M + 2))) :
    ℝ :=
  ProbabilityTheory.covariance
    (fun Z => φ ((particlePath (odeField s 1) 1 Z timeOne) 0).1)
    (fun Z => φ ((particlePath (odeField s 1) 1 Z timeOne) 1).1) μ
end PalomarKR06.LaneG
end
end
end
section
set_option autoImplicit false
public section
noncomputable section
namespace PalomarKR06.LaneG
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal BoundedContinuousFunction
/-- Law with density `q` with respect to Lebesgue measure (l.119 identification), on configuration
space `Config d N = (Phase d)^N`. The shared `PalomarKR06.densMeas` has the same body but is typed on
`Phase d` only, so it cannot carry `Q_N : Config d N → ℝ`; on `Phase d` the two agree
(`densLaw_eq_densMeas`, by `rfl`). -/
@[expose] def densLaw {α : Type*} [MeasureSpace α] (q : α → ℝ) : Measure α :=
  volume.withDensity fun z => ENNReal.ofReal (q z)
end PalomarKR06.LaneG
end
end
end
section
set_option autoImplicit false
public section
noncomputable section
namespace PalomarKR06.LaneG
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal BoundedContinuousFunction
/-- `𝔼_μ[φ(x_1(1))]` for the eq:ode particle path (normalization `1/N`, R-5). -/
@[expose] def expectFirstAtOne {d M : ℕ} (s : ℝ) (φ : Pos d → ℝ) (μ : Measure (Config d (M + 1))) :
    ℝ :=
  ∫ Z, φ ((particlePath (odeField s 1) 1 Z timeOne) 0).1 ∂μ
end PalomarKR06.LaneG
end
end
end
section
set_option autoImplicit false
public section
noncomputable section
namespace PalomarKR06.LaneG
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal BoundedContinuousFunction
/-- Projection onto the first `k` of `k + n` labels. -/
@[expose] def firstK {d : ℕ} (k n : ℕ) : C(Config d (k + n), Config d k) :=
  ⟨fun Z i => Z (Fin.castAdd n i), by fun_prop⟩
end PalomarKR06.LaneG
end
end
end
section
set_option autoImplicit false
public section
noncomputable section
namespace PalomarKR06.LaneG
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal BoundedContinuousFunction
/-- Equal-weight mixture `(μ + ν)/2` (l.145). -/
@[expose] def mixLaw {α : Type*} [MeasurableSpace α] (μ ν : Measure α) : Measure α :=
  (2 : ℝ≥0∞)⁻¹ • (μ + ν)
end PalomarKR06.LaneG
end
end
end
section
set_option autoImplicit false
@[expose] public section
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal
namespace PalomarKR06
theorem continuous_particlePath {d N : ℕ} (F : Config d N → Config d N) (T : ℝ)
    (Z₀ : Config d N) : Continuous (particlePath F T Z₀) :=
  by
  unfold particlePath
  split_ifs with h
  · have hd := (Classical.choose_spec h).1.2.2
    have hc : ContinuousOn (Classical.choose h) (Icc 0 T) :=
      fun t ht => (hd t ht).continuousWithinAt
    exact hc.domRestrict
  · exact continuous_const
end PalomarKR06
end
end
section
set_option autoImplicit false
@[expose] public section
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal
namespace PalomarKR06
/-- The particle path as an element of `C([0,T], 𝔻^N)` (path space of eq:paths, l.270). -/
noncomputable def particlePathC {d N : ℕ} (F : Config d N → Config d N) (T : ℝ)
    (Z₀ : Config d N) : C(Icc (0 : ℝ) T, Config d N) :=
  ⟨particlePath F T Z₀, continuous_particlePath F T Z₀⟩
end PalomarKR06
end
end
section
set_option autoImplicit false
public section
namespace PalomarKR06
open MeasureTheory Set
open scoped ENNReal NNReal
/-- `T_max` (L361-363). Mandatory spec: `rieszTMax_spec`. -/
@[expose] noncomputable def rieszTMax {d : ℕ} (s : ℝ) (f₀ : Phase d → ℝ) : ℝ≥0∞ :=
  ⨆ (T : ℝ≥0) (_ : ∃ Φ, IsRieszCharSol s f₀ T Φ), (T : ℝ≥0∞)
private theorem tmax_eq {d : ℕ} (s : ℝ) (f₀ : Phase d → ℝ) :
    rieszTMax s f₀ = KineticRiesz.rieszTMax s f₀ := by
  simp only [rieszTMax, KineticRiesz.rieszTMax, PalomarKR06.riesz_iff]

end PalomarKR06
end
end
section
set_option autoImplicit false
public section
noncomputable section
namespace PalomarKR06.LaneG
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal BoundedContinuousFunction
/-- Candidate: cor:cov (l.506-508). Separate witnesses for the two refinements (R-G1). -/
theorem cor_cov (d : ℕ) (hd : 2 ≤ d) (s : ℝ) (hs0 : 0 ≤ s)
    (hyp : EqRange d s ∨ ∃ q : ℕ, 1 ≤ q ∧ q ≤ d / 2 ∧ 2 ≤ d - q ∧ orbitExp d s q < 1 / 4 ∧
      (4 ≤ d - q → Extra d s q)) :
    -- K0: the conclusions of th:contrast for g_s on [0,1]
    (∃ (f₀ : Phase d → ℝ) (φ : Pos d → ℝ) (Qp Qm : (N : ℕ) → Config d N → ℝ),
      (IsProbDensity f₀ ∧ ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f₀ ∧ HasCompactSupport f₀) ∧
      (ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ ∧ HasCompactSupport φ ∧ ∀ x, 0 ≤ φ x ∧ φ x ≤ 1) ∧
      (∀ N, IsCcProbDensity (Qp N) ∧ IsSymmetric (densLaw (Qp N))) ∧
      (∀ N, IsCcProbDensity (Qm N) ∧ IsSymmetric (densLaw (Qm N))) ∧
      InitCond f₀ (fun N => densLaw (Qp N)) ∧ EnergyCond s f₀ (fun N => densLaw (Qp N)) ∧
      InitCond f₀ (fun N => densLaw (Qm N)) ∧ EnergyCond s f₀ (fun N => densLaw (Qm N)) ∧
      (∀ N, ∀ᵐ Z ∂(densLaw (Qp N)), SurvivesUniquelyOn (odeField s 1) 1 Z) ∧
      (∀ N, ∀ᵐ Z ∂(densLaw (Qm N)), SurvivesUniquelyOn (odeField s 1) 1 Z) ∧
      (∀ N, AEMeasurable (fun Z : Config d N => particlePath (odeField s 1) 1 Z timeOne) (densLaw (Qp N))) ∧
      (∀ N, AEMeasurable (fun Z : Config d N => particlePath (odeField s 1) 1 Z timeOne) (densLaw (Qm N))) ∧
      (∀ N, AEMeasurable (fun Z : Config d N => particlePath (odeField s 1) 1 Z timeOne) (mixLaw (densLaw (Qp N)) (densLaw (Qm N)))) ∧
      (∃ f : ℝ → Phase d → ℝ, IsSmoothRieszSol s 1 f₀ 0 1 f ∧
        (∀ f', IsSmoothRieszSol s 1 f₀ 0 1 f' → ∀ t ∈ Icc (0 : ℝ) 1, f' t = f t) ∧
        (∫ x, φ x * spatialDensity (f 1) x = 1) ∧
        ∃ Φ : ℝ → Phase d → Phase d, IsSmoothCharFlow s 1 f 0 1 Φ ∧
          (∀ Φ', IsSmoothCharFlow s 1 f 0 1 Φ' → ∀ t ∈ Icc (0 : ℝ) 1, Φ' t = Φ t) ∧
          ∀ k : ℕ, 1 ≤ k → ∃ Ψ : Config d k → C(Icc (0 : ℝ) 1, Config d k), Continuous Ψ ∧
            (∀ z (t : Icc (0 : ℝ) 1) i, Ψ z t i = Φ t (z i)) ∧
            (∀ n : ℕ, AEMeasurable (fun Z => (firstK k n).comp (particlePathC (odeField s 1) 1 Z))
                (densLaw (Qp (k + n)))) ∧
            ∀ F : C(Icc (0 : ℝ) 1, Config d k) →ᵇ ℝ,
              Tendsto (fun n : ℕ => ∫ Z, F ((firstK k n).comp (particlePathC (odeField s 1) 1 Z))
                  ∂(densLaw (Qp (k + n))))
                atTop (𝓝 (∫ z, F (Ψ z) ∂(prodLaw f₀ k)))) ∧
      Tendsto (fun n : ℕ => expectFirstAtOne s φ (densLaw (Qp (n + 1)))) atTop (𝓝 1) ∧
      (∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
        expectFirstAtOne s φ (densLaw (Qm (2 * n + 1 + 1))) ≤ 1 / 2 + ε) ∧
      InitCond f₀ (fun N => mixLaw (densLaw (Qp N)) (densLaw (Qm N))) ∧
      EnergyCond s f₀ (fun N => mixLaw (densLaw (Qp N)) (densLaw (Qm N))) ∧
      (∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
        1 / 16 - ε ≤ covFirstTwoAtOne s φ
          (mixLaw (densLaw (Qp (2 * n + 2))) (densLaw (Qm (2 * n + 2)))))) ∧
    -- K1: "In eq:range one can take Q_N^+ = f_0^{⊗N}"
    (EqRange d s → ∃ (f₀ : Phase d → ℝ) (φ : Pos d → ℝ) (Qm : (N : ℕ) → Config d N → ℝ),
      (IsProbDensity f₀ ∧ ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f₀ ∧ HasCompactSupport f₀) ∧
      (ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ ∧ HasCompactSupport φ ∧ ∀ x, 0 ≤ φ x ∧ φ x ≤ 1) ∧
      (∀ N, IsCcProbDensity (Qm N) ∧ IsSymmetric (densLaw (Qm N))) ∧
      InitCond f₀ (prodLaw f₀) ∧ EnergyCond s f₀ (prodLaw f₀) ∧
      InitCond f₀ (fun N => densLaw (Qm N)) ∧ EnergyCond s f₀ (fun N => densLaw (Qm N)) ∧
      (∀ N, ∀ᵐ Z ∂(prodLaw f₀ N), SurvivesUniquelyOn (odeField s 1) 1 Z) ∧
      (∀ N, ∀ᵐ Z ∂(densLaw (Qm N)), SurvivesUniquelyOn (odeField s 1) 1 Z) ∧
      (∀ N, AEMeasurable (fun Z : Config d N => particlePath (odeField s 1) 1 Z timeOne) (prodLaw f₀ N)) ∧
      (∀ N, AEMeasurable (fun Z : Config d N => particlePath (odeField s 1) 1 Z timeOne) (densLaw (Qm N))) ∧
      (∀ N, AEMeasurable (fun Z : Config d N => particlePath (odeField s 1) 1 Z timeOne) (mixLaw (prodLaw f₀ N) (densLaw (Qm N)))) ∧
      (∃ f : ℝ → Phase d → ℝ, IsSmoothRieszSol s 1 f₀ 0 1 f ∧
        (∀ f', IsSmoothRieszSol s 1 f₀ 0 1 f' → ∀ t ∈ Icc (0 : ℝ) 1, f' t = f t) ∧
        (∫ x, φ x * spatialDensity (f 1) x = 1) ∧
        ∃ Φ : ℝ → Phase d → Phase d, IsSmoothCharFlow s 1 f 0 1 Φ ∧
          (∀ Φ', IsSmoothCharFlow s 1 f 0 1 Φ' → ∀ t ∈ Icc (0 : ℝ) 1, Φ' t = Φ t) ∧
          ∀ k : ℕ, 1 ≤ k → ∃ Ψ : Config d k → C(Icc (0 : ℝ) 1, Config d k), Continuous Ψ ∧
            (∀ z (t : Icc (0 : ℝ) 1) i, Ψ z t i = Φ t (z i)) ∧
            (∀ n : ℕ, AEMeasurable (fun Z => (firstK k n).comp (particlePathC (odeField s 1) 1 Z))
                (prodLaw f₀ (k + n))) ∧
            ∀ F : C(Icc (0 : ℝ) 1, Config d k) →ᵇ ℝ,
              Tendsto (fun n : ℕ => ∫ Z, F ((firstK k n).comp (particlePathC (odeField s 1) 1 Z))
                  ∂(prodLaw f₀ (k + n)))
                atTop (𝓝 (∫ z, F (Ψ z) ∂(prodLaw f₀ k)))) ∧
      Tendsto (fun n : ℕ => expectFirstAtOne s φ (prodLaw f₀ (n + 1))) atTop (𝓝 1) ∧
      (∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
        expectFirstAtOne s φ (densLaw (Qm (2 * n + 1 + 1))) ≤ 1 / 2 + ε) ∧
      InitCond f₀ (fun N => mixLaw (prodLaw f₀ N) (densLaw (Qm N))) ∧
      EnergyCond s f₀ (fun N => mixLaw (prodLaw f₀ N) (densLaw (Qm N))) ∧
      (∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
        1 / 16 - ε ≤ covFirstTwoAtOne s φ (mixLaw (prodLaw f₀ (2 * n + 2)) (densLaw (Qm (2 * n + 2)))))) ∧
    -- K2: "In the second case the convergence for Q_N^+ holds on every [0,T] with T < T_max"
    ((∃ q : ℕ, 1 ≤ q ∧ q ≤ d / 2 ∧ 2 ≤ d - q ∧ orbitExp d s q < 1 / 4 ∧
        (4 ≤ d - q → Extra d s q)) →
      ∃ (f₀ : Phase d → ℝ) (φ : Pos d → ℝ) (Qp Qm : (N : ℕ) → Config d N → ℝ),
      (IsProbDensity f₀ ∧ ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f₀ ∧ HasCompactSupport f₀) ∧
      (ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ ∧ HasCompactSupport φ ∧ ∀ x, 0 ≤ φ x ∧ φ x ≤ 1) ∧
      (∀ N, IsCcProbDensity (Qp N) ∧ IsSymmetric (densLaw (Qp N))) ∧
      (∀ N, IsCcProbDensity (Qm N) ∧ IsSymmetric (densLaw (Qm N))) ∧
      InitCond f₀ (fun N => densLaw (Qp N)) ∧ EnergyCond s f₀ (fun N => densLaw (Qp N)) ∧
      InitCond f₀ (fun N => densLaw (Qm N)) ∧ EnergyCond s f₀ (fun N => densLaw (Qm N)) ∧
      (∀ T : ℝ, 0 < T → ∀ N, ∀ᵐ Z ∂(densLaw (Qp N)), SurvivesUniquelyOn (odeField s 1) T Z) ∧
      (∀ N, ∀ᵐ Z ∂(densLaw (Qm N)), SurvivesUniquelyOn (odeField s 1) 1 Z) ∧
      (∀ N, AEMeasurable (fun Z : Config d N => particlePath (odeField s 1) 1 Z timeOne) (densLaw (Qp N))) ∧
      (∀ N, AEMeasurable (fun Z : Config d N => particlePath (odeField s 1) 1 Z timeOne) (densLaw (Qm N))) ∧
      (∀ N, AEMeasurable (fun Z : Config d N => particlePath (odeField s 1) 1 Z timeOne) (mixLaw (densLaw (Qp N)) (densLaw (Qm N)))) ∧
      (∃ f : ℝ → Phase d → ℝ, IsSmoothRieszSol s 1 f₀ 0 1 f ∧
        (∀ f', IsSmoothRieszSol s 1 f₀ 0 1 f' → ∀ t ∈ Icc (0 : ℝ) 1, f' t = f t) ∧
        (∫ x, φ x * spatialDensity (f 1) x = 1) ∧
        ∃ Φ : ℝ → Phase d → Phase d, IsSmoothCharFlow s 1 f 0 1 Φ ∧
          (∀ Φ', IsSmoothCharFlow s 1 f 0 1 Φ' → ∀ t ∈ Icc (0 : ℝ) 1, Φ' t = Φ t) ∧
          ∀ k : ℕ, 1 ≤ k → ∃ Ψ : Config d k → C(Icc (0 : ℝ) 1, Config d k), Continuous Ψ ∧
            (∀ z (t : Icc (0 : ℝ) 1) i, Ψ z t i = Φ t (z i)) ∧
            (∀ n : ℕ, AEMeasurable (fun Z => (firstK k n).comp (particlePathC (odeField s 1) 1 Z))
                (densLaw (Qp (k + n)))) ∧
            ∀ F : C(Icc (0 : ℝ) 1, Config d k) →ᵇ ℝ,
              Tendsto (fun n : ℕ => ∫ Z, F ((firstK k n).comp (particlePathC (odeField s 1) 1 Z))
                  ∂(densLaw (Qp (k + n))))
                atTop (𝓝 (∫ z, F (Ψ z) ∂(prodLaw f₀ k)))) ∧
      (∀ T : ℝ, 0 < T → ENNReal.ofReal T < rieszTMax s f₀ →
        ∃ Φ : ℝ → Phase d → Phase d, IsRieszCharSol s f₀ T Φ ∧
          (∀ Φ', IsRieszCharSol s f₀ T Φ' → ∀ t ∈ Icc (0 : ℝ) T, Φ' t = Φ t) ∧
          ∀ k : ℕ, 1 ≤ k → ∃ Ψ : Config d k → C(Icc (0 : ℝ) T, Config d k), Continuous Ψ ∧
            (∀ z (t : Icc (0 : ℝ) T) i, Ψ z t i = Φ t (z i)) ∧
              (∀ n : ℕ, AEMeasurable (fun Z => (firstK k n).comp (particlePathC (odeField s 1) T Z))
                  (densLaw (Qp (k + n)))) ∧
            ∀ F : C(Icc (0 : ℝ) T, Config d k) →ᵇ ℝ,
              Tendsto (fun n : ℕ => ∫ Z, F ((firstK k n).comp (particlePathC (odeField s 1) T Z))
                  ∂(densLaw (Qp (k + n))))
                atTop (𝓝 (∫ z, F (Ψ z) ∂(prodLaw f₀ k)))) ∧
      Tendsto (fun n : ℕ => expectFirstAtOne s φ (densLaw (Qp (n + 1)))) atTop (𝓝 1) ∧
      (∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
        expectFirstAtOne s φ (densLaw (Qm (2 * n + 1 + 1))) ≤ 1 / 2 + ε) ∧
      InitCond f₀ (fun N => mixLaw (densLaw (Qp N)) (densLaw (Qm N))) ∧
      EnergyCond s f₀ (fun N => mixLaw (densLaw (Qp N)) (densLaw (Qm N))) ∧
      (∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
        1 / 16 - ε ≤ covFirstTwoAtOne s φ
          (mixLaw (densLaw (Qp (2 * n + 2))) (densLaw (Qm (2 * n + 2)))))) :=
  by
    first | exact KineticRiesz.LaneG.cor_cov | (apply KineticRiesz.LaneG.cor_cov <;> assumption) | (simp only [PalomarKR06.riesz_iff, PalomarKR06.smooth_ext_iff, PalomarKR06.smooth_iff, PalomarKR06.tmax_eq] at *; apply KineticRiesz.LaneG.cor_cov <;> assumption)
end PalomarKR06.LaneG
end
end
end
section
set_option autoImplicit false
public section
noncomputable section
namespace PalomarKR06.LaneG
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal BoundedContinuousFunction
/-- Candidate: th:contrast (l.135-151). -/
theorem th_contrast (d : ℕ) (hd : d = 3 ∨ d = 4) :
    let s : ℝ := (d : ℝ) - 2
    ∃ (f₀ : Phase d → ℝ) (φ : Pos d → ℝ) (Qp Qm : (N : ℕ) → Config d N → ℝ),
      (IsProbDensity f₀ ∧ ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f₀ ∧ HasCompactSupport f₀) ∧
      (ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ ∧ HasCompactSupport φ ∧ ∀ x, 0 ≤ φ x ∧ φ x ≤ 1) ∧
      (∀ N, IsCcProbDensity (Qp N) ∧ IsSymmetric (densLaw (Qp N))) ∧
      (∀ N, IsCcProbDensity (Qm N) ∧ IsSymmetric (densLaw (Qm N))) ∧
      InitCond f₀ (fun N => densLaw (Qp N)) ∧ EnergyCond s f₀ (fun N => densLaw (Qp N)) ∧
      InitCond f₀ (fun N => densLaw (Qm N)) ∧ EnergyCond s f₀ (fun N => densLaw (Qm N)) ∧
      (∀ T : ℝ, 0 < T → ∀ N, ∀ᵐ Z ∂(densLaw (Qp N)), SurvivesUniquelyOn (odeField s 1) T Z) ∧
      (∀ N, ∀ᵐ Z ∂(densLaw (Qm N)), SurvivesUniquelyOn (odeField s 1) 1 Z) ∧
      (∀ N, AEMeasurable (fun Z : Config d N => particlePath (odeField s 1) 1 Z timeOne) (densLaw (Qp N))) ∧
      (∀ N, AEMeasurable (fun Z : Config d N => particlePath (odeField s 1) 1 Z timeOne) (densLaw (Qm N))) ∧
      (∀ N, AEMeasurable (fun Z : Config d N => particlePath (odeField s 1) 1 Z timeOne) (mixLaw (densLaw (Qp N)) (densLaw (Qm N)))) ∧
      -- (1)
      (∀ T : ℝ, 0 < T →
        ∃ f : ℝ → Phase d → ℝ, IsSmoothRieszSol s 1 f₀ 0 T f ∧
          (∀ f', IsSmoothRieszSol s 1 f₀ 0 T f' → ∀ t ∈ Icc (0 : ℝ) T, f' t = f t) ∧
          ∃ Φ : ℝ → Phase d → Phase d, IsSmoothCharFlow s 1 f 0 T Φ ∧
            (∀ Φ', IsSmoothCharFlow s 1 f 0 T Φ' → ∀ t ∈ Icc (0 : ℝ) T, Φ' t = Φ t) ∧
            ∀ k : ℕ, 1 ≤ k → ∃ Ψ : Config d k → C(Icc (0 : ℝ) T, Config d k), Continuous Ψ ∧
              (∀ z (t : Icc (0 : ℝ) T) i, Ψ z t i = Φ t (z i)) ∧
              (∀ n : ℕ, AEMeasurable (fun Z => (firstK k n).comp (particlePathC (odeField s 1) T Z))
                  (densLaw (Qp (k + n)))) ∧
              ∀ F : C(Icc (0 : ℝ) T, Config d k) →ᵇ ℝ,
                Tendsto (fun n : ℕ => ∫ Z, F ((firstK k n).comp (particlePathC (odeField s 1) T Z))
                    ∂(densLaw (Qp (k + n))))
                  atTop (𝓝 (∫ z, F (Ψ z) ∂(prodLaw f₀ k)))) ∧
      -- (2)
      (∃ f : ℝ → Phase d → ℝ, IsSmoothRieszSol s 1 f₀ 0 1 f ∧
        (∀ f', IsSmoothRieszSol s 1 f₀ 0 1 f' → ∀ t ∈ Icc (0 : ℝ) 1, f' t = f t) ∧
        ∫ x, φ x * spatialDensity (f 1) x = 1) ∧
      Tendsto (fun n : ℕ => expectFirstAtOne s φ (densLaw (Qp (n + 1)))) atTop (𝓝 1) ∧
      (∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
        expectFirstAtOne s φ (densLaw (Qm (2 * n + 1 + 1))) ≤ 1 / 2 + ε) ∧
      -- (3)
      InitCond f₀ (fun N => mixLaw (densLaw (Qp N)) (densLaw (Qm N))) ∧
      EnergyCond s f₀ (fun N => mixLaw (densLaw (Qp N)) (densLaw (Qm N))) ∧
      (∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
        1 / 16 - ε ≤ covFirstTwoAtOne s φ
          (mixLaw (densLaw (Qp (2 * n + 2))) (densLaw (Qm (2 * n + 2))))) :=
  by
    first | exact KineticRiesz.LaneG.th_contrast | (apply KineticRiesz.LaneG.th_contrast <;> assumption) | (simp only [PalomarKR06.riesz_iff, PalomarKR06.smooth_ext_iff, PalomarKR06.smooth_iff, PalomarKR06.tmax_eq] at *; apply KineticRiesz.LaneG.th_contrast <;> assumption)
end PalomarKR06.LaneG
end
end
end
section
set_option autoImplicit false
public section
open MeasureTheory ProbabilityTheory
open scoped ENNReal
namespace PalomarKR06
/-- `b` is centered in each variable for independent variables of laws `μ`, `ν`: its conditional
expectation given either variable vanishes (l.694-695). Integrability is part of the meaning. -/
@[expose] def IsCentered {E : Type*} [MeasurableSpace E] (μ ν : Measure E) (b : E → E → ℝ) :
    Prop :=
  Integrable (Function.uncurry b) (μ.prod ν) ∧ (∀ᵐ z ∂μ, ∫ z', b z z' ∂ν = 0) ∧
    ∀ᵐ z' ∂ν, ∫ z, b z z' ∂μ = 0
end PalomarKR06
end
end
section
set_option autoImplicit false
@[expose] public section
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal
namespace PalomarKR06
/-- `𝖴_N(a) = (N-1)⁻¹ ∑_{i ≠ j} a(z_i, z_j)` (eq:U, l.760). -/
noncomputable def ustat {d N : ℕ} (a : Phase d → Phase d → ℝ) (Z : Config d N) : ℝ :=
  ((N : ℝ) - 1)⁻¹ * ∑ p ∈ (Finset.univ : Finset (Fin N × Fin N)).filter (fun p => p.1 ≠ p.2),
    a (Z p.1) (Z p.2)
end PalomarKR06
end
end
section
set_option autoImplicit false
public section
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal
namespace PalomarKR06
/-- lem:stats (l.772-788), stated for an arbitrary probability law `μ` on `𝔻` (R-B2: ruled
strengthening of the `f_t` setup of l.758-765; consumers instantiate `μ := densMeas (f t)`).
Clause (a) `‖𝒰(b)‖₂ ≤ 2‖b‖₂`; (b) eq:moment with `C_j` depending only on `j` (RULED scope);
(c) eq:tail with an absolute `C > 0` (RULED scope; `0 ≤ L` is TYPING, R-B3); (d) eq:triple with an
absolute `C > 0` uniform in `p ∈ [1,2]` (S3 literal). `d₂(b)` (l.766-769), the normalized sum over
ordered distinct triples, and "centered in each of three variables" are written out in place. -/
theorem lem_stats {d : ℕ} :
    (∀ (N : ℕ) (μ : Measure (Phase d)) [IsProbabilityMeasure μ] (b : Phase d → Phase d → ℝ),
      IsCentered μ μ b →
      eLpNorm (ustat (N := N) b) 2 (Measure.pi fun _ : Fin N => μ) ≤
        2 * eLpNorm (Function.uncurry b) 2 (μ.prod μ)) ∧
    (∀ j : ℕ, Even j → 2 ≤ j → ∃ C_j : ℝ, ∀ (N : ℕ) (μ : Measure (Phase d)) [IsProbabilityMeasure μ]
      (b : Phase d → Phase d → ℝ), IsCentered μ μ b →
      eLpNorm (ustat (N := N) b) j (Measure.pi fun _ : Fin N => μ) ≤
        ENNReal.ofReal C_j * (eLpNorm (Function.uncurry b) 2 (μ.prod μ) +
          ENNReal.ofReal ((N : ℝ) ^ (-(1 / 2 : ℝ))) *
            max (essSup (fun z => eLpNorm (b z) 2 μ) μ)
              (essSup (fun z => eLpNorm (fun z' => b z' z) 2 μ) μ) +
          ENNReal.ofReal ((N : ℝ)⁻¹) * eLpNorm (Function.uncurry b) ∞ (μ.prod μ))) ∧
    (∃ C : ℝ, 0 < C ∧ ∀ (μ : Measure (Phase d)) [IsProbabilityMeasure μ]
      (bN : ℕ → Phase d → Phase d → ℝ) (b : Phase d → Phase d → ℝ) (L q : ℝ),
      (∀ N, IsCentered μ μ (bN N)) →
      AEStronglyMeasurable (Function.uncurry b) (μ.prod μ) →
      Tendsto (fun N => eLpNorm (Function.uncurry (bN N) - Function.uncurry b) 2 (μ.prod μ))
        atTop (𝓝 0) →
      0 ≤ L → eLpNorm (Function.uncurry b) 2 (μ.prod μ) ≤ ENNReal.ofReal L → 1 ≤ q →
      limsup (fun N => ∫⁻ Z, ENNReal.ofReal (|ustat (N := N) (bN N) Z| - C * L * q)
          ∂(Measure.pi fun _ : Fin N => μ)) atTop ≤ ENNReal.ofReal (C * L * Real.exp (-q))) ∧
    (∃ C : ℝ, 0 < C ∧ ∀ (N : ℕ) (μ : Measure (Phase d)) [IsProbabilityMeasure μ]
      (G : Phase d → Phase d → Phase d → ℝ) (p : ℝ),
      (Integrable (fun r : Phase d × Phase d × Phase d => G r.1 r.2.1 r.2.2) (μ.prod (μ.prod μ)) ∧
        (∀ᵐ q ∂(μ.prod μ), ∫ z, G z q.1 q.2 ∂μ = 0) ∧
        (∀ᵐ q ∂(μ.prod μ), ∫ z, G q.1 z q.2 ∂μ = 0) ∧
        ∀ᵐ q ∂(μ.prod μ), ∫ z, G q.1 q.2 z ∂μ = 0) →
      1 ≤ p → p ≤ 2 →
      eLpNorm (fun Z : Config d N => (((N : ℝ) - 1) ^ 2)⁻¹ *
          ∑ r ∈ (Finset.univ : Finset (Fin N × Fin N × Fin N)).filter
            (fun r => r.1 ≠ r.2.1 ∧ r.2.1 ≠ r.2.2 ∧ r.1 ≠ r.2.2), G (Z r.1) (Z r.2.1) (Z r.2.2))
          (ENNReal.ofReal p) (Measure.pi fun _ : Fin N => μ) ≤
        ENNReal.ofReal (C * (N : ℝ) ^ (3 / p - 2)) *
          eLpNorm (fun r : Phase d × Phase d × Phase d => G r.1 r.2.1 r.2.2) (ENNReal.ofReal p)
            (μ.prod (μ.prod μ))) :=
  by
    first | exact KineticRiesz.lem_stats | (apply KineticRiesz.lem_stats <;> assumption) | (simp only [PalomarKR06.riesz_iff, PalomarKR06.smooth_ext_iff, PalomarKR06.smooth_iff, PalomarKR06.tmax_eq] at *; apply KineticRiesz.lem_stats <;> assumption)
end PalomarKR06
end
end
