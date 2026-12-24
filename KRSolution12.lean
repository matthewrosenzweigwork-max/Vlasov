module
public import KineticRiesz.Frozen.LaneH.ThRound
public import KineticRiesz.Frozen.LaneH.ThRoundOddNPatch
public import KineticRiesz.Frozen.LaneA.CorGlobal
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
public import Mathlib.Probability.Moments.Covariance
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.MeasureTheory.Function.LpSeminorm.Defs
public import Mathlib.Topology.Order.ProjIcc
public import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
public import Mathlib.Probability.ConditionalProbability
public import Mathlib.MeasureTheory.Measure.GiryMonad
public import Mathlib.Topology.MetricSpace.Holder
/-! Statement surface reconstructed from the independently reviewed frozen declarations of the released kinetic Riesz development. Deliberate proof holes occur only at the explicitly compared theorem declarations. Definitions are taken verbatim from the release; Solution imports the unchanged proved declarations. -/
section
set_option autoImplicit false
public section
namespace PalomarKR12
open MeasureTheory
/-- Position space `ℝ^d` (R-1). -/
abbrev Pos (d : ℕ) := EuclideanSpace ℝ (Fin d)
end PalomarKR12
end
end
section
set_option autoImplicit false
public section
namespace PalomarKR12
open MeasureTheory
/-- Phase space `𝔻 = ℝ^d × ℝ^d`, `z = (x, v)` (L119). Product (max) norm, R-2 / W-2. -/
abbrev Phase (d : ℕ) := Pos d × Pos d
end PalomarKR12
end
end
section
set_option autoImplicit false
@[expose] public section
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal
namespace PalomarKR12
/-- Configurations `𝐙 = (Z_1, …, Z_N) ∈ 𝔻^N` (𝔻 at l.119). -/
abbrev Config (d N : ℕ) := Fin N → Phase d
end PalomarKR12
end
end
section
set_option autoImplicit false
@[expose] public section
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal
namespace PalomarKR12
/-- Distinct positions (`Ω_N`, l.971). -/
def NoCollision {d N : ℕ} (Z : Config d N) : Prop :=
  ∀ i j, i ≠ j → (Z i).1 ≠ (Z j).1
end PalomarKR12
end
end
section
set_option autoImplicit false
public section
namespace PalomarKR12
open MeasureTheory
/-- `eq:potential` (L87-89): `g_s(x) = |x|^{-s}/s` (`s > 0`), `-log |x|` (`s = 0`).
Consumers carry `0 ≤ s` (R-7). The value at `x = 0` is Mathlib's (`0`), watch W-1 (R-3). -/
@[expose] noncomputable def rieszPotential {d : ℕ} (s : ℝ) (x : Pos d) : ℝ :=
  if s = 0 then -Real.log ‖x‖ else ‖x‖ ^ (-s) / s
end PalomarKR12
end
end
section
set_option autoImplicit false
@[expose] public section
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal
namespace PalomarKR12
/-- `ρ_f(x) = ∫ f(x,v) dv` as a lower integral. -/
noncomputable def spatialDensityL {d : ℕ} (f : Phase d → ℝ) (x : Pos d) : ℝ≥0∞ :=
  ∫⁻ v, ENNReal.ofReal (f (x, v))
end PalomarKR12
end
end
section
set_option autoImplicit false
@[expose] public section
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal
namespace PalomarKR12
/-- `∬ g_s(x-y)₋ ρ(x) ρ(y)`. -/
noncomputable def interactionNeg {d : ℕ} (s : ℝ) (f : Phase d → ℝ) : ℝ≥0∞ :=
  ∫⁻ p : Pos d × Pos d, ENNReal.ofReal (-rieszPotential s (p.1 - p.2)) *
    spatialDensityL f p.1 * spatialDensityL f p.2
end PalomarKR12
end
end
section
set_option autoImplicit false
@[expose] public section
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal
namespace PalomarKR12
/-- `∬ g_s(x-y)₊ ρ(x) ρ(y)`. -/
noncomputable def interactionPos {d : ℕ} (s : ℝ) (f : Phase d → ℝ) : ℝ≥0∞ :=
  ∫⁻ p : Pos d × Pos d, ENNReal.ofReal (rieszPotential s (p.1 - p.2)) *
    spatialDensityL f p.1 * spatialDensityL f p.2
end PalomarKR12
end
end
section
set_option autoImplicit false
@[expose] public section
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal
namespace PalomarKR12
/-- `∫ |v|² f`. -/
noncomputable def kineticPart {d : ℕ} (f : Phase d → ℝ) : ℝ≥0∞ :=
  ∫⁻ z, ENNReal.ofReal (‖z.2‖ ^ 2 * f z)
end PalomarKR12
end
end
section
set_option autoImplicit false
@[expose] public section
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal
namespace PalomarKR12
/-- "`H(f)` is finite" (l.389, l.411): all three parts are finite. -/
def VlasovEnergyFinite {d : ℕ} (s : ℝ) (f : Phase d → ℝ) : Prop :=
  kineticPart f < ⊤ ∧ interactionPos s f < ⊤ ∧ interactionNeg s f < ⊤
end PalomarKR12
end
end
section
set_option autoImplicit false
@[expose] public section
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal
namespace PalomarKR12
/-- `H_N(𝐙)` (l.103). -/
noncomputable def particleEnergy {d N : ℕ} (s : ℝ) (Z : Config d N) : ℝ :=
  (2 * (N : ℝ))⁻¹ * ∑ i, ‖(Z i).2‖ ^ 2 +
    ((N : ℝ) ^ 2)⁻¹ * ∑ p ∈ (Finset.univ : Finset (Fin N × Fin N)).filter (fun p => p.1 < p.2),
      rieszPotential s ((Z p.1).1 - (Z p.2).1)
end PalomarKR12
end
end
section
set_option autoImplicit false
@[expose] public section
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal
namespace PalomarKR12
/-- `H(f)` (l.105). Meaningful only under `VlasovEnergyFinite`, which every predicate using it
carries (ruling R-4). -/
noncomputable def vlasovEnergy {d : ℕ} (s : ℝ) (f : Phase d → ℝ) : ℝ :=
  ((kineticPart f).toReal + ((interactionPos s f).toReal - (interactionNeg s f).toReal)) / 2
end PalomarKR12
end
end
section
set_option autoImplicit false
@[expose] public section
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal
namespace PalomarKR12
/-- eq:energy (l.130): `𝔼_{Q_N}|H_N - H(f₀)| → 0`, with `H(f₀)` finite and laws not charging the
collision set (watch W-1; for `s > 0` and `s = 0` the source energy is `+∞` there). -/
def EnergyCond {d : ℕ} (s : ℝ) (f₀ : Phase d → ℝ) (Q : (N : ℕ) → Measure (Config d N)) : Prop :=
  VlasovEnergyFinite s f₀ ∧ (∀ N, Q N {Z | ¬ NoCollision Z} = 0) ∧
    Tendsto (fun N => ∫⁻ Z, ENNReal.ofReal |particleEnergy s Z - vlasovEnergy s f₀| ∂(Q N))
      atTop (𝓝 0)
end PalomarKR12
end
end
section
set_option autoImplicit false
@[expose] public section
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal
namespace PalomarKR12
/-- Law of the first `k` of `k + n` particles (`Q_{N,k}` with `N = k + n`). -/
noncomputable def marg {d : ℕ} (k n : ℕ) (μ : Measure (Config d (k + n))) :
    Measure (Config d k) :=
  μ.map fun Z i => Z (Fin.castAdd n i)
end PalomarKR12
end
end
section
set_option autoImplicit false
@[expose] public section
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal
namespace PalomarKR12
/-- The measure with density `f` (identification of l.119). -/
noncomputable def densMeas {d : ℕ} (f : Phase d → ℝ) : Measure (Phase d) :=
  volume.withDensity fun z => ENNReal.ofReal (f z)
end PalomarKR12
end
end
section
set_option autoImplicit false
@[expose] public section
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal
namespace PalomarKR12
/-- `f^{⊗N}` as a measure on `𝔻^N` (`P_t = f_t^{⊗N}`, l.166). -/
noncomputable def prodLaw {d : ℕ} (f : Phase d → ℝ) (N : ℕ) : Measure (Config d N) :=
  Measure.pi fun _ : Fin N => densMeas f
end PalomarKR12
end
end
section
set_option autoImplicit false
@[expose] public section
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal
namespace PalomarKR12
/-- eq:init (l.126-129). -/
def InitCond {d : ℕ} (f₀ : Phase d → ℝ) (Q : (N : ℕ) → Measure (Config d N)) : Prop :=
  (∀ n, marg 1 n (Q (1 + n)) = prodLaw f₀ 1) ∧
    ∀ k, 1 ≤ k → Tendsto (fun n => InformationTheory.klDiv (marg k n (Q (k + n))) (prodLaw f₀ k))
      atTop (𝓝 0)
end PalomarKR12
end
end
section
set_option autoImplicit false
public section
namespace PalomarKR12
open MeasureTheory
/-- Probability density on phase space. -/
@[expose] def IsProbDensity {d : ℕ} (f₀ : Phase d → ℝ) : Prop :=
  (∀ z, 0 ≤ f₀ z) ∧ Integrable f₀ ∧ ∫ z, f₀ z = 1
end PalomarKR12
end
end
section
set_option autoImplicit false
@[expose] public section
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal
namespace PalomarKR12
/-- Symmetric law. -/
def IsSymmetric {d N : ℕ} (μ : Measure (Config d N)) : Prop :=
  ∀ σ : Equiv.Perm (Fin N), μ.map (fun Z => Z ∘ σ) = μ
end PalomarKR12
end
end
section
set_option autoImplicit false
public section
noncomputable section
namespace PalomarKR12.LaneG
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal BoundedContinuousFunction
/-- The time `1 ∈ [0,1]`. -/
@[expose] def timeOne : Icc (0 : ℝ) 1 := ⟨1, Set.right_mem_Icc.mpr zero_le_one⟩
end PalomarKR12.LaneG
end
end
end
section
set_option autoImplicit false
@[expose] public section
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal
namespace PalomarKR12
/-- Pair field `𝐙 ↦ (v_i, c ∑_{j ≠ i} K(x_i - x_j))_i`. -/
noncomputable def pairField {d N : ℕ} (c : ℝ) (K : Pos d → Pos d) (Z : Config d N) : Config d N :=
  fun i => ((Z i).2, c • ∑ j ∈ Finset.univ.filter (· ≠ i), K ((Z i).1 - (Z j).1))
end PalomarKR12
end
end
section
set_option autoImplicit false
public section
namespace PalomarKR12
open MeasureTheory
/-- `eq:potential` (L88-89): `K_s(x) = x / |x|^{s+2}`. Value at `0` is `0`, watch W-1. -/
@[expose] noncomputable def rieszForce {d : ℕ} (s : ℝ) (x : Pos d) : Pos d :=
  (‖x‖ ^ (s + 2))⁻¹ • x
end PalomarKR12
end
end
section
set_option autoImplicit false
@[expose] public section
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal
namespace PalomarKR12
/-- eq:ode (l.92-95) with coupling `κ` (l.5773; `κ = 1` is eq:ode): normalization `κ/N`,
Riesz force `K_s`. -/
noncomputable def odeField {d N : ℕ} (s : ℝ) (κ : ℝ) : Config d N → Config d N :=
  pairField (κ / N) (rieszForce s)
end PalomarKR12
end
end
section
set_option autoImplicit false
@[expose] public section
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal
namespace PalomarKR12
/-- `z` is a classical collision-free solution of `ż = F(z)` on `[0,T]` with `z 0 = Z₀`. -/
def IsCFSolution {d N : ℕ} (F : Config d N → Config d N) (T : ℝ) (Z₀ : Config d N)
    (z : ℝ → Config d N) : Prop :=
  z 0 = Z₀ ∧ (∀ t ∈ Icc (0 : ℝ) T, NoCollision (z t)) ∧
    ∀ t ∈ Icc (0 : ℝ) T, HasDerivWithinAt z (F (z t)) (Icc 0 T) t
end PalomarKR12
end
end
section
set_option autoImplicit false
@[expose] public section
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal
namespace PalomarKR12
/-- Existence together with uniqueness on `[0,T]` (the guard of `particlePath`).
For fields locally Lipschitz on `Ω_N` it is equivalent to `SurvivesOn`
(admission obligation `survivesUniquelyOn_iff_survivesOn`). -/
def SurvivesUniquelyOn {d N : ℕ} (F : Config d N → Config d N) (T : ℝ) (Z₀ : Config d N) : Prop :=
  ∃ z, IsCFSolution F T Z₀ z ∧ ∀ z', IsCFSolution F T Z₀ z' → EqOn z z' (Icc 0 T)
end PalomarKR12
end
end
section
set_option autoImplicit false
@[expose] public section
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal
namespace PalomarKR12
/-- The particle path on `[0,T]`: the unique collision-free solution, and the whole path equal to
zero otherwise (l.268, ruling R-B1). -/
noncomputable def particlePath {d N : ℕ} (F : Config d N → Config d N) (T : ℝ)
    (Z₀ : Config d N) : Icc (0 : ℝ) T → Config d N :=
  open Classical in
  if h : SurvivesUniquelyOn F T Z₀ then fun t => Classical.choose h t else fun _ => 0
end PalomarKR12
end
end
section
set_option autoImplicit false
public section
noncomputable section
namespace PalomarKR12.LaneG
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal BoundedContinuousFunction
/-- `𝔼_μ[φ(x_1(1))]` for the eq:ode particle path (normalization `1/N`, R-5). -/
@[expose] def expectFirstAtOne {d M : ℕ} (s : ℝ) (φ : Pos d → ℝ) (μ : Measure (Config d (M + 1))) :
    ℝ :=
  ∫ Z, φ ((particlePath (odeField s 1) 1 Z timeOne) 0).1 ∂μ
end PalomarKR12.LaneG
end
end
end
section
set_option autoImplicit false
public section
noncomputable section
namespace PalomarKR12.LaneG
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal BoundedContinuousFunction
/-- `q` is a probability density in `C_c^∞` (l.136, l.480-482). -/
@[expose] def IsCcProbDensity {α : Type*} [NormedAddCommGroup α] [NormedSpace ℝ α]
    [MeasureSpace α] (q : α → ℝ) : Prop :=
  ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) q ∧ HasCompactSupport q ∧ (∀ z, 0 ≤ q z) ∧ ∫ z, q z = 1
end PalomarKR12.LaneG
end
end
end
section
set_option autoImplicit false
public section
noncomputable section
namespace PalomarKR12.LaneG
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal BoundedContinuousFunction
/-- Law with density `q` with respect to Lebesgue measure (l.119 identification), on configuration
space `Config d N = (Phase d)^N`. The shared `PalomarKR12.densMeas` has the same body but is typed on
`Phase d` only, so it cannot carry `Q_N : Config d N → ℝ`; on `Phase d` the two agree
(`densLaw_eq_densMeas`, by `rfl`). -/
@[expose] def densLaw {α : Type*} [MeasureSpace α] (q : α → ℝ) : Measure α :=
  volume.withDensity fun z => ENNReal.ofReal (q z)
end PalomarKR12.LaneG
end
end
end
section
set_option autoImplicit false
public section
namespace PalomarKR12.LaneH
open MeasureTheory Filter Topology InformationTheory PalomarKR12
open PalomarKR12.LaneG (densLaw IsCcProbDensity timeOne expectFirstAtOne)
open scoped ENNReal NNReal ContDiff
open PalomarKR12.LaneG (densLaw IsCcProbDensity timeOne expectFirstAtOne)
/-- Probability density on a measure space. KEPT lane-local in v4.2: the frozen `PalomarKR12.IsProbDensity` is
stated on `Phase d` only, and this predicate is applied on `Config d N` and `Pos d`, so it cannot be replaced
(same body as `IsProbDensity`). -/
@[expose] def IsProbDens {α : Type*} [MeasureSpace α] (f : α → ℝ) : Prop :=
  (∀ z, 0 ≤ f z) ∧ Integrable f ∧ ∫ z, f z = 1
end PalomarKR12.LaneH
end
end
section
set_option autoImplicit false
public section
namespace PalomarKR12
open MeasureTheory Set
open scoped ENNReal NNReal
/-- Spatial density `ρ(x) = ∫ f(x, v) dv`. -/
@[expose] noncomputable def spatialDensity {d : ℕ} (f : Phase d → ℝ) (x : Pos d) : ℝ :=
  ∫ v, f (x, v)
end PalomarKR12
end
end
section
set_option autoImplicit false
public section
namespace PalomarKR12
open MeasureTheory Set
open scoped ENNReal NNReal
/-- eq:vp force `F = -g_s * ∇ρ`, derivative on the density (L97-101). -/
@[expose] noncomputable def rieszFieldSmooth {d : ℕ} (s : ℝ) (f : Phase d → ℝ) (x : Pos d) :
    Pos d :=
  -∫ y, rieszPotential s y • gradient (spatialDensity f) (x - y)
end PalomarKR12
end
end
section
set_option autoImplicit false
public section
namespace PalomarKR12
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

end PalomarKR12
end
end
section
set_option autoImplicit false
public section
namespace PalomarKR12
open MeasureTheory Set
open scoped ENNReal NNReal
/-- lem:local's class: no external field. -/
@[expose] def IsSmoothRieszSol {d : ℕ} (s κ : ℝ) (f₀ : Phase d → ℝ) (a b : ℝ)
    (f : ℝ → Phase d → ℝ) : Prop :=
  IsSmoothRieszSolExt s κ (fun _ _ => 0) f₀ a b f
private theorem smooth_iff {d : ℕ} (s κ : ℝ) (f₀ : Phase d → ℝ) (a b : ℝ) (f : ℝ → Phase d → ℝ) :
    IsSmoothRieszSol s κ f₀ a b f ↔ KineticRiesz.IsSmoothRieszSol s κ f₀ a b f := by
  simp only [IsSmoothRieszSol, KineticRiesz.IsSmoothRieszSol, PalomarKR12.smooth_ext_iff]

end PalomarKR12
end
end
section
set_option autoImplicit false
public section
namespace PalomarKR12.LaneH
open MeasureTheory Filter Topology InformationTheory PalomarKR12
open PalomarKR12.LaneG (densLaw IsCcProbDensity timeOne expectFirstAtOne)
open scoped ENNReal NNReal ContDiff
open PalomarKR12.LaneG (densLaw IsCcProbDensity timeOne expectFirstAtOne)
/-- R-6b (amended) self-contained form for the smooth class on `[a,b]` at unit coupling: membership plus
uniqueness ON `Icc a b`. Every statement below reads `f` only at times in `Icc a b` (W-6b). -/
@[expose] def IsUniqueSmoothSol {d : ℕ} (s : ℝ) (f₀ : Phase d → ℝ) (a b : ℝ) (f : ℝ → Phase d → ℝ) :
    Prop :=
  IsSmoothRieszSol s 1 f₀ a b f ∧
    ∀ f' : ℝ → Phase d → ℝ, IsSmoothRieszSol s 1 f₀ a b f' → ∀ t ∈ Set.Icc a b, f' t = f t
private theorem unique_iff {d : ℕ} (s : ℝ) (f₀ : Phase d → ℝ) (a b : ℝ) (f : ℝ → Phase d → ℝ) :
    IsUniqueSmoothSol s f₀ a b f ↔ KineticRiesz.LaneH.IsUniqueSmoothSol s f₀ a b f := by
  simp only [IsUniqueSmoothSol, KineticRiesz.LaneH.IsUniqueSmoothSol, PalomarKR12.smooth_iff]

end PalomarKR12.LaneH
end
end
section
set_option autoImplicit false
public section
namespace PalomarKR12.LaneH
open MeasureTheory Filter Topology InformationTheory PalomarKR12
open PalomarKR12.LaneG (densLaw IsCcProbDensity timeOne expectFirstAtOne)
open scoped ENNReal NNReal ContDiff
open PalomarKR12.LaneG (densLaw IsCcProbDensity timeOne expectFirstAtOne)
/-- Sequence of laws `N ↦ Q_N dZ` from densities on `𝔻^N` (l.119 identification). -/
@[expose] noncomputable def lawSeq {d : ℕ} (Q : (N : ℕ) → Config d N → ℝ) :
    (N : ℕ) → Measure (Config d N) :=
  fun N => densLaw (Q N)
end PalomarKR12.LaneH
end
end
section
set_option autoImplicit false
public section
namespace PalomarKR12.LaneH
open MeasureTheory Filter Topology InformationTheory PalomarKR12
open PalomarKR12.LaneG (densLaw IsCcProbDensity timeOne expectFirstAtOne)
open scoped ENNReal NNReal ContDiff
open PalomarKR12.LaneG (densLaw IsCcProbDensity timeOne expectFirstAtOne)
/-- observed relative entropy `H((D^N)_# Q | (D_# f₀)^{⊗N})` (eq:round) -/
@[expose] noncomputable def observedEntropy {d N : ℕ} (D : Phase d → Phase d)
    (μ : Measure (Config d N)) (f₀ : Phase d → ℝ) : ℝ≥0∞ :=
  klDiv (μ.map fun Z i => D (Z i)) (Measure.pi fun _ : Fin N => (densMeas f₀).map D)
end PalomarKR12.LaneH
end
end
section
set_option autoImplicit false
public section
namespace PalomarKR12.LaneH
open MeasureTheory Filter Topology InformationTheory PalomarKR12
open PalomarKR12.LaneG (densLaw IsCcProbDensity timeOne expectFirstAtOne)
open scoped ENNReal NNReal ContDiff
open PalomarKR12.LaneG (densLaw IsCcProbDensity timeOne expectFirstAtOne)
/-- Phases of all particles at time one under eq:ode (`κ = 1`, normalization `1/N`, l.93), via the shared
`particlePath` (R-5: the unique collision-free solution, whole path zero on breakdown, l.268). -/
@[expose] noncomputable def phaseAtOne {d N : ℕ} (s : ℝ) (Z : Config d N) : Config d N :=
  particlePath (odeField s 1) 1 Z ⟨1, ⟨zero_le_one, le_rfl⟩⟩
end PalomarKR12.LaneH
end
end
section
set_option autoImplicit false
public section
namespace PalomarKR12.LaneH
open MeasureTheory Filter Topology InformationTheory PalomarKR12
open PalomarKR12.LaneG (densLaw IsCcProbDensity timeOne expectFirstAtOne)
open scoped ENNReal NNReal ContDiff
open PalomarKR12.LaneG (densLaw IsCcProbDensity timeOne expectFirstAtOne)
/-- last coordinate of `v ∈ ℝ^d` (the axis `e_d`) -/
@[expose] noncomputable def lastCoord {d : ℕ} (v : Pos d) : ℝ :=
  ∑ j : Fin d, if j.val = d - 1 then v j else 0
end PalomarKR12.LaneH
end
end
section
set_option autoImplicit false
public section
namespace PalomarKR12.LaneH
open MeasureTheory Filter Topology InformationTheory PalomarKR12
open PalomarKR12.LaneG (densLaw IsCcProbDensity timeOne expectFirstAtOne)
open scoped ENNReal NNReal ContDiff
open PalomarKR12.LaneG (densLaw IsCcProbDensity timeOne expectFirstAtOne)
/-- transverse index `j` is rounded, given the sign of `v_d` (sgn 0 := +, l.6906) -/
@[expose] def roundedIndex {d : ℕ} (Iplus : Finset (Fin d)) (v : Pos d) (j : Fin d) : Prop :=
  j.val ≠ d - 1 ∧ (j ∈ Iplus ↔ 0 ≤ lastCoord v)
end PalomarKR12.LaneH
end
end
section
set_option autoImplicit false
public section
namespace PalomarKR12.LaneH
open MeasureTheory Filter Topology InformationTheory PalomarKR12
open PalomarKR12.LaneG (densLaw IsCcProbDensity timeOne expectFirstAtOne)
open scoped ENNReal NNReal ContDiff
open PalomarKR12.LaneG (densLaw IsCcProbDensity timeOne expectFirstAtOne)
/-- `D^v_u` (l.6907) -/
@[expose] noncomputable def roundV {d : ℕ} (Iplus : Finset (Fin d)) (u : ℝ) (z : Phase d) :
    Phase d :=
  (z.1, WithLp.toLp 2 (fun j => by
      classical exact if roundedIndex Iplus z.2 j then u * ⌊z.2 j / u⌋ else z.2 j))
end PalomarKR12.LaneH
end
end
section
set_option autoImplicit false
public section
namespace PalomarKR12.LaneH
open MeasureTheory Filter Topology InformationTheory PalomarKR12
open PalomarKR12.LaneG (densLaw IsCcProbDensity timeOne expectFirstAtOne)
open scoped ENNReal NNReal ContDiff
open PalomarKR12.LaneG (densLaw IsCcProbDensity timeOne expectFirstAtOne)
/-- `D^x_u` (l.6903-6907): left endpoint `n u` of the cell `[n u, (n+1) u)` -/
@[expose] noncomputable def roundX {d : ℕ} (Iplus : Finset (Fin d)) (u : ℝ) (z : Phase d) :
    Phase d :=
  (WithLp.toLp 2 (fun j => by
      classical exact if roundedIndex Iplus z.2 j then u * ⌊z.1 j / u⌋ else z.1 j), z.2)
end PalomarKR12.LaneH
end
end
section
set_option autoImplicit false
public section
namespace PalomarKR12.LaneH
open MeasureTheory Filter Topology InformationTheory PalomarKR12
open PalomarKR12.LaneG (densLaw IsCcProbDensity timeOne expectFirstAtOne)
open scoped ENNReal NNReal ContDiff
open PalomarKR12.LaneG (densLaw IsCcProbDensity timeOne expectFirstAtOne)
/-- th:round (l.6912-6924); "along the even sizes" scopes eq:gap only (R-H4) -/
theorem th_round (d : ℕ) (hd : 2 ≤ d) (s : ℝ) (hs : 0 < s) (hsd : s < d) :
    ∃ f0 : Phase d → ℝ, ∃ f : ℝ → Phase d → ℝ, ∃ φ : Pos d → ℝ,
      ContDiff ℝ ∞ f0 ∧ HasCompactSupport f0 ∧ IsProbDensity f0 ∧ IsUniqueSmoothSol s f0 0 1 f ∧
      ContDiff ℝ ∞ φ ∧ HasCompactSupport φ ∧ (∀ x, 0 ≤ φ x ∧ φ x ≤ 1) ∧
      ∫ x, φ x * spatialDensity (f 1) x = 1 ∧
      ∃ a₀ : ℝ, a₀ < 1 / d ∧ ∀ a : ℝ, a₀ < a → a < 1 / d →
        ∀ b : ℝ, 1 / d < b → b < (1 - a) / (d - 1) →
        ∃ Q : (N : ℕ) → Config d N → ℝ,
          (∀ N, ContDiff ℝ ∞ (Q N) ∧ IsProbDens (Q N) ∧ IsSymmetric (densLaw (Q N))) ∧
          InitCond f0 (lawSeq Q) ∧ EnergyCond s f0 (lawSeq Q) ∧
          (∀ N, AEMeasurable (phaseAtOne (d := d) (N := N) s) (lawSeq Q N)) ∧
          (∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop, Even N → ∀ h : 0 < N,
            ∫ Z, φ (phaseAtOne s Z ⟨0, h⟩).1 ∂(lawSeq Q N) ≤ 1 / 2 + ε) ∧
          (∃ C : ℝ, ∀ᶠ N : ℕ in atTop, klDiv (lawSeq Q N) (prodLaw f0 N) ≤
            ENNReal.ofReal (C * N * Real.log N)) ∧
          (∀ Iplus : Finset (Fin d), ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop,
            observedEntropy (roundX Iplus ((N : ℝ) ^ (-b))) (lawSeq Q N) f0 ≤ ENNReal.ofReal (ε * N) ∧
            observedEntropy (roundV Iplus ((N : ℝ) ^ (a - b))) (lawSeq Q N) f0 ≤ ENNReal.ofReal (ε * N)) :=
  by
    first | exact KineticRiesz.LaneH.th_round | (apply KineticRiesz.LaneH.th_round <;> assumption) | (simp only [PalomarKR12.smooth_ext_iff, PalomarKR12.smooth_iff, PalomarKR12.LaneH.unique_iff] at *; apply KineticRiesz.LaneH.th_round <;> assumption)
end PalomarKR12.LaneH
end
end
section
set_option autoImplicit false
@[expose] public section
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal
namespace PalomarKR12
/-- Pointwise product density `∏_i f(z_i)`. -/
noncomputable def prodDensity {d N : ℕ} (f : Phase d → ℝ) (Z : Config d N) : ℝ :=
  ∏ i, f (Z i)
end PalomarKR12
end
end
section
set_option autoImplicit false
public section
namespace PalomarKR12.LaneH
open MeasureTheory Filter Topology InformationTheory PalomarKR12
open PalomarKR12.LaneG (densLaw IsCcProbDensity timeOne expectFirstAtOne)
open scoped ENNReal NNReal ContDiff
open PalomarKR12.LaneG (densLaw IsCcProbDensity timeOne expectFirstAtOne)
/-- SF-10 odd-N patch (internal helper node `th:round#oddN-patch`, not a numbered statement): the product
law satisfies, at every size, the all-N clauses of th:round other than eq:energy (eq:energy for i.i.d. data
is the shared node R-IID, owner B). Source precedent: th:failure's proof, l.6811. -/
theorem th_round_oddN_patch (d : ℕ) (f0 : Phase d → ℝ) (hf : IsProbDensity f0) :
    (∀ n : ℕ, marg 1 n (prodLaw f0 (1 + n)) = prodLaw f0 1) ∧
    (∀ k n : ℕ, klDiv (marg k n (prodLaw f0 (k + n))) (prodLaw f0 k) = 0) ∧
    (∀ N : ℕ, klDiv (prodLaw f0 N) (prodLaw f0 N) = 0) ∧
    (∀ D : Phase d → Phase d, Measurable D → ∀ N : ℕ, observedEntropy D (prodLaw f0 N) f0 = 0) ∧
    (∀ N : ℕ, IsSymmetric (prodLaw f0 N)) ∧
    (∀ N : ℕ, prodLaw f0 N = densLaw (prodDensity (N := N) f0)) ∧
    (ContDiff ℝ ∞ f0 → ∀ N : ℕ, ContDiff ℝ ∞ (prodDensity (N := N) f0)) :=
  by
    first | exact KineticRiesz.LaneH.th_round_oddN_patch | (apply KineticRiesz.LaneH.th_round_oddN_patch <;> assumption) | (simp only [PalomarKR12.smooth_ext_iff, PalomarKR12.smooth_iff, PalomarKR12.LaneH.unique_iff] at *; apply KineticRiesz.LaneH.th_round_oddN_patch <;> assumption)
end PalomarKR12.LaneH
end
end
section
set_option autoImplicit false
@[expose] public section
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal
namespace PalomarKR12
/-- Contiguity (l.166-169); plain measures, so subprobabilities are allowed (l.170). -/
def ContiguousTo {d : ℕ} (G P : (N : ℕ) → Measure (Config d N)) : Prop :=
  ∀ A : (N : ℕ) → Set (Config d N), (∀ N, MeasurableSet (A N)) →
    Tendsto (fun N => P N (A N)) atTop (𝓝 0) → Tendsto (fun N => G N (A N)) atTop (𝓝 0)
end PalomarKR12
end
end
section
set_option autoImplicit false
public section
namespace PalomarKR12
open MeasureTheory
/-- `eq:range` (L241-246), lane D's literal form. `d ≥ 2` (L234) and `s ≥ 0` (L240) are separate
premises at every use; for `d < 2` this predicate is `False`. -/
@[expose] def EqRange (d : ℕ) (s : ℝ) : Prop :=
  (d = 2 ∧ s < 5 - Real.sqrt 22) ∨ (d = 3 ∧ s ≤ 0.902) ∨ (d = 4 ∧ s ≤ 1.455) ∨
    (5 ≤ d ∧ s < ((d : ℝ) - 1) / 2)
end PalomarKR12
end
end
section
set_option autoImplicit false
public section
namespace PalomarKR12
open MeasureTheory Set
open scoped ENNReal NNReal
/-- `eq:weight` (L183-188): positive `C²` weight, `|∇w| + |∇²w| ≤ C w`, `∫ (1+|v|²) w < ∞`. -/
@[expose] def IsAdmissibleWeight {d : ℕ} (w : Phase d → ℝ) : Prop :=
  (∀ z, 0 < w z) ∧ ContDiff ℝ 2 w ∧
  (∃ C : ℝ, ∀ z, ‖fderiv ℝ w z‖ + ‖iteratedFDeriv ℝ 2 w z‖ ≤ C * w z) ∧
  Integrable (fun z : Phase d => (1 + ‖z.2‖ ^ 2) * w z)
end PalomarKR12
end
end
section
set_option autoImplicit false
public section
namespace PalomarKR12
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
end PalomarKR12
end
end
section
set_option autoImplicit false
public section
namespace PalomarKR12
open MeasureTheory Set
open scoped ENNReal NNReal
/-- Sheared weight `w_t(x, v) = w(x - t v, v)` (L228). -/
@[expose] def shearWeight {d : ℕ} (w : Phase d → ℝ) (t : ℝ) (z : Phase d) : ℝ :=
  w (z.1 - t • z.2, z.2)
end PalomarKR12
end
end
section
set_option autoImplicit false
public section
namespace PalomarKR12
open MeasureTheory Set
open scoped ENNReal NNReal
/-- `eq:vlasov` (L162-164): `F(x) = ∫_𝔻 K(x - y) f(y, w) dy dw`. -/
@[expose] noncomputable def vlasovForce {d : ℕ} (K : Pos d → Pos d) (f : Phase d → ℝ)
    (x : Pos d) : Pos d :=
  ∫ p, f p • K (x - p.1)
end PalomarKR12
end
end
section
set_option autoImplicit false
public section
namespace PalomarKR12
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
private theorem weighted_iff {d : ℕ} (K : Pos d → Pos d) (w f₀ : Phase d → ℝ) (T : ℝ) (f : ℝ → Phase d → ℝ) (Φ : ℝ → Phase d → Phase d) :
    IsWeightedCharSol K w f₀ T f Φ ↔ KineticRiesz.IsWeightedCharSol K w f₀ T f Φ := by
  constructor
  · rintro ⟨h0,h1,h2,h3,h4,h5,h6,h7⟩; exact ⟨h0,h1,h2,h3,h4,h5,h6,h7⟩
  · rintro ⟨h0,h1,h2,h3,h4,h5,h6,h7⟩; exact ⟨h0,h1,h2,h3,h4,h5,h6,h7⟩

end PalomarKR12
end
end
section
set_option autoImplicit false
public section
namespace PalomarKR12
open MeasureTheory
/-- `eq:K` (L236-239): for `j = 0,1,2`, `|∇^j K(y)| ≤ C_K |y|^{-1-s-j}` for `0 < |y| ≤ 1`, and
`sup_{|y| ≥ 1} |∇^j K(y)| ≤ C_K`. The regularity `K ∈ C²(ℝ^d∖{0})` is a separate premise. -/
@[expose] def KernelBounds {d : ℕ} (s CK : ℝ) (K : Pos d → Pos d) : Prop :=
  ∀ j : ℕ, j ≤ 2 →
    (∀ y : Pos d, 0 < ‖y‖ → ‖y‖ ≤ 1 →
      ‖iteratedFDeriv ℝ j K y‖ ≤ CK * ‖y‖ ^ (-(1 + s + j))) ∧
    (∀ y : Pos d, 1 ≤ ‖y‖ → ‖iteratedFDeriv ℝ j K y‖ ≤ CK)
end PalomarKR12
end
end
section
set_option autoImplicit false
@[expose] public section
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal
namespace PalomarKR12
/-- "The classical particle solution exists without collisions on `[0,T]`" (l.251-252). -/
def SurvivesOn {d N : ℕ} (F : Config d N → Config d N) (T : ℝ) (Z₀ : Config d N) : Prop :=
  ∃ z, IsCFSolution F T Z₀ z
end PalomarKR12
end
end
section
set_option autoImplicit false
@[expose] public section
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal
namespace PalomarKR12
/-- `Q_N(t)`: the law at time `t ∈ [0,T]` of the particles started from the law `Q`. -/
noncomputable def lawAt {d N : ℕ} (F : Config d N → Config d N) (T : ℝ)
    (Q : Measure (Config d N)) (t : Icc (0 : ℝ) T) : Measure (Config d N) :=
  Q.map fun Z => particlePath F T Z t
end PalomarKR12
end
end
section
set_option autoImplicit false
@[expose] public section
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal
namespace PalomarKR12
/-- Law of the first `k ≤ N` particles (for `k = k_N` varying with `N`). -/
noncomputable def margLE {d N : ℕ} (k : ℕ) (hk : k ≤ N) (μ : Measure (Config d N)) :
    Measure (Config d k) :=
  μ.map fun Z i => Z (Fin.castLE hk i)
end PalomarKR12
end
end
section
set_option autoImplicit false
public section
namespace PalomarKR12
open MeasureTheory Set
open scoped ENNReal NNReal
/-- `T_*` (L228-232): sup of the horizons `T` carrying a class solution on `[0,T]`.
The supremum ranges over solutions `IsWeightedCharSol` with these initial data. -/
@[expose] noncomputable def vlasovTStar {d : ℕ} (K : Pos d → Pos d) (w f₀ : Phase d → ℝ) :
    ℝ≥0∞ :=
  ⨆ (T : ℝ≥0) (_ : ∃ f Φ, IsWeightedCharSol K w f₀ T f Φ), (T : ℝ≥0∞)
private theorem tstar_eq {d : ℕ} (K : Pos d → Pos d) (w f₀ : Phase d → ℝ) :
    vlasovTStar K w f₀ = KineticRiesz.vlasovTStar K w f₀ := by
  simp only [vlasovTStar, KineticRiesz.vlasovTStar, PalomarKR12.weighted_iff]

end PalomarKR12
end
end
section
set_option autoImplicit false
public section
namespace PalomarKR12
open MeasureTheory Set
open scoped ENNReal NNReal
/-- Force in `L¹(0,T; W^{1,∞})`, Lipschitz representative (cor:weak, `d = 2`). -/
@[expose] def ForceL1W1Inf {d : ℕ} (T : ℝ) (G : ℝ → Pos d → Pos d) : Prop :=
  ∃ a : ℝ → ℝ, IntegrableOn a (Ioo 0 T) ∧ ∀ᵐ t ∂(volume.restrict (Ioo 0 T)),
    (∀ x, ‖G t x‖ ≤ a t) ∧ LipschitzWith (Real.toNNReal (a t)) (G t)
end PalomarKR12
end
end
section
set_option autoImplicit false
public section
namespace PalomarKR12
open MeasureTheory Set
open scoped ENNReal NNReal
/-- Narrowly continuous distributional probability solution of eq:vlasov on `[0,T]` with force `G`,
initial datum `f₀`; integrability clauses make every integral meaningful (R-4, R-A5). -/
@[expose] def IsDistribSolution {d : ℕ} (f₀ : Phase d → ℝ) (T : ℝ)
    (g : ℝ → ProbabilityMeasure (Phase d)) (G : ℝ → Pos d → Pos d) : Prop :=
  ContinuousOn g (Icc 0 T) ∧
  ((g 0 : Measure (Phase d)) = volume.withDensity (fun z => ENNReal.ofReal (f₀ z))) ∧
  (∀ C : Set (Phase d), IsCompact C →
    ∫⁻ t in Ioo 0 T, ∫⁻ z in C, ‖G t z.1‖ₑ ∂(g t : Measure (Phase d)) < ⊤) ∧
  ∀ φ : ℝ × Phase d → ℝ, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ → HasCompactSupport φ →
    tsupport φ ⊆ Ioo 0 T ×ˢ univ →
    IntegrableOn (fun t => ∫ z, fderiv ℝ φ (t, z) (1, (z.2, G t z.1)) ∂(g t : Measure (Phase d)))
      (Ioo 0 T) ∧
    (∀ᵐ t ∂(volume.restrict (Ioo 0 T)),
      Integrable (fun z => fderiv ℝ φ (t, z) (1, (z.2, G t z.1))) (g t : Measure (Phase d))) ∧
    ∫ t in Ioo 0 T, ∫ z, fderiv ℝ φ (t, z) (1, (z.2, G t z.1)) ∂(g t : Measure (Phase d)) = 0
end PalomarKR12
end
end
section
set_option autoImplicit false
public section
namespace PalomarKR12
open MeasureTheory Set
open scoped ENNReal NNReal
/-- `G` is a Lebesgue representative of `K * ρ_g` for a.e. `t ∈ (0,T)`. -/
@[expose] def IsForceOf {d : ℕ} (K : Pos d → Pos d) (T : ℝ)
    (g : ℝ → ProbabilityMeasure (Phase d)) (G : ℝ → Pos d → Pos d) : Prop :=
  ∀ᵐ t ∂(volume.restrict (Ioo 0 T)), ∀ᵐ x ∂(volume : Measure (Pos d)),
    Integrable (fun y => K (x - y)) ((g t : Measure (Phase d)).map Prod.fst) ∧
    G t x = ∫ y, K (x - y) ∂((g t : Measure (Phase d)).map Prod.fst)
end PalomarKR12
end
end
section
set_option autoImplicit false
public section
namespace PalomarKR12
open MeasureTheory Set
open scoped ENNReal NNReal
/-- `ρ_g ∈ L²(0,T; L^p(ℝ^d))` (eq:spatial). -/
@[expose] def SpatialL2Lp {d : ℕ} (T : ℝ) (g : ℝ → ProbabilityMeasure (Phase d)) (p : ℝ) :
    Prop :=
  ∃ r : ℝ → Pos d → ℝ, Measurable (Function.uncurry r) ∧ (∀ t x, 0 ≤ r t x) ∧
    (∀ᵐ t ∂(volume.restrict (Ioo 0 T)),
      (g t : Measure (Phase d)).map Prod.fst =
        volume.withDensity (fun x => ENNReal.ofReal (r t x))) ∧
    ∫⁻ t in Ioo 0 T, eLpNorm (r t) (ENNReal.ofReal p) volume ^ 2 < ⊤
end PalomarKR12
end
end
section
set_option autoImplicit false
@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal
namespace PalomarKR12
theorem cor_global {d : ℕ} (s : ℝ) (hs0 : 0 ≤ s) (c : ℝ) (hc : c ≠ 0)
    (hs : EqRange d s)
    (hcase : (d = 3 ∨ d = 4) ∨ (2 ≤ d ∧ s = 0) ∨
      (5 ≤ d ∧ 0 < s ∧ s ≤ 3 * ((d : ℝ) - 1) / ((d : ℝ) + 2) ∧ (c < 0 → s < 2)))
    (w f₀ : Phase d → ℝ) (hw : IsAdmissibleWeight w) (hlen : IsLengthAdmissible w f₀) :
    let K : Pos d → Pos d := fun x => c • rieszForce s x
    vlasovTStar K w f₀ = ⊤ ∧
    ∀ (T : ℝ), 0 < T →
      ∀ (Q : (N : ℕ) → Measure (Config d N)), (∀ N, IsProbabilityMeasure (Q N)) →
      ContiguousTo Q (prodLaw f₀) →
    ∃ f : ℝ → Phase d → ℝ, ∃ Φ : ℝ → Phase d → Phase d,
      IsWeightedCharSol K w f₀ T f Φ ∧
      (∀ f' Φ', IsWeightedCharSol K w f₀ T f' Φ' →
        ∀ t ∈ Set.Icc (0 : ℝ) T, f' t = f t ∧ Φ' t = Φ t) ∧
      ∀ κ : ℕ → ℝ, ((κ = fun N : ℕ => ((N : ℝ) - 1)⁻¹) ∨ (κ = fun N : ℕ => (N : ℝ)⁻¹)) →
        Tendsto (fun N => Q N {Z | ¬ SurvivesOn (pairField (κ N) K) T Z}) atTop (𝓝 0) ∧
        (∀ ε : ℝ≥0∞, 0 < ε → Tendsto (fun N => Q N {Z | ε ≤ (N : ℝ≥0∞)⁻¹ * ∑ i : Fin N,
            ⨆ t : Icc (0 : ℝ) T, edist (particlePath (pairField (κ N) K) T Z t i)
              (Φ t (Z i))}) atTop (𝓝 0)) ∧
        ((∀ N : ℕ, ∀ t : Icc (0 : ℝ) T,
            AEMeasurable (fun Z => particlePath (pairField (κ N) K) T Z t) (Q N)) ∧
          ∀ tN : ℕ → Icc (0 : ℝ) T,
          ContiguousTo (fun N => lawAt (pairField (κ N) K) T (Q N) (tN N))
            (fun N => prodLaw (f (tN N)) N)) ∧
        ((∀ N, IsSymmetric (Q N)) → ∀ k : ℕ → ℕ, (∀ N, 1 ≤ k N) →
          Tendsto (fun N => (k N : ℝ) / N) atTop (𝓝 0) →
          ∀ ε : ℝ≥0∞, 0 < ε → ∀ᶠ N in atTop, ∀ hk : k N ≤ N, ∀ t : Icc (0 : ℝ) T,
            etvDist (margLE (k N) hk (lawAt (pairField (κ N) K) T (Q N) t))
              (prodLaw (f t) (k N)) ≤ ε) :=
  by
    first | exact KineticRiesz.cor_global | (apply KineticRiesz.cor_global <;> assumption) | (simp only [PalomarKR12.smooth_ext_iff, PalomarKR12.weighted_iff, PalomarKR12.smooth_iff, PalomarKR12.LaneH.unique_iff, PalomarKR12.tstar_eq] at *; apply KineticRiesz.cor_global <;> assumption)
end PalomarKR12
end
end
end
