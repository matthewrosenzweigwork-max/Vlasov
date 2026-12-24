module
public import KineticRiesz.Frozen.LaneH.PrGibbsRound
public import KineticRiesz.Frozen.LaneH.PrGibbsFailure
public import KineticRiesz.Frozen.LaneH.PrGibbsSlow
public import KineticRiesz.Frozen.LaneH.PrGibbsSlowPart1
public import KineticRiesz.Frozen.LaneG.ThFailure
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
public import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
public import Mathlib.Probability.ConditionalProbability
public import Mathlib.MeasureTheory.Measure.GiryMonad
/-! Statement surface reconstructed from the independently reviewed frozen declarations of the released kinetic Riesz development. Deliberate proof holes occur only at the explicitly compared theorem declarations. Definitions are taken verbatim from the release; Solution imports the unchanged proved declarations. -/
section
set_option autoImplicit false
public section
namespace PalomarKR02
open MeasureTheory
/-- Position space `ℝ^d` (R-1). -/
abbrev Pos (d : ℕ) := EuclideanSpace ℝ (Fin d)
end PalomarKR02
end
end
section
set_option autoImplicit false
public section
namespace PalomarKR02
open MeasureTheory
/-- Phase space `𝔻 = ℝ^d × ℝ^d`, `z = (x, v)` (L119). Product (max) norm, R-2 / W-2. -/
abbrev Phase (d : ℕ) := Pos d × Pos d
end PalomarKR02
end
end
section
set_option autoImplicit false
@[expose] public section
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal
namespace PalomarKR02
/-- Configurations `𝐙 = (Z_1, …, Z_N) ∈ 𝔻^N` (𝔻 at l.119). -/
abbrev Config (d N : ℕ) := Fin N → Phase d
end PalomarKR02
end
end
section
set_option autoImplicit false
@[expose] public section
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal
namespace PalomarKR02
/-- Distinct positions (`Ω_N`, l.971). -/
def NoCollision {d N : ℕ} (Z : Config d N) : Prop :=
  ∀ i j, i ≠ j → (Z i).1 ≠ (Z j).1
end PalomarKR02
end
end
section
set_option autoImplicit false
public section
namespace PalomarKR02
open MeasureTheory
/-- `eq:potential` (L87-89): `g_s(x) = |x|^{-s}/s` (`s > 0`), `-log |x|` (`s = 0`).
Consumers carry `0 ≤ s` (R-7). The value at `x = 0` is Mathlib's (`0`), watch W-1 (R-3). -/
@[expose] noncomputable def rieszPotential {d : ℕ} (s : ℝ) (x : Pos d) : ℝ :=
  if s = 0 then -Real.log ‖x‖ else ‖x‖ ^ (-s) / s
end PalomarKR02
end
end
section
set_option autoImplicit false
@[expose] public section
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal
namespace PalomarKR02
/-- `ρ_f(x) = ∫ f(x,v) dv` as a lower integral. -/
noncomputable def spatialDensityL {d : ℕ} (f : Phase d → ℝ) (x : Pos d) : ℝ≥0∞ :=
  ∫⁻ v, ENNReal.ofReal (f (x, v))
end PalomarKR02
end
end
section
set_option autoImplicit false
@[expose] public section
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal
namespace PalomarKR02
/-- `∬ g_s(x-y)₋ ρ(x) ρ(y)`. -/
noncomputable def interactionNeg {d : ℕ} (s : ℝ) (f : Phase d → ℝ) : ℝ≥0∞ :=
  ∫⁻ p : Pos d × Pos d, ENNReal.ofReal (-rieszPotential s (p.1 - p.2)) *
    spatialDensityL f p.1 * spatialDensityL f p.2
end PalomarKR02
end
end
section
set_option autoImplicit false
@[expose] public section
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal
namespace PalomarKR02
/-- `∬ g_s(x-y)₊ ρ(x) ρ(y)`. -/
noncomputable def interactionPos {d : ℕ} (s : ℝ) (f : Phase d → ℝ) : ℝ≥0∞ :=
  ∫⁻ p : Pos d × Pos d, ENNReal.ofReal (rieszPotential s (p.1 - p.2)) *
    spatialDensityL f p.1 * spatialDensityL f p.2
end PalomarKR02
end
end
section
set_option autoImplicit false
@[expose] public section
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal
namespace PalomarKR02
/-- `∫ |v|² f`. -/
noncomputable def kineticPart {d : ℕ} (f : Phase d → ℝ) : ℝ≥0∞ :=
  ∫⁻ z, ENNReal.ofReal (‖z.2‖ ^ 2 * f z)
end PalomarKR02
end
end
section
set_option autoImplicit false
@[expose] public section
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal
namespace PalomarKR02
/-- "`H(f)` is finite" (l.389, l.411): all three parts are finite. -/
def VlasovEnergyFinite {d : ℕ} (s : ℝ) (f : Phase d → ℝ) : Prop :=
  kineticPart f < ⊤ ∧ interactionPos s f < ⊤ ∧ interactionNeg s f < ⊤
end PalomarKR02
end
end
section
set_option autoImplicit false
@[expose] public section
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal
namespace PalomarKR02
/-- `H_N(𝐙)` (l.103). -/
noncomputable def particleEnergy {d N : ℕ} (s : ℝ) (Z : Config d N) : ℝ :=
  (2 * (N : ℝ))⁻¹ * ∑ i, ‖(Z i).2‖ ^ 2 +
    ((N : ℝ) ^ 2)⁻¹ * ∑ p ∈ (Finset.univ : Finset (Fin N × Fin N)).filter (fun p => p.1 < p.2),
      rieszPotential s ((Z p.1).1 - (Z p.2).1)
end PalomarKR02
end
end
section
set_option autoImplicit false
@[expose] public section
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal
namespace PalomarKR02
/-- `H(f)` (l.105). Meaningful only under `VlasovEnergyFinite`, which every predicate using it
carries (ruling R-4). -/
noncomputable def vlasovEnergy {d : ℕ} (s : ℝ) (f : Phase d → ℝ) : ℝ :=
  ((kineticPart f).toReal + ((interactionPos s f).toReal - (interactionNeg s f).toReal)) / 2
end PalomarKR02
end
end
section
set_option autoImplicit false
@[expose] public section
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal
namespace PalomarKR02
/-- eq:energy (l.130): `𝔼_{Q_N}|H_N - H(f₀)| → 0`, with `H(f₀)` finite and laws not charging the
collision set (watch W-1; for `s > 0` and `s = 0` the source energy is `+∞` there). -/
def EnergyCond {d : ℕ} (s : ℝ) (f₀ : Phase d → ℝ) (Q : (N : ℕ) → Measure (Config d N)) : Prop :=
  VlasovEnergyFinite s f₀ ∧ (∀ N, Q N {Z | ¬ NoCollision Z} = 0) ∧
    Tendsto (fun N => ∫⁻ Z, ENNReal.ofReal |particleEnergy s Z - vlasovEnergy s f₀| ∂(Q N))
      atTop (𝓝 0)
end PalomarKR02
end
end
section
set_option autoImplicit false
@[expose] public section
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal
namespace PalomarKR02
/-- Law of the first `k` of `k + n` particles (`Q_{N,k}` with `N = k + n`). -/
noncomputable def marg {d : ℕ} (k n : ℕ) (μ : Measure (Config d (k + n))) :
    Measure (Config d k) :=
  μ.map fun Z i => Z (Fin.castAdd n i)
end PalomarKR02
end
end
section
set_option autoImplicit false
@[expose] public section
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal
namespace PalomarKR02
/-- The measure with density `f` (identification of l.119). -/
noncomputable def densMeas {d : ℕ} (f : Phase d → ℝ) : Measure (Phase d) :=
  volume.withDensity fun z => ENNReal.ofReal (f z)
end PalomarKR02
end
end
section
set_option autoImplicit false
@[expose] public section
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal
namespace PalomarKR02
/-- `f^{⊗N}` as a measure on `𝔻^N` (`P_t = f_t^{⊗N}`, l.166). -/
noncomputable def prodLaw {d : ℕ} (f : Phase d → ℝ) (N : ℕ) : Measure (Config d N) :=
  Measure.pi fun _ : Fin N => densMeas f
end PalomarKR02
end
end
section
set_option autoImplicit false
@[expose] public section
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal
namespace PalomarKR02
/-- eq:init (l.126-129). -/
def InitCond {d : ℕ} (f₀ : Phase d → ℝ) (Q : (N : ℕ) → Measure (Config d N)) : Prop :=
  (∀ n, marg 1 n (Q (1 + n)) = prodLaw f₀ 1) ∧
    ∀ k, 1 ≤ k → Tendsto (fun n => InformationTheory.klDiv (marg k n (Q (k + n))) (prodLaw f₀ k))
      atTop (𝓝 0)
end PalomarKR02
end
end
section
set_option autoImplicit false
public section
namespace PalomarKR02
open MeasureTheory
/-- Probability density on phase space. -/
@[expose] def IsProbDensity {d : ℕ} (f₀ : Phase d → ℝ) : Prop :=
  (∀ z, 0 ≤ f₀ z) ∧ Integrable f₀ ∧ ∫ z, f₀ z = 1
end PalomarKR02
end
end
section
set_option autoImplicit false
@[expose] public section
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal
namespace PalomarKR02
/-- Symmetric law. -/
def IsSymmetric {d N : ℕ} (μ : Measure (Config d N)) : Prop :=
  ∀ σ : Equiv.Perm (Fin N), μ.map (fun Z => Z ∘ σ) = μ
end PalomarKR02
end
end
section
set_option autoImplicit false
public section
namespace PalomarKR02
open MeasureTheory Set
open scoped ENNReal NNReal
/-- Spatial density `ρ(x) = ∫ f(x, v) dv`. -/
@[expose] noncomputable def spatialDensity {d : ℕ} (f : Phase d → ℝ) (x : Pos d) : ℝ :=
  ∫ v, f (x, v)
end PalomarKR02
end
end
section
set_option autoImplicit false
public section
noncomputable section
namespace PalomarKR02.LaneG
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal BoundedContinuousFunction
/-- The time `1 ∈ [0,1]`. -/
@[expose] def timeOne : Icc (0 : ℝ) 1 := ⟨1, Set.right_mem_Icc.mpr zero_le_one⟩
end PalomarKR02.LaneG
end
end
end
section
set_option autoImplicit false
@[expose] public section
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal
namespace PalomarKR02
/-- Pair field `𝐙 ↦ (v_i, c ∑_{j ≠ i} K(x_i - x_j))_i`. -/
noncomputable def pairField {d N : ℕ} (c : ℝ) (K : Pos d → Pos d) (Z : Config d N) : Config d N :=
  fun i => ((Z i).2, c • ∑ j ∈ Finset.univ.filter (· ≠ i), K ((Z i).1 - (Z j).1))
end PalomarKR02
end
end
section
set_option autoImplicit false
public section
namespace PalomarKR02
open MeasureTheory
/-- `eq:potential` (L88-89): `K_s(x) = x / |x|^{s+2}`. Value at `0` is `0`, watch W-1. -/
@[expose] noncomputable def rieszForce {d : ℕ} (s : ℝ) (x : Pos d) : Pos d :=
  (‖x‖ ^ (s + 2))⁻¹ • x
end PalomarKR02
end
end
section
set_option autoImplicit false
@[expose] public section
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal
namespace PalomarKR02
/-- eq:ode (l.92-95) with coupling `κ` (l.5773; `κ = 1` is eq:ode): normalization `κ/N`,
Riesz force `K_s`. -/
noncomputable def odeField {d N : ℕ} (s : ℝ) (κ : ℝ) : Config d N → Config d N :=
  pairField (κ / N) (rieszForce s)
end PalomarKR02
end
end
section
set_option autoImplicit false
@[expose] public section
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal
namespace PalomarKR02
/-- `z` is a classical collision-free solution of `ż = F(z)` on `[0,T]` with `z 0 = Z₀`. -/
def IsCFSolution {d N : ℕ} (F : Config d N → Config d N) (T : ℝ) (Z₀ : Config d N)
    (z : ℝ → Config d N) : Prop :=
  z 0 = Z₀ ∧ (∀ t ∈ Icc (0 : ℝ) T, NoCollision (z t)) ∧
    ∀ t ∈ Icc (0 : ℝ) T, HasDerivWithinAt z (F (z t)) (Icc 0 T) t
end PalomarKR02
end
end
section
set_option autoImplicit false
@[expose] public section
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal
namespace PalomarKR02
/-- Existence together with uniqueness on `[0,T]` (the guard of `particlePath`).
For fields locally Lipschitz on `Ω_N` it is equivalent to `SurvivesOn`
(admission obligation `survivesUniquelyOn_iff_survivesOn`). -/
def SurvivesUniquelyOn {d N : ℕ} (F : Config d N → Config d N) (T : ℝ) (Z₀ : Config d N) : Prop :=
  ∃ z, IsCFSolution F T Z₀ z ∧ ∀ z', IsCFSolution F T Z₀ z' → EqOn z z' (Icc 0 T)
end PalomarKR02
end
end
section
set_option autoImplicit false
@[expose] public section
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal
namespace PalomarKR02
/-- The particle path on `[0,T]`: the unique collision-free solution, and the whole path equal to
zero otherwise (l.268, ruling R-B1). -/
noncomputable def particlePath {d N : ℕ} (F : Config d N → Config d N) (T : ℝ)
    (Z₀ : Config d N) : Icc (0 : ℝ) T → Config d N :=
  open Classical in
  if h : SurvivesUniquelyOn F T Z₀ then fun t => Classical.choose h t else fun _ => 0
end PalomarKR02
end
end
section
set_option autoImplicit false
public section
noncomputable section
namespace PalomarKR02.LaneG
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal BoundedContinuousFunction
/-- `𝔼_μ[φ(x_1(1))]` for the eq:ode particle path (normalization `1/N`, R-5). -/
@[expose] def expectFirstAtOne {d M : ℕ} (s : ℝ) (φ : Pos d → ℝ) (μ : Measure (Config d (M + 1))) :
    ℝ :=
  ∫ Z, φ ((particlePath (odeField s 1) 1 Z timeOne) 0).1 ∂μ
end PalomarKR02.LaneG
end
end
end
section
set_option autoImplicit false
public section
noncomputable section
namespace PalomarKR02.LaneG
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal BoundedContinuousFunction
/-- `q` is a probability density in `C_c^∞` (l.136, l.480-482). -/
@[expose] def IsCcProbDensity {α : Type*} [NormedAddCommGroup α] [NormedSpace ℝ α]
    [MeasureSpace α] (q : α → ℝ) : Prop :=
  ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) q ∧ HasCompactSupport q ∧ (∀ z, 0 ≤ q z) ∧ ∫ z, q z = 1
end PalomarKR02.LaneG
end
end
end
section
set_option autoImplicit false
public section
noncomputable section
namespace PalomarKR02.LaneG
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal BoundedContinuousFunction
/-- Law with density `q` with respect to Lebesgue measure (l.119 identification), on configuration
space `Config d N = (Phase d)^N`. The shared `PalomarKR02.densMeas` has the same body but is typed on
`Phase d` only, so it cannot carry `Q_N : Config d N → ℝ`; on `Phase d` the two agree
(`densLaw_eq_densMeas`, by `rfl`). -/
@[expose] def densLaw {α : Type*} [MeasureSpace α] (q : α → ℝ) : Measure α :=
  volume.withDensity fun z => ENNReal.ofReal (q z)
end PalomarKR02.LaneG
end
end
end
section
set_option autoImplicit false
public section
namespace PalomarKR02.LaneH
open MeasureTheory Filter Topology InformationTheory PalomarKR02
open PalomarKR02.LaneG (densLaw IsCcProbDensity timeOne expectFirstAtOne)
open scoped ENNReal NNReal ContDiff
open PalomarKR02.LaneG (densLaw IsCcProbDensity timeOne expectFirstAtOne)
/-- `p = V * ρ₀` (l.3158) -/
@[expose] noncomputable def potP {d : ℕ} (s : ℝ) (f₀ : Phase d → ℝ) (x : Pos d) : ℝ :=
  ∫ y, rieszPotential s (x - y) * spatialDensity f₀ y
end PalomarKR02.LaneH
end
end
section
set_option autoImplicit false
public section
namespace PalomarKR02.LaneH
open MeasureTheory Filter Topology InformationTheory PalomarKR02
open PalomarKR02.LaneG (densLaw IsCcProbDensity timeOne expectFirstAtOne)
open scoped ENNReal NNReal ContDiff
open PalomarKR02.LaneG (densLaw IsCcProbDensity timeOne expectFirstAtOne)
/-- R-4: the two Bochner integrals defining `p` and `I` are genuine. -/
@[expose] def ModEnergyWellDefined {d : ℕ} (s : ℝ) (f₀ : Phase d → ℝ) : Prop :=
  (∀ x, Integrable (fun y => rieszPotential s (x - y) * spatialDensity f₀ y)) ∧
    Integrable (fun x => potP s f₀ x * spatialDensity f₀ x)
end PalomarKR02.LaneH
end
end
section
set_option autoImplicit false
public section
namespace PalomarKR02.LaneH
open MeasureTheory Filter Topology InformationTheory PalomarKR02
open PalomarKR02.LaneG (densLaw IsCcProbDensity timeOne expectFirstAtOne)
open scoped ENNReal NNReal ContDiff
open PalomarKR02.LaneG (densLaw IsCcProbDensity timeOne expectFirstAtOne)
/-- `I = ∫ p ρ₀` (l.3158) -/
@[expose] noncomputable def potI {d : ℕ} (s : ℝ) (f₀ : Phase d → ℝ) : ℝ :=
  ∫ x, potP s f₀ x * spatialDensity f₀ x
end PalomarKR02.LaneH
end
end
section
set_option autoImplicit false
public section
namespace PalomarKR02.LaneH
open MeasureTheory Filter Topology InformationTheory PalomarKR02
open PalomarKR02.LaneG (densLaw IsCcProbDensity timeOne expectFirstAtOne)
open scoped ENNReal NNReal ContDiff
open PalomarKR02.LaneG (densLaw IsCcProbDensity timeOne expectFirstAtOne)
/-- modulated energy `𝒟_N` (eq:modG, l.3161) -/
@[expose] noncomputable def modEnergy {d N : ℕ} (s : ℝ) (f₀ : Phase d → ℝ) (Z : Config d N) : ℝ :=
  (1 / (N : ℝ)) * (∑ i, ∑ j, if i < j then rieszPotential s ((Z i).1 - (Z j).1) else 0)
    - ∑ i, potP s f₀ (Z i).1 + (N : ℝ) * potI s f₀ / 2
end PalomarKR02.LaneH
end
end
section
set_option autoImplicit false
public section
namespace PalomarKR02.LaneH
open MeasureTheory Filter Topology InformationTheory PalomarKR02
open PalomarKR02.LaneG (densLaw IsCcProbDensity timeOne expectFirstAtOne)
open scoped ENNReal NNReal ContDiff
open PalomarKR02.LaneG (densLaw IsCcProbDensity timeOne expectFirstAtOne)
/-- `Z_{N,β}` (eq:modG, l.3163) as a lower integral -/
@[expose] noncomputable def partitionFn {d : ℕ} (s : ℝ) (N : ℕ) (f₀ : Phase d → ℝ) (β : ℝ) : ℝ≥0∞ :=
  ∫⁻ Z, ENNReal.ofReal (Real.exp (-β * modEnergy s f₀ Z)) ∂(prodLaw f₀ N)
end PalomarKR02.LaneH
end
end
section
set_option autoImplicit false
public section
namespace PalomarKR02.LaneH
open MeasureTheory Filter Topology InformationTheory PalomarKR02
open PalomarKR02.LaneG (densLaw IsCcProbDensity timeOne expectFirstAtOne)
open scoped ENNReal NNReal ContDiff
open PalomarKR02.LaneG (densLaw IsCcProbDensity timeOne expectFirstAtOne)
/-- `Γ_{N,β}` (eq:modG, l.3162) -/
@[expose] noncomputable def gibbsRef {d : ℕ} (s : ℝ) (N : ℕ) (f₀ : Phase d → ℝ) (β : ℝ) :
    Measure (Config d N) :=
  (prodLaw f₀ N).withDensity
    (fun Z => ENNReal.ofReal (Real.exp (-β * modEnergy s f₀ Z)) / partitionFn s N f₀ β)
end PalomarKR02.LaneH
end
end
section
set_option autoImplicit false
public section
namespace PalomarKR02.LaneH
open MeasureTheory Filter Topology InformationTheory PalomarKR02
open PalomarKR02.LaneG (densLaw IsCcProbDensity timeOne expectFirstAtOne)
open scoped ENNReal NNReal ContDiff
open PalomarKR02.LaneG (densLaw IsCcProbDensity timeOne expectFirstAtOne)
/-- eq:gibbs (l.8315) for a law sequence; `0 < Z_{N,β} < ∞` and both entropies finite are asserted, so
no junk value of the division or of `toReal` can satisfy it (R-4). -/
@[expose] def EqGibbs {d : ℕ} (s : ℝ) (f₀ : Phase d → ℝ) (Q : (N : ℕ) → Measure (Config d N))
    (B : ℝ) : Prop :=
  ModEnergyWellDefined s f₀ ∧
  ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop, ∀ β ∈ Set.Icc (0 : ℝ) B,
    partitionFn s N f₀ β ≠ 0 ∧ partitionFn s N f₀ β ≠ ⊤ ∧
    klDiv (Q N) (gibbsRef s N f₀ β) ≠ ⊤ ∧ klDiv (Q N) (prodLaw f₀ N) ≠ ⊤ ∧
    (1 / (N : ℝ)) * |(klDiv (Q N) (gibbsRef s N f₀ β)).toReal -
      (klDiv (Q N) (prodLaw f₀ N)).toReal| ≤ ε
end PalomarKR02.LaneH
end
end
section
set_option autoImplicit false
public section
namespace PalomarKR02.LaneH
open MeasureTheory Filter Topology InformationTheory PalomarKR02
open PalomarKR02.LaneG (densLaw IsCcProbDensity timeOne expectFirstAtOne)
open scoped ENNReal NNReal ContDiff
open PalomarKR02.LaneG (densLaw IsCcProbDensity timeOne expectFirstAtOne)
/-- Probability density on a measure space. KEPT lane-local in v4.2: the frozen `PalomarKR02.IsProbDensity` is
stated on `Phase d` only, and this predicate is applied on `Config d N` and `Pos d`, so it cannot be replaced
(same body as `IsProbDensity`). -/
@[expose] def IsProbDens {α : Type*} [MeasureSpace α] (f : α → ℝ) : Prop :=
  (∀ z, 0 ≤ f z) ∧ Integrable f ∧ ∫ z, f z = 1
end PalomarKR02.LaneH
end
end
section
set_option autoImplicit false
public section
namespace PalomarKR02
open MeasureTheory Set
open scoped ENNReal NNReal
/-- eq:vp force `F = -g_s * ∇ρ`, derivative on the density (L97-101). -/
@[expose] noncomputable def rieszFieldSmooth {d : ℕ} (s : ℝ) (f : Phase d → ℝ) (x : Pos d) :
    Pos d :=
  -∫ y, rieszPotential s y • gradient (spatialDensity f) (x - y)
end PalomarKR02
end
end
section
set_option autoImplicit false
public section
namespace PalomarKR02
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

end PalomarKR02
end
end
section
set_option autoImplicit false
public section
namespace PalomarKR02
open MeasureTheory Set
open scoped ENNReal NNReal
/-- lem:local's class: no external field. -/
@[expose] def IsSmoothRieszSol {d : ℕ} (s κ : ℝ) (f₀ : Phase d → ℝ) (a b : ℝ)
    (f : ℝ → Phase d → ℝ) : Prop :=
  IsSmoothRieszSolExt s κ (fun _ _ => 0) f₀ a b f
private theorem smooth_iff {d : ℕ} (s κ : ℝ) (f₀ : Phase d → ℝ) (a b : ℝ) (f : ℝ → Phase d → ℝ) :
    IsSmoothRieszSol s κ f₀ a b f ↔ KineticRiesz.IsSmoothRieszSol s κ f₀ a b f := by
  simp only [IsSmoothRieszSol, KineticRiesz.IsSmoothRieszSol, PalomarKR02.smooth_ext_iff]

end PalomarKR02
end
end
section
set_option autoImplicit false
public section
namespace PalomarKR02.LaneH
open MeasureTheory Filter Topology InformationTheory PalomarKR02
open PalomarKR02.LaneG (densLaw IsCcProbDensity timeOne expectFirstAtOne)
open scoped ENNReal NNReal ContDiff
open PalomarKR02.LaneG (densLaw IsCcProbDensity timeOne expectFirstAtOne)
/-- R-6b (amended) self-contained form for the smooth class on `[a,b]` at unit coupling: membership plus
uniqueness ON `Icc a b`. Every statement below reads `f` only at times in `Icc a b` (W-6b). -/
@[expose] def IsUniqueSmoothSol {d : ℕ} (s : ℝ) (f₀ : Phase d → ℝ) (a b : ℝ) (f : ℝ → Phase d → ℝ) :
    Prop :=
  IsSmoothRieszSol s 1 f₀ a b f ∧
    ∀ f' : ℝ → Phase d → ℝ, IsSmoothRieszSol s 1 f₀ a b f' → ∀ t ∈ Set.Icc a b, f' t = f t
private theorem unique_iff {d : ℕ} (s : ℝ) (f₀ : Phase d → ℝ) (a b : ℝ) (f : ℝ → Phase d → ℝ) :
    IsUniqueSmoothSol s f₀ a b f ↔ KineticRiesz.LaneH.IsUniqueSmoothSol s f₀ a b f := by
  simp only [IsUniqueSmoothSol, KineticRiesz.LaneH.IsUniqueSmoothSol, PalomarKR02.smooth_iff]

end PalomarKR02.LaneH
end
end
section
set_option autoImplicit false
public section
namespace PalomarKR02.LaneH
open MeasureTheory Filter Topology InformationTheory PalomarKR02
open PalomarKR02.LaneG (densLaw IsCcProbDensity timeOne expectFirstAtOne)
open scoped ENNReal NNReal ContDiff
open PalomarKR02.LaneG (densLaw IsCcProbDensity timeOne expectFirstAtOne)
/-- Sequence of laws `N ↦ Q_N dZ` from densities on `𝔻^N` (l.119 identification). -/
@[expose] noncomputable def lawSeq {d : ℕ} (Q : (N : ℕ) → Config d N → ℝ) :
    (N : ℕ) → Measure (Config d N) :=
  fun N => densLaw (Q N)
end PalomarKR02.LaneH
end
end
section
set_option autoImplicit false
public section
namespace PalomarKR02.LaneH
open MeasureTheory Filter Topology InformationTheory PalomarKR02
open PalomarKR02.LaneG (densLaw IsCcProbDensity timeOne expectFirstAtOne)
open scoped ENNReal NNReal ContDiff
open PalomarKR02.LaneG (densLaw IsCcProbDensity timeOne expectFirstAtOne)
/-- observed relative entropy `H((D^N)_# Q | (D_# f₀)^{⊗N})` (eq:round) -/
@[expose] noncomputable def observedEntropy {d N : ℕ} (D : Phase d → Phase d)
    (μ : Measure (Config d N)) (f₀ : Phase d → ℝ) : ℝ≥0∞ :=
  klDiv (μ.map fun Z i => D (Z i)) (Measure.pi fun _ : Fin N => (densMeas f₀).map D)
end PalomarKR02.LaneH
end
end
section
set_option autoImplicit false
public section
namespace PalomarKR02.LaneH
open MeasureTheory Filter Topology InformationTheory PalomarKR02
open PalomarKR02.LaneG (densLaw IsCcProbDensity timeOne expectFirstAtOne)
open scoped ENNReal NNReal ContDiff
open PalomarKR02.LaneG (densLaw IsCcProbDensity timeOne expectFirstAtOne)
/-- observed relative entropy with respect to `(D^N)_# Γ_{N,β}` -/
@[expose] noncomputable def observedGibbsEntropy {d N : ℕ} (s : ℝ) (D : Phase d → Phase d)
    (μ : Measure (Config d N)) (f₀ : Phase d → ℝ) (β : ℝ) : ℝ≥0∞ :=
  klDiv (μ.map fun Z i => D (Z i)) ((gibbsRef s N f₀ β).map fun Z i => D (Z i))
end PalomarKR02.LaneH
end
end
section
set_option autoImplicit false
public section
namespace PalomarKR02.LaneH
open MeasureTheory Filter Topology InformationTheory PalomarKR02
open PalomarKR02.LaneG (densLaw IsCcProbDensity timeOne expectFirstAtOne)
open scoped ENNReal NNReal ContDiff
open PalomarKR02.LaneG (densLaw IsCcProbDensity timeOne expectFirstAtOne)
/-- Phases of all particles at time one under eq:ode (`κ = 1`, normalization `1/N`, l.93), via the shared
`particlePath` (R-5: the unique collision-free solution, whole path zero on breakdown, l.268). -/
@[expose] noncomputable def phaseAtOne {d N : ℕ} (s : ℝ) (Z : Config d N) : Config d N :=
  particlePath (odeField s 1) 1 Z ⟨1, ⟨zero_le_one, le_rfl⟩⟩
end PalomarKR02.LaneH
end
end
section
set_option autoImplicit false
public section
namespace PalomarKR02.LaneH
open MeasureTheory Filter Topology InformationTheory PalomarKR02
open PalomarKR02.LaneG (densLaw IsCcProbDensity timeOne expectFirstAtOne)
open scoped ENNReal NNReal ContDiff
open PalomarKR02.LaneG (densLaw IsCcProbDensity timeOne expectFirstAtOne)
/-- last coordinate of `v ∈ ℝ^d` (the axis `e_d`) -/
@[expose] noncomputable def lastCoord {d : ℕ} (v : Pos d) : ℝ :=
  ∑ j : Fin d, if j.val = d - 1 then v j else 0
end PalomarKR02.LaneH
end
end
section
set_option autoImplicit false
public section
namespace PalomarKR02.LaneH
open MeasureTheory Filter Topology InformationTheory PalomarKR02
open PalomarKR02.LaneG (densLaw IsCcProbDensity timeOne expectFirstAtOne)
open scoped ENNReal NNReal ContDiff
open PalomarKR02.LaneG (densLaw IsCcProbDensity timeOne expectFirstAtOne)
/-- transverse index `j` is rounded, given the sign of `v_d` (sgn 0 := +, l.6906) -/
@[expose] def roundedIndex {d : ℕ} (Iplus : Finset (Fin d)) (v : Pos d) (j : Fin d) : Prop :=
  j.val ≠ d - 1 ∧ (j ∈ Iplus ↔ 0 ≤ lastCoord v)
end PalomarKR02.LaneH
end
end
section
set_option autoImplicit false
public section
namespace PalomarKR02.LaneH
open MeasureTheory Filter Topology InformationTheory PalomarKR02
open PalomarKR02.LaneG (densLaw IsCcProbDensity timeOne expectFirstAtOne)
open scoped ENNReal NNReal ContDiff
open PalomarKR02.LaneG (densLaw IsCcProbDensity timeOne expectFirstAtOne)
/-- `D^v_u` (l.6907) -/
@[expose] noncomputable def roundV {d : ℕ} (Iplus : Finset (Fin d)) (u : ℝ) (z : Phase d) :
    Phase d :=
  (z.1, WithLp.toLp 2 (fun j => by
      classical exact if roundedIndex Iplus z.2 j then u * ⌊z.2 j / u⌋ else z.2 j))
end PalomarKR02.LaneH
end
end
section
set_option autoImplicit false
public section
namespace PalomarKR02.LaneH
open MeasureTheory Filter Topology InformationTheory PalomarKR02
open PalomarKR02.LaneG (densLaw IsCcProbDensity timeOne expectFirstAtOne)
open scoped ENNReal NNReal ContDiff
open PalomarKR02.LaneG (densLaw IsCcProbDensity timeOne expectFirstAtOne)
/-- `D^x_u` (l.6903-6907): left endpoint `n u` of the cell `[n u, (n+1) u)` -/
@[expose] noncomputable def roundX {d : ℕ} (Iplus : Finset (Fin d)) (u : ℝ) (z : Phase d) :
    Phase d :=
  (WithLp.toLp 2 (fun j => by
      classical exact if roundedIndex Iplus z.2 j then u * ⌊z.1 j / u⌋ else z.1 j), z.2)
end PalomarKR02.LaneH
end
end
section
set_option autoImplicit false
public section
namespace PalomarKR02.LaneH
open MeasureTheory Filter Topology InformationTheory PalomarKR02
open PalomarKR02.LaneG (densLaw IsCcProbDensity timeOne expectFirstAtOne)
open scoped ENNReal NNReal ContDiff
open PalomarKR02.LaneG (densLaw IsCcProbDensity timeOne expectFirstAtOne)
/-- pr:gibbs for the laws of th:round, with the observed-reference clause -/
theorem pr_gibbs_round (d : ℕ) (hd : 2 ≤ d) (s : ℝ) (hs : 0 < s) (hsd : s < d) :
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
            observedEntropy (roundV Iplus ((N : ℝ) ^ (a - b))) (lawSeq Q N) f0 ≤ ENNReal.ofReal (ε * N)) ∧
          (∀ B : ℝ, EqGibbs s f0 (lawSeq Q) B) ∧
          ∀ B : ℝ, ∀ Iplus : Finset (Fin d), ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop,
            ∀ β ∈ Set.Icc (0 : ℝ) B,
            observedGibbsEntropy s (roundX Iplus ((N : ℝ) ^ (-b))) (lawSeq Q N) f0 β ≤
              ENNReal.ofReal (ε * N) ∧
            observedGibbsEntropy s (roundV Iplus ((N : ℝ) ^ (a - b))) (lawSeq Q N) f0 β ≤
              ENNReal.ofReal (ε * N) :=
  by
    first | exact KineticRiesz.LaneH.pr_gibbs_round | (apply KineticRiesz.LaneH.pr_gibbs_round <;> assumption) | (simp only [PalomarKR02.smooth_ext_iff, PalomarKR02.smooth_iff, PalomarKR02.LaneH.unique_iff] at *; apply KineticRiesz.LaneH.pr_gibbs_round <;> assumption)
end PalomarKR02.LaneH
end
end
section
set_option autoImplicit false
public section
noncomputable section
namespace PalomarKR02.LaneH
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal BoundedContinuousFunction
open PalomarKR02.LaneG (densLaw IsCcProbDensity timeOne expectFirstAtOne)
/-- pr:gibbs (l.8313-8320) for the laws of th:failure (l.478-498): the constructed family satisfies every
th:failure clause and eq:gibbs for every `B`. Accepted statement b3ca331e (STATEMENT_DECISIONS 2026-12-16 19:08). -/
theorem pr_gibbs_failure (d : ℕ) (s : ℝ) (hs : (0 < s ∧ s < d) ∨ (s = 0 ∧ 2 ≤ d)) :
    let m : ℕ := if 2 ≤ d then 2 else 3
    ∃ (f₀ : Phase d → ℝ) (φ : Pos d → ℝ) (Q : (N : ℕ) → Config d N → ℝ),
      (IsProbDensity f₀ ∧ ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f₀ ∧ HasCompactSupport f₀) ∧
      (ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ ∧ HasCompactSupport φ ∧ ∀ x, 0 ≤ φ x ∧ φ x ≤ 1) ∧
      (∀ N, IsCcProbDensity (Q N) ∧ IsSymmetric (densLaw (Q N))) ∧
      InitCond f₀ (fun N => densLaw (Q N)) ∧ EnergyCond s f₀ (fun N => densLaw (Q N)) ∧
      (∀ N, ∀ᵐ Z ∂(densLaw (Q N)), SurvivesUniquelyOn (odeField s 1) 1 Z) ∧
      (∀ N, AEMeasurable (fun Z : Config d N => particlePath (odeField s 1) 1 Z timeOne) (densLaw (Q N))) ∧
      (∃ f : ℝ → Phase d → ℝ, IsSmoothRieszSol s 1 f₀ 0 1 f ∧
        (∀ f', IsSmoothRieszSol s 1 f₀ 0 1 f' → ∀ t ∈ Icc (0 : ℝ) 1, f' t = f t) ∧
        ∫ x, φ x * spatialDensity (f 1) x = 1) ∧
      (∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
        expectFirstAtOne s φ (densLaw (Q (m * (n + 1) - 1 + 1))) ≤ 1 / 2 + ε) ∧
      (∀ hd : 2 ≤ d, ∀ A : Pos d ≃ₗᵢ[ℝ] Pos d,
        A (EuclideanSpace.single (⟨d - 1, by omega⟩ : Fin d) 1) =
            EuclideanSpace.single (⟨d - 1, by omega⟩ : Fin d) 1 →
          ∀ x v, f₀ (A x, A v) = f₀ (x, v)) ∧
      (0 < s → Tendsto (fun n : ℕ =>
          InformationTheory.klDiv (densLaw (Q (m * n))) (prodLaw f₀ (m * n)) /
            ENNReal.ofReal (((m * n : ℕ) : ℝ) * Real.log ((m * n : ℕ) : ℝ)))
          atTop (𝓝 (ENNReal.ofReal (((m : ℝ) - 1) / m * ((d : ℝ) / s - 1))))) ∧
      (s = 0 → ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ᶠ n : ℕ in atTop,
          ENNReal.ofReal (c * ((2 * n : ℕ) : ℝ) ^ 2) ≤
            InformationTheory.klDiv (densLaw (Q (2 * n))) (prodLaw f₀ (2 * n)) ∧
          InformationTheory.klDiv (densLaw (Q (2 * n))) (prodLaw f₀ (2 * n)) ≤
            ENNReal.ofReal (C * ((2 * n : ℕ) : ℝ) ^ 2))
      ∧ (∀ B : ℝ, EqGibbs s f₀ (fun N => densLaw (Q N)) B) :=
  by
    first | exact KineticRiesz.LaneH.pr_gibbs_failure | (apply KineticRiesz.LaneH.pr_gibbs_failure <;> assumption) | (simp only [PalomarKR02.smooth_ext_iff, PalomarKR02.smooth_iff, PalomarKR02.LaneH.unique_iff] at *; apply KineticRiesz.LaneH.pr_gibbs_failure <;> assumption)
end PalomarKR02.LaneH
end
end
end
section
set_option autoImplicit false
public section
namespace PalomarKR02.LaneH
open MeasureTheory Filter Topology InformationTheory PalomarKR02
open PalomarKR02.LaneG (densLaw IsCcProbDensity timeOne expectFirstAtOne)
open scoped ENNReal NNReal ContDiff
open PalomarKR02.LaneG (densLaw IsCcProbDensity timeOne expectFirstAtOne)
/-- The entropy half of eq:init (l.127), i.e. the second conjunct of the shared `InitCond`. th:slow's
headline (l.523-524) and part 2 assert only this half. -/
@[expose] def InitEntropyCond {d : ℕ} (f₀ : Phase d → ℝ) (Q : (N : ℕ) → Measure (Config d N)) : Prop :=
  ∀ k, 1 ≤ k → Tendsto (fun n => klDiv (marg k n (Q (k + n))) (prodLaw f₀ k)) atTop (𝓝 0)
end PalomarKR02.LaneH
end
end
section
set_option autoImplicit false
public section
namespace PalomarKR02.LaneH
open MeasureTheory Filter Topology InformationTheory PalomarKR02
open PalomarKR02.LaneG (densLaw IsCcProbDensity timeOne expectFirstAtOne)
open scoped ENNReal NNReal ContDiff
open PalomarKR02.LaneG (densLaw IsCcProbDensity timeOne expectFirstAtOne)
/-- Smooth symmetric compactly supported probability density on `𝔻^N` (th:slow l.521). Symmetry is the
shared `IsSymmetric` of the law; for a continuous density it is pointwise symmetry. -/
@[expose] def IsSmoothSymCompactLaw {d N : ℕ} (Q : Config d N → ℝ) : Prop :=
  ContDiff ℝ ∞ Q ∧ HasCompactSupport Q ∧ IsProbDens Q ∧ IsSymmetric (densLaw Q)
end PalomarKR02.LaneH
end
end
section
set_option autoImplicit false
public section
namespace PalomarKR02.LaneH
open MeasureTheory Filter Topology InformationTheory PalomarKR02
open PalomarKR02.LaneG (densLaw IsCcProbDensity timeOne expectFirstAtOne)
open scoped ENNReal NNReal ContDiff
open PalomarKR02.LaneG (densLaw IsCcProbDensity timeOne expectFirstAtOne)
/-- pr:gibbs for the laws of th:slow (headline) -/
theorem pr_gibbs_slow (d : ℕ) (hd : 2 ≤ d) (s : ℝ) (hs : 0 < s) (hsd : s < d) :
    ∃ f0 : Phase d → ℝ, ∃ f : ℝ → Phase d → ℝ, ∃ φ : Phase d → ℝ,
      ContDiff ℝ ∞ f0 ∧ IsProbDensity f0 ∧ IsUniqueSmoothSol s f0 0 1 f ∧
      ContDiff ℝ ∞ φ ∧ (∀ z, 0 ≤ φ z ∧ φ z ≤ 1) ∧
      ∀ b : ℕ → ℝ, Tendsto b atTop atTop →
        ∃ Q : (N : ℕ) → Config d N → ℝ,
          (∀ N, IsSmoothSymCompactLaw (Q N)) ∧
          InitEntropyCond f0 (lawSeq Q) ∧
          EnergyCond s f0 (lawSeq Q) ∧
          (∀ᶠ N : ℕ in atTop, klDiv (lawSeq Q N) (prodLaw f0 N) ≤ ENNReal.ofReal ((N : ℝ) * b N)) ∧
          (∀ B : ℝ, EqGibbs s f0 (lawSeq Q) B) ∧
          (∀ N, AEMeasurable (phaseAtOne (d := d) (N := N) s) (lawSeq Q N)) ∧
          ∃ δ : ℝ, 0 < δ ∧ ∃ᶠ N : ℕ in atTop, ∃ h : 0 < N,
            δ ≤ |(∫ Z, φ (phaseAtOne s Z ⟨0, h⟩) ∂(lawSeq Q N)) - ∫ z, φ z * f 1 z| :=
  by
    first | exact KineticRiesz.LaneH.pr_gibbs_slow | (apply KineticRiesz.LaneH.pr_gibbs_slow <;> assumption) | (simp only [PalomarKR02.smooth_ext_iff, PalomarKR02.smooth_iff, PalomarKR02.LaneH.unique_iff] at *; apply KineticRiesz.LaneH.pr_gibbs_slow <;> assumption)
end PalomarKR02.LaneH
end
end
section
set_option autoImplicit false
public section
namespace PalomarKR02
open MeasureTheory
/-- `eq:range` (L241-246), lane D's literal form. `d ≥ 2` (L234) and `s ≥ 0` (L240) are separate
premises at every use; for `d < 2` this predicate is `False`. -/
@[expose] def EqRange (d : ℕ) (s : ℝ) : Prop :=
  (d = 2 ∧ s < 5 - Real.sqrt 22) ∨ (d = 3 ∧ s ≤ 0.902) ∨ (d = 4 ∧ s ≤ 1.455) ∨
    (5 ≤ d ∧ s < ((d : ℝ) - 1) / 2)
end PalomarKR02
end
end
section
set_option autoImplicit false
public section
namespace PalomarKR02.LaneH
open MeasureTheory Filter Topology InformationTheory PalomarKR02
open PalomarKR02.LaneG (densLaw IsCcProbDensity timeOne expectFirstAtOne)
open scoped ENNReal NNReal ContDiff
open PalomarKR02.LaneG (densLaw IsCcProbDensity timeOne expectFirstAtOne)
/-- eq:life range (l.364-367). -/
@[expose] def EqLifeRange (d : ℕ) (s : ℝ) : Prop :=
  0 ≤ s ∧ s ≤ min ((d : ℝ) - 2) (max 2 (3 * ((d : ℝ) - 1) / ((d : ℝ) + 2)))
end PalomarKR02.LaneH
end
end
section
set_option autoImplicit false
public section
namespace PalomarKR02.LaneH
open MeasureTheory Filter Topology InformationTheory PalomarKR02
open PalomarKR02.LaneG (densLaw IsCcProbDensity timeOne expectFirstAtOne)
open scoped ENNReal NNReal ContDiff
open PalomarKR02.LaneG (densLaw IsCcProbDensity timeOne expectFirstAtOne)
/-- pr:gibbs for the laws of th:slow (1) -/
theorem pr_gibbs_slow_part1 (d : ℕ) (hd : 2 ≤ d) (s : ℝ) (hs : 0 < s) (hsd : s < d)
    (hcase : EqRange d s ∨ (3 ≤ d ∧ EqLifeRange d s)) :
    ∃ f0 : Phase d → ℝ, ∃ f : ℝ → Phase d → ℝ, ∃ φ : Phase d → ℝ,
      ContDiff ℝ ∞ f0 ∧ HasCompactSupport f0 ∧ IsProbDensity f0 ∧ IsUniqueSmoothSol s f0 0 1 f ∧
      ContDiff ℝ ∞ φ ∧ (∀ z, 0 ≤ φ z ∧ φ z ≤ 1) ∧
      (∃ ψ : Pos d → ℝ, ContDiff ℝ ∞ ψ ∧ HasCompactSupport ψ ∧ φ = fun z => ψ z.1) ∧
      ∀ b : ℕ → ℝ, Tendsto b atTop atTop →
        ∃ Q : (N : ℕ) → Config d N → ℝ,
          (∀ N, IsSmoothSymCompactLaw (Q N)) ∧
          InitCond f0 (lawSeq Q) ∧
          EnergyCond s f0 (lawSeq Q) ∧
          (∀ᶠ N : ℕ in atTop, klDiv (lawSeq Q N) (prodLaw f0 N) ≤ ENNReal.ofReal ((N : ℝ) * b N)) ∧
          (∀ B : ℝ, EqGibbs s f0 (lawSeq Q) B) ∧
          (∀ N, AEMeasurable (phaseAtOne (d := d) (N := N) s) (lawSeq Q N)) ∧
          ∃ δ : ℝ, 0 < δ ∧ ∃ᶠ N : ℕ in atTop, ∃ h : 0 < N,
            δ ≤ |(∫ Z, φ (phaseAtOne s Z ⟨0, h⟩) ∂(lawSeq Q N)) - ∫ z, φ z * f 1 z| :=
  by
    first | exact KineticRiesz.LaneH.pr_gibbs_slow_part1 | (apply KineticRiesz.LaneH.pr_gibbs_slow_part1 <;> assumption) | (simp only [PalomarKR02.smooth_ext_iff, PalomarKR02.smooth_iff, PalomarKR02.LaneH.unique_iff] at *; apply KineticRiesz.LaneH.pr_gibbs_slow_part1 <;> assumption)
end PalomarKR02.LaneH
end
end
section
set_option autoImplicit false
public section
noncomputable section
namespace PalomarKR02.LaneG
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal BoundedContinuousFunction
/-- Candidate: th:failure (l.478-498). Joint witnesses (R-G2). v2.1: R-W3 conjuncts. -/
theorem th_failure (d : ℕ) (s : ℝ) (hs : (0 < s ∧ s < d) ∨ (s = 0 ∧ 2 ≤ d)) :
    let m : ℕ := if 2 ≤ d then 2 else 3
    ∃ (f₀ : Phase d → ℝ) (φ : Pos d → ℝ) (Q : (N : ℕ) → Config d N → ℝ),
      (IsProbDensity f₀ ∧ ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f₀ ∧ HasCompactSupport f₀) ∧
      (ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ ∧ HasCompactSupport φ ∧ ∀ x, 0 ≤ φ x ∧ φ x ≤ 1) ∧
      (∀ N, IsCcProbDensity (Q N) ∧ IsSymmetric (densLaw (Q N))) ∧
      InitCond f₀ (fun N => densLaw (Q N)) ∧ EnergyCond s f₀ (fun N => densLaw (Q N)) ∧
      (∀ N, ∀ᵐ Z ∂(densLaw (Q N)), SurvivesUniquelyOn (odeField s 1) 1 Z) ∧
      (∀ N, AEMeasurable (fun Z : Config d N => particlePath (odeField s 1) 1 Z timeOne) (densLaw (Q N))) ∧
      (∃ f : ℝ → Phase d → ℝ, IsSmoothRieszSol s 1 f₀ 0 1 f ∧
        (∀ f', IsSmoothRieszSol s 1 f₀ 0 1 f' → ∀ t ∈ Icc (0 : ℝ) 1, f' t = f t) ∧
        ∫ x, φ x * spatialDensity (f 1) x = 1) ∧
      (∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
        expectFirstAtOne s φ (densLaw (Q (m * (n + 1) - 1 + 1))) ≤ 1 / 2 + ε) ∧
      (∀ hd : 2 ≤ d, ∀ A : Pos d ≃ₗᵢ[ℝ] Pos d,
        A (EuclideanSpace.single (⟨d - 1, by omega⟩ : Fin d) 1) =
            EuclideanSpace.single (⟨d - 1, by omega⟩ : Fin d) 1 →
          ∀ x v, f₀ (A x, A v) = f₀ (x, v)) ∧
      (0 < s → Tendsto (fun n : ℕ =>
          InformationTheory.klDiv (densLaw (Q (m * n))) (prodLaw f₀ (m * n)) /
            ENNReal.ofReal (((m * n : ℕ) : ℝ) * Real.log ((m * n : ℕ) : ℝ)))
          atTop (𝓝 (ENNReal.ofReal (((m : ℝ) - 1) / m * ((d : ℝ) / s - 1))))) ∧
      (s = 0 → ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ᶠ n : ℕ in atTop,
          ENNReal.ofReal (c * ((2 * n : ℕ) : ℝ) ^ 2) ≤
            InformationTheory.klDiv (densLaw (Q (2 * n))) (prodLaw f₀ (2 * n)) ∧
          InformationTheory.klDiv (densLaw (Q (2 * n))) (prodLaw f₀ (2 * n)) ≤
            ENNReal.ofReal (C * ((2 * n : ℕ) : ℝ) ^ 2)) :=
  by
    first | exact KineticRiesz.LaneG.th_failure | (apply KineticRiesz.LaneG.th_failure <;> assumption) | (simp only [PalomarKR02.smooth_ext_iff, PalomarKR02.smooth_iff, PalomarKR02.LaneH.unique_iff] at *; apply KineticRiesz.LaneG.th_failure <;> assumption)
end PalomarKR02.LaneG
end
end
end
