module
public import KineticRiesz.Frozen.LaneF.ThMain
public import KineticRiesz.Frozen.LaneF.ExtraIffPoly
public import KineticRiesz.Frozen.LaneF.ExtraOfLtTwoDiv
public import KineticRiesz.Frozen.LaneF.ExtraFourIff
public import KineticRiesz.Frozen.LaneF.LemRestore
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
public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Topology.MetricSpace.Holder
public import Mathlib.Topology.Semicontinuity.Defs
public import Mathlib.Topology.Algebra.Support
public import Mathlib.Data.Fintype.Perm
/-! Statement surface reconstructed from the independently reviewed frozen declarations of the released kinetic Riesz development. Deliberate proof holes occur only at the explicitly compared theorem declarations. Definitions are taken verbatim from the release; Solution imports the unchanged proved declarations. -/
section
set_option autoImplicit false
public section
namespace PalomarKR08
open MeasureTheory
/-- Position space `ℝ^d` (R-1). -/
abbrev Pos (d : ℕ) := EuclideanSpace ℝ (Fin d)
end PalomarKR08
end
end
section
set_option autoImplicit false
public section
namespace PalomarKR08
open MeasureTheory
/-- Phase space `𝔻 = ℝ^d × ℝ^d`, `z = (x, v)` (L119). Product (max) norm, R-2 / W-2. -/
abbrev Phase (d : ℕ) := Pos d × Pos d
end PalomarKR08
end
end
section
set_option autoImplicit false
@[expose] public section
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal
namespace PalomarKR08
/-- Configurations `𝐙 = (Z_1, …, Z_N) ∈ 𝔻^N` (𝔻 at l.119). -/
abbrev Config (d N : ℕ) := Fin N → Phase d
end PalomarKR08
end
end
section
set_option autoImplicit false
@[expose] public section
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal
namespace PalomarKR08
/-- Distinct positions (`Ω_N`, l.971). -/
def NoCollision {d N : ℕ} (Z : Config d N) : Prop :=
  ∀ i j, i ≠ j → (Z i).1 ≠ (Z j).1
end PalomarKR08
end
end
section
set_option autoImplicit false
public section
namespace PalomarKR08
open MeasureTheory
/-- `eq:potential` (L87-89): `g_s(x) = |x|^{-s}/s` (`s > 0`), `-log |x|` (`s = 0`).
Consumers carry `0 ≤ s` (R-7). The value at `x = 0` is Mathlib's (`0`), watch W-1 (R-3). -/
@[expose] noncomputable def rieszPotential {d : ℕ} (s : ℝ) (x : Pos d) : ℝ :=
  if s = 0 then -Real.log ‖x‖ else ‖x‖ ^ (-s) / s
end PalomarKR08
end
end
section
set_option autoImplicit false
@[expose] public section
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal
namespace PalomarKR08
/-- `ρ_f(x) = ∫ f(x,v) dv` as a lower integral. -/
noncomputable def spatialDensityL {d : ℕ} (f : Phase d → ℝ) (x : Pos d) : ℝ≥0∞ :=
  ∫⁻ v, ENNReal.ofReal (f (x, v))
end PalomarKR08
end
end
section
set_option autoImplicit false
@[expose] public section
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal
namespace PalomarKR08
/-- `∬ g_s(x-y)₋ ρ(x) ρ(y)`. -/
noncomputable def interactionNeg {d : ℕ} (s : ℝ) (f : Phase d → ℝ) : ℝ≥0∞ :=
  ∫⁻ p : Pos d × Pos d, ENNReal.ofReal (-rieszPotential s (p.1 - p.2)) *
    spatialDensityL f p.1 * spatialDensityL f p.2
end PalomarKR08
end
end
section
set_option autoImplicit false
@[expose] public section
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal
namespace PalomarKR08
/-- `∬ g_s(x-y)₊ ρ(x) ρ(y)`. -/
noncomputable def interactionPos {d : ℕ} (s : ℝ) (f : Phase d → ℝ) : ℝ≥0∞ :=
  ∫⁻ p : Pos d × Pos d, ENNReal.ofReal (rieszPotential s (p.1 - p.2)) *
    spatialDensityL f p.1 * spatialDensityL f p.2
end PalomarKR08
end
end
section
set_option autoImplicit false
@[expose] public section
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal
namespace PalomarKR08
/-- `∫ |v|² f`. -/
noncomputable def kineticPart {d : ℕ} (f : Phase d → ℝ) : ℝ≥0∞ :=
  ∫⁻ z, ENNReal.ofReal (‖z.2‖ ^ 2 * f z)
end PalomarKR08
end
end
section
set_option autoImplicit false
@[expose] public section
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal
namespace PalomarKR08
/-- "`H(f)` is finite" (l.389, l.411): all three parts are finite. -/
def VlasovEnergyFinite {d : ℕ} (s : ℝ) (f : Phase d → ℝ) : Prop :=
  kineticPart f < ⊤ ∧ interactionPos s f < ⊤ ∧ interactionNeg s f < ⊤
end PalomarKR08
end
end
section
set_option autoImplicit false
@[expose] public section
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal
namespace PalomarKR08
/-- `H_N(𝐙)` (l.103). -/
noncomputable def particleEnergy {d N : ℕ} (s : ℝ) (Z : Config d N) : ℝ :=
  (2 * (N : ℝ))⁻¹ * ∑ i, ‖(Z i).2‖ ^ 2 +
    ((N : ℝ) ^ 2)⁻¹ * ∑ p ∈ (Finset.univ : Finset (Fin N × Fin N)).filter (fun p => p.1 < p.2),
      rieszPotential s ((Z p.1).1 - (Z p.2).1)
end PalomarKR08
end
end
section
set_option autoImplicit false
@[expose] public section
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal
namespace PalomarKR08
/-- `H(f)` (l.105). Meaningful only under `VlasovEnergyFinite`, which every predicate using it
carries (ruling R-4). -/
noncomputable def vlasovEnergy {d : ℕ} (s : ℝ) (f : Phase d → ℝ) : ℝ :=
  ((kineticPart f).toReal + ((interactionPos s f).toReal - (interactionNeg s f).toReal)) / 2
end PalomarKR08
end
end
section
set_option autoImplicit false
@[expose] public section
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal
namespace PalomarKR08
/-- eq:energy (l.130): `𝔼_{Q_N}|H_N - H(f₀)| → 0`, with `H(f₀)` finite and laws not charging the
collision set (watch W-1; for `s > 0` and `s = 0` the source energy is `+∞` there). -/
def EnergyCond {d : ℕ} (s : ℝ) (f₀ : Phase d → ℝ) (Q : (N : ℕ) → Measure (Config d N)) : Prop :=
  VlasovEnergyFinite s f₀ ∧ (∀ N, Q N {Z | ¬ NoCollision Z} = 0) ∧
    Tendsto (fun N => ∫⁻ Z, ENNReal.ofReal |particleEnergy s Z - vlasovEnergy s f₀| ∂(Q N))
      atTop (𝓝 0)
end PalomarKR08
end
end
section
set_option autoImplicit false
@[expose] public section
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal
namespace PalomarKR08
/-- Law of the first `k` of `k + n` particles (`Q_{N,k}` with `N = k + n`). -/
noncomputable def marg {d : ℕ} (k n : ℕ) (μ : Measure (Config d (k + n))) :
    Measure (Config d k) :=
  μ.map fun Z i => Z (Fin.castAdd n i)
end PalomarKR08
end
end
section
set_option autoImplicit false
@[expose] public section
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal
namespace PalomarKR08
/-- The measure with density `f` (identification of l.119). -/
noncomputable def densMeas {d : ℕ} (f : Phase d → ℝ) : Measure (Phase d) :=
  volume.withDensity fun z => ENNReal.ofReal (f z)
end PalomarKR08
end
end
section
set_option autoImplicit false
@[expose] public section
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal
namespace PalomarKR08
/-- `f^{⊗N}` as a measure on `𝔻^N` (`P_t = f_t^{⊗N}`, l.166). -/
noncomputable def prodLaw {d : ℕ} (f : Phase d → ℝ) (N : ℕ) : Measure (Config d N) :=
  Measure.pi fun _ : Fin N => densMeas f
end PalomarKR08
end
end
section
set_option autoImplicit false
@[expose] public section
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal
namespace PalomarKR08
/-- eq:init (l.126-129). -/
def InitCond {d : ℕ} (f₀ : Phase d → ℝ) (Q : (N : ℕ) → Measure (Config d N)) : Prop :=
  (∀ n, marg 1 n (Q (1 + n)) = prodLaw f₀ 1) ∧
    ∀ k, 1 ≤ k → Tendsto (fun n => InformationTheory.klDiv (marg k n (Q (k + n))) (prodLaw f₀ k))
      atTop (𝓝 0)
end PalomarKR08
end
end
section
set_option autoImplicit false
public section
namespace PalomarKR08
open MeasureTheory
/-- Probability density on phase space. -/
@[expose] def IsProbDensity {d : ℕ} (f₀ : Phase d → ℝ) : Prop :=
  (∀ z, 0 ≤ f₀ z) ∧ Integrable f₀ ∧ ∫ z, f₀ z = 1
end PalomarKR08
end
end
section
set_option autoImplicit false
public section
namespace PalomarKR08
open MeasureTheory Set
open scoped ENNReal NNReal
/-- Pushforward of `f₀ dz` by `Φ t` (L357-358). -/
@[expose] noncomputable def pushDensity {d : ℕ} (f₀ : Phase d → ℝ) (Φ : ℝ → Phase d → Phase d)
    (t : ℝ) : Measure (Phase d) :=
  (volume.withDensity (fun z => ENNReal.ofReal (f₀ z))).map (Φ t)
end PalomarKR08
end
end
section
set_option autoImplicit false
public section
namespace PalomarKR08
open MeasureTheory
/-- `eq:potential` (L88-89): `K_s(x) = x / |x|^{s+2}`. Value at `0` is `0`, watch W-1. -/
@[expose] noncomputable def rieszForce {d : ℕ} (s : ℝ) (x : Pos d) : Pos d :=
  (‖x‖ ^ (s + 2))⁻¹ • x
end PalomarKR08
end
end
section
set_option autoImplicit false
public section
namespace PalomarKR08
open MeasureTheory Set
open scoped ENNReal NNReal
/-- Riesz field `(K_s * μ)(x)` of a spatial measure (eq:vp, `s < d - 1`, L101). -/
@[expose] noncomputable def rieszField {d : ℕ} (s : ℝ) (μ : Measure (Pos d)) (x : Pos d) : Pos d :=
  ∫ y, rieszForce s (x - y) ∂μ
end PalomarKR08
end
end
section
set_option autoImplicit false
public section
namespace PalomarKR08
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

end PalomarKR08
end
end
section
set_option autoImplicit false
public section
namespace PalomarKR08
open MeasureTheory Set
open scoped ENNReal NNReal
/-- Simultaneous rotations by `α_j` in the first `q` coordinate planes `(x_{2j-1}, x_{2j})`
(1-indexed; here `(2j, 2j+1)` 0-indexed), L337-341. -/
@[expose] noncomputable def planeRotation {d : ℕ} (q : ℕ) (hq : 2 * q ≤ d) (α : Fin q → ℝ)
    (x : Pos d) : Pos d :=
  WithLp.toLp 2 (fun i : Fin d =>
    if h : i.val / 2 < q then
      if he : i.val % 2 = 0 then
        Real.cos (α ⟨i.val / 2, h⟩) * x.ofLp i -
          Real.sin (α ⟨i.val / 2, h⟩) * x.ofLp ⟨i.val + 1, by omega⟩
      else
        Real.sin (α ⟨i.val / 2, h⟩) * x.ofLp ⟨i.val - 1, by omega⟩ +
          Real.cos (α ⟨i.val / 2, h⟩) * x.ofLp i
    else x.ofLp i)
end PalomarKR08
end
end
section
set_option autoImplicit false
public section
namespace PalomarKR08
open MeasureTheory Set
open scoped ENNReal NNReal
/-- `O_α` acting simultaneously on `x` and `v` (L338-340). -/
@[expose] noncomputable def phaseRotation {d : ℕ} (q : ℕ) (hq : 2 * q ≤ d) (α : Fin q → ℝ)
    (z : Phase d) : Phase d :=
  (planeRotation q hq α z.1, planeRotation q hq α z.2)
end PalomarKR08
end
end
section
set_option autoImplicit false
public section
namespace PalomarKR08
open MeasureTheory Set
open scoped ENNReal NNReal
/-- Velocity slab `D_ν = ℝ^d × (ν + [-1,1]^d)` (L344). -/
@[expose] def velocitySlab {d : ℕ} (ν : Fin d → ℤ) : Set (Phase d) :=
  {z | ∀ i, |z.2.ofLp i - (ν i : ℝ)| ≤ 1}
end PalomarKR08
end
end
section
set_option autoImplicit false
public section
namespace PalomarKR08
open MeasureTheory Set
open scoped ENNReal NNReal
/-- Hypotheses on `f₀` of Sec. 1.4 (L342-351) for exponent `s` and `q` planes: probability density,
finite second velocity moment, an invariant lower semicontinuous representative `f̃`, and eq:slabs
for it (suprema and Lipschitz seminorms in `ℝ≥0∞`, so no junk). -/
@[expose] def IsRotationAdmissible {d : ℕ} (s : ℝ) (q : ℕ) (hq : 2 * q ≤ d) (f₀ : Phase d → ℝ) :
    Prop :=
  IsProbDensity f₀ ∧ Integrable (fun z : Phase d => ‖z.2‖ ^ 2 * f₀ z) ∧
  ∃ g : Phase d → ℝ, LowerSemicontinuous g ∧ g =ᵐ[volume] f₀ ∧
    (∀ α z, g (phaseRotation q hq α z) = g z) ∧
    (∑' ν : Fin d → ℤ, ⨆ z ∈ velocitySlab ν, ENNReal.ofReal (g z)) < ⊤ ∧
    ((d : ℝ) - 2 < s → (∑' ν : Fin d → ℤ, ⨆ z ∈ velocitySlab ν, ⨆ z' ∈ velocitySlab ν,
      ⨆ (_ : z ≠ z'), edist (g z) (g z') / edist z z') < ⊤)
end PalomarKR08
end
end
section
set_option autoImplicit false
@[expose] public section
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal
namespace PalomarKR08
/-- Symmetric law. -/
def IsSymmetric {d N : ℕ} (μ : Measure (Config d N)) : Prop :=
  ∀ σ : Equiv.Perm (Fin N), μ.map (fun Z => Z ∘ σ) = μ
end PalomarKR08
end
end
section
set_option autoImplicit false
@[expose] public section
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal
namespace PalomarKR08
/-- `z` is a classical collision-free solution of `ż = F(z)` on `[0,T]` with `z 0 = Z₀`. -/
def IsCFSolution {d N : ℕ} (F : Config d N → Config d N) (T : ℝ) (Z₀ : Config d N)
    (z : ℝ → Config d N) : Prop :=
  z 0 = Z₀ ∧ (∀ t ∈ Icc (0 : ℝ) T, NoCollision (z t)) ∧
    ∀ t ∈ Icc (0 : ℝ) T, HasDerivWithinAt z (F (z t)) (Icc 0 T) t
end PalomarKR08
end
end
section
set_option autoImplicit false
@[expose] public section
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal
namespace PalomarKR08
/-- Existence together with uniqueness on `[0,T]` (the guard of `particlePath`).
For fields locally Lipschitz on `Ω_N` it is equivalent to `SurvivesOn`
(admission obligation `survivesUniquelyOn_iff_survivesOn`). -/
def SurvivesUniquelyOn {d N : ℕ} (F : Config d N → Config d N) (T : ℝ) (Z₀ : Config d N) : Prop :=
  ∃ z, IsCFSolution F T Z₀ z ∧ ∀ z', IsCFSolution F T Z₀ z' → EqOn z z' (Icc 0 T)
end PalomarKR08
end
end
section
set_option autoImplicit false
@[expose] public section
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal
namespace PalomarKR08
/-- The particle path on `[0,T]`: the unique collision-free solution, and the whole path equal to
zero otherwise (l.268, ruling R-B1). -/
noncomputable def particlePath {d N : ℕ} (F : Config d N → Config d N) (T : ℝ)
    (Z₀ : Config d N) : Icc (0 : ℝ) T → Config d N :=
  open Classical in
  if h : SurvivesUniquelyOn F T Z₀ then fun t => Classical.choose h t else fun _ => 0
end PalomarKR08
end
end
section
set_option autoImplicit false
@[expose] public section
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal
namespace PalomarKR08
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
end PalomarKR08
end
end
section
set_option autoImplicit false
@[expose] public section
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal
namespace PalomarKR08
/-- The particle path as an element of `C([0,T], 𝔻^N)` (path space of eq:paths, l.270). -/
noncomputable def particlePathC {d N : ℕ} (F : Config d N → Config d N) (T : ℝ)
    (Z₀ : Config d N) : C(Icc (0 : ℝ) T, Config d N) :=
  ⟨particlePath F T Z₀, continuous_particlePath F T Z₀⟩
end PalomarKR08
end
end
section
set_option autoImplicit false
public section
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal
namespace PalomarKR08.LaneF
/-- Path of particle `i` under the shared particle path map (R-5, zero path on breakdown). -/
@[expose] noncomputable def pathOf {d N : ℕ} (F : Config d N → Config d N) (T : ℝ)
    (Z : Config d N) (i : Fin N) : C(Icc (0 : ℝ) T, Phase d) :=
  (⟨fun c : Config d N => c i, continuous_apply i⟩ : C(Config d N, Phase d)).comp
    (particlePathC F T Z)
end PalomarKR08.LaneF
end
end
section
set_option autoImplicit false
public section
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal
namespace PalomarKR08.LaneF
/-- eq:paths (l.269-273) along particle numbers `Nf n`: empirical path measure converges weakly in
probability to the law `γ_# μ₀` of the characteristic paths. -/
@[expose] def EqPaths {d : ℕ} (Nf : ℕ → ℕ) (F : (n : ℕ) → Config d (Nf n) → Config d (Nf n))
    (T : ℝ) (P : (n : ℕ) → Measure (Config d (Nf n))) (μ₀ : Measure (Phase d))
    (γ : Phase d → C(Icc (0 : ℝ) T, Phase d)) : Prop :=
  ∀ φ : BoundedContinuousFunction C(Icc (0 : ℝ) T, Phase d) ℝ, ∀ ε : ℝ, 0 < ε →
    Tendsto (fun n => P n {Z | ε < |(Nf n : ℝ)⁻¹ * ∑ i, φ (pathOf (F n) T Z i) - ∫ z, φ (γ z) ∂μ₀|})
      atTop (𝓝 0)
end PalomarKR08.LaneF
end
end
section
set_option autoImplicit false
public section
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal
namespace PalomarKR08.LaneF
/-- eq:extra (l.374-376), with `p` the effective dimension. -/
@[expose] def ExtraCond (p : ℕ) (e : ℝ) : Prop :=
  (1 + e) / (p : ℝ) < (1 - 2 * e / ((p : ℝ) - 2)) / ((p : ℝ) - 2 + 2 * e)
end PalomarKR08.LaneF
end
end
section
set_option autoImplicit false
public section
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal
namespace PalomarKR08.LaneF
/-- "the trajectories of any fixed number of labels converge in law to independent Vlasov
characteristics" (l.395-396). -/
@[expose] def FixedLabelsLaw {d : ℕ} (Nf : ℕ → ℕ) (F : (n : ℕ) → Config d (Nf n) → Config d (Nf n))
    (T : ℝ) (P : (n : ℕ) → Measure (Config d (Nf n))) (μ₀ : Measure (Phase d))
    (γ : Phase d → C(Icc (0 : ℝ) T, Phase d)) : Prop :=
  ∀ k, 1 ≤ k → ∀ φ : BoundedContinuousFunction (Fin k → C(Icc (0 : ℝ) T, Phase d)) ℝ,
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ hk : k ≤ Nf n,
      |∫ Z, φ (fun i => pathOf (F n) T Z (Fin.castLE hk i)) ∂(P n)
        - ∫ z, φ (fun i => γ (z i)) ∂(Measure.pi fun _ : Fin k => μ₀)| ≤ ε
end PalomarKR08.LaneF
end
end
section
set_option autoImplicit false
public section
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal
namespace PalomarKR08.LaneF
/-- Local `C^{k,η}`: `C^k` with locally `η`-Hölder `k`-th derivative. -/
@[expose] def LocHolderCk {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (k : ℕ) (η : ℝ≥0) (f : E → F) : Prop :=
  ContDiff ℝ k f ∧ ∀ K : Set E, IsCompact K → ∃ C : ℝ≥0, HolderOnWith C η (iteratedFDeriv ℝ k f) K
end PalomarKR08.LaneF
end
end
section
set_option autoImplicit false
@[expose] public section
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal
namespace PalomarKR08
/-- `Q_N(t)`: the law at time `t ∈ [0,T]` of the particles started from the law `Q`. -/
noncomputable def lawAt {d N : ℕ} (F : Config d N → Config d N) (T : ℝ)
    (Q : Measure (Config d N)) (t : Icc (0 : ℝ) T) : Measure (Config d N) :=
  Q.map fun Z => particlePath F T Z t
end PalomarKR08
end
end
section
set_option autoImplicit false
@[expose] public section
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal
namespace PalomarKR08
/-- Law of the first `k ≤ N` particles (for `k = k_N` varying with `N`). -/
noncomputable def margLE {d N : ℕ} (k : ℕ) (hk : k ≤ N) (μ : Measure (Config d N)) :
    Measure (Config d k) :=
  μ.map fun Z i => Z (Fin.castLE hk i)
end PalomarKR08
end
end
section
set_option autoImplicit false
public section
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal
namespace PalomarKR08.LaneF
/-- Fixed marginals converge in total variation uniformly on `[0,T]` (l.407-408); `ft t` is `f_t`. -/
@[expose] def TVFixed {d : ℕ} (Nf : ℕ → ℕ) (F : (n : ℕ) → Config d (Nf n) → Config d (Nf n))
    (T : ℝ) (P : (n : ℕ) → Measure (Config d (Nf n))) (ft : Icc (0 : ℝ) T → Measure (Phase d)) :
    Prop :=
  ∀ k, 1 ≤ k → ∀ ε : ℝ≥0∞, 0 < ε → ∀ᶠ n in atTop, ∀ hk : k ≤ Nf n, ∀ t : Icc (0 : ℝ) T,
    etvDist (margLE k hk (lawAt (F n) T (P n) t)) (Measure.pi fun _ : Fin k => ft t) ≤ ε
end PalomarKR08.LaneF
end
end
section
set_option autoImplicit false
public section
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal
namespace PalomarKR08.LaneF
/-- eq:tracking (l.397-401), Euclidean `|Z|² = |x|² + |v|²`; `Ψ` is the flow on `[0,T]`. -/
@[expose] def Tracking {d : ℕ} (Nf : ℕ → ℕ) (F : (n : ℕ) → Config d (Nf n) → Config d (Nf n))
    (T : ℝ) (P : (n : ℕ) → Measure (Config d (Nf n))) (Ψ : Icc (0 : ℝ) T → Phase d → Phase d) :
    Prop :=
  Tendsto (fun n => ∫⁻ Z, ⨆ t : Icc (0 : ℝ) T, ENNReal.ofReal ((Nf n : ℝ)⁻¹ * ∑ i,
      (‖(particlePath (F n) T Z t i).1 - (Ψ t (Z i)).1‖ ^ 2
        + ‖(particlePath (F n) T Z t i).2 - (Ψ t (Z i)).2‖ ^ 2)) ∂(P n)) atTop (𝓝 0)
end PalomarKR08.LaneF
end
end
section
set_option autoImplicit false
public section
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal
namespace PalomarKR08.LaneF
/-- The path `t ↦ Φ t z`, `t ∈ [0,T]`, of a flow that is jointly continuous on `[0,T] × 𝔻`
(reads `Φ` only at times in `[0,T]`). -/
@[expose] def charPathOf {d : ℕ} {T : ℝ} {Φ : ℝ → Phase d → Phase d}
    (h : ContinuousOn (Function.uncurry Φ) (Icc 0 T ×ˢ univ)) (z : Phase d) :
    C(Icc (0 : ℝ) T, Phase d) :=
  ⟨fun t => Φ t.1 z,
    h.comp_continuous (continuous_subtype_val.prodMk continuous_const)
      (fun t => ⟨t.2, mem_univ _⟩)⟩
end PalomarKR08.LaneF
end
end
section
set_option autoImplicit false
public section
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal
namespace PalomarKR08.LaneF
/-- The measure with density `Q` on `𝔻^N`. -/
@[expose] noncomputable def configMeas {d N : ℕ} (Q : Config d N → ℝ) : Measure (Config d N) :=
  volume.withDensity fun Z => ENNReal.ofReal (Q Z)
end PalomarKR08.LaneF
end
end
section
set_option autoImplicit false
public section
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal
namespace PalomarKR08.LaneF
/-- eq:orbits (l.369-372): `e = (s + 1 - (d+q)/2)_+`. -/
@[expose] noncomputable def orbitExcess (d q : ℕ) (s : ℝ) : ℝ :=
  max (s + 1 - ((d : ℝ) + (q : ℝ)) / 2) 0
end PalomarKR08.LaneF
end
end
section
set_option autoImplicit false
@[expose] public section
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal
namespace PalomarKR08
/-- Pair field `𝐙 ↦ (v_i, c ∑_{j ≠ i} K(x_i - x_j))_i`. -/
noncomputable def pairField {d N : ℕ} (c : ℝ) (K : Pos d → Pos d) (Z : Config d N) : Config d N :=
  fun i => ((Z i).2, c • ∑ j ∈ Finset.univ.filter (· ≠ i), K ((Z i).1 - (Z j).1))
end PalomarKR08
end
end
section
set_option autoImplicit false
@[expose] public section
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal
namespace PalomarKR08
/-- eq:ode (l.92-95) with coupling `κ` (l.5773; `κ = 1` is eq:ode): normalization `κ/N`,
Riesz force `K_s`. -/
noncomputable def odeField {d N : ℕ} (s : ℝ) (κ : ℝ) : Config d N → Config d N :=
  pairField (κ / N) (rieszForce s)
end PalomarKR08
end
end
section
set_option autoImplicit false
public section
namespace PalomarKR08
open MeasureTheory Set
open scoped ENNReal NNReal
/-- `T_max` (L361-363). Mandatory spec: `rieszTMax_spec`. -/
@[expose] noncomputable def rieszTMax {d : ℕ} (s : ℝ) (f₀ : Phase d → ℝ) : ℝ≥0∞ :=
  ⨆ (T : ℝ≥0) (_ : ∃ Φ, IsRieszCharSol s f₀ T Φ), (T : ℝ≥0∞)
private theorem tmax_eq {d : ℕ} (s : ℝ) (f₀ : Phase d → ℝ) :
    rieszTMax s f₀ = KineticRiesz.rieszTMax s f₀ := by
  simp only [rieszTMax, KineticRiesz.rieszTMax, PalomarKR08.riesz_iff]

end PalomarKR08
end
end
section
set_option autoImplicit false
public section
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal
namespace PalomarKR08.LaneF
/-- Theorem 1.5 (th:main, l.387-409). One jointly chosen sequence `Q` carries every clause (R-F3).
For every `0 < T < T_max` the characteristic flow is the unique class solution on `[0,T]` (R-6b). -/
theorem th_main (d q : ℕ) (s : ℝ) (hd : 2 ≤ d) (hs0 : 0 ≤ s) (hs : s < (d : ℝ) - 1)
    (hq : 2 * q ≤ d) (hp : 2 ≤ d - q) (f₀ : Phase d → ℝ) (hf₀ : IsRotationAdmissible s q hq f₀)
    (horb : orbitExcess d q s < 1 / 4)
    (hextra : 0 < q → 4 ≤ d - q → ExtraCond (d - q) (orbitExcess d q s)) :
    ∃ Q : (N : ℕ) → Config d N → ℝ,
      (∀ N, Measurable (Q N) ∧ (∀ Z, 0 ≤ Q N Z) ∧ IsProbabilityMeasure (configMeas (Q N)) ∧
        IsSymmetric (configMeas (Q N))) ∧
      InitCond f₀ (fun N => configMeas (Q N)) ∧
      (VlasovEnergyFinite s f₀ → EnergyCond s f₀ (fun N => configMeas (Q N))) ∧
      (∀ T : ℝ, 0 < T → ENNReal.ofReal T < rieszTMax s f₀ →
        ∃ Φ : ℝ → Phase d → Phase d, ∃ hΦ : IsRieszCharSol s f₀ T Φ,
          (∀ Φ' : ℝ → Phase d → Phase d, IsRieszCharSol s f₀ T Φ' → ∀ t ∈ Icc (0 : ℝ) T, Φ' t = Φ t) ∧
          (∀ N, AEMeasurable (particlePathC (odeField s 1) T) (configMeas (Q N))) ∧
          EqPaths (fun N => N) (fun _ => odeField s 1) T (fun N => configMeas (Q N)) (densMeas f₀)
            (charPathOf hΦ.flow_continuous) ∧
          FixedLabelsLaw (fun N => N) (fun _ => odeField s 1) T (fun N => configMeas (Q N))
            (densMeas f₀) (charPathOf hΦ.flow_continuous) ∧
          Tracking (fun N => N) (fun _ => odeField s 1) T (fun N => configMeas (Q N))
            (fun t => Φ t) ∧
          (q = 0 → TVFixed (fun N => N) (fun _ => odeField s 1) T (fun N => configMeas (Q N))
            (fun t => pushDensity f₀ Φ t))) ∧
      (∀ N, LowerSemicontinuous (Q N)) ∧
      (Continuous f₀ → ∀ N, Continuous (Q N)) ∧
      (LocallyLipschitz f₀ → ∀ N, LocallyLipschitz (Q N)) ∧
      (∀ k : ℕ, ContDiff ℝ k f₀ → ∀ N, ContDiff ℝ k (Q N)) ∧
      (∀ (k : ℕ) (η : ℝ≥0), 0 < η → η ≤ 1 → LocHolderCk k η f₀ → ∀ N, LocHolderCk k η (Q N)) ∧
      (ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f₀ → ∀ N, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (Q N)) ∧
      (HasCompactSupport f₀ → ∀ N, HasCompactSupport (Q N)) ∧
      (q = 0 →
        (∀ N, ∃ a : ℝ, 0 ≤ a ∧ a ≤ 1 ∧ ∃ u w : Phase d → ℝ, IsProbDensity u ∧ IsProbDensity w ∧
          ∀ Z, Q N Z = a * ∏ i, u (Z i) + (1 - a) * ∏ i, w (Z i)) ∧
        Tendsto (fun N => InformationTheory.klDiv (configMeas (Q N)) (prodLaw f₀ N) / (N : ℝ≥0∞))
          atTop (𝓝 0)) :=
  by
    first | exact KineticRiesz.LaneF.th_main | (apply KineticRiesz.LaneF.th_main <;> assumption) | (simp only [PalomarKR08.riesz_iff, PalomarKR08.tmax_eq] at *; apply KineticRiesz.LaneF.th_main <;> assumption)
end PalomarKR08.LaneF
end
end
section
set_option autoImplicit false
public section
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal
namespace PalomarKR08.LaneF
/-- eq:poly (l.377-380). -/
@[expose] def PolyCond (p : ℕ) (e : ℝ) : Prop :=
  0 < 2 - ((p : ℝ) + 2 * (p : ℝ) / ((p : ℝ) - 2)) * e - 2 * e ^ 2
end PalomarKR08.LaneF
end
end
section
set_option autoImplicit false
public section
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal
namespace PalomarKR08.LaneF
/-- l.377: "Equivalently, for p ≥ 4 the additional condition is eq:poly". -/
theorem extra_iff_poly (d q : ℕ) (s : ℝ) (hq : 2 * q ≤ d) (hp : 4 ≤ d - q) :
    ExtraCond (d - q) (orbitExcess d q s) ↔ PolyCond (d - q) (orbitExcess d q s) :=
  by
    first | exact KineticRiesz.LaneF.extra_iff_poly | (apply KineticRiesz.LaneF.extra_iff_poly <;> assumption) | (simp only [PalomarKR08.riesz_iff, PalomarKR08.tmax_eq] at *; apply KineticRiesz.LaneF.extra_iff_poly <;> assumption)
end PalomarKR08.LaneF
end
end
section
set_option autoImplicit false
public section
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal
namespace PalomarKR08.LaneF
/-- l.381-382: "e < 2/(p+5) suffices for every p ≥ 4". -/
theorem extra_of_lt_two_div (d q : ℕ) (s : ℝ) (hq : 2 * q ≤ d) (hp : 4 ≤ d - q)
    (he : orbitExcess d q s < 2 / (((d - q : ℕ) : ℝ) + 5)) :
    ExtraCond (d - q) (orbitExcess d q s) :=
  by
    first | exact KineticRiesz.LaneF.extra_of_lt_two_div | (apply KineticRiesz.LaneF.extra_of_lt_two_div <;> assumption) | (simp only [PalomarKR08.riesz_iff, PalomarKR08.tmax_eq] at *; apply KineticRiesz.LaneF.extra_of_lt_two_div <;> assumption)
end PalomarKR08.LaneF
end
end
section
set_option autoImplicit false
public section
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal
namespace PalomarKR08.LaneF
/-- l.383: "For p = 4 the exact additional condition is e < √5 - 2". -/
theorem extra_four_iff (d q : ℕ) (s : ℝ) (hq : 2 * q ≤ d) (hp : d - q = 4) :
    ExtraCond (d - q) (orbitExcess d q s) ↔ orbitExcess d q s < Real.sqrt 5 - 2 :=
  by
    first | exact KineticRiesz.LaneF.extra_four_iff | (apply KineticRiesz.LaneF.extra_four_iff <;> assumption) | (simp only [PalomarKR08.riesz_iff, PalomarKR08.tmax_eq] at *; apply KineticRiesz.LaneF.extra_four_iff <;> assumption)
end PalomarKR08.LaneF
end
end
section
set_option autoImplicit false
public section
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal
namespace PalomarKR08.LaneF
/-- `max(g_0, -L)`: the logarithmic potential truncated from below (l.4958, l.416). -/
@[expose] noncomputable def logPotTrunc {d : ℕ} (L : ℝ) (x : Pos d) : ℝ :=
  max (rieszPotential 0 x) (-L)
end PalomarKR08.LaneF
end
end
section
set_option autoImplicit false
public section
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal
namespace PalomarKR08.LaneF
/-- `H_N` with the truncated logarithmic potential. -/
@[expose] noncomputable def particleEnergyTrunc {d N : ℕ} (L : ℝ) (Z : Config d N) : ℝ :=
  (2 * (N : ℝ))⁻¹ * ∑ i, ‖(Z i).2‖ ^ 2 +
    ((N : ℝ) ^ 2)⁻¹ * ∑ p ∈ (Finset.univ : Finset (Fin N × Fin N)).filter (fun p => p.1 < p.2),
      logPotTrunc L ((Z p.1).1 - (Z p.2).1)
end PalomarKR08.LaneF
end
end
section
set_option autoImplicit false
public section
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal
namespace PalomarKR08.LaneF
/-- The restoring measure `r = (f - P₁)/γ` of eq:restore. -/
@[expose] noncomputable def restoreR {d N : ℕ} (h1 : 1 ≤ N) (f : Phase d → ℝ)
    (P : Measure (Config d N)) (γ : ℝ) : Measure (Phase d) :=
  (ENNReal.ofReal γ)⁻¹ • (densMeas f - P.map (fun Z => Z ⟨0, h1⟩))
end PalomarKR08.LaneF
end
end
section
set_option autoImplicit false
public section
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal
namespace PalomarKR08.LaneF
/-- `Q = P + γ r^{⊗N}` of eq:restore. -/
@[expose] noncomputable def restoreQ {d N : ℕ} (h1 : 1 ≤ N) (f : Phase d → ℝ)
    (P : Measure (Config d N)) (γ : ℝ) : Measure (Config d N) :=
  P + ENNReal.ofReal γ • Measure.pi (fun _ : Fin N => restoreR h1 f P γ)
end PalomarKR08.LaneF
end
end
section
set_option autoImplicit false
public section
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal
namespace PalomarKR08.LaneF
/-- `H(f)` with the truncated logarithmic potential, from lower integrals of the positive and
negative parts (R-4; both are finite under lem:restore's hypotheses). -/
@[expose] noncomputable def vlasovEnergyTrunc {d : ℕ} (L : ℝ) (f : Phase d → ℝ) : ℝ :=
  ((kineticPart f).toReal +
    ((∫⁻ p : Pos d × Pos d, ENNReal.ofReal (logPotTrunc L (p.1 - p.2)) *
        spatialDensityL f p.1 * spatialDensityL f p.2).toReal -
      (∫⁻ p : Pos d × Pos d, ENNReal.ofReal (-logPotTrunc L (p.1 - p.2)) *
        spatialDensityL f p.1 * spatialDensityL f p.2).toReal)) / 2
end PalomarKR08.LaneF
end
end
section
set_option autoImplicit false
public section
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal
namespace PalomarKR08.LaneF
/-- Lemma 4.4 (lem:restore, l.4944-4959). The entropy sandwich is stated in `ℝ≥0∞` without `toReal`
(R-1): `H(Q_k) ≤ (1-γ) H(P̄_k) + kγ log(1/γ)` and `(1-γ) H(P̄_k) ≤ H(Q_k) + h(γ)`, equivalent to the
source's two-sided real inequality under its proviso that `H(P̄_k|f^k)` is finite. -/
theorem lem_restore (d : ℕ) (s : ℝ) (hd : 2 ≤ d) (hs0 : 0 ≤ s) (hs : s < (d : ℝ) - 1)
    (f : Phase d → ℝ) (hf : IsProbDensity f)
    (hρ : ∃ Mρ : ℝ≥0∞, Mρ < ⊤ ∧ ∀ᵐ x : Pos d, spatialDensityL f x ≤ Mρ)
    (hkin : kineticPart f < ⊤) :
    (∀ N (h1 : 1 ≤ N) (P : Measure (Config d N)) (γ : ℝ),
      IsSymmetric P → 0 < γ → γ < 1 → P univ = ENNReal.ofReal (1 - γ) →
      P.map (fun Z => Z ⟨0, h1⟩) ≤ densMeas f →
      (restoreQ h1 f P γ).map (fun Z => Z ⟨0, h1⟩) = densMeas f ∧
      ∀ k (hk1 : 1 ≤ k) (hk : k ≤ N),
        InformationTheory.klDiv (margLE k hk ((ENNReal.ofReal (1 - γ))⁻¹ • P)) (prodLaw f k) ≠ ⊤ →
        InformationTheory.klDiv (margLE k hk (restoreQ h1 f P γ)) (prodLaw f k) ≤
            ENNReal.ofReal (1 - γ) *
              InformationTheory.klDiv (margLE k hk ((ENNReal.ofReal (1 - γ))⁻¹ • P)) (prodLaw f k)
            + ENNReal.ofReal (k * γ * Real.log (1 / γ)) ∧
        ENNReal.ofReal (1 - γ) *
            InformationTheory.klDiv (margLE k hk ((ENNReal.ofReal (1 - γ))⁻¹ • P)) (prodLaw f k) ≤
          InformationTheory.klDiv (margLE k hk (restoreQ h1 f P γ)) (prodLaw f k)
            + ENNReal.ofReal (Real.binEntropy γ)) ∧
    (VlasovEnergyFinite s f → ∀ ε : ℝ≥0∞, 0 < ε → ∃ γ₀ : ℝ, 0 < γ₀ ∧
      ∀ N (h1 : 1 ≤ N) (P : Measure (Config d N)) (γ : ℝ),
        IsSymmetric P → 0 < γ → γ < 1 → P univ = ENNReal.ofReal (1 - γ) →
        P.map (fun Z => Z ⟨0, h1⟩) ≤ densMeas f → γ < γ₀ →
        ENNReal.ofReal γ * ∫⁻ Z, ENNReal.ofReal |particleEnergy s Z - vlasovEnergy s f|
          ∂(Measure.pi fun _ : Fin N => restoreR h1 f P γ) ≤ ε) ∧
    (s = 0 → ∀ L : ℝ, ∀ ε : ℝ≥0∞, 0 < ε → ∃ γ₀ : ℝ, 0 < γ₀ ∧
      ∀ N (h1 : 1 ≤ N) (P : Measure (Config d N)) (γ : ℝ),
        IsSymmetric P → 0 < γ → γ < 1 → P univ = ENNReal.ofReal (1 - γ) →
        P.map (fun Z => Z ⟨0, h1⟩) ≤ densMeas f → γ < γ₀ →
        ENNReal.ofReal γ * ∫⁻ Z, ENNReal.ofReal |particleEnergyTrunc L Z - vlasovEnergyTrunc L f|
          ∂(Measure.pi fun _ : Fin N => restoreR h1 f P γ) ≤ ε) :=
  by
    first | exact KineticRiesz.LaneF.lem_restore | (apply KineticRiesz.LaneF.lem_restore <;> assumption) | (simp only [PalomarKR08.riesz_iff, PalomarKR08.tmax_eq] at *; apply KineticRiesz.LaneF.lem_restore <;> assumption)
end PalomarKR08.LaneF
end
end
