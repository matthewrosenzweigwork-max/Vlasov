module
public import KineticRiesz.Frozen.LaneF.CorEqual
public import KineticRiesz.Frozen.LaneF.PrContinuum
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
namespace PalomarKR03
open MeasureTheory
/-- Position space `ℝ^d` (R-1). -/
abbrev Pos (d : ℕ) := EuclideanSpace ℝ (Fin d)
end PalomarKR03
end
end
section
set_option autoImplicit false
public section
namespace PalomarKR03
open MeasureTheory
/-- Phase space `𝔻 = ℝ^d × ℝ^d`, `z = (x, v)` (L119). Product (max) norm, R-2 / W-2. -/
abbrev Phase (d : ℕ) := Pos d × Pos d
end PalomarKR03
end
end
section
set_option autoImplicit false
@[expose] public section
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal
namespace PalomarKR03
/-- Configurations `𝐙 = (Z_1, …, Z_N) ∈ 𝔻^N` (𝔻 at l.119). -/
abbrev Config (d N : ℕ) := Fin N → Phase d
end PalomarKR03
end
end
section
set_option autoImplicit false
public section
namespace PalomarKR03
open MeasureTheory Set
open scoped ENNReal NNReal
/-- Pushforward of `f₀ dz` by `Φ t` (L357-358). -/
@[expose] noncomputable def pushDensity {d : ℕ} (f₀ : Phase d → ℝ) (Φ : ℝ → Phase d → Phase d)
    (t : ℝ) : Measure (Phase d) :=
  (volume.withDensity (fun z => ENNReal.ofReal (f₀ z))).map (Φ t)
end PalomarKR03
end
end
section
set_option autoImplicit false
public section
namespace PalomarKR03
open MeasureTheory
/-- `eq:potential` (L88-89): `K_s(x) = x / |x|^{s+2}`. Value at `0` is `0`, watch W-1. -/
@[expose] noncomputable def rieszForce {d : ℕ} (s : ℝ) (x : Pos d) : Pos d :=
  (‖x‖ ^ (s + 2))⁻¹ • x
end PalomarKR03
end
end
section
set_option autoImplicit false
public section
namespace PalomarKR03
open MeasureTheory Set
open scoped ENNReal NNReal
/-- Riesz field `(K_s * μ)(x)` of a spatial measure (eq:vp, `s < d - 1`, L101). -/
@[expose] noncomputable def rieszField {d : ℕ} (s : ℝ) (μ : Measure (Pos d)) (x : Pos d) : Pos d :=
  ∫ y, rieszForce s (x - y) ∂μ
end PalomarKR03
end
end
section
set_option autoImplicit false
public section
namespace PalomarKR03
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

end PalomarKR03
end
end
section
set_option autoImplicit false
public section
namespace PalomarKR03
open MeasureTheory
/-- Probability density on phase space. -/
@[expose] def IsProbDensity {d : ℕ} (f₀ : Phase d → ℝ) : Prop :=
  (∀ z, 0 ≤ f₀ z) ∧ Integrable f₀ ∧ ∫ z, f₀ z = 1
end PalomarKR03
end
end
section
set_option autoImplicit false
public section
namespace PalomarKR03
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
end PalomarKR03
end
end
section
set_option autoImplicit false
public section
namespace PalomarKR03
open MeasureTheory Set
open scoped ENNReal NNReal
/-- `O_α` acting simultaneously on `x` and `v` (L338-340). -/
@[expose] noncomputable def phaseRotation {d : ℕ} (q : ℕ) (hq : 2 * q ≤ d) (α : Fin q → ℝ)
    (z : Phase d) : Phase d :=
  (planeRotation q hq α z.1, planeRotation q hq α z.2)
end PalomarKR03
end
end
section
set_option autoImplicit false
public section
namespace PalomarKR03
open MeasureTheory Set
open scoped ENNReal NNReal
/-- Velocity slab `D_ν = ℝ^d × (ν + [-1,1]^d)` (L344). -/
@[expose] def velocitySlab {d : ℕ} (ν : Fin d → ℤ) : Set (Phase d) :=
  {z | ∀ i, |z.2.ofLp i - (ν i : ℝ)| ≤ 1}
end PalomarKR03
end
end
section
set_option autoImplicit false
public section
namespace PalomarKR03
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
end PalomarKR03
end
end
section
set_option autoImplicit false
@[expose] public section
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal
namespace PalomarKR03
/-- Symmetric law. -/
def IsSymmetric {d N : ℕ} (μ : Measure (Config d N)) : Prop :=
  ∀ σ : Equiv.Perm (Fin N), μ.map (fun Z => Z ∘ σ) = μ
end PalomarKR03
end
end
section
set_option autoImplicit false
public section
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal
namespace PalomarKR03.LaneF
/-- Index set of a rectangular grid with side vector `side`. -/
abbrev GridIdx {q : ℕ} (side : Fin q → ℕ) := (ℓ : Fin q) → Fin (side ℓ)
end PalomarKR03.LaneF
end
end
section
set_option autoImplicit false
public section
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal
namespace PalomarKR03.LaneF
/-- Data of eq:data: representatives and position/velocity deformations. -/
abbrev DataSp (d q n : ℕ) (side : Fin n → Fin q → ℕ) :=
  (Fin n → Phase d) × ((i : Fin n) → GridIdx (side i) → Pos d) ×
    ((i : Fin n) → GridIdx (side i) → Pos d)
end PalomarKR03.LaneF
end
end
section
set_option autoImplicit false
public section
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal
namespace PalomarKR03.LaneF
/-- Shortest coordinate representative of a frequency (l.3752-3753). -/
@[expose] def shortRep {m : ℕ} (k : Fin m) : ℤ := if 2 * k.val ≤ m then k.val else k.val - m
end PalomarKR03.LaneF
end
end
section
set_option autoImplicit false
public section
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal
namespace PalomarKR03.LaneF
/-- `|k|₁` of the shortest representative. -/
@[expose] def freqL1 {q : ℕ} {side : Fin q → ℕ} (k : GridIdx side) : ℕ :=
  ∑ ℓ, (shortRep (k ℓ)).natAbs
end PalomarKR03.LaneF
end
end
section
set_option autoImplicit false
public section
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal
namespace PalomarKR03.LaneF
/-- Equally spaced angles starting at zero (l.3821). -/
@[expose] noncomputable def gridAngle {q : ℕ} {side : Fin q → ℕ} (α : GridIdx side) : Fin q → ℝ :=
  fun ℓ => 2 * Real.pi * (α ℓ : ℝ) / (side ℓ : ℝ)
end PalomarKR03.LaneF
end
end
section
set_option autoImplicit false
public section
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal
namespace PalomarKR03.LaneF
/-- Fourier coefficient for the normalized counting measure on a grid. -/
@[expose] noncomputable def gridDFT {d q : ℕ} {side : Fin q → ℕ} (y : GridIdx side → Pos d)
    (k : GridIdx side) : EuclideanSpace ℂ (Fin d) :=
  WithLp.toLp 2 (fun c => (1 / (Fintype.card (GridIdx side) : ℂ)) *
    ∑ α, ((y α).ofLp c : ℂ) *
      Complex.exp (-Complex.I * ∑ ℓ, ((shortRep (k ℓ) : ℝ) * gridAngle α ℓ : ℝ)))
end PalomarKR03.LaneF
end
end
section
set_option autoImplicit false
public section
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal
namespace PalomarKR03.LaneF
/-- eq:noise (l.3748-3752) for one realization, with `n` grids. -/
@[expose] def NoiseOK {d q n : ℕ} {side : Fin n → Fin q → ℕ} (θ : ℝ)
    (y w : (i : Fin n) → GridIdx (side i) → Pos d) : Prop :=
  ∀ i, ∑ k, Real.exp (freqL1 k) * ((1 + (freqL1 k : ℝ)) * ‖gridDFT (y i) k‖ + ‖gridDFT (w i) k‖)
    ≤ Real.exp (-(n : ℝ) ^ θ)
end PalomarKR03.LaneF
end
end
section
set_option autoImplicit false
public section
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal
namespace PalomarKR03.LaneF
/-- The array eq:data, `O_α(Z_i + (y_i(α), w_i(α)))`. -/
@[expose] noncomputable def arrayMap {d q n : ℕ} (hq : 2 * q ≤ d) {side : Fin n → Fin q → ℕ}
    (ξ : DataSp d q n side) (a : Σ i, GridIdx (side i)) : Phase d :=
  phaseRotation q hq (gridAngle a.2) ((ξ.1 a.1).1 + ξ.2.1 a.1 a.2, (ξ.1 a.1).2 + ξ.2.2 a.1 a.2)
end PalomarKR03.LaneF
end
end
section
set_option autoImplicit false
public section
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal
namespace PalomarKR03.LaneF
/-- Admissible random data of Sec. 4.1/th:class: probability; pairwise distinct positions a.s.
(l.3765); eq:noise with probability → 1 (l.3747-3751); `y = w = 0` when `q = 0` (l.3746). -/
@[expose] def AdmData {d q : ℕ} (hq : 2 * q ≤ d) (θ : ℝ) (nG : ℕ → ℕ)
    (side : (j : ℕ) → Fin (nG j) → Fin q → ℕ) (Ξ : (j : ℕ) → Measure (DataSp d q (nG j) (side j))) :
    Prop :=
  (∀ j, IsProbabilityMeasure (Ξ j)) ∧
  (∀ j, ∀ᵐ ξ ∂(Ξ j), Function.Injective (fun a => (arrayMap hq ξ a).1)) ∧
  Tendsto (fun j => Ξ j {ξ | ¬ NoiseOK θ ξ.2.1 ξ.2.2}) atTop (𝓝 0) ∧
  (q = 0 → ∀ j, ∀ᵐ ξ ∂(Ξ j), ξ.2.1 = 0 ∧ ξ.2.2 = 0)
end PalomarKR03.LaneF
end
end
section
set_option autoImplicit false
public section
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal
namespace PalomarKR03.LaneF
/-- eq:bump (l.3737-3741): `μ = c 1_{h>0} e^{-1/h}`, `h` smooth invariant, `{h>0}` nonempty with
compact closure inside `⋂_j {ℓ_j ≠ 0}` (only compact closure for `q = 0`), unit mass. -/
@[expose] def angMom {d : ℕ} (q : ℕ) (hq : 2 * q ≤ d) (j : Fin q) (z : Phase d) : ℝ :=
  z.1.ofLp ⟨2 * j.val, by omega⟩ * z.2.ofLp ⟨2 * j.val + 1, by omega⟩
    - z.1.ofLp ⟨2 * j.val + 1, by omega⟩ * z.2.ofLp ⟨2 * j.val, by omega⟩
end PalomarKR03.LaneF
end
end
section
set_option autoImplicit false
public section
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal
namespace PalomarKR03.LaneF
/-- eq:bump (l.3737-3741). -/
@[expose] def BumpForm {d : ℕ} (q : ℕ) (hq : 2 * q ≤ d) (μ : Phase d → ℝ) : Prop :=
  ∃ (c : ℝ) (h : Phase d → ℝ), ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) h ∧
    (∀ α z, h (phaseRotation q hq α z) = h z) ∧
    (∀ z, μ z = if 0 < h z then c * Real.exp (-1 / h z) else 0) ∧
    {z | 0 < h z}.Nonempty ∧ IsCompact (closure {z | 0 < h z}) ∧
    closure {z | 0 < h z} ⊆ {z | ∀ j, angMom q hq j z ≠ 0} ∧
    ∫⁻ z, ENNReal.ofReal (μ z) = 1
end PalomarKR03.LaneF
end
end
section
set_option autoImplicit false
@[expose] public section
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal
namespace PalomarKR03
/-- Distinct positions (`Ω_N`, l.971). -/
def NoCollision {d N : ℕ} (Z : Config d N) : Prop :=
  ∀ i j, i ≠ j → (Z i).1 ≠ (Z j).1
end PalomarKR03
end
end
section
set_option autoImplicit false
public section
namespace PalomarKR03
open MeasureTheory
/-- `eq:potential` (L87-89): `g_s(x) = |x|^{-s}/s` (`s > 0`), `-log |x|` (`s = 0`).
Consumers carry `0 ≤ s` (R-7). The value at `x = 0` is Mathlib's (`0`), watch W-1 (R-3). -/
@[expose] noncomputable def rieszPotential {d : ℕ} (s : ℝ) (x : Pos d) : ℝ :=
  if s = 0 then -Real.log ‖x‖ else ‖x‖ ^ (-s) / s
end PalomarKR03
end
end
section
set_option autoImplicit false
@[expose] public section
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal
namespace PalomarKR03
/-- `ρ_f(x) = ∫ f(x,v) dv` as a lower integral. -/
noncomputable def spatialDensityL {d : ℕ} (f : Phase d → ℝ) (x : Pos d) : ℝ≥0∞ :=
  ∫⁻ v, ENNReal.ofReal (f (x, v))
end PalomarKR03
end
end
section
set_option autoImplicit false
@[expose] public section
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal
namespace PalomarKR03
/-- `∬ g_s(x-y)₋ ρ(x) ρ(y)`. -/
noncomputable def interactionNeg {d : ℕ} (s : ℝ) (f : Phase d → ℝ) : ℝ≥0∞ :=
  ∫⁻ p : Pos d × Pos d, ENNReal.ofReal (-rieszPotential s (p.1 - p.2)) *
    spatialDensityL f p.1 * spatialDensityL f p.2
end PalomarKR03
end
end
section
set_option autoImplicit false
@[expose] public section
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal
namespace PalomarKR03
/-- `∬ g_s(x-y)₊ ρ(x) ρ(y)`. -/
noncomputable def interactionPos {d : ℕ} (s : ℝ) (f : Phase d → ℝ) : ℝ≥0∞ :=
  ∫⁻ p : Pos d × Pos d, ENNReal.ofReal (rieszPotential s (p.1 - p.2)) *
    spatialDensityL f p.1 * spatialDensityL f p.2
end PalomarKR03
end
end
section
set_option autoImplicit false
@[expose] public section
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal
namespace PalomarKR03
/-- `∫ |v|² f`. -/
noncomputable def kineticPart {d : ℕ} (f : Phase d → ℝ) : ℝ≥0∞ :=
  ∫⁻ z, ENNReal.ofReal (‖z.2‖ ^ 2 * f z)
end PalomarKR03
end
end
section
set_option autoImplicit false
@[expose] public section
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal
namespace PalomarKR03
/-- "`H(f)` is finite" (l.389, l.411): all three parts are finite. -/
def VlasovEnergyFinite {d : ℕ} (s : ℝ) (f : Phase d → ℝ) : Prop :=
  kineticPart f < ⊤ ∧ interactionPos s f < ⊤ ∧ interactionNeg s f < ⊤
end PalomarKR03
end
end
section
set_option autoImplicit false
@[expose] public section
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal
namespace PalomarKR03
/-- `H_N(𝐙)` (l.103). -/
noncomputable def particleEnergy {d N : ℕ} (s : ℝ) (Z : Config d N) : ℝ :=
  (2 * (N : ℝ))⁻¹ * ∑ i, ‖(Z i).2‖ ^ 2 +
    ((N : ℝ) ^ 2)⁻¹ * ∑ p ∈ (Finset.univ : Finset (Fin N × Fin N)).filter (fun p => p.1 < p.2),
      rieszPotential s ((Z p.1).1 - (Z p.2).1)
end PalomarKR03
end
end
section
set_option autoImplicit false
@[expose] public section
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal
namespace PalomarKR03
/-- `H(f)` (l.105). Meaningful only under `VlasovEnergyFinite`, which every predicate using it
carries (ruling R-4). -/
noncomputable def vlasovEnergy {d : ℕ} (s : ℝ) (f : Phase d → ℝ) : ℝ :=
  ((kineticPart f).toReal + ((interactionPos s f).toReal - (interactionNeg s f).toReal)) / 2
end PalomarKR03
end
end
section
set_option autoImplicit false
public section
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal
namespace PalomarKR03.LaneF
/-- eq:energy (l.130) along particle numbers `Nf n`; same body as B's `EnergyCond`
(conclusion position only, R-EC1). -/
@[expose] def EnergyAlong {d : ℕ} (Nf : ℕ → ℕ) (s : ℝ) (f₀ : Phase d → ℝ)
    (P : (n : ℕ) → Measure (Config d (Nf n))) : Prop :=
  VlasovEnergyFinite s f₀ ∧ (∀ n, P n {Z | ¬ NoCollision Z} = 0) ∧
    Tendsto (fun n => ∫⁻ Z, ENNReal.ofReal |particleEnergy s Z - vlasovEnergy s f₀| ∂(P n))
      atTop (𝓝 0)
end PalomarKR03.LaneF
end
end
section
set_option autoImplicit false
@[expose] public section
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal
namespace PalomarKR03
/-- `z` is a classical collision-free solution of `ż = F(z)` on `[0,T]` with `z 0 = Z₀`. -/
def IsCFSolution {d N : ℕ} (F : Config d N → Config d N) (T : ℝ) (Z₀ : Config d N)
    (z : ℝ → Config d N) : Prop :=
  z 0 = Z₀ ∧ (∀ t ∈ Icc (0 : ℝ) T, NoCollision (z t)) ∧
    ∀ t ∈ Icc (0 : ℝ) T, HasDerivWithinAt z (F (z t)) (Icc 0 T) t
end PalomarKR03
end
end
section
set_option autoImplicit false
@[expose] public section
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal
namespace PalomarKR03
/-- Existence together with uniqueness on `[0,T]` (the guard of `particlePath`).
For fields locally Lipschitz on `Ω_N` it is equivalent to `SurvivesOn`
(admission obligation `survivesUniquelyOn_iff_survivesOn`). -/
def SurvivesUniquelyOn {d N : ℕ} (F : Config d N → Config d N) (T : ℝ) (Z₀ : Config d N) : Prop :=
  ∃ z, IsCFSolution F T Z₀ z ∧ ∀ z', IsCFSolution F T Z₀ z' → EqOn z z' (Icc 0 T)
end PalomarKR03
end
end
section
set_option autoImplicit false
@[expose] public section
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal
namespace PalomarKR03
/-- The particle path on `[0,T]`: the unique collision-free solution, and the whole path equal to
zero otherwise (l.268, ruling R-B1). -/
noncomputable def particlePath {d N : ℕ} (F : Config d N → Config d N) (T : ℝ)
    (Z₀ : Config d N) : Icc (0 : ℝ) T → Config d N :=
  open Classical in
  if h : SurvivesUniquelyOn F T Z₀ then fun t => Classical.choose h t else fun _ => 0
end PalomarKR03
end
end
section
set_option autoImplicit false
@[expose] public section
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal
namespace PalomarKR03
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
end PalomarKR03
end
end
section
set_option autoImplicit false
@[expose] public section
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal
namespace PalomarKR03
/-- The particle path as an element of `C([0,T], 𝔻^N)` (path space of eq:paths, l.270). -/
noncomputable def particlePathC {d N : ℕ} (F : Config d N → Config d N) (T : ℝ)
    (Z₀ : Config d N) : C(Icc (0 : ℝ) T, Config d N) :=
  ⟨particlePath F T Z₀, continuous_particlePath F T Z₀⟩
end PalomarKR03
end
end
section
set_option autoImplicit false
public section
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal
namespace PalomarKR03.LaneF
/-- Path of particle `i` under the shared particle path map (R-5, zero path on breakdown). -/
@[expose] noncomputable def pathOf {d N : ℕ} (F : Config d N → Config d N) (T : ℝ)
    (Z : Config d N) (i : Fin N) : C(Icc (0 : ℝ) T, Phase d) :=
  (⟨fun c : Config d N => c i, continuous_apply i⟩ : C(Config d N, Phase d)).comp
    (particlePathC F T Z)
end PalomarKR03.LaneF
end
end
section
set_option autoImplicit false
public section
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal
namespace PalomarKR03.LaneF
/-- eq:paths (l.269-273) along particle numbers `Nf n`: empirical path measure converges weakly in
probability to the law `γ_# μ₀` of the characteristic paths. -/
@[expose] def EqPaths {d : ℕ} (Nf : ℕ → ℕ) (F : (n : ℕ) → Config d (Nf n) → Config d (Nf n))
    (T : ℝ) (P : (n : ℕ) → Measure (Config d (Nf n))) (μ₀ : Measure (Phase d))
    (γ : Phase d → C(Icc (0 : ℝ) T, Phase d)) : Prop :=
  ∀ φ : BoundedContinuousFunction C(Icc (0 : ℝ) T, Phase d) ℝ, ∀ ε : ℝ, 0 < ε →
    Tendsto (fun n => P n {Z | ε < |(Nf n : ℝ)⁻¹ * ∑ i, φ (pathOf (F n) T Z i) - ∫ z, φ (γ z) ∂μ₀|})
      atTop (𝓝 0)
end PalomarKR03.LaneF
end
end
section
set_option autoImplicit false
public section
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal
namespace PalomarKR03.LaneF
/-- "the trajectories of any fixed number of labels converge in law to independent Vlasov
characteristics" (l.395-396). -/
@[expose] def FixedLabelsLaw {d : ℕ} (Nf : ℕ → ℕ) (F : (n : ℕ) → Config d (Nf n) → Config d (Nf n))
    (T : ℝ) (P : (n : ℕ) → Measure (Config d (Nf n))) (μ₀ : Measure (Phase d))
    (γ : Phase d → C(Icc (0 : ℝ) T, Phase d)) : Prop :=
  ∀ k, 1 ≤ k → ∀ φ : BoundedContinuousFunction (Fin k → C(Icc (0 : ℝ) T, Phase d)) ℝ,
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ hk : k ≤ Nf n,
      |∫ Z, φ (fun i => pathOf (F n) T Z (Fin.castLE hk i)) ∂(P n)
        - ∫ z, φ (fun i => γ (z i)) ∂(Measure.pi fun _ : Fin k => μ₀)| ≤ ε
end PalomarKR03.LaneF
end
end
section
set_option autoImplicit false
@[expose] public section
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal
namespace PalomarKR03
/-- Law of the first `k ≤ N` particles (for `k = k_N` varying with `N`). -/
noncomputable def margLE {d N : ℕ} (k : ℕ) (hk : k ≤ N) (μ : Measure (Config d N)) :
    Measure (Config d k) :=
  μ.map fun Z i => Z (Fin.castLE hk i)
end PalomarKR03
end
end
section
set_option autoImplicit false
@[expose] public section
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal
namespace PalomarKR03
/-- The measure with density `f` (identification of l.119). -/
noncomputable def densMeas {d : ℕ} (f : Phase d → ℝ) : Measure (Phase d) :=
  volume.withDensity fun z => ENNReal.ofReal (f z)
end PalomarKR03
end
end
section
set_option autoImplicit false
@[expose] public section
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal
namespace PalomarKR03
/-- `f^{⊗N}` as a measure on `𝔻^N` (`P_t = f_t^{⊗N}`, l.166). -/
noncomputable def prodLaw {d : ℕ} (f : Phase d → ℝ) (N : ℕ) : Measure (Config d N) :=
  Measure.pi fun _ : Fin N => densMeas f
end PalomarKR03
end
end
section
set_option autoImplicit false
public section
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal
namespace PalomarKR03.LaneF
/-- eq:init (l.126-129) along particle numbers `Nf n` (B's `InitCond` is the case of all `N`). -/
@[expose] def InitAlong {d : ℕ} (Nf : ℕ → ℕ) (f₀ : Phase d → ℝ)
    (P : (n : ℕ) → Measure (Config d (Nf n))) : Prop :=
  (∀ n (h : 1 ≤ Nf n), margLE 1 h (P n) = prodLaw f₀ 1) ∧
  ∀ k, 1 ≤ k → ∀ ε : ℝ≥0∞, 0 < ε → ∀ᶠ n in atTop, ∀ hk : k ≤ Nf n,
    InformationTheory.klDiv (margLE k hk (P n)) (prodLaw f₀ k) ≤ ε
end PalomarKR03.LaneF
end
end
section
set_option autoImplicit false
public section
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal
namespace PalomarKR03.LaneF
/-- eq:like (l.3767-3771) for the representative laws `R_n = (Ξ j).map Prod.fst`. -/
@[expose] def LikeCond {d q : ℕ} (μ : Phase d → ℝ) (δ : ℝ) (nG : ℕ → ℕ)
    (side : (j : ℕ) → Fin (nG j) → Fin q → ℕ) (Ξ : (j : ℕ) → Measure (DataSp d q (nG j) (side j))) :
    Prop :=
  ∃ R' : (j : ℕ) → Measure (Fin (nG j) → Phase d),
    (∀ j, R' j ≤ (Ξ j).map Prod.fst) ∧
    (∀ j, R' j ≤ ((nG j : ℝ≥0∞) ^ δ) • Measure.pi (fun _ : Fin (nG j) => densMeas μ)) ∧
    Tendsto (fun j => R' j univ) atTop (𝓝 1)
end PalomarKR03.LaneF
end
end
section
set_option autoImplicit false
public section
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal
namespace PalomarKR03.LaneF
/-- Local `C^{k,η}`: `C^k` with locally `η`-Hölder `k`-th derivative. -/
@[expose] def LocHolderCk {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (k : ℕ) (η : ℝ≥0) (f : E → F) : Prop :=
  ContDiff ℝ k f ∧ ∀ K : Set E, IsCompact K → ∃ C : ℝ≥0, HolderOnWith C η (iteratedFDeriv ℝ k f) K
end PalomarKR03.LaneF
end
end
section
set_option autoImplicit false
public section
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal
namespace PalomarKR03.LaneF
/-- eq:tracking (l.397-401), Euclidean `|Z|² = |x|² + |v|²`; `Ψ` is the flow on `[0,T]`. -/
@[expose] def Tracking {d : ℕ} (Nf : ℕ → ℕ) (F : (n : ℕ) → Config d (Nf n) → Config d (Nf n))
    (T : ℝ) (P : (n : ℕ) → Measure (Config d (Nf n))) (Ψ : Icc (0 : ℝ) T → Phase d → Phase d) :
    Prop :=
  Tendsto (fun n => ∫⁻ Z, ⨆ t : Icc (0 : ℝ) T, ENNReal.ofReal ((Nf n : ℝ)⁻¹ * ∑ i,
      (‖(particlePath (F n) T Z t i).1 - (Ψ t (Z i)).1‖ ^ 2
        + ‖(particlePath (F n) T Z t i).2 - (Ψ t (Z i)).2‖ ^ 2)) ∂(P n)) atTop (𝓝 0)
end PalomarKR03.LaneF
end
end
section
set_option autoImplicit false
public section
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal
namespace PalomarKR03.LaneF
/-- Law of the `N` labelled particles: the array with labels permuted uniformly (l.3746). -/
@[expose] noncomputable def arrayLaw {d q n : ℕ} (hq : 2 * q ≤ d) {side : Fin n → Fin q → ℕ}
    (N : ℕ) (Ξ : Measure (DataSp d q n side)) : Measure (Config d N) :=
  (Fintype.card (Fin N ≃ Σ i, GridIdx (side i)) : ℝ≥0∞)⁻¹ •
    ∑ e : Fin N ≃ Σ i, GridIdx (side i), Ξ.map (fun ξ => fun a => arrayMap hq ξ (e a))
end PalomarKR03.LaneF
end
end
section
set_option autoImplicit false
public section
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal
namespace PalomarKR03.LaneF
/-- The path `t ↦ Φ t z`, `t ∈ [0,T]`, of a flow that is jointly continuous on `[0,T] × 𝔻`
(reads `Φ` only at times in `[0,T]`). -/
@[expose] def charPathOf {d : ℕ} {T : ℝ} {Φ : ℝ → Phase d → Phase d}
    (h : ContinuousOn (Function.uncurry Φ) (Icc 0 T ×ˢ univ)) (z : Phase d) :
    C(Icc (0 : ℝ) T, Phase d) :=
  ⟨fun t => Φ t.1 z,
    h.comp_continuous (continuous_subtype_val.prodMk continuous_const)
      (fun t => ⟨t.2, mem_univ _⟩)⟩
end PalomarKR03.LaneF
end
end
section
set_option autoImplicit false
public section
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal
namespace PalomarKR03.LaneF
/-- The measure with density `Q` on `𝔻^N`. -/
@[expose] noncomputable def configMeas {d N : ℕ} (Q : Config d N → ℝ) : Measure (Config d N) :=
  volume.withDensity fun Z => ENNReal.ofReal (Q Z)
end PalomarKR03.LaneF
end
end
section
set_option autoImplicit false
public section
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal
namespace PalomarKR03.LaneF
/-- eq:orbits (l.369-372): `e = (s + 1 - (d+q)/2)_+`. -/
@[expose] noncomputable def orbitExcess (d q : ℕ) (s : ℝ) : ℝ :=
  max (s + 1 - ((d : ℝ) + (q : ℝ)) / 2) 0
end PalomarKR03.LaneF
end
end
section
set_option autoImplicit false
@[expose] public section
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal
namespace PalomarKR03
/-- Pair field `𝐙 ↦ (v_i, c ∑_{j ≠ i} K(x_i - x_j))_i`. -/
noncomputable def pairField {d N : ℕ} (c : ℝ) (K : Pos d → Pos d) (Z : Config d N) : Config d N :=
  fun i => ((Z i).2, c • ∑ j ∈ Finset.univ.filter (· ≠ i), K ((Z i).1 - (Z j).1))
end PalomarKR03
end
end
section
set_option autoImplicit false
@[expose] public section
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal
namespace PalomarKR03
/-- eq:ode (l.92-95) with coupling `κ` (l.5773; `κ = 1` is eq:ode): normalization `κ/N`,
Riesz force `K_s`. -/
noncomputable def odeField {d N : ℕ} (s : ℝ) (κ : ℝ) : Config d N → Config d N :=
  pairField (κ / N) (rieszForce s)
end PalomarKR03
end
end
section
set_option autoImplicit false
public section
namespace PalomarKR03
open MeasureTheory Set
open scoped ENNReal NNReal
/-- `T_max` (L361-363). Mandatory spec: `rieszTMax_spec`. -/
@[expose] noncomputable def rieszTMax {d : ℕ} (s : ℝ) (f₀ : Phase d → ℝ) : ℝ≥0∞ :=
  ⨆ (T : ℝ≥0) (_ : ∃ Φ, IsRieszCharSol s f₀ T Φ), (T : ℝ≥0∞)
private theorem tmax_eq {d : ℕ} (s : ℝ) (f₀ : Phase d → ℝ) :
    rieszTMax s f₀ = KineticRiesz.rieszTMax s f₀ := by
  simp only [rieszTMax, KineticRiesz.rieszTMax, PalomarKR03.riesz_iff]

end PalomarKR03
end
end
section
set_option autoImplicit false
public section
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal
namespace PalomarKR03.LaneF
/-- Corollary 4.7 (cor:equal, l.5744-5752): along `N = n ⌈n^β⌉^q` with all grids cubes of side
`⌈n^β⌉` (l.5754), th:main and th:class hold under eq:orbits without eq:extra. Both conclusions are
written out (R-C7); clauses guarded by `q = 0` are dropped since `q ≥ 1`. θ is fixed before `μ`, `T`
(l.5756-5757: chosen from the exponents only). -/
theorem cor_equal (d q : ℕ) (s : ℝ) (hd : 2 ≤ d) (hs0 : 0 ≤ s) (hs : s < (d : ℝ) - 1)
    (hq : 2 * q ≤ d) (hp : 2 ≤ d - q) (hq1 : 1 ≤ q) (β : ℝ) (hβ : 2 / (((d - q : ℕ) : ℝ) - 1) < β)
    (hβs : β * max (s - q) 0 < 1) (horb : orbitExcess d q s < 1 / 4) :
    (∀ f₀ : Phase d → ℝ, IsRotationAdmissible s q hq f₀ →
      ∃ Q : (n : ℕ) → Config d (n * ⌈(n : ℝ) ^ β⌉₊ ^ q) → ℝ,
        (∀ n, Measurable (Q n) ∧ (∀ Z, 0 ≤ Q n Z) ∧ IsProbabilityMeasure (configMeas (Q n)) ∧
          IsSymmetric (configMeas (Q n))) ∧
        InitAlong (fun n => n * ⌈(n : ℝ) ^ β⌉₊ ^ q) f₀ (fun n => configMeas (Q n)) ∧
        (VlasovEnergyFinite s f₀ →
          EnergyAlong (fun n => n * ⌈(n : ℝ) ^ β⌉₊ ^ q) s f₀ (fun n => configMeas (Q n))) ∧
        (∀ T : ℝ, 0 < T → ENNReal.ofReal T < rieszTMax s f₀ →
          ∃ Φ : ℝ → Phase d → Phase d, ∃ hΦ : IsRieszCharSol s f₀ T Φ,
            (∀ Φ' : ℝ → Phase d → Phase d, IsRieszCharSol s f₀ T Φ' →
              ∀ t ∈ Icc (0 : ℝ) T, Φ' t = Φ t) ∧
            (∀ n : ℕ, AEMeasurable (particlePathC (odeField s 1) T) (configMeas (Q n))) ∧
            EqPaths (fun n => n * ⌈(n : ℝ) ^ β⌉₊ ^ q) (fun _ => odeField s 1) T
              (fun n => configMeas (Q n)) (densMeas f₀) (charPathOf hΦ.flow_continuous) ∧
            FixedLabelsLaw (fun n => n * ⌈(n : ℝ) ^ β⌉₊ ^ q) (fun _ => odeField s 1) T
              (fun n => configMeas (Q n)) (densMeas f₀) (charPathOf hΦ.flow_continuous) ∧
            Tracking (fun n => n * ⌈(n : ℝ) ^ β⌉₊ ^ q) (fun _ => odeField s 1) T
              (fun n => configMeas (Q n)) (fun t => Φ t)) ∧
        (∀ n, LowerSemicontinuous (Q n)) ∧
        (Continuous f₀ → ∀ n, Continuous (Q n)) ∧
        (LocallyLipschitz f₀ → ∀ n, LocallyLipschitz (Q n)) ∧
        (∀ k : ℕ, ContDiff ℝ k f₀ → ∀ n, ContDiff ℝ k (Q n)) ∧
        (∀ (k : ℕ) (η : ℝ≥0), 0 < η → η ≤ 1 → LocHolderCk k η f₀ → ∀ n, LocHolderCk k η (Q n)) ∧
        (ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f₀ → ∀ n, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (Q n)) ∧
        (HasCompactSupport f₀ → ∀ n, HasCompactSupport (Q n))) ∧
    (∃ θ : ℝ, 0 < θ ∧ θ < 1 ∧
      ∀ μ : Phase d → ℝ, BumpForm q hq μ →
      ∀ T : ℝ, ENNReal.ofReal T < rieszTMax s μ →
        ∃ Φ : ℝ → Phase d → Phase d, ∃ hΦ : IsRieszCharSol s μ T Φ,
          (∀ Φ' : ℝ → Phase d → Phase d, IsRieszCharSol s μ T Φ' → ∀ t ∈ Icc (0 : ℝ) T, Φ' t = Φ t) ∧
          ∃ δ : ℝ, 0 < δ ∧
            (∀ Ξ, AdmData hq θ (fun n => n) (fun n _ _ => ⌈(n : ℝ) ^ β⌉₊) Ξ →
              LikeCond μ δ (fun n => n) (fun n _ _ => ⌈(n : ℝ) ^ β⌉₊) Ξ →
              (∀ n : ℕ, AEMeasurable (particlePathC (odeField s 1) T)
                (arrayLaw hq (n * ⌈(n : ℝ) ^ β⌉₊ ^ q) (Ξ n))) ∧
              EqPaths (fun n => n * ⌈(n : ℝ) ^ β⌉₊ ^ q) (fun _ => odeField s 1) T
                (fun n => arrayLaw hq (n * ⌈(n : ℝ) ^ β⌉₊ ^ q) (Ξ n))
                (densMeas μ) (charPathOf hΦ.flow_continuous)) ∧
            (∀ Ξ, AdmData hq θ (fun n => n) (fun n _ _ => ⌈(n : ℝ) ^ β⌉₊) Ξ →
              Tendsto (fun n => InformationTheory.klDiv ((Ξ n).map Prod.fst)
                  (Measure.pi fun _ : Fin n => densMeas μ) / ENNReal.ofReal (Real.log n))
                atTop (𝓝 0) →
              (∀ n : ℕ, AEMeasurable (particlePathC (odeField s 1) T)
                (arrayLaw hq (n * ⌈(n : ℝ) ^ β⌉₊ ^ q) (Ξ n))) ∧
              EqPaths (fun n => n * ⌈(n : ℝ) ^ β⌉₊ ^ q) (fun _ => odeField s 1) T
                (fun n => arrayLaw hq (n * ⌈(n : ℝ) ^ β⌉₊ ^ q) (Ξ n))
                (densMeas μ) (charPathOf hΦ.flow_continuous))) :=
  by
    first | exact KineticRiesz.LaneF.cor_equal | (apply KineticRiesz.LaneF.cor_equal <;> assumption) | (simp only [PalomarKR03.riesz_iff, PalomarKR03.tmax_eq] at *; apply KineticRiesz.LaneF.cor_equal <;> assumption)
end PalomarKR03.LaneF
end
end
section
set_option autoImplicit false
public section
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal
namespace PalomarKR03.LaneF
/-- Proposition 4.6 (pr:continuum, l.5265-5282). The approximants `(g_j, a_j)` are chosen before `T`
(l.5268-5272). R-6b for the flows of `f₀` and of `μ_j`; R-F7 for "smooth with compact support on
[0,T]"; `‖μ_{j,t} - f_t‖₁` is `etvDist` (unhalved). -/
theorem pr_continuum (d q : ℕ) (s : ℝ) (hd : 2 ≤ d) (hs0 : 0 ≤ s) (hs : s < (d : ℝ) - 1)
    (hq : 2 * q ≤ d) (hp : 2 ≤ d - q) (f₀ : Phase d → ℝ) (hf₀ : IsRotationAdmissible s q hq f₀) :
    0 < rieszTMax s f₀ ∧
    (∀ T : ℝ, 0 ≤ T → ENNReal.ofReal T < rieszTMax s f₀ →
      ∃ Φ : ℝ → Phase d → Phase d, IsRieszCharSol s f₀ T Φ ∧
        ∀ Φ' : ℝ → Phase d → Phase d, IsRieszCharSol s f₀ T Φ' → ∀ t ∈ Icc (0 : ℝ) T, Φ' t = Φ t) ∧
    (s ≤ min ((d : ℝ) - 2) (max 2 (3 * ((d : ℝ) - 1) / ((d : ℝ) + 2))) → rieszTMax s f₀ = ⊤) ∧
    (orbitExcess d q s < 1 / 4 →
      ∃ (g : ℕ → Phase d → ℝ) (a : ℕ → ℝ),
        (∀ j, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (g j) ∧ HasCompactSupport (g j) ∧
          (∀ α z, g j (phaseRotation q hq α z) = g j z) ∧ (∀ z, 0 ≤ g j z) ∧
          (∀ᵐ z, g j z ≤ f₀ z) ∧ 0 < a j ∧ ∫⁻ z, ENNReal.ofReal (g j z) = ENNReal.ofReal (a j) ∧
          BumpForm q hq (fun z => g j z / a j)) ∧
        Tendsto a atTop (𝓝 1) ∧
        ∀ T : ℝ, ENNReal.ofReal T < rieszTMax s f₀ →
          ∃ Φ : ℝ → Phase d → Phase d, ∃ hΦ : IsRieszCharSol s f₀ T Φ,
            (∀ Φ' : ℝ → Phase d → Phase d, IsRieszCharSol s f₀ T Φ' →
              ∀ t ∈ Icc (0 : ℝ) T, Φ' t = Φ t) ∧
            ∃ (Φj : ℕ → ℝ → Phase d → Phase d)
              (hcj : ∀ j, ContinuousOn (Function.uncurry (Φj j)) (Icc 0 T ×ˢ univ)),
              (∀ᶠ j in atTop, IsRieszCharSol s (fun z => g j z / a j) T (Φj j) ∧
                (∀ Φ' : ℝ → Phase d → Phase d, IsRieszCharSol s (fun z => g j z / a j) T Φ' →
                  ∀ t ∈ Icc (0 : ℝ) T, Φ' t = Φj j t) ∧
                ∃ (F : ℝ → Phase d → ℝ) (K : Set (Phase d)), IsCompact K ∧
                  ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (Function.uncurry F) (Icc 0 T ×ˢ univ) ∧
                  ∀ t ∈ Icc (0 : ℝ) T, (∀ z, z ∉ K → F t z = 0) ∧
                    pushDensity (fun z => g j z / a j) (Φj j) t = densMeas (F t)) ∧
              (∀ φ : BoundedContinuousFunction C(Icc (0 : ℝ) T, Phase d) ℝ,
                Tendsto (fun j => ∫ z, φ (charPathOf (hcj j) z) ∂(densMeas (fun z => g j z / a j)))
                  atTop (𝓝 (∫ z, φ (charPathOf hΦ.flow_continuous z) ∂(densMeas f₀)))) ∧
              ∀ ε : ℝ≥0∞, 0 < ε → ∀ᶠ j in atTop, ∀ t : Icc (0 : ℝ) T,
                etvDist (pushDensity (fun z => g j z / a j) (Φj j) t) (pushDensity f₀ Φ t) ≤ ε) :=
  by
    first | exact KineticRiesz.LaneF.pr_continuum | (apply KineticRiesz.LaneF.pr_continuum <;> assumption) | (simp only [PalomarKR03.riesz_iff, PalomarKR03.tmax_eq] at *; apply KineticRiesz.LaneF.pr_continuum <;> assumption)
end PalomarKR03.LaneF
end
end
