module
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
namespace PalomarKR07
open MeasureTheory
/-- Position space `ℝ^d` (R-1). -/
abbrev Pos (d : ℕ) := EuclideanSpace ℝ (Fin d)
end PalomarKR07
end
end
section
set_option autoImplicit false
public section
namespace PalomarKR07
open MeasureTheory
/-- Phase space `𝔻 = ℝ^d × ℝ^d`, `z = (x, v)` (L119). Product (max) norm, R-2 / W-2. -/
abbrev Phase (d : ℕ) := Pos d × Pos d
end PalomarKR07
end
end
section
set_option autoImplicit false
@[expose] public section
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal
namespace PalomarKR07
/-- Configurations `𝐙 = (Z_1, …, Z_N) ∈ 𝔻^N` (𝔻 at l.119). -/
abbrev Config (d N : ℕ) := Fin N → Phase d
end PalomarKR07
end
end
section
set_option autoImplicit false
@[expose] public section
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal
namespace PalomarKR07
/-- Distinct positions (`Ω_N`, l.971). -/
def NoCollision {d N : ℕ} (Z : Config d N) : Prop :=
  ∀ i j, i ≠ j → (Z i).1 ≠ (Z j).1
end PalomarKR07
end
end
section
set_option autoImplicit false
public section
namespace PalomarKR07
open MeasureTheory
/-- `eq:potential` (L87-89): `g_s(x) = |x|^{-s}/s` (`s > 0`), `-log |x|` (`s = 0`).
Consumers carry `0 ≤ s` (R-7). The value at `x = 0` is Mathlib's (`0`), watch W-1 (R-3). -/
@[expose] noncomputable def rieszPotential {d : ℕ} (s : ℝ) (x : Pos d) : ℝ :=
  if s = 0 then -Real.log ‖x‖ else ‖x‖ ^ (-s) / s
end PalomarKR07
end
end
section
set_option autoImplicit false
@[expose] public section
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal
namespace PalomarKR07
/-- `ρ_f(x) = ∫ f(x,v) dv` as a lower integral. -/
noncomputable def spatialDensityL {d : ℕ} (f : Phase d → ℝ) (x : Pos d) : ℝ≥0∞ :=
  ∫⁻ v, ENNReal.ofReal (f (x, v))
end PalomarKR07
end
end
section
set_option autoImplicit false
@[expose] public section
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal
namespace PalomarKR07
/-- `∬ g_s(x-y)₋ ρ(x) ρ(y)`. -/
noncomputable def interactionNeg {d : ℕ} (s : ℝ) (f : Phase d → ℝ) : ℝ≥0∞ :=
  ∫⁻ p : Pos d × Pos d, ENNReal.ofReal (-rieszPotential s (p.1 - p.2)) *
    spatialDensityL f p.1 * spatialDensityL f p.2
end PalomarKR07
end
end
section
set_option autoImplicit false
@[expose] public section
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal
namespace PalomarKR07
/-- `∬ g_s(x-y)₊ ρ(x) ρ(y)`. -/
noncomputable def interactionPos {d : ℕ} (s : ℝ) (f : Phase d → ℝ) : ℝ≥0∞ :=
  ∫⁻ p : Pos d × Pos d, ENNReal.ofReal (rieszPotential s (p.1 - p.2)) *
    spatialDensityL f p.1 * spatialDensityL f p.2
end PalomarKR07
end
end
section
set_option autoImplicit false
@[expose] public section
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal
namespace PalomarKR07
/-- `∫ |v|² f`. -/
noncomputable def kineticPart {d : ℕ} (f : Phase d → ℝ) : ℝ≥0∞ :=
  ∫⁻ z, ENNReal.ofReal (‖z.2‖ ^ 2 * f z)
end PalomarKR07
end
end
section
set_option autoImplicit false
@[expose] public section
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal
namespace PalomarKR07
/-- "`H(f)` is finite" (l.389, l.411): all three parts are finite. -/
def VlasovEnergyFinite {d : ℕ} (s : ℝ) (f : Phase d → ℝ) : Prop :=
  kineticPart f < ⊤ ∧ interactionPos s f < ⊤ ∧ interactionNeg s f < ⊤
end PalomarKR07
end
end
section
set_option autoImplicit false
@[expose] public section
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal
namespace PalomarKR07
/-- `H_N(𝐙)` (l.103). -/
noncomputable def particleEnergy {d N : ℕ} (s : ℝ) (Z : Config d N) : ℝ :=
  (2 * (N : ℝ))⁻¹ * ∑ i, ‖(Z i).2‖ ^ 2 +
    ((N : ℝ) ^ 2)⁻¹ * ∑ p ∈ (Finset.univ : Finset (Fin N × Fin N)).filter (fun p => p.1 < p.2),
      rieszPotential s ((Z p.1).1 - (Z p.2).1)
end PalomarKR07
end
end
section
set_option autoImplicit false
@[expose] public section
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal
namespace PalomarKR07
/-- `H(f)` (l.105). Meaningful only under `VlasovEnergyFinite`, which every predicate using it
carries (ruling R-4). -/
noncomputable def vlasovEnergy {d : ℕ} (s : ℝ) (f : Phase d → ℝ) : ℝ :=
  ((kineticPart f).toReal + ((interactionPos s f).toReal - (interactionNeg s f).toReal)) / 2
end PalomarKR07
end
end
section
set_option autoImplicit false
@[expose] public section
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal
namespace PalomarKR07
/-- eq:energy (l.130): `𝔼_{Q_N}|H_N - H(f₀)| → 0`, with `H(f₀)` finite and laws not charging the
collision set (watch W-1; for `s > 0` and `s = 0` the source energy is `+∞` there). -/
def EnergyCond {d : ℕ} (s : ℝ) (f₀ : Phase d → ℝ) (Q : (N : ℕ) → Measure (Config d N)) : Prop :=
  VlasovEnergyFinite s f₀ ∧ (∀ N, Q N {Z | ¬ NoCollision Z} = 0) ∧
    Tendsto (fun N => ∫⁻ Z, ENNReal.ofReal |particleEnergy s Z - vlasovEnergy s f₀| ∂(Q N))
      atTop (𝓝 0)
end PalomarKR07
end
end
section
set_option autoImplicit false
@[expose] public section
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal
namespace PalomarKR07
/-- Law of the first `k` of `k + n` particles (`Q_{N,k}` with `N = k + n`). -/
noncomputable def marg {d : ℕ} (k n : ℕ) (μ : Measure (Config d (k + n))) :
    Measure (Config d k) :=
  μ.map fun Z i => Z (Fin.castAdd n i)
end PalomarKR07
end
end
section
set_option autoImplicit false
@[expose] public section
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal
namespace PalomarKR07
/-- The measure with density `f` (identification of l.119). -/
noncomputable def densMeas {d : ℕ} (f : Phase d → ℝ) : Measure (Phase d) :=
  volume.withDensity fun z => ENNReal.ofReal (f z)
end PalomarKR07
end
end
section
set_option autoImplicit false
@[expose] public section
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal
namespace PalomarKR07
/-- `f^{⊗N}` as a measure on `𝔻^N` (`P_t = f_t^{⊗N}`, l.166). -/
noncomputable def prodLaw {d : ℕ} (f : Phase d → ℝ) (N : ℕ) : Measure (Config d N) :=
  Measure.pi fun _ : Fin N => densMeas f
end PalomarKR07
end
end
section
set_option autoImplicit false
@[expose] public section
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal
namespace PalomarKR07
/-- eq:init (l.126-129). -/
def InitCond {d : ℕ} (f₀ : Phase d → ℝ) (Q : (N : ℕ) → Measure (Config d N)) : Prop :=
  (∀ n, marg 1 n (Q (1 + n)) = prodLaw f₀ 1) ∧
    ∀ k, 1 ≤ k → Tendsto (fun n => InformationTheory.klDiv (marg k n (Q (k + n))) (prodLaw f₀ k))
      atTop (𝓝 0)
end PalomarKR07
end
end
section
set_option autoImplicit false
public section
namespace PalomarKR07
open MeasureTheory Set
open scoped ENNReal NNReal
/-- Pushforward of `f₀ dz` by `Φ t` (L357-358). -/
@[expose] noncomputable def pushDensity {d : ℕ} (f₀ : Phase d → ℝ) (Φ : ℝ → Phase d → Phase d)
    (t : ℝ) : Measure (Phase d) :=
  (volume.withDensity (fun z => ENNReal.ofReal (f₀ z))).map (Φ t)
end PalomarKR07
end
end
section
set_option autoImplicit false
public section
namespace PalomarKR07
open MeasureTheory
/-- `eq:potential` (L88-89): `K_s(x) = x / |x|^{s+2}`. Value at `0` is `0`, watch W-1. -/
@[expose] noncomputable def rieszForce {d : ℕ} (s : ℝ) (x : Pos d) : Pos d :=
  (‖x‖ ^ (s + 2))⁻¹ • x
end PalomarKR07
end
end
section
set_option autoImplicit false
public section
namespace PalomarKR07
open MeasureTheory Set
open scoped ENNReal NNReal
/-- Riesz field `(K_s * μ)(x)` of a spatial measure (eq:vp, `s < d - 1`, L101). -/
@[expose] noncomputable def rieszField {d : ℕ} (s : ℝ) (μ : Measure (Pos d)) (x : Pos d) : Pos d :=
  ∫ y, rieszForce s (x - y) ∂μ
end PalomarKR07
end
end
section
set_option autoImplicit false
public section
namespace PalomarKR07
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
end PalomarKR07
end
end
section
set_option autoImplicit false
@[expose] public section
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal
namespace PalomarKR07
/-- Symmetric law. -/
def IsSymmetric {d N : ℕ} (μ : Measure (Config d N)) : Prop :=
  ∀ σ : Equiv.Perm (Fin N), μ.map (fun Z => Z ∘ σ) = μ
end PalomarKR07
end
end
section
set_option autoImplicit false
public section
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal
namespace PalomarKR07.LaneF
/-- eq:bump (l.3737-3741): `μ = c 1_{h>0} e^{-1/h}`, `h` smooth invariant, `{h>0}` nonempty with
compact closure inside `⋂_j {ℓ_j ≠ 0}` (only compact closure for `q = 0`), unit mass. -/
@[expose] def angMom {d : ℕ} (q : ℕ) (hq : 2 * q ≤ d) (j : Fin q) (z : Phase d) : ℝ :=
  z.1.ofLp ⟨2 * j.val, Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left j.isLt (Nat.zero_lt_succ 1)) hq⟩ * z.2.ofLp ⟨2 * j.val + 1, Nat.lt_of_lt_of_le (Nat.lt_succ_self (2*j.val+1)) (Eq.mp (congrArg (fun x => x ≤ d) (Nat.mul_succ 2 j.val)) (Nat.le_trans (Nat.mul_le_mul_left 2 (Nat.succ_le_of_lt j.isLt)) hq))⟩
    - z.1.ofLp ⟨2 * j.val + 1, Nat.lt_of_lt_of_le (Nat.lt_succ_self (2*j.val+1)) (Eq.mp (congrArg (fun x => x ≤ d) (Nat.mul_succ 2 j.val)) (Nat.le_trans (Nat.mul_le_mul_left 2 (Nat.succ_le_of_lt j.isLt)) hq))⟩ * z.2.ofLp ⟨2 * j.val, Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left j.isLt (Nat.zero_lt_succ 1)) hq⟩
end PalomarKR07.LaneF
end
end
section
set_option autoImplicit false
public section
namespace PalomarKR07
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
          Real.sin (α ⟨i.val / 2, h⟩) * x.ofLp ⟨i.val + 1, Eq.mp (congrArg (fun x => x+1<d) ((Nat.zero_add _).symm.trans ((congrArg (fun n => n+2*(i.val/2)) he.symm).trans (Nat.mod_add_div i.val 2)))) (Nat.lt_of_lt_of_le (Nat.lt_succ_self (2*(i.val/2)+1)) (Eq.mp (congrArg (fun x => x ≤ d) (Nat.mul_succ 2 (i.val/2))) (Nat.le_trans (Nat.mul_le_mul_left 2 (Nat.succ_le_of_lt h)) hq)))⟩
      else
        Real.sin (α ⟨i.val / 2, h⟩) * x.ofLp ⟨i.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le i.val 1) i.isLt⟩ +
          Real.cos (α ⟨i.val / 2, h⟩) * x.ofLp i
    else x.ofLp i)
end PalomarKR07
end
end
section
set_option autoImplicit false
public section
namespace PalomarKR07
open MeasureTheory Set
open scoped ENNReal NNReal
/-- `O_α` acting simultaneously on `x` and `v` (L338-340). -/
@[expose] noncomputable def phaseRotation {d : ℕ} (q : ℕ) (hq : 2 * q ≤ d) (α : Fin q → ℝ)
    (z : Phase d) : Phase d :=
  (planeRotation q hq α z.1, planeRotation q hq α z.2)
end PalomarKR07
end
end
section
set_option autoImplicit false
public section
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal
namespace PalomarKR07.LaneF
/-- eq:bump (l.3737-3741). -/
@[expose] def BumpForm {d : ℕ} (q : ℕ) (hq : 2 * q ≤ d) (μ : Phase d → ℝ) : Prop :=
  ∃ (c : ℝ) (h : Phase d → ℝ), ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) h ∧
    (∀ α z, h (phaseRotation q hq α z) = h z) ∧
    (∀ z, μ z = if 0 < h z then c * Real.exp (-1 / h z) else 0) ∧
    {z | 0 < h z}.Nonempty ∧ IsCompact (closure {z | 0 < h z}) ∧
    closure {z | 0 < h z} ⊆ {z | ∀ j, angMom q hq j z ≠ 0} ∧
    ∫⁻ z, ENNReal.ofReal (μ z) = 1
end PalomarKR07.LaneF
end
end
section
set_option autoImplicit false
public section
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal
namespace PalomarKR07.LaneF
/-- Index set of a rectangular grid with side vector `side`. -/
abbrev GridIdx {q : ℕ} (side : Fin q → ℕ) := (ℓ : Fin q) → Fin (side ℓ)
end PalomarKR07.LaneF
end
end
section
set_option autoImplicit false
public section
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal
namespace PalomarKR07.LaneF
/-- Data of eq:data: representatives and position/velocity deformations. -/
abbrev DataSp (d q n : ℕ) (side : Fin n → Fin q → ℕ) :=
  (Fin n → Phase d) × ((i : Fin n) → GridIdx (side i) → Pos d) ×
    ((i : Fin n) → GridIdx (side i) → Pos d)
end PalomarKR07.LaneF
end
end
section
set_option autoImplicit false
@[expose] public section
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal
namespace PalomarKR07
/-- `z` is a classical collision-free solution of `ż = F(z)` on `[0,T]` with `z 0 = Z₀`. -/
def IsCFSolution {d N : ℕ} (F : Config d N → Config d N) (T : ℝ) (Z₀ : Config d N)
    (z : ℝ → Config d N) : Prop :=
  z 0 = Z₀ ∧ (∀ t ∈ Icc (0 : ℝ) T, NoCollision (z t)) ∧
    ∀ t ∈ Icc (0 : ℝ) T, HasDerivWithinAt z (F (z t)) (Icc 0 T) t
end PalomarKR07
end
end
section
set_option autoImplicit false
@[expose] public section
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal
namespace PalomarKR07
/-- Existence together with uniqueness on `[0,T]` (the guard of `particlePath`).
For fields locally Lipschitz on `Ω_N` it is equivalent to `SurvivesOn`
(admission obligation `survivesUniquelyOn_iff_survivesOn`). -/
def SurvivesUniquelyOn {d N : ℕ} (F : Config d N → Config d N) (T : ℝ) (Z₀ : Config d N) : Prop :=
  ∃ z, IsCFSolution F T Z₀ z ∧ ∀ z', IsCFSolution F T Z₀ z' → EqOn z z' (Icc 0 T)
end PalomarKR07
end
end
section
set_option autoImplicit false
@[expose] public section
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal
namespace PalomarKR07
/-- The particle path on `[0,T]`: the unique collision-free solution, and the whole path equal to
zero otherwise (l.268, ruling R-B1). -/
noncomputable def particlePath {d N : ℕ} (F : Config d N → Config d N) (T : ℝ)
    (Z₀ : Config d N) : Icc (0 : ℝ) T → Config d N :=
  open Classical in
  if h : SurvivesUniquelyOn F T Z₀ then fun t => Classical.choose h t else fun _ => 0
end PalomarKR07
end
end
section
set_option autoImplicit false
@[expose] public section
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal
namespace PalomarKR07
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
end PalomarKR07
end
end
section
set_option autoImplicit false
@[expose] public section
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal
namespace PalomarKR07
/-- The particle path as an element of `C([0,T], 𝔻^N)` (path space of eq:paths, l.270). -/
noncomputable def particlePathC {d N : ℕ} (F : Config d N → Config d N) (T : ℝ)
    (Z₀ : Config d N) : C(Icc (0 : ℝ) T, Config d N) :=
  ⟨particlePath F T Z₀, continuous_particlePath F T Z₀⟩
end PalomarKR07
end
end
section
set_option autoImplicit false
public section
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal
namespace PalomarKR07.LaneF
/-- Path of particle `i` under the shared particle path map (R-5, zero path on breakdown). -/
@[expose] noncomputable def pathOf {d N : ℕ} (F : Config d N → Config d N) (T : ℝ)
    (Z : Config d N) (i : Fin N) : C(Icc (0 : ℝ) T, Phase d) :=
  (⟨fun c : Config d N => c i, continuous_apply i⟩ : C(Config d N, Phase d)).comp
    (particlePathC F T Z)
end PalomarKR07.LaneF
end
end
section
set_option autoImplicit false
public section
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal
namespace PalomarKR07.LaneF
/-- eq:paths (l.269-273) along particle numbers `Nf n`: empirical path measure converges weakly in
probability to the law `γ_# μ₀` of the characteristic paths. -/
@[expose] def EqPaths {d : ℕ} (Nf : ℕ → ℕ) (F : (n : ℕ) → Config d (Nf n) → Config d (Nf n))
    (T : ℝ) (P : (n : ℕ) → Measure (Config d (Nf n))) (μ₀ : Measure (Phase d))
    (γ : Phase d → C(Icc (0 : ℝ) T, Phase d)) : Prop :=
  ∀ φ : BoundedContinuousFunction C(Icc (0 : ℝ) T, Phase d) ℝ, ∀ ε : ℝ, 0 < ε →
    Tendsto (fun n => P n {Z | ε < |(Nf n : ℝ)⁻¹ * ∑ i, φ (pathOf (F n) T Z i) - ∫ z, φ (γ z) ∂μ₀|})
      atTop (𝓝 0)
end PalomarKR07.LaneF
end
end
section
set_option autoImplicit false
public section
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal
namespace PalomarKR07.LaneF
/-- eq:extra (l.374-376), with `p` the effective dimension. -/
@[expose] def ExtraCond (p : ℕ) (e : ℝ) : Prop :=
  (1 + e) / (p : ℝ) < (1 - 2 * e / ((p : ℝ) - 2)) / ((p : ℝ) - 2 + 2 * e)
end PalomarKR07.LaneF
end
end
section
set_option autoImplicit false
public section
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal
namespace PalomarKR07.LaneF
/-- Grid clause of lem:powers (l.3819-3824): eventually in `N`, `n N` rectangular product grids with
positive integer side lengths and total cardinality `N`; `m N ∼ (n N)^β`; all but `O(n^η)` grids are
cubes of side `m`; among the exceptions `O(1)` special grids have sides `m + O(√m)`, the others
`m + O(n^λ)`. The grid with side vector `side N i` is `∏_ℓ {2πk/side : 0 ≤ k < side}` (`gridAngle`). -/
@[expose] def IsGridFamily (q : ℕ) (β η lam : ℝ) (n m : ℕ → ℕ)
    (side : (N : ℕ) → Fin (n N) → Fin q → ℕ) : Prop :=
  Asymptotics.IsEquivalent atTop (fun N => (m N : ℝ)) (fun N => (n N : ℝ) ^ β) ∧
  ∃ C : ℝ, ∀ᶠ N in atTop,
    (∀ i ℓ, 0 < side N i ℓ) ∧ (∑ i, ∏ ℓ, side N i ℓ) = N ∧
    ∃ spec exc : Finset (Fin (n N)), spec ⊆ exc ∧
      (exc.card : ℝ) ≤ C * (n N : ℝ) ^ η ∧ (spec.card : ℝ) ≤ C ∧
      (∀ i, i ∉ exc → ∀ ℓ, side N i ℓ = m N) ∧
      (∀ i ∈ spec, ∀ ℓ, |(side N i ℓ : ℝ) - (m N : ℝ)| ≤ C * Real.sqrt (m N : ℝ)) ∧
      (∀ i ∈ exc \ spec, ∀ ℓ, |(side N i ℓ : ℝ) - (m N : ℝ)| ≤ C * (n N : ℝ) ^ lam)
end PalomarKR07.LaneF
end
end
section
set_option autoImplicit false
public section
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal
namespace PalomarKR07.LaneF
/-- Shortest coordinate representative of a frequency (l.3752-3753). -/
@[expose] def shortRep {m : ℕ} (k : Fin m) : ℤ := if 2 * k.val ≤ m then k.val else k.val - m
end PalomarKR07.LaneF
end
end
section
set_option autoImplicit false
public section
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal
namespace PalomarKR07.LaneF
/-- `|k|₁` of the shortest representative. -/
@[expose] def freqL1 {q : ℕ} {side : Fin q → ℕ} (k : GridIdx side) : ℕ :=
  ∑ ℓ, (shortRep (k ℓ)).natAbs
end PalomarKR07.LaneF
end
end
section
set_option autoImplicit false
public section
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal
namespace PalomarKR07.LaneF
/-- Equally spaced angles starting at zero (l.3821). -/
@[expose] noncomputable def gridAngle {q : ℕ} {side : Fin q → ℕ} (α : GridIdx side) : Fin q → ℝ :=
  fun ℓ => 2 * Real.pi * (α ℓ : ℝ) / (side ℓ : ℝ)
end PalomarKR07.LaneF
end
end
section
set_option autoImplicit false
public section
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal
namespace PalomarKR07.LaneF
/-- Fourier coefficient for the normalized counting measure on a grid. -/
@[expose] noncomputable def gridDFT {d q : ℕ} {side : Fin q → ℕ} (y : GridIdx side → Pos d)
    (k : GridIdx side) : EuclideanSpace ℂ (Fin d) :=
  WithLp.toLp 2 (fun c => (1 / (Fintype.card (GridIdx side) : ℂ)) *
    ∑ α, ((y α).ofLp c : ℂ) *
      Complex.exp (-Complex.I * ∑ ℓ, ((shortRep (k ℓ) : ℝ) * gridAngle α ℓ : ℝ)))
end PalomarKR07.LaneF
end
end
section
set_option autoImplicit false
public section
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal
namespace PalomarKR07.LaneF
/-- eq:noise (l.3748-3752) for one realization, with `n` grids. -/
@[expose] def NoiseOK {d q n : ℕ} {side : Fin n → Fin q → ℕ} (θ : ℝ)
    (y w : (i : Fin n) → GridIdx (side i) → Pos d) : Prop :=
  ∀ i, ∑ k, Real.exp (freqL1 k) * ((1 + (freqL1 k : ℝ)) * ‖gridDFT (y i) k‖ + ‖gridDFT (w i) k‖)
    ≤ Real.exp (-(n : ℝ) ^ θ)
end PalomarKR07.LaneF
end
end
section
set_option autoImplicit false
public section
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal
namespace PalomarKR07.LaneF
/-- eq:powers (l.3809-3818), exponents for `p = d - q`, `q > 0`. -/
@[expose] def PowersCond (p q : ℕ) (s e β η lam A A' A'' R θ : ℝ) : Prop :=
  0 < β ∧ 0 ≤ η ∧ η < 1 ∧ 0 < lam ∧ lam ≤ β / 2 ∧ A' < A ∧ A'' ≤ A' ∧ 0 < A'' ∧
  0 < R ∧ R < θ ∧ θ < 1 ∧
  β * max (s - (q : ℝ)) 0 < 1 ∧ 2 / ((p : ℝ) - 1) < A ∧ (1 + η) / ((p : ℝ) - 1) < A' ∧
  1 / ((p : ℝ) - 1) < A'' ∧
  A < β ∧ A' < β - lam ∧ A'' < β / 2 ∧ θ < β - A' ∧
  (p = 2 → (1 + A * e) / 2 < R) ∧ (3 ≤ p → (1 + e) / (p : ℝ) < R)
end PalomarKR07.LaneF
end
end
section
set_option autoImplicit false
public section
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal
namespace PalomarKR07.LaneF
/-- The array eq:data, `O_α(Z_i + (y_i(α), w_i(α)))`. -/
@[expose] noncomputable def arrayMap {d q n : ℕ} (hq : 2 * q ≤ d) {side : Fin n → Fin q → ℕ}
    (ξ : DataSp d q n side) (a : Σ i, GridIdx (side i)) : Phase d :=
  phaseRotation q hq (gridAngle a.2) ((ξ.1 a.1).1 + ξ.2.1 a.1 a.2, (ξ.1 a.1).2 + ξ.2.2 a.1 a.2)
end PalomarKR07.LaneF
end
end
section
set_option autoImplicit false
public section
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal
namespace PalomarKR07.LaneF
/-- Law of the `N` labelled particles: the array with labels permuted uniformly (l.3746). -/
@[expose] noncomputable def arrayLaw {d q n : ℕ} (hq : 2 * q ≤ d) {side : Fin n → Fin q → ℕ}
    (N : ℕ) (Ξ : Measure (DataSp d q n side)) : Measure (Config d N) :=
  (Fintype.card (Fin N ≃ Σ i, GridIdx (side i)) : ℝ≥0∞)⁻¹ •
    ∑ e : Fin N ≃ Σ i, GridIdx (side i), Ξ.map (fun ξ => fun a => arrayMap hq ξ (e a))
end PalomarKR07.LaneF
end
end
section
set_option autoImplicit false
public section
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal
namespace PalomarKR07.LaneF
/-- The path `t ↦ Φ t z`, `t ∈ [0,T]`, of a flow that is jointly continuous on `[0,T] × 𝔻`
(reads `Φ` only at times in `[0,T]`). -/
@[expose] def charPathOf {d : ℕ} {T : ℝ} {Φ : ℝ → Phase d → Phase d}
    (h : ContinuousOn (Function.uncurry Φ) (Icc 0 T ×ˢ univ)) (z : Phase d) :
    C(Icc (0 : ℝ) T, Phase d) :=
  ⟨fun t => Φ t.1 z,
    h.comp_continuous (continuous_subtype_val.prodMk continuous_const)
      (fun t => ⟨t.2, mem_univ _⟩)⟩
end PalomarKR07.LaneF
end
end
section
set_option autoImplicit false
public section
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal
namespace PalomarKR07.LaneF
/-- The measure with density `Q` on `𝔻^N`. -/
@[expose] noncomputable def configMeas {d N : ℕ} (Q : Config d N → ℝ) : Measure (Config d N) :=
  volume.withDensity fun Z => ENNReal.ofReal (Q Z)
end PalomarKR07.LaneF
end
end
section
set_option autoImplicit false
public section
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal
namespace PalomarKR07.LaneF
/-- eq:orbits (l.369-372): `e = (s + 1 - (d+q)/2)_+`. -/
@[expose] noncomputable def orbitExcess (d q : ℕ) (s : ℝ) : ℝ :=
  max (s + 1 - ((d : ℝ) + (q : ℝ)) / 2) 0
end PalomarKR07.LaneF
end
end
section
set_option autoImplicit false
@[expose] public section
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal
namespace PalomarKR07
/-- Pair field `𝐙 ↦ (v_i, c ∑_{j ≠ i} K(x_i - x_j))_i`. -/
noncomputable def pairField {d N : ℕ} (c : ℝ) (K : Pos d → Pos d) (Z : Config d N) : Config d N :=
  fun i => ((Z i).2, c • ∑ j ∈ Finset.univ.filter (· ≠ i), K ((Z i).1 - (Z j).1))
end PalomarKR07
end
end
section
set_option autoImplicit false
@[expose] public section
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal
namespace PalomarKR07
/-- eq:ode (l.92-95) with coupling `κ` (l.5773; `κ = 1` is eq:ode): normalization `κ/N`,
Riesz force `K_s`. -/
noncomputable def odeField {d N : ℕ} (s : ℝ) (κ : ℝ) : Config d N → Config d N :=
  pairField (κ / N) (rieszForce s)
end PalomarKR07
end
end
section
set_option autoImplicit false
public section
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal
namespace PalomarKR07.LaneF
/-- Admissible random data of Sec. 4.1/th:class: probability; pairwise distinct positions a.s.
(l.3765); eq:noise with probability → 1 (l.3747-3751); `y = w = 0` when `q = 0` (l.3746). -/
@[expose] def AdmData {d q : ℕ} (hq : 2 * q ≤ d) (θ : ℝ) (nG : ℕ → ℕ)
    (side : (j : ℕ) → Fin (nG j) → Fin q → ℕ) (Ξ : (j : ℕ) → Measure (DataSp d q (nG j) (side j))) :
    Prop :=
  (∀ j, IsProbabilityMeasure (Ξ j)) ∧
  (∀ j, ∀ᵐ ξ ∂(Ξ j), Function.Injective (fun a => (arrayMap hq ξ a).1)) ∧
  Tendsto (fun j => Ξ j {ξ | ¬ NoiseOK θ ξ.2.1 ξ.2.2}) atTop (𝓝 0) ∧
  (q = 0 → ∀ j, ∀ᵐ ξ ∂(Ξ j), ξ.2.1 = 0 ∧ ξ.2.2 = 0)
end PalomarKR07.LaneF
end
end
section
set_option autoImplicit false
public section
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal
namespace PalomarKR07.LaneF
/-- eq:like (l.3767-3771) for the representative laws `R_n = (Ξ j).map Prod.fst`. -/
@[expose] def LikeCond {d q : ℕ} (μ : Phase d → ℝ) (δ : ℝ) (nG : ℕ → ℕ)
    (side : (j : ℕ) → Fin (nG j) → Fin q → ℕ) (Ξ : (j : ℕ) → Measure (DataSp d q (nG j) (side j))) :
    Prop :=
  ∃ R' : (j : ℕ) → Measure (Fin (nG j) → Phase d),
    (∀ j, R' j ≤ (Ξ j).map Prod.fst) ∧
    (∀ j, R' j ≤ ((nG j : ℝ≥0∞) ^ δ) • Measure.pi (fun _ : Fin (nG j) => densMeas μ)) ∧
    Tendsto (fun j => R' j univ) atTop (𝓝 1)
end PalomarKR07.LaneF
end
end
section
set_option autoImplicit false
@[expose] public section
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal
namespace PalomarKR07
/-- `Q_N(t)`: the law at time `t ∈ [0,T]` of the particles started from the law `Q`. -/
noncomputable def lawAt {d N : ℕ} (F : Config d N → Config d N) (T : ℝ)
    (Q : Measure (Config d N)) (t : Icc (0 : ℝ) T) : Measure (Config d N) :=
  Q.map fun Z => particlePath F T Z t
end PalomarKR07
end
end
section
set_option autoImplicit false
@[expose] public section
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal
namespace PalomarKR07
/-- Law of the first `k ≤ N` particles (for `k = k_N` varying with `N`). -/
noncomputable def margLE {d N : ℕ} (k : ℕ) (hk : k ≤ N) (μ : Measure (Config d N)) :
    Measure (Config d k) :=
  μ.map fun Z i => Z (Fin.castLE hk i)
end PalomarKR07
end
end
section
set_option autoImplicit false
public section
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal
namespace PalomarKR07.LaneF
/-- eq:tv (l.3774-3776): for every `k = k_N = o(N / log N)`, uniformly on `[0,T]`. -/
@[expose] def TVGrowing {d : ℕ} (Nf : ℕ → ℕ) (F : (n : ℕ) → Config d (Nf n) → Config d (Nf n))
    (T : ℝ) (P : (n : ℕ) → Measure (Config d (Nf n))) (ft : Icc (0 : ℝ) T → Measure (Phase d)) :
    Prop :=
  ∀ k : ℕ → ℕ, (∀ n, 1 ≤ k n) →
    Tendsto (fun n => (k n : ℝ) * Real.log (Nf n) / (Nf n : ℝ)) atTop (𝓝 0) →
    ∀ ε : ℝ≥0∞, 0 < ε → ∀ᶠ n in atTop, ∀ hk : k n ≤ Nf n, ∀ t : Icc (0 : ℝ) T,
      etvDist (margLE (k n) hk (lawAt (F n) T (P n) t)) (Measure.pi fun _ : Fin (k n) => ft t) ≤ ε
end PalomarKR07.LaneF
end
end
section
set_option autoImplicit false
public section
namespace PalomarKR07
open MeasureTheory Set
open scoped ENNReal NNReal
/-- `T_max` (L361-363). Mandatory spec: `rieszTMax_spec`. -/
@[expose] noncomputable def rieszTMax {d : ℕ} (s : ℝ) (f₀ : Phase d → ℝ) : ℝ≥0∞ :=
  ⨆ (T : ℝ≥0) (_ : ∃ Φ, IsRieszCharSol s f₀ T Φ), (T : ℝ≥0∞)
end PalomarKR07
end
end
