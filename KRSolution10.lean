module
public import KineticRiesz.Frozen.LaneF.LemEst
public import KineticRiesz.Frozen.LaneF.ExistsSmoothStep
public import KineticRiesz.Frozen.LaneF.ExistsDyadicPartition
public import KineticRiesz.Frozen.LemMom.LemMom
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.Analysis.Normed.Lp.PiLp
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Topology.MetricSpace.Holder
public import Mathlib.Topology.Semicontinuity.Defs
public import Mathlib.Topology.Algebra.Support
public import Mathlib.Data.Fintype.Perm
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
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Function.EssSup
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
/-! Statement surface reconstructed from the independently reviewed frozen declarations of the released kinetic Riesz development. Deliberate proof holes occur only at the explicitly compared theorem declarations. Definitions are taken verbatim from the release; Solution imports the unchanged proved declarations. -/
section
set_option autoImplicit false
public section
namespace PalomarKR10
open MeasureTheory
/-- Position space `ℝ^d` (R-1). -/
abbrev Pos (d : ℕ) := EuclideanSpace ℝ (Fin d)
end PalomarKR10
end
end
section
set_option autoImplicit false
public section
namespace PalomarKR10
open MeasureTheory
/-- Phase space `𝔻 = ℝ^d × ℝ^d`, `z = (x, v)` (L119). Product (max) norm, R-2 / W-2. -/
abbrev Phase (d : ℕ) := Pos d × Pos d
end PalomarKR10
end
end
section
set_option autoImplicit false
public section
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal
namespace PalomarKR10.LaneF
/-- eq:bump (l.3737-3741): `μ = c 1_{h>0} e^{-1/h}`, `h` smooth invariant, `{h>0}` nonempty with
compact closure inside `⋂_j {ℓ_j ≠ 0}` (only compact closure for `q = 0`), unit mass. -/
@[expose] def angMom {d : ℕ} (q : ℕ) (hq : 2 * q ≤ d) (j : Fin q) (z : Phase d) : ℝ :=
  z.1.ofLp ⟨2 * j.val, by omega⟩ * z.2.ofLp ⟨2 * j.val + 1, by omega⟩
    - z.1.ofLp ⟨2 * j.val + 1, by omega⟩ * z.2.ofLp ⟨2 * j.val, by omega⟩
end PalomarKR10.LaneF
end
end
section
set_option autoImplicit false
public section
namespace PalomarKR10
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
end PalomarKR10
end
end
section
set_option autoImplicit false
public section
namespace PalomarKR10
open MeasureTheory Set
open scoped ENNReal NNReal
/-- `O_α` acting simultaneously on `x` and `v` (L338-340). -/
@[expose] noncomputable def phaseRotation {d : ℕ} (q : ℕ) (hq : 2 * q ≤ d) (α : Fin q → ℝ)
    (z : Phase d) : Phase d :=
  (planeRotation q hq α z.1, planeRotation q hq α z.2)
end PalomarKR10
end
end
section
set_option autoImplicit false
public section
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal
namespace PalomarKR10.LaneF
/-- eq:bump (l.3737-3741) with its fixed function `h` and constant `c`. `BumpForm` is `∃ c h` of this body. -/
@[expose] def BumpWith {d : ℕ} (q : ℕ) (hq : 2 * q ≤ d) (c : ℝ) (h μ : Phase d → ℝ) : Prop :=
  ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) h ∧
    (∀ α z, h (phaseRotation q hq α z) = h z) ∧
    (∀ z, μ z = if 0 < h z then c * Real.exp (-1 / h z) else 0) ∧
    {z | 0 < h z}.Nonempty ∧ IsCompact (closure {z | 0 < h z}) ∧
    closure {z | 0 < h z} ⊆ {z | ∀ j, angMom q hq j z ≠ 0} ∧
    ∫⁻ z, ENNReal.ofReal (μ z) = 1
end PalomarKR10.LaneF
end
end
section
set_option autoImplicit false
public section
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal
namespace PalomarKR10.LaneF
/-- eq:extra (l.374-376), with `p` the effective dimension. -/
@[expose] def ExtraCond (p : ℕ) (e : ℝ) : Prop :=
  (1 + e) / (p : ℝ) < (1 - 2 * e / ((p : ℝ) - 2)) / ((p : ℝ) - 2 + 2 * e)
end PalomarKR10.LaneF
end
end
section
set_option autoImplicit false
public section
namespace PalomarKR10
open MeasureTheory Set
open scoped ENNReal NNReal
/-- Pushforward of `f₀ dz` by `Φ t` (L357-358). -/
@[expose] noncomputable def pushDensity {d : ℕ} (f₀ : Phase d → ℝ) (Φ : ℝ → Phase d → Phase d)
    (t : ℝ) : Measure (Phase d) :=
  (volume.withDensity (fun z => ENNReal.ofReal (f₀ z))).map (Φ t)
end PalomarKR10
end
end
section
set_option autoImplicit false
public section
namespace PalomarKR10
open MeasureTheory
/-- `eq:potential` (L88-89): `K_s(x) = x / |x|^{s+2}`. Value at `0` is `0`, watch W-1. -/
@[expose] noncomputable def rieszForce {d : ℕ} (s : ℝ) (x : Pos d) : Pos d :=
  (‖x‖ ^ (s + 2))⁻¹ • x
end PalomarKR10
end
end
section
set_option autoImplicit false
public section
namespace PalomarKR10
open MeasureTheory Set
open scoped ENNReal NNReal
/-- Riesz field `(K_s * μ)(x)` of a spatial measure (eq:vp, `s < d - 1`, L101). -/
@[expose] noncomputable def rieszField {d : ℕ} (s : ℝ) (μ : Measure (Pos d)) (x : Pos d) : Pos d :=
  ∫ y, rieszForce s (x - y) ∂μ
end PalomarKR10
end
end
section
set_option autoImplicit false
public section
namespace PalomarKR10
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

end PalomarKR10
end
end
section
set_option autoImplicit false
public section
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal
namespace PalomarKR10.LaneF
/-- `r_j(x)`: Euclidean norm of the `j`-th two-dimensional component (l.3789). -/
@[expose] noncomputable def planeRadius {d : ℕ} (q : ℕ) (hq : 2 * q ≤ d) (j : Fin q) (x : Pos d) : ℝ :=
  Real.sqrt (x.ofLp ⟨2 * j.val, by omega⟩ ^ 2 + x.ofLp ⟨2 * j.val + 1, by omega⟩ ^ 2)
end PalomarKR10.LaneF
end
end
section
set_option autoImplicit false
public section
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal
namespace PalomarKR10.LaneF
open Classical in
/-- The extension cutoff of l.3974-3977 on `[0,T_*]`: smooth, rotation invariant, compactly supported,
zero near the axes, and equal to one on a compact neighbourhood of the spatial supports of the limiting
characteristics from the initial support. -/
@[expose] def IsCompCutoff {d : ℕ} (s : ℝ) (q : ℕ) (hq : 2 * q ≤ d) (f₀ : Phase d → ℝ) (Tst : ℝ)
    (ζ : Pos d → ℝ) : Prop :=
  ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ζ ∧ (∀ α x, ζ (planeRotation q hq α x) = ζ x) ∧
    HasCompactSupport ζ ∧ (∃ δ : ℝ, 0 < δ ∧ ∀ x, (∃ j, planeRadius q hq j x < δ) → ζ x = 0) ∧
    ∃ Φ : ℝ → Phase d → Phase d, IsRieszCharSol s f₀ Tst Φ ∧
      ∃ K : Set (Pos d), IsCompact K ∧
        (∀ t ∈ Icc (0 : ℝ) Tst, ∀ z ∈ tsupport f₀, (Φ t z).1 ∈ interior K) ∧ ∀ x ∈ K, ζ x = 1
private theorem cutoff_iff {d : ℕ} (s : ℝ) (q : ℕ) (hq : 2 * q ≤ d) (f₀ : Phase d → ℝ) (Tst : ℝ) (ζ : Pos d → ℝ) :
    IsCompCutoff s q hq f₀ Tst ζ ↔ KineticRiesz.LaneF.IsCompCutoff s q hq f₀ Tst ζ := by
  simp only [IsCompCutoff, KineticRiesz.LaneF.IsCompCutoff, PalomarKR10.riesz_iff] <;> rfl

end PalomarKR10.LaneF
end
end
section
set_option autoImplicit false
public section
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal
namespace PalomarKR10.LaneF
open Classical in
/-- `μ_{i,t} = f₀ ∘ Ψ_{i,t,0}`: the solution of species `i` with initial density `f₀` transported by the
phase-volume-preserving flow of eq:multi (l.3979-3984, l.4041-4044). -/
@[expose] def compDens {d n : ℕ} (f₀ : Phase d → ℝ) (Ψ : Fin n → ℝ → ℝ → Phase d → Phase d)
    (i : Fin n) (t : ℝ) (z : Phase d) : ℝ :=
  f₀ (Ψ i t 0 z)
end PalomarKR10.LaneF
end
end
section
set_option autoImplicit false
@[expose] public section
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal
namespace PalomarKR10
/-- The measure with density `f` (identification of l.119). -/
noncomputable def densMeas {d : ℕ} (f : Phase d → ℝ) : Measure (Phase d) :=
  volume.withDensity fun z => ENNReal.ofReal (f z)
end PalomarKR10
end
end
section
set_option autoImplicit false
public section
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal
namespace PalomarKR10.LaneF
open Classical in
/-- `F_t = ∑_j ω_j K_s * ρ_{μ_{j,t}}` (eq:multi, l.3980-3982). -/
@[expose] noncomputable def compField {d n : ℕ} (s : ℝ) (f₀ : Phase d → ℝ) (ω : Fin n → ℝ)
    (Ψ : Fin n → ℝ → ℝ → Phase d → Phase d) (t : ℝ) (x : Pos d) : Pos d :=
  ∑ j, ω j • ∫ y, rieszForce s (x - y.1) ∂(densMeas (compDens f₀ Ψ j t))
end PalomarKR10.LaneF
end
end
section
set_option autoImplicit false
public section
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal
namespace PalomarKR10.LaneF
/-- Index set of a rectangular grid with side vector `side`. -/
abbrev GridIdx {q : ℕ} (side : Fin q → ℕ) := (ℓ : Fin q) → Fin (side ℓ)
end PalomarKR10.LaneF
end
end
section
set_option autoImplicit false
public section
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal
namespace PalomarKR10.LaneF
open Classical in
/-- `ω_i = M_i / N` with `M_i = |G_i|` (l.3891). -/
@[expose] noncomputable def gridWeight {q n : ℕ} (N : ℕ) (side : Fin n → Fin q → ℕ) (i : Fin n) : ℝ :=
  (Fintype.card (GridIdx (side i)) : ℝ) / N
end PalomarKR10.LaneF
end
end
section
set_option autoImplicit false
public section
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal
namespace PalomarKR10.LaneF
/-- Equally spaced angles starting at zero (l.3821). -/
@[expose] noncomputable def gridAngle {q : ℕ} {side : Fin q → ℕ} (α : GridIdx side) : Fin q → ℝ :=
  fun ℓ => 2 * Real.pi * (α ℓ : ℝ) / (side ℓ : ℝ)
end PalomarKR10.LaneF
end
end
section
set_option autoImplicit false
public section
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal
namespace PalomarKR10.LaneF
open Classical in
/-- `S_i(x) = N⁻¹ ∑_{α ∈ G_i ∖ {0}} K_s(x - O_α x)` (eq:reps, l.3899-3903). -/
@[expose] noncomputable def selfForce {d : ℕ} (s : ℝ) (q : ℕ) (hq : 2 * q ≤ d) (N : ℕ)
    (side : Fin q → ℕ) (x : Pos d) : Pos d :=
  (N : ℝ)⁻¹ • ∑ α ∈ Finset.univ.filter (fun α : GridIdx side => ∃ ℓ, (α ℓ).val ≠ 0),
    rieszForce s (x - planeRotation q hq (gridAngle α) x)
end PalomarKR10.LaneF
end
end
section
set_option autoImplicit false
public section
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal
namespace PalomarKR10.LaneF
open Classical in
/-- The comparison flows `Ψ_{i,t,u}` of eq:multi on `[0,T_*]` with the extended `S_i`, in the class in
which the source constructs them and proves uniqueness (l.3986-4004): two-time flows, the characteristic
ODE, and `C²`-bounded densities with supports in a fixed ball. -/
structure IsCompFlow {d n : ℕ} (s : ℝ) (q : ℕ) (hq : 2 * q ≤ d) (f₀ : Phase d → ℝ)
    (ζ : Pos d → ℝ) (N : ℕ) (side : Fin n → Fin q → ℕ) (Tst : ℝ)
    (Ψ : Fin n → ℝ → ℝ → Phase d → Phase d) : Prop where
  flow_id : ∀ i, ∀ t ∈ Icc (0 : ℝ) Tst, Ψ i t t = id
  flow_comp : ∀ i, ∀ t ∈ Icc (0 : ℝ) Tst, ∀ u ∈ Icc (0 : ℝ) Tst, ∀ w ∈ Icc (0 : ℝ) Tst,
    Ψ i u w ∘ Ψ i t u = Ψ i t w
  flow_continuous : ∀ i, ∀ t ∈ Icc (0 : ℝ) Tst, ∀ u ∈ Icc (0 : ℝ) Tst, Continuous (Ψ i t u)
  flow_ode : ∀ i z, ∀ t ∈ Icc (0 : ℝ) Tst, ∀ u ∈ Icc (0 : ℝ) Tst,
    HasDerivWithinAt (fun u' => Ψ i t u' z)
      ((Ψ i t u z).2, ζ (Ψ i t u z).1 • selfForce s q hq N (side i) (Ψ i t u z).1 +
        compField s f₀ (gridWeight N side) Ψ u (Ψ i t u z).1) (Icc 0 Tst) u
  regular : ∃ B R : ℝ, ∀ i, ∀ t ∈ Icc (0 : ℝ) Tst,
    ContDiff ℝ 2 (compDens f₀ Ψ i t) ∧
    (∀ k : ℕ, k ≤ 2 → ∀ z, ‖iteratedFDeriv ℝ k (compDens f₀ Ψ i t) z‖ ≤ B) ∧
    ∀ z, compDens f₀ Ψ i t z ≠ 0 → ‖z‖ ≤ R
private theorem compflow_iff {d n : ℕ} (s : ℝ) (q : ℕ) (hq : 2 * q ≤ d) (f₀ : Phase d → ℝ) (ζ : Pos d → ℝ) (N : ℕ) (side : Fin n → Fin q → ℕ) (Tst : ℝ) (Ψ : Fin n → ℝ → ℝ → Phase d → Phase d) :
    IsCompFlow s q hq f₀ ζ N side Tst Ψ ↔ KineticRiesz.LaneF.IsCompFlow s q hq f₀ ζ N side Tst Ψ := by
  constructor
  · rintro ⟨h0,h1,h2,h3,h4⟩; exact ⟨h0,h1,h2,h3,h4⟩
  · rintro ⟨h0,h1,h2,h3,h4⟩; exact ⟨h0,h1,h2,h3,h4⟩

end PalomarKR10.LaneF
end
end
section
set_option autoImplicit false
public section
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal
namespace PalomarKR10.LaneF
open Classical in
/-- The smooth dyadic partition of l.4063-4066: profile `φ` on `[1/2,2]` at scales `b_*/2^k`, plus a smooth
remainder vanishing near `D = 0`. -/
@[expose] def IsDyadicPartition (bst : ℝ) (φ φfar : ℝ → ℝ) : Prop :=
  ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ ∧ (∀ r, φ r ≠ 0 → r ∈ Icc (1 / 2 : ℝ) 2) ∧
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φfar ∧ (∃ δ : ℝ, 0 < δ ∧ ∀ r, r < δ → φfar r = 0) ∧
    ∀ r : ℝ, 0 < r → φfar r + ∑' k : ℕ, φ (r / (bst / 2 ^ k)) = 1
end PalomarKR10.LaneF
end
end
section
set_option autoImplicit false
public section
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal
namespace PalomarKR10.LaneF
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
end PalomarKR10.LaneF
end
end
section
set_option autoImplicit false
public section
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal
namespace PalomarKR10.LaneF
/-- eq:powers (l.3809-3818), exponents for `p = d - q`, `q > 0`. -/
@[expose] def PowersCond (p q : ℕ) (s e β η lam A A' A'' R θ : ℝ) : Prop :=
  0 < β ∧ 0 ≤ η ∧ η < 1 ∧ 0 < lam ∧ lam ≤ β / 2 ∧ A' < A ∧ A'' ≤ A' ∧ 0 < A'' ∧
  0 < R ∧ R < θ ∧ θ < 1 ∧
  β * max (s - (q : ℝ)) 0 < 1 ∧ 2 / ((p : ℝ) - 1) < A ∧ (1 + η) / ((p : ℝ) - 1) < A' ∧
  1 / ((p : ℝ) - 1) < A'' ∧
  A < β ∧ A' < β - lam ∧ A'' < β / 2 ∧ θ < β - A' ∧
  (p = 2 → (1 + A * e) / 2 < R) ∧ (3 ≤ p → (1 + e) / (p : ℝ) < R)
end PalomarKR10.LaneF
end
end
section
set_option autoImplicit false
public section
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal
namespace PalomarKR10.LaneF
/-- The angular average `J(x,x') = ∫_{𝕋^q} K_s(x - O_α x') dα/(2π)^q` (l.3892-3894). -/
@[expose] noncomputable def angAvgForce {d : ℕ} (s : ℝ) (q : ℕ) (hq : 2 * q ≤ d) (x x' : Pos d) :
    Pos d :=
  ((2 * Real.pi) ^ q)⁻¹ •
    ∫ α in Set.pi univ (fun _ : Fin q => Icc (0 : ℝ) (2 * Real.pi)),
      rieszForce s (x - planeRotation q hq α x')
end PalomarKR10.LaneF
end
end
section
set_option autoImplicit false
public section
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal
namespace PalomarKR10.LaneF
open Classical in
/-- `n ω_j (J'(x,x') - ∫ J'(x,y) dμ_{j,t}(y,w))` (eq:pair, l.4068-4069). `J' = J_b` gives `k_{ij,b}`, and
`J' = J` gives the full centered force `k_{ij}` (l.4083). -/
@[expose] noncomputable def centeredKernel {d q n : ℕ} (f₀ : Phase d → ℝ) (N : ℕ)
    (side : Fin n → Fin q → ℕ) (Ψ : Fin n → ℝ → ℝ → Phase d → Phase d)
    (J' : Pos d → Pos d → Pos d) (j : Fin n) (t : ℝ) (z z' : Phase d) : Pos d :=
  ((n : ℝ) * gridWeight N side j) •
    (J' z.1 z'.1 - ∫ y, J' z.1 y.1 ∂(densMeas (compDens f₀ Ψ j t)))
end PalomarKR10.LaneF
end
end
section
set_option autoImplicit false
public section
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal
namespace PalomarKR10.LaneF
open Classical in
/-- `A_i(z) · k = χ(H log n h_{i,t}(z)) ∇_v log μ_{i,t}(z) · k`, with the score extended by zero
(eq:pair, l.4070, l.4077); `h_{i,t} = h ∘ Ψ_{i,t,0}`. -/
@[expose] noncomputable def cutScore {d n : ℕ} (f₀ h : Phase d → ℝ) (χ : ℝ → ℝ) (H : ℝ)
    (Ψ : Fin n → ℝ → ℝ → Phase d → Phase d) (i : Fin n) (t : ℝ) (z : Phase d) (k : Pos d) : ℝ :=
  χ (H * Real.log n * h (Ψ i t 0 z)) *
    (if 0 < compDens f₀ Ψ i t z then
      fderiv ℝ (fun v => Real.log (compDens f₀ Ψ i t (z.1, v))) z.2 k else 0)
end PalomarKR10.LaneF
end
end
section
set_option autoImplicit false
public section
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal
namespace PalomarKR10.LaneF
/-- `D(x,x') = |Y(x) - Y(x')|` with `Y = (r_1,…,r_q,x_{2q+1},…,x_d)` (l.3790-3794); `Y = x` if `q = 0`. -/
@[expose] noncomputable def gridDist {d : ℕ} (q : ℕ) (hq : 2 * q ≤ d) (x x' : Pos d) : ℝ :=
  Real.sqrt (∑ j : Fin q, (planeRadius q hq j x - planeRadius q hq j x') ^ 2 +
    ∑ c ∈ Finset.univ.filter (fun c : Fin d => 2 * q ≤ c.val), (x.ofLp c - x'.ofLp c) ^ 2)
end PalomarKR10.LaneF
end
end
section
set_option autoImplicit false
public section
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal
namespace PalomarKR10.LaneF
open Classical in
/-- `J_b(x,x') = φ(D(x,x')/b) J(x,x')`. -/
@[expose] noncomputable def dyadicPiece {d : ℕ} (s : ℝ) (q : ℕ) (hq : 2 * q ≤ d) (φ : ℝ → ℝ)
    (b : ℝ) (x x' : Pos d) : Pos d :=
  φ (gridDist q hq x x' / b) • angAvgForce s q hq x x'
end PalomarKR10.LaneF
end
end
section
set_option autoImplicit false
public section
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal
namespace PalomarKR10.LaneF
open Classical in
/-- `H_{ij,b}(z,z') = A_i(z)·k_{ij,b}(z,z') + A_j(z')·k_{ji,b}(z',z)` at time `t` (eq:pair). -/
@[expose] noncomputable def pairKernel {d q n : ℕ} (s : ℝ) (hq : 2 * q ≤ d) (f₀ h : Phase d → ℝ)
    (χ : ℝ → ℝ) (H : ℝ) (φ : ℝ → ℝ) (N : ℕ) (side : Fin n → Fin q → ℕ)
    (Ψ : Fin n → ℝ → ℝ → Phase d → Phase d) (b : ℝ) (i j : Fin n) (t : ℝ) (z z' : Phase d) : ℝ :=
  cutScore f₀ h χ H Ψ i t z (centeredKernel f₀ N side Ψ (dyadicPiece s q hq φ b) j t z z') +
    cutScore f₀ h χ H Ψ j t z' (centeredKernel f₀ N side Ψ (dyadicPiece s q hq φ b) i t z' z)
end PalomarKR10.LaneF
end
end
section
set_option autoImplicit false
public section
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal
namespace PalomarKR10.LaneF
open Classical in
/-- `H_{ij,b}[u]`: the kernel at time `t+u` at the two phases transported from `t` to `t+u` (l.4085-4087). -/
@[expose] noncomputable def transKernel {d q n : ℕ} (s : ℝ) (hq : 2 * q ≤ d) (f₀ h : Phase d → ℝ)
    (χ : ℝ → ℝ) (H : ℝ) (φ : ℝ → ℝ) (N : ℕ) (side : Fin n → Fin q → ℕ)
    (Ψ : Fin n → ℝ → ℝ → Phase d → Phase d) (b : ℝ) (i j : Fin n) (t u : ℝ) (z z' : Phase d) : ℝ :=
  pairKernel s hq f₀ h χ H φ N side Ψ b i j (t + u) (Ψ i t (t + u) z) (Ψ j t (t + u) z')
end PalomarKR10.LaneF
end
end
section
set_option autoImplicit false
public section
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal
namespace PalomarKR10.LaneF
open Classical in
/-- `U_{ij,b} = ∫_0^{τ_b} (1 - u/τ_b) H_{ij,b}[u] du` with `τ_b = √b` (eq:correct). -/
@[expose] noncomputable def avgU {d q n : ℕ} (s : ℝ) (hq : 2 * q ≤ d) (f₀ h : Phase d → ℝ)
    (χ : ℝ → ℝ) (H : ℝ) (φ : ℝ → ℝ) (N : ℕ) (side : Fin n → Fin q → ℕ)
    (Ψ : Fin n → ℝ → ℝ → Phase d → Phase d) (b : ℝ) (i j : Fin n) (t : ℝ) (z z' : Phase d) : ℝ :=
  ∫ u in (0 : ℝ)..Real.sqrt b,
    (1 - u / Real.sqrt b) * transKernel s hq f₀ h χ H φ N side Ψ b i j t u z z'
end PalomarKR10.LaneF
end
end
section
set_option autoImplicit false
public section
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal
namespace PalomarKR10.LaneF
open Classical in
/-- `V_{ij,b} = τ_b⁻¹ ∫_0^{τ_b} H_{ij,b}[u] du` (eq:correct). -/
@[expose] noncomputable def avgV {d q n : ℕ} (s : ℝ) (hq : 2 * q ≤ d) (f₀ h : Phase d → ℝ)
    (χ : ℝ → ℝ) (H : ℝ) (φ : ℝ → ℝ) (N : ℕ) (side : Fin n → Fin q → ℕ)
    (Ψ : Fin n → ℝ → ℝ → Phase d → Phase d) (b : ℝ) (i j : Fin n) (t : ℝ) (z z' : Phase d) : ℝ :=
  (Real.sqrt b)⁻¹ * ∫ u in (0 : ℝ)..Real.sqrt b, transKernel s hq f₀ h χ H φ N side Ψ b i j t u z z'
end PalomarKR10.LaneF
end
end
section
set_option autoImplicit false
public section
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal
namespace PalomarKR10.LaneF
open Classical in
/-- `L_{ij,b} = ∇_v U_{ij,b}`, the gradient in the velocity of the first phase (eq:correct, l.4095). -/
@[expose] noncomputable def gradL {d q n : ℕ} (s : ℝ) (hq : 2 * q ≤ d) (f₀ h : Phase d → ℝ)
    (χ : ℝ → ℝ) (H : ℝ) (φ : ℝ → ℝ) (N : ℕ) (side : Fin n → Fin q → ℕ)
    (Ψ : Fin n → ℝ → ℝ → Phase d → Phase d) (b : ℝ) (i j : Fin n) (t : ℝ) (z z' : Phase d) :
    Pos d →L[ℝ] ℝ :=
  fderiv ℝ (fun v => avgU s hq f₀ h χ H φ N side Ψ b i j t (z.1, v) z') z.2
end PalomarKR10.LaneF
end
end
section
set_option autoImplicit false
public section
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal
namespace PalomarKR10.LaneF
/-- eq:orbits (l.369-372): `e = (s + 1 - (d+q)/2)_+`. -/
@[expose] noncomputable def orbitExcess (d q : ℕ) (s : ℝ) : ℝ :=
  max (s + 1 - ((d : ℝ) + (q : ℝ)) / 2) 0
end PalomarKR10.LaneF
end
end
section
set_option autoImplicit false
public section
namespace PalomarKR10
open MeasureTheory Set
open scoped ENNReal NNReal
/-- `T_max` (L361-363). Mandatory spec: `rieszTMax_spec`. -/
@[expose] noncomputable def rieszTMax {d : ℕ} (s : ℝ) (f₀ : Phase d → ℝ) : ℝ≥0∞ :=
  ⨆ (T : ℝ≥0) (_ : ∃ Φ, IsRieszCharSol s f₀ T Φ), (T : ℝ≥0∞)
private theorem tmax_eq {d : ℕ} (s : ℝ) (f₀ : Phase d → ℝ) :
    rieszTMax s f₀ = KineticRiesz.rieszTMax s f₀ := by
  simp only [rieszTMax, KineticRiesz.rieszTMax, PalomarKR10.riesz_iff]

end PalomarKR10
end
end
section
set_option autoImplicit false
public section
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal
namespace PalomarKR10.LaneF
open Classical in
/-- Lemma 4.3 (lem:est, l.4109-4121). Here `e = orbitExcess`, `p = d - q`, `a = p/2 + e`, `κ = 1/4 - e` (eq:a,
l.3797), and `C_n = C(1 + log n)^C`. Norms are in `L²(μ_{i,t} ⊗ μ_{j,t})` (l.4056); `‖·‖_∞` is taken over the
positivity sets ("uniformly on the reference supports"). The pairs are `i ≠ j`, `t ∈ [0,T]`, and the dyadic
scales are `b = b_*/2^k`. -/
theorem lem_est (d q : ℕ) (s : ℝ) (hd : 2 ≤ d) (hs0 : 0 ≤ s) (hs : s < (d : ℝ) - 1)
    (hq : 2 * q ≤ d) (hp : 2 ≤ d - q) (horb : orbitExcess d q s < 1 / 4)
    (hextra : 0 < q → 4 ≤ d - q → ExtraCond (d - q) (orbitExcess d q s))
    (β η lam A A' A'' R θ : ℝ) (nG : ℕ → ℕ) (side : (N : ℕ) → Fin (nG N) → Fin q → ℕ)
    (hgrid : 0 < q → PowersCond (d - q) q s (orbitExcess d q s) β η lam A A' A'' R θ ∧
      ∃ m, IsGridFamily q β η lam nG m side)
    (hgrid0 : q = 0 → ∀ N, nG N = N)
    (f₀ : Phase d → ℝ) (c : ℝ) (h : Phase d → ℝ) (hbump : BumpWith q hq c h f₀)
    (T : ℝ) (hT : ENNReal.ofReal T < rieszTMax s f₀) :
    (∃ Tst : ℝ, T < Tst ∧ ENNReal.ofReal Tst < rieszTMax s f₀ ∧
      ∃ ζ : Pos d → ℝ, IsCompCutoff s q hq f₀ Tst ζ) ∧
    ∀ Tst : ℝ, T < Tst → ENNReal.ofReal Tst < rieszTMax s f₀ →
    ∀ ζ : Pos d → ℝ, IsCompCutoff s q hq f₀ Tst ζ →
    ∀ χ : ℝ → ℝ, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) χ → (∀ r : ℝ, r ≤ 1 / 2 → χ r = 0) →
      (∀ r : ℝ, 1 ≤ r → χ r = 1) →
    ∃ H₀ b₀ : ℝ, 0 < b₀ ∧ ∀ H : ℝ, H₀ ≤ H → ∀ bst : ℝ, 0 < bst → bst ≤ b₀ →
    ∀ φ φfar : ℝ → ℝ, IsDyadicPartition bst φ φfar →
    ∃ C : ℝ, ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      (∃ Ψ : Fin (nG N) → ℝ → ℝ → Phase d → Phase d, IsCompFlow s q hq f₀ ζ N (side N) Tst Ψ) ∧
      ∀ Ψ : Fin (nG N) → ℝ → ℝ → Phase d → Phase d, IsCompFlow s q hq f₀ ζ N (side N) Tst Ψ →
      -- D-E1 (v2.2, R-4): the Bochner integrals and derivatives inside the defs are genuine
      (∀ l : Fin (nG N), ∀ t' ∈ Icc (0 : ℝ) Tst, ∀ x : Pos d,
        Integrable (fun y : Phase d => rieszForce s (x - y.1)) (densMeas (compDens f₀ Ψ l t')) ∧
        (∀ k : ℕ, Integrable (fun y : Phase d => dyadicPiece s q hq φ (bst / 2 ^ k) x y.1)
          (densMeas (compDens f₀ Ψ l t'))) ∧
        ∀ z : Phase d, 0 < compDens f₀ Ψ l t' z →
          DifferentiableAt ℝ (fun v : Pos d => Real.log (compDens f₀ Ψ l t' (z.1, v))) z.2) ∧
      (∀ x x' : Pos d, 0 < gridDist q hq x x' →
        IntegrableOn (fun α : Fin q → ℝ => rieszForce s (x - planeRotation q hq α x'))
          (Set.pi univ (fun _ : Fin q => Icc (0 : ℝ) (2 * Real.pi)))) ∧
      ∀ i j : Fin (nG N), i ≠ j → ∀ t ∈ Icc (0 : ℝ) T, ∀ k : ℕ,
        -- D-E1 (v2.2, R-4), at this pair, time and scale
        (∀ z z' : Phase d, 0 < compDens f₀ Ψ i t z → 0 < compDens f₀ Ψ j t z' →
          IntervalIntegrable (fun u => transKernel s hq f₀ h χ H φ N (side N) Ψ (bst / 2 ^ k) i j t u z z')
            volume 0 (Real.sqrt (bst / 2 ^ k)) ∧
          DifferentiableAt ℝ (fun v : Pos d =>
            avgU s hq f₀ h χ H φ N (side N) Ψ (bst / 2 ^ k) i j t (z.1, v) z') z.2) ∧
        (∀ z : Phase d, 0 < compDens f₀ Ψ i t z →
          Integrable (fun y : Phase d => angAvgForce s q hq z.1 y.1) (densMeas (compDens f₀ Ψ j t))) ∧
        -- eq:avg
        eLpNorm (fun p : Phase d × Phase d =>
            avgV s hq f₀ h χ H φ N (side N) Ψ (bst / 2 ^ k) i j t p.1 p.2) 2
            ((densMeas (compDens f₀ Ψ i t)).prod (densMeas (compDens f₀ Ψ j t))) +
          eLpNorm (fun p : Phase d × Phase d =>
            gradL s hq f₀ h χ H φ N (side N) Ψ (bst / 2 ^ k) i j t p.1 p.2) 2
            ((densMeas (compDens f₀ Ψ i t)).prod (densMeas (compDens f₀ Ψ j t))) ≤
          ENNReal.ofReal (C * (bst / 2 ^ k) ^ (1 / 4 - orbitExcess d q s)) ∧
        eLpNorm (fun p : Phase d × Phase d =>
            avgU s hq f₀ h χ H φ N (side N) Ψ (bst / 2 ^ k) i j t p.1 p.2) 2
            ((densMeas (compDens f₀ Ψ i t)).prod (densMeas (compDens f₀ Ψ j t))) ≤
          ENNReal.ofReal (C * (bst / 2 ^ k) ^ (1 / 2 + (1 / 4 - orbitExcess d q s))) ∧
        -- eq:linfty
        (∀ z z' : Phase d, 0 < compDens f₀ Ψ i t z → 0 < compDens f₀ Ψ j t z' →
          |avgU s hq f₀ h χ H φ N (side N) Ψ (bst / 2 ^ k) i j t z z'| ≤
            C * (1 + Real.log (nG N)) ^ C *
              (bst / 2 ^ k) ^ (1 / 2 - (((d - q : ℕ) : ℝ) / 2 + orbitExcess d q s)) ∧
          ‖gradL s hq f₀ h χ H φ N (side N) Ψ (bst / 2 ^ k) i j t z z'‖ ≤
            C * (1 + Real.log (nG N)) ^ C *
              (bst / 2 ^ k) ^ (-(((d - q : ℕ) : ℝ) / 2 + orbitExcess d q s))) ∧
        -- eq:same
        ∫⁻ p : Phase d × Phase d,
            ENNReal.ofReal (‖centeredKernel f₀ N (side N) Ψ (angAvgForce s q hq) j t p.1 p.2‖ *
              ‖gradL s hq f₀ h χ H φ N (side N) Ψ (bst / 2 ^ k) i j t p.1 p.2‖)
            ∂((densMeas (compDens f₀ Ψ i t)).prod (densMeas (compDens f₀ Ψ j t))) ≤
          ENNReal.ofReal (C * (bst / 2 ^ k) ^ (1 / 2 - 2 * orbitExcess d q s)) ∧
        -- eq:avg with one argument fixed, at cost C_n
        (∀ z' : Phase d, 0 < compDens f₀ Ψ j t z' →
          eLpNorm (fun z => avgV s hq f₀ h χ H φ N (side N) Ψ (bst / 2 ^ k) i j t z z') 2
              (densMeas (compDens f₀ Ψ i t)) +
            eLpNorm (fun z => gradL s hq f₀ h χ H φ N (side N) Ψ (bst / 2 ^ k) i j t z z') 2
              (densMeas (compDens f₀ Ψ i t)) ≤
            ENNReal.ofReal (C * (1 + Real.log (nG N)) ^ C *
              (bst / 2 ^ k) ^ (1 / 4 - orbitExcess d q s)) ∧
          eLpNorm (fun z => avgU s hq f₀ h χ H φ N (side N) Ψ (bst / 2 ^ k) i j t z z') 2
              (densMeas (compDens f₀ Ψ i t)) ≤
            ENNReal.ofReal (C * (1 + Real.log (nG N)) ^ C *
              (bst / 2 ^ k) ^ (1 / 2 + (1 / 4 - orbitExcess d q s)))) ∧
        (∀ z : Phase d, 0 < compDens f₀ Ψ i t z →
          eLpNorm (fun z' => avgV s hq f₀ h χ H φ N (side N) Ψ (bst / 2 ^ k) i j t z z') 2
              (densMeas (compDens f₀ Ψ j t)) +
            eLpNorm (fun z' => gradL s hq f₀ h χ H φ N (side N) Ψ (bst / 2 ^ k) i j t z z') 2
              (densMeas (compDens f₀ Ψ j t)) ≤
            ENNReal.ofReal (C * (1 + Real.log (nG N)) ^ C *
              (bst / 2 ^ k) ^ (1 / 4 - orbitExcess d q s)) ∧
          eLpNorm (fun z' => avgU s hq f₀ h χ H φ N (side N) Ψ (bst / 2 ^ k) i j t z z') 2
              (densMeas (compDens f₀ Ψ j t)) ≤
            ENNReal.ofReal (C * (1 + Real.log (nG N)) ^ C *
              (bst / 2 ^ k) ^ (1 / 2 + (1 / 4 - orbitExcess d q s)))) :=
  by
    first | exact KineticRiesz.LaneF.lem_est | (apply KineticRiesz.LaneF.lem_est <;> assumption) | (simp only [PalomarKR10.riesz_iff, PalomarKR10.LaneF.compflow_iff, PalomarKR10.tmax_eq, PalomarKR10.LaneF.cutoff_iff] at *; apply KineticRiesz.LaneF.lem_est <;> assumption)
end PalomarKR10.LaneF
end
end
section
set_option autoImplicit false
public section
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal
namespace PalomarKR10.LaneF
open Classical in
/-- A smooth step `χ`: `0` on `(-∞,1/2]`, `1` on `[1,∞)` (the `χ` of eq:pair, l.4071-4072). -/
theorem exists_smooth_step :
    ∃ χ : ℝ → ℝ, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) χ ∧ (∀ r : ℝ, r ≤ 1 / 2 → χ r = 0) ∧
      ∀ r : ℝ, 1 ≤ r → χ r = 1 :=
  by
    first | exact KineticRiesz.LaneF.exists_smooth_step | (apply KineticRiesz.LaneF.exists_smooth_step <;> assumption) | (simp only [PalomarKR10.riesz_iff, PalomarKR10.LaneF.compflow_iff, PalomarKR10.tmax_eq, PalomarKR10.LaneF.cutoff_iff] at *; apply KineticRiesz.LaneF.exists_smooth_step <;> assumption)
end PalomarKR10.LaneF
end
end
section
set_option autoImplicit false
public section
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal
namespace PalomarKR10.LaneF
open Classical in
/-- A smooth dyadic partition at every top scale `b_* > 0` (l.4063-4066). -/
theorem exists_dyadicPartition (bst : ℝ) (hb : 0 < bst) :
    ∃ φ φfar : ℝ → ℝ, IsDyadicPartition bst φ φfar :=
  by
    first | exact KineticRiesz.LaneF.exists_dyadicPartition | (apply KineticRiesz.LaneF.exists_dyadicPartition <;> assumption) | (simp only [PalomarKR10.riesz_iff, PalomarKR10.LaneF.compflow_iff, PalomarKR10.tmax_eq, PalomarKR10.LaneF.cutoff_iff] at *; apply KineticRiesz.LaneF.exists_dyadicPartition <;> assumption)
end PalomarKR10.LaneF
end
end
section
set_option autoImplicit false
public section
open MeasureTheory ProbabilityTheory
open scoped ENNReal
namespace PalomarKR10
/-- `b` is centered in each variable for independent variables of laws `μ`, `ν`: its conditional
expectation given either variable vanishes (l.694-695). Integrability is part of the meaning. -/
@[expose] def IsCentered {E : Type*} [MeasurableSpace E] (μ ν : Measure E) (b : E → E → ℝ) :
    Prop :=
  Integrable (Function.uncurry b) (μ.prod ν) ∧ (∀ᵐ z ∂μ, ∫ z', b z z' ∂ν = 0) ∧
    ∀ᵐ z' ∂ν, ∫ z, b z z' ∂μ = 0
end PalomarKR10
end
end
section
set_option autoImplicit false
public section
open MeasureTheory ProbabilityTheory
open scoped ENNReal
namespace PalomarKR10
/-- `𝒰(b) = n⁻¹ ∑_{i<k} b_{ik}(Z_i, Z_k)` (l.696). -/
@[expose] noncomputable def ustatNonident {Ω E : Type*} {n : ℕ} (b : Fin n → Fin n → E → E → ℝ)
    (Z : Fin n → Ω → E) (ω : Ω) : ℝ :=
  (n : ℝ)⁻¹ * ∑ p ∈ (Finset.univ : Finset (Fin n × Fin n)).filter (fun p => p.1 < p.2),
    b p.1 p.2 (Z p.1 ω) (Z p.2 ω)
end PalomarKR10
end
end
section
set_option autoImplicit false
public section
open MeasureTheory ProbabilityTheory
open scoped ENNReal
namespace PalomarKR10
/-- `B = max_{i<k} ‖b_{ik}‖_2` (l.696), in `ℝ≥0∞`. -/
@[expose] noncomputable def kernelB {E : Type*} [MeasurableSpace E] {n : ℕ} (μ : Fin n → Measure E)
    (b : Fin n → Fin n → E → E → ℝ) : ℝ≥0∞ :=
  ⨆ i, ⨆ k, ⨆ (_ : i < k), eLpNorm (Function.uncurry (b i k)) 2 ((μ i).prod (μ k))
end PalomarKR10
end
end
section
set_option autoImplicit false
public section
open MeasureTheory ProbabilityTheory
open scoped ENNReal
namespace PalomarKR10
/-- `M = max_{i<k} ‖b_{ik}‖_∞` (l.696), in `ℝ≥0∞`. -/
@[expose] noncomputable def kernelM {E : Type*} [MeasurableSpace E] {n : ℕ} (μ : Fin n → Measure E)
    (b : Fin n → Fin n → E → E → ℝ) : ℝ≥0∞ :=
  ⨆ i, ⨆ k, ⨆ (_ : i < k), eLpNorm (Function.uncurry (b i k)) ∞ ((μ i).prod (μ k))
end PalomarKR10
end
end
section
set_option autoImplicit false
public section
open MeasureTheory ProbabilityTheory
open scoped ENNReal
namespace PalomarKR10
/-- `L` = max over `i<k` of the row and column `L²` norms (l.697-698), in `ℝ≥0∞`. -/
@[expose] noncomputable def kernelL {E : Type*} [MeasurableSpace E] {n : ℕ} (μ : Fin n → Measure E)
    (b : Fin n → Fin n → E → E → ℝ) : ℝ≥0∞ :=
  ⨆ i, ⨆ k, ⨆ (_ : i < k),
    max (essSup (fun z => eLpNorm (b i k z) 2 (μ k)) (μ i))
        (essSup (fun z' => eLpNorm (fun z => b i k z z') 2 (μ i)) (μ k))
end PalomarKR10
end
end
section
set_option autoImplicit false
public section
open MeasureTheory ProbabilityTheory
open scoped ENNReal
namespace PalomarKR10
/-- lem:mom (l.701-711): eq:nonident, eq:tailgrid and the restricted exponential moment. -/
theorem lem_mom :
    ∃ C : ℝ, 0 < C ∧
    (∀ {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E] (ℙ : Measure Ω)
      [IsProbabilityMeasure ℙ] (n : ℕ) (Z : Fin n → Ω → E) (μ : Fin n → Measure E)
      (b : Fin n → Fin n → E → E → ℝ),
      (∀ i, Measurable (Z i)) → iIndepFun Z ℙ → (∀ i, ℙ.map (Z i) = μ i) →
      (∀ i k, i < k → IsCentered (μ i) (μ k) (b i k)) →
      ∀ j : ℕ, Even j → 2 ≤ j →
        eLpNorm (ustatNonident b Z) j ℙ ≤
          ENNReal.ofReal (C * j) *
            (kernelB μ b ^ 2 + 2 * j * kernelL μ b ^ 2 / n + (j : ℝ≥0∞) ^ 2 * kernelM μ b ^ 2 / n ^ 2)
              ^ (1 / 2 : ℝ)) ∧
    ∃ c : ℝ, 0 < c ∧ ∀ B₀ : ℝ, 0 < B₀ → ∀ C_L c₀ : ℝ, 0 < c₀ → ∃ n₀ : ℕ, ∃ K₀ : ℝ,
      ∀ {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E] (ℙ : Measure Ω)
        [IsProbabilityMeasure ℙ] (n : ℕ) (Z : Fin n → Ω → E) (μ : Fin n → Measure E)
        (b : Fin n → Fin n → E → E → ℝ),
        n₀ ≤ n →
        (∀ i, Measurable (Z i)) → iIndepFun Z ℙ → (∀ i, ℙ.map (Z i) = μ i) →
        (∀ i k, i < k → IsCentered (μ i) (μ k) (b i k)) →
        kernelB μ b ≤ ENNReal.ofReal B₀ →
        kernelL μ b ≤ ENNReal.ofReal (C_L * (1 + Real.log n) ^ C_L) →
        kernelM μ b ≤ ENNReal.ofReal ((n : ℝ) ^ (1 - c₀)) →
        (∀ u : ℝ, 1 ≤ u → u ≤ Real.log n ^ 2 →
          ℙ {ω | u < |ustatNonident b Z ω|} ≤ ENNReal.ofReal (C * Real.exp (-c * u / B₀))) ∧
        ∫⁻ ω, ENNReal.ofReal (Real.exp (c / (2 * B₀) * |ustatNonident b Z ω|)) *
            {ω | |ustatNonident b Z ω| ≤ Real.log n ^ 2}.indicator 1 ω ∂ℙ ≤ ENNReal.ofReal K₀ :=
  by
    first | exact KineticRiesz.lem_mom | (apply KineticRiesz.lem_mom <;> assumption) | (simp only [PalomarKR10.riesz_iff, PalomarKR10.LaneF.compflow_iff, PalomarKR10.tmax_eq, PalomarKR10.LaneF.cutoff_iff] at *; apply KineticRiesz.lem_mom <;> assumption)
end PalomarKR10
end
end
