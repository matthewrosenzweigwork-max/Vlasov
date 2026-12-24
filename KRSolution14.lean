module
public import KineticRiesz.Frozen.LaneC.CorContig
public import KineticRiesz.Frozen.LaneA.CorWeak
public import KineticRiesz.Frozen.LaneA.CorWeakL2
public import KineticRiesz.Frozen.LaneA.CorWeakConclusions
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
public import Mathlib.Topology.MetricSpace.Holder
/-! Statement surface reconstructed from the independently reviewed frozen declarations of the released kinetic Riesz development. Deliberate proof holes occur only at the explicitly compared theorem declarations. Definitions are taken verbatim from the release; Solution imports the unchanged proved declarations. -/
section
set_option autoImplicit false
public section
namespace PalomarKR14
open MeasureTheory
/-- Position space `ℝ^d` (R-1). -/
abbrev Pos (d : ℕ) := EuclideanSpace ℝ (Fin d)
end PalomarKR14
end
end
section
set_option autoImplicit false
public section
namespace PalomarKR14
open MeasureTheory
/-- Phase space `𝔻 = ℝ^d × ℝ^d`, `z = (x, v)` (L119). Product (max) norm, R-2 / W-2. -/
abbrev Phase (d : ℕ) := Pos d × Pos d
end PalomarKR14
end
end
section
set_option autoImplicit false
@[expose] public section
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal
namespace PalomarKR14
/-- Configurations `𝐙 = (Z_1, …, Z_N) ∈ 𝔻^N` (𝔻 at l.119). -/
abbrev Config (d N : ℕ) := Fin N → Phase d
end PalomarKR14
end
end
section
set_option autoImplicit false
@[expose] public section
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal
namespace PalomarKR14
/-- Contiguity (l.166-169); plain measures, so subprobabilities are allowed (l.170). -/
def ContiguousTo {d : ℕ} (G P : (N : ℕ) → Measure (Config d N)) : Prop :=
  ∀ A : (N : ℕ) → Set (Config d N), (∀ N, MeasurableSet (A N)) →
    Tendsto (fun N => P N (A N)) atTop (𝓝 0) → Tendsto (fun N => G N (A N)) atTop (𝓝 0)
end PalomarKR14
end
end
section
set_option autoImplicit false
public section
namespace PalomarKR14
open MeasureTheory
/-- `eq:range` (L241-246), lane D's literal form. `d ≥ 2` (L234) and `s ≥ 0` (L240) are separate
premises at every use; for `d < 2` this predicate is `False`. -/
@[expose] def EqRange (d : ℕ) (s : ℝ) : Prop :=
  (d = 2 ∧ s < 5 - Real.sqrt 22) ∨ (d = 3 ∧ s ≤ 0.902) ∨ (d = 4 ∧ s ≤ 1.455) ∨
    (5 ≤ d ∧ s < ((d : ℝ) - 1) / 2)
end PalomarKR14
end
end
section
set_option autoImplicit false
public section
namespace PalomarKR14
open MeasureTheory Set
open scoped ENNReal NNReal
/-- `eq:weight` (L183-188): positive `C²` weight, `|∇w| + |∇²w| ≤ C w`, `∫ (1+|v|²) w < ∞`. -/
@[expose] def IsAdmissibleWeight {d : ℕ} (w : Phase d → ℝ) : Prop :=
  (∀ z, 0 < w z) ∧ ContDiff ℝ 2 w ∧
  (∃ C : ℝ, ∀ z, ‖fderiv ℝ w z‖ + ‖iteratedFDeriv ℝ 2 w z‖ ≤ C * w z) ∧
  Integrable (fun z : Phase d => (1 + ‖z.2‖ ^ 2) * w z)
end PalomarKR14
end
end
section
set_option autoImplicit false
public section
namespace PalomarKR14
open MeasureTheory
/-- Probability density on phase space. -/
@[expose] def IsProbDensity {d : ℕ} (f₀ : Phase d → ℝ) : Prop :=
  (∀ z, 0 ≤ f₀ z) ∧ Integrable f₀ ∧ ∫ z, f₀ z = 1
end PalomarKR14
end
end
section
set_option autoImplicit false
public section
namespace PalomarKR14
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
end PalomarKR14
end
end
section
set_option autoImplicit false
@[expose] public section
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal
namespace PalomarKR14
/-- Symmetric law. -/
def IsSymmetric {d N : ℕ} (μ : Measure (Config d N)) : Prop :=
  ∀ σ : Equiv.Perm (Fin N), μ.map (fun Z => Z ∘ σ) = μ
end PalomarKR14
end
end
section
set_option autoImplicit false
public section
namespace PalomarKR14
open MeasureTheory Set
open scoped ENNReal NNReal
/-- Sheared weight `w_t(x, v) = w(x - t v, v)` (L228). -/
@[expose] def shearWeight {d : ℕ} (w : Phase d → ℝ) (t : ℝ) (z : Phase d) : ℝ :=
  w (z.1 - t • z.2, z.2)
end PalomarKR14
end
end
section
set_option autoImplicit false
public section
namespace PalomarKR14
open MeasureTheory Set
open scoped ENNReal NNReal
/-- `eq:vlasov` (L162-164): `F(x) = ∫_𝔻 K(x - y) f(y, w) dy dw`. -/
@[expose] noncomputable def vlasovForce {d : ℕ} (K : Pos d → Pos d) (f : Phase d → ℝ)
    (x : Pos d) : Pos d :=
  ∫ p, f p • K (x - p.1)
end PalomarKR14
end
end
section
set_option autoImplicit false
public section
namespace PalomarKR14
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
end PalomarKR14
end
end
section
set_option autoImplicit false
public section
namespace PalomarKR14
open MeasureTheory
/-- `eq:K` (L236-239): for `j = 0,1,2`, `|∇^j K(y)| ≤ C_K |y|^{-1-s-j}` for `0 < |y| ≤ 1`, and
`sup_{|y| ≥ 1} |∇^j K(y)| ≤ C_K`. The regularity `K ∈ C²(ℝ^d∖{0})` is a separate premise. -/
@[expose] def KernelBounds {d : ℕ} (s CK : ℝ) (K : Pos d → Pos d) : Prop :=
  ∀ j : ℕ, j ≤ 2 →
    (∀ y : Pos d, 0 < ‖y‖ → ‖y‖ ≤ 1 →
      ‖iteratedFDeriv ℝ j K y‖ ≤ CK * ‖y‖ ^ (-(1 + s + j))) ∧
    (∀ y : Pos d, 1 ≤ ‖y‖ → ‖iteratedFDeriv ℝ j K y‖ ≤ CK)
end PalomarKR14
end
end
section
set_option autoImplicit false
@[expose] public section
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal
namespace PalomarKR14
/-- Distinct positions (`Ω_N`, l.971). -/
def NoCollision {d N : ℕ} (Z : Config d N) : Prop :=
  ∀ i j, i ≠ j → (Z i).1 ≠ (Z j).1
end PalomarKR14
end
end
section
set_option autoImplicit false
@[expose] public section
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal
namespace PalomarKR14
/-- `z` is a classical collision-free solution of `ż = F(z)` on `[0,T]` with `z 0 = Z₀`. -/
def IsCFSolution {d N : ℕ} (F : Config d N → Config d N) (T : ℝ) (Z₀ : Config d N)
    (z : ℝ → Config d N) : Prop :=
  z 0 = Z₀ ∧ (∀ t ∈ Icc (0 : ℝ) T, NoCollision (z t)) ∧
    ∀ t ∈ Icc (0 : ℝ) T, HasDerivWithinAt z (F (z t)) (Icc 0 T) t
end PalomarKR14
end
end
section
set_option autoImplicit false
@[expose] public section
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal
namespace PalomarKR14
/-- "The classical particle solution exists without collisions on `[0,T]`" (l.251-252). -/
def SurvivesOn {d N : ℕ} (F : Config d N → Config d N) (T : ℝ) (Z₀ : Config d N) : Prop :=
  ∃ z, IsCFSolution F T Z₀ z
end PalomarKR14
end
end
section
set_option autoImplicit false
@[expose] public section
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal
namespace PalomarKR14
/-- Existence together with uniqueness on `[0,T]` (the guard of `particlePath`).
For fields locally Lipschitz on `Ω_N` it is equivalent to `SurvivesOn`
(admission obligation `survivesUniquelyOn_iff_survivesOn`). -/
def SurvivesUniquelyOn {d N : ℕ} (F : Config d N → Config d N) (T : ℝ) (Z₀ : Config d N) : Prop :=
  ∃ z, IsCFSolution F T Z₀ z ∧ ∀ z', IsCFSolution F T Z₀ z' → EqOn z z' (Icc 0 T)
end PalomarKR14
end
end
section
set_option autoImplicit false
@[expose] public section
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal
namespace PalomarKR14
/-- The particle path on `[0,T]`: the unique collision-free solution, and the whole path equal to
zero otherwise (l.268, ruling R-B1). -/
noncomputable def particlePath {d N : ℕ} (F : Config d N → Config d N) (T : ℝ)
    (Z₀ : Config d N) : Icc (0 : ℝ) T → Config d N :=
  open Classical in
  if h : SurvivesUniquelyOn F T Z₀ then fun t => Classical.choose h t else fun _ => 0
end PalomarKR14
end
end
section
set_option autoImplicit false
@[expose] public section
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal
namespace PalomarKR14
/-- `Q_N(t)`: the law at time `t ∈ [0,T]` of the particles started from the law `Q`. -/
noncomputable def lawAt {d N : ℕ} (F : Config d N → Config d N) (T : ℝ)
    (Q : Measure (Config d N)) (t : Icc (0 : ℝ) T) : Measure (Config d N) :=
  Q.map fun Z => particlePath F T Z t
end PalomarKR14
end
end
section
set_option autoImplicit false
@[expose] public section
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal
namespace PalomarKR14
/-- Law of the first `k ≤ N` particles (for `k = k_N` varying with `N`). -/
noncomputable def margLE {d N : ℕ} (k : ℕ) (hk : k ≤ N) (μ : Measure (Config d N)) :
    Measure (Config d k) :=
  μ.map fun Z i => Z (Fin.castLE hk i)
end PalomarKR14
end
end
section
set_option autoImplicit false
@[expose] public section
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal
namespace PalomarKR14
/-- Pair field `𝐙 ↦ (v_i, c ∑_{j ≠ i} K(x_i - x_j))_i`. -/
noncomputable def pairField {d N : ℕ} (c : ℝ) (K : Pos d → Pos d) (Z : Config d N) : Config d N :=
  fun i => ((Z i).2, c • ∑ j ∈ Finset.univ.filter (· ≠ i), K ((Z i).1 - (Z j).1))
end PalomarKR14
end
end
section
set_option autoImplicit false
@[expose] public section
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal
namespace PalomarKR14
/-- The measure with density `f` (identification of l.119). -/
noncomputable def densMeas {d : ℕ} (f : Phase d → ℝ) : Measure (Phase d) :=
  volume.withDensity fun z => ENNReal.ofReal (f z)
end PalomarKR14
end
end
section
set_option autoImplicit false
@[expose] public section
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal
namespace PalomarKR14
/-- `f^{⊗N}` as a measure on `𝔻^N` (`P_t = f_t^{⊗N}`, l.166). -/
noncomputable def prodLaw {d : ℕ} (f : Phase d → ℝ) (N : ℕ) : Measure (Config d N) :=
  Measure.pi fun _ : Fin N => densMeas f
end PalomarKR14
end
end
section
set_option autoImplicit false
public section
namespace PalomarKR14
open MeasureTheory Set
open scoped ENNReal NNReal
/-- `T_*` (L228-232): sup of the horizons `T` carrying a class solution on `[0,T]`.
The supremum ranges over solutions `IsWeightedCharSol` with these initial data. -/
@[expose] noncomputable def vlasovTStar {d : ℕ} (K : Pos d → Pos d) (w f₀ : Phase d → ℝ) :
    ℝ≥0∞ :=
  ⨆ (T : ℝ≥0) (_ : ∃ f Φ, IsWeightedCharSol K w f₀ T f Φ), (T : ℝ≥0∞)
end PalomarKR14
end
end
section
set_option autoImplicit false
public section
namespace PalomarKR14
open MeasureTheory
/-- `eq:potential` (L88-89): `K_s(x) = x / |x|^{s+2}`. Value at `0` is `0`, watch W-1. -/
@[expose] noncomputable def rieszForce {d : ℕ} (s : ℝ) (x : Pos d) : Pos d :=
  (‖x‖ ^ (s + 2))⁻¹ • x
end PalomarKR14
end
end
section
set_option autoImplicit false
public section
namespace PalomarKR14
open MeasureTheory Set
open scoped ENNReal NNReal
/-- Force in `L¹(0,T; W^{1,∞})`, Lipschitz representative (cor:weak, `d = 2`). -/
@[expose] def ForceL1W1Inf {d : ℕ} (T : ℝ) (G : ℝ → Pos d → Pos d) : Prop :=
  ∃ a : ℝ → ℝ, IntegrableOn a (Ioo 0 T) ∧ ∀ᵐ t ∂(volume.restrict (Ioo 0 T)),
    (∀ x, ‖G t x‖ ≤ a t) ∧ LipschitzWith (Real.toNNReal (a t)) (G t)
end PalomarKR14
end
end
section
set_option autoImplicit false
public section
namespace PalomarKR14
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
end PalomarKR14
end
end
section
set_option autoImplicit false
public section
namespace PalomarKR14
open MeasureTheory Set
open scoped ENNReal NNReal
/-- `G` is a Lebesgue representative of `K * ρ_g` for a.e. `t ∈ (0,T)`. -/
@[expose] def IsForceOf {d : ℕ} (K : Pos d → Pos d) (T : ℝ)
    (g : ℝ → ProbabilityMeasure (Phase d)) (G : ℝ → Pos d → Pos d) : Prop :=
  ∀ᵐ t ∂(volume.restrict (Ioo 0 T)), ∀ᵐ x ∂(volume : Measure (Pos d)),
    Integrable (fun y => K (x - y)) ((g t : Measure (Phase d)).map Prod.fst) ∧
    G t x = ∫ y, K (x - y) ∂((g t : Measure (Phase d)).map Prod.fst)
end PalomarKR14
end
end
section
set_option autoImplicit false
public section
namespace PalomarKR14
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
end PalomarKR14
end
end
section
set_option autoImplicit false
@[expose] public section
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal
namespace PalomarKR14
/-- eq:ode (l.92-95) with coupling `κ` (l.5773; `κ = 1` is eq:ode): normalization `κ/N`,
Riesz force `K_s`. -/
noncomputable def odeField {d N : ℕ} (s : ℝ) (κ : ℝ) : Config d N → Config d N :=
  pairField (κ / N) (rieszForce s)
end PalomarKR14
end
end
section
set_option autoImplicit false
@[expose] public section
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal
namespace PalomarKR14
/-- Law of the first `k` of `k + n` particles (`Q_{N,k}` with `N = k + n`). -/
noncomputable def marg {d : ℕ} (k n : ℕ) (μ : Measure (Config d (k + n))) :
    Measure (Config d k) :=
  μ.map fun Z i => Z (Fin.castAdd n i)
end PalomarKR14
end
end
section
set_option autoImplicit false
public section
namespace PalomarKR14
open MeasureTheory
/-- `eq:potential` (L87-89): `g_s(x) = |x|^{-s}/s` (`s > 0`), `-log |x|` (`s = 0`).
Consumers carry `0 ≤ s` (R-7). The value at `x = 0` is Mathlib's (`0`), watch W-1 (R-3). -/
@[expose] noncomputable def rieszPotential {d : ℕ} (s : ℝ) (x : Pos d) : ℝ :=
  if s = 0 then -Real.log ‖x‖ else ‖x‖ ^ (-s) / s
end PalomarKR14
end
end
section
set_option autoImplicit false
@[expose] public section
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal
namespace PalomarKR14
/-- `ρ_f(x) = ∫ f(x,v) dv` as a lower integral. -/
noncomputable def spatialDensityL {d : ℕ} (f : Phase d → ℝ) (x : Pos d) : ℝ≥0∞ :=
  ∫⁻ v, ENNReal.ofReal (f (x, v))
end PalomarKR14
end
end
section
set_option autoImplicit false
public section
noncomputable section
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal
namespace PalomarKR14.LaneC.Contig
variable {d : ℕ}
/-- μ-chaos for an arbitrary probability measure (cor:contig, l.3167-3168). -/
@[expose] def IsChaoticM (Q : (N : ℕ) → Measure (Config d N)) (μ : Measure (Phase d)) : Prop :=
  ∀ k, 1 ≤ k → ∀ φ : BoundedContinuousFunction (Config d k) ℝ,
    Tendsto (fun n => ∫ Z, φ Z ∂(marg k n (Q (k + n)))) atTop
      (𝓝 (∫ Z, φ Z ∂(Measure.pi fun _ : Fin k => μ)))
end PalomarKR14.LaneC.Contig
end
end
end
section
set_option autoImplicit false
public section
noncomputable section
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal
namespace PalomarKR14.LaneC.Contig
variable {d : ℕ}
@[expose] noncomputable def meanPot (s : ℝ) (f₀ : Phase d → ℝ) (x : Pos d) : ℝ :=
  ∫ y, rieszPotential s (x - y) * (spatialDensityL f₀ y).toReal
end PalomarKR14.LaneC.Contig
end
end
end
section
set_option autoImplicit false
public section
noncomputable section
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal
namespace PalomarKR14.LaneC.Contig
variable {d : ℕ}
@[expose] noncomputable def selfEnergy (s : ℝ) (f₀ : Phase d → ℝ) : ℝ :=
  ∫ x, meanPot s f₀ x * (spatialDensityL f₀ x).toReal
end PalomarKR14.LaneC.Contig
end
end
end
section
set_option autoImplicit false
public section
noncomputable section
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal
namespace PalomarKR14.LaneC.Contig
variable {d : ℕ}
@[expose] noncomputable def modEnergy {N : ℕ} (s : ℝ) (f₀ : Phase d → ℝ) (Z : Config d N) : ℝ :=
  (N : ℝ)⁻¹ * ∑ i : Fin N, ∑ j : Fin N, (if i < j then rieszPotential s ((Z i).1 - (Z j).1) else 0)
    - ∑ i : Fin N, meanPot s f₀ (Z i).1 + N * selfEnergy s f₀ / 2
end PalomarKR14.LaneC.Contig
end
end
end
section
set_option autoImplicit false
public section
noncomputable section
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal
namespace PalomarKR14.LaneC.Contig
variable {d : ℕ}
@[expose] noncomputable def partitionFn (s : ℝ) (f₀ : Phase d → ℝ) (N : ℕ) (β : ℝ) : ℝ≥0∞ :=
  ∫⁻ Z, ENNReal.ofReal (Real.exp (-β * modEnergy s f₀ Z)) ∂(prodLaw f₀ N)
end PalomarKR14.LaneC.Contig
end
end
end
section
set_option autoImplicit false
public section
noncomputable section
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal
namespace PalomarKR14.LaneC.Contig
variable {d : ℕ}
@[expose] noncomputable def modGibbs (s : ℝ) (f₀ : Phase d → ℝ) (N : ℕ) (β : ℝ) :
    Measure (Config d N) :=
  (prodLaw f₀ N).withDensity fun Z =>
    ENNReal.ofReal (Real.exp (-β * modEnergy s f₀ Z)) / partitionFn s f₀ N β
end PalomarKR14.LaneC.Contig
end
end
end
@[expose] public section
noncomputable section
open MeasureTheory Set
open scoped ENNReal NNReal
namespace PalomarKR14
private theorem weighted_iff {d : ℕ} (K : Pos d → Pos d) (w f₀ : Phase d → ℝ) (T : ℝ)
    (f : ℝ → Phase d → ℝ) (Φ : ℝ → Phase d → Phase d) :
    IsWeightedCharSol K w f₀ T f Φ ↔ KineticRiesz.IsWeightedCharSol K w f₀ T f Φ := by
  constructor
  · rintro ⟨ha,hb,hc,hd,he,hf,hg,hh⟩; exact ⟨ha,hb,hc,hd,he,hf,hg,hh⟩
  · rintro ⟨ha,hb,hc,hd,he,hf,hg,hh⟩; exact ⟨ha,hb,hc,hd,he,hf,hg,hh⟩
private theorem tstar_eq {d : ℕ} (K : Pos d → Pos d) (w f₀ : Phase d → ℝ) :
    vlasovTStar K w f₀ = KineticRiesz.vlasovTStar K w f₀ := by
  simp only [vlasovTStar, KineticRiesz.vlasovTStar, weighted_iff]
end PalomarKR14
end
end


section
set_option autoImplicit false
@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal
namespace PalomarKR14
variable {d : ℕ}
open PalomarKR14.LaneC.Contig (IsChaoticM modGibbs)
theorem cor_contig (s : ℝ) (hs0 : 0 ≤ s) (hs : s < (d : ℝ) / 2)
    (f₀ : Phase d → ℝ) (hf₀ : IsProbDensity f₀)
    (hρ : ∃ Mρ : ℝ≥0∞, Mρ < ∞ ∧ ∀ᵐ x : Pos d, spatialDensityL f₀ x ≤ Mρ)
    (hlog : s = 0 → ∃ R : ℝ, ∀ᵐ x : Pos d, R < ‖x‖ → spatialDensityL f₀ x = 0)
    (β : ℕ → ℝ) (B : ℝ) (hβ : ∀ N, 0 ≤ β N ∧ β N ≤ B) :
    (ContiguousTo (fun N => modGibbs s f₀ N (β N)) (prodLaw f₀) ∧
      ContiguousTo (prodLaw f₀) (fun N => modGibbs s f₀ N (β N))) ∧
    ∀ t : ℝ, ∀ ht : 0 ≤ t,
      (∀ N : ℕ,
        AEMeasurable (fun Z => particlePath (odeField s 1) t Z ⟨t, ht, le_rfl⟩) (prodLaw f₀ N) ∧
        AEMeasurable (fun Z => particlePath (odeField s 1) t Z ⟨t, ht, le_rfl⟩)
          (modGibbs s f₀ N (β N))) ∧
      ∀ μ : Measure (Phase d), IsProbabilityMeasure μ →
      (IsChaoticM (fun N => lawAt (odeField s 1) t (prodLaw f₀ N) ⟨t, ht, le_rfl⟩) μ ↔
       IsChaoticM (fun N => lawAt (odeField s 1) t (modGibbs s f₀ N (β N)) ⟨t, ht, le_rfl⟩) μ) :=
  by
    first | exact KineticRiesz.cor_contig | (apply KineticRiesz.cor_contig <;> assumption) | (simp only [PalomarKR14.weighted_iff, PalomarKR14.tstar_eq] at *; apply KineticRiesz.cor_contig <;> assumption)
end PalomarKR14
end
end
end
section
set_option autoImplicit false
@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal
namespace PalomarKR14
theorem cor_weak {d : ℕ} (hd : 2 ≤ d) (s : ℝ) (hs0 : 0 ≤ s) (hs : EqRange d s)
    (K : Pos d → Pos d) (hKreg : ContDiffOn ℝ 2 K {0}ᶜ) (CK : ℝ) (hK : KernelBounds s CK K)
    (w f₀ : Phase d → ℝ) (hw : IsAdmissibleWeight w) (hlen : IsLengthAdmissible w f₀)
    (T : ℝ≥0) (g : ℝ → ProbabilityMeasure (Phase d)) (G : ℝ → Pos d → Pos d)
    (hg : IsDistribSolution f₀ T g G) (hG : IsForceOf K T g G)
    (hρ : (3 ≤ d ∧ ∃ p : ℝ, (1 < p ∧ p ≤ 2 ∧ 2 * (d : ℝ) / (2 * d - s - 2) < p ∧
        ((d : ℝ) - 1) / (d - 1 - s) ≤ p) ∧ SpatialL2Lp T g p) ∨
      (d = 2 ∧ ForceL1W1Inf T G)) :
    ∃ _hT : (T : ℝ≥0∞) < vlasovTStar K w f₀,
      ∃ (f : ℝ → Phase d → ℝ) (Φ : ℝ → Phase d → Phase d), IsWeightedCharSol K w f₀ T f Φ ∧
        (∀ (f' : ℝ → Phase d → ℝ) (Φ' : ℝ → Phase d → Phase d),
          IsWeightedCharSol K w f₀ T f' Φ' → ∀ t ∈ Icc (0 : ℝ) T, f' t = f t ∧ Φ' t = Φ t) ∧
        ∀ t ∈ Icc (0 : ℝ) T,
          (g t : Measure (Phase d)) = volume.withDensity (fun z => ENNReal.ofReal (f t z)) :=
  by
    first | exact KineticRiesz.cor_weak | (apply KineticRiesz.cor_weak <;> assumption) | (simp only [PalomarKR14.weighted_iff, PalomarKR14.tstar_eq] at *; apply KineticRiesz.cor_weak <;> assumption)
end PalomarKR14
end
end
end
section
set_option autoImplicit false
@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal
namespace PalomarKR14
theorem cor_weak_L2 {d : ℕ} (hd : 2 ≤ d) (s : ℝ) (hs0 : 0 ≤ s) (hs : EqRange d s)
    (K : Pos d → Pos d) (hKreg : ContDiffOn ℝ 2 K {0}ᶜ) (CK : ℝ) (hK : KernelBounds s CK K)
    (w f₀ : Phase d → ℝ) (hw : IsAdmissibleWeight w) (hlen : IsLengthAdmissible w f₀)
    (T : ℝ≥0) (g : ℝ → ProbabilityMeasure (Phase d)) (G : ℝ → Pos d → Pos d)
    (hg : IsDistribSolution f₀ T g G) (hG : IsForceOf K T g G)
    (hρ : (3 ≤ d ∧ SpatialL2Lp T g 2) ∨ (d = 2 ∧ ForceL1W1Inf T G)) :
    ∃ _hT : (T : ℝ≥0∞) < vlasovTStar K w f₀,
      ∃ (f : ℝ → Phase d → ℝ) (Φ : ℝ → Phase d → Phase d), IsWeightedCharSol K w f₀ T f Φ ∧
        (∀ (f' : ℝ → Phase d → ℝ) (Φ' : ℝ → Phase d → Phase d),
          IsWeightedCharSol K w f₀ T f' Φ' → ∀ t ∈ Icc (0 : ℝ) T, f' t = f t ∧ Φ' t = Φ t) ∧
        ∀ t ∈ Icc (0 : ℝ) T,
          (g t : Measure (Phase d)) = volume.withDensity (fun z => ENNReal.ofReal (f t z)) :=
  by
    first | exact KineticRiesz.cor_weak_L2 | (apply KineticRiesz.cor_weak_L2 <;> assumption) | (simp only [PalomarKR14.weighted_iff, PalomarKR14.tstar_eq] at *; apply KineticRiesz.cor_weak_L2 <;> assumption)
end PalomarKR14
end
end
end
section
set_option autoImplicit false
@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal
namespace PalomarKR14
theorem cor_weak_conclusions {d : ℕ} (hd : 2 ≤ d) (s : ℝ) (hs0 : 0 ≤ s) (hs : EqRange d s)
    (K : Pos d → Pos d) (hKreg : ContDiffOn ℝ 2 K {0}ᶜ) (CK : ℝ) (hK : KernelBounds s CK K)
    (w f₀ : Phase d → ℝ) (hw : IsAdmissibleWeight w) (hlen : IsLengthAdmissible w f₀)
    (T : ℝ≥0) (g : ℝ → ProbabilityMeasure (Phase d)) (G : ℝ → Pos d → Pos d)
    (hg : IsDistribSolution f₀ T g G) (hG : IsForceOf K T g G)
    (hρ : (3 ≤ d ∧ ∃ p : ℝ, (1 < p ∧ p ≤ 2 ∧ 2 * (d : ℝ) / (2 * d - s - 2) < p ∧
        ((d : ℝ) - 1) / (d - 1 - s) ≤ p) ∧ SpatialL2Lp T g p) ∨
      (d = 2 ∧ ForceL1W1Inf T G)) :
    0 < (T : ℝ) →
    ∀ (Q : (N : ℕ) → Measure (Config d N)), (∀ N, IsProbabilityMeasure (Q N)) →
      ContiguousTo Q (prodLaw f₀) →
    ∃ f : ℝ → Phase d → ℝ, ∃ Φ : ℝ → Phase d → Phase d,
      IsWeightedCharSol K w f₀ T f Φ ∧
      (∀ f' Φ', IsWeightedCharSol K w f₀ T f' Φ' →
        ∀ t ∈ Set.Icc (0 : ℝ) T, f' t = f t ∧ Φ' t = Φ t) ∧
      (∀ t ∈ Icc (0 : ℝ) T, (g t : Measure (Phase d)) =
        volume.withDensity (fun z => ENNReal.ofReal (f t z))) ∧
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
    first | exact KineticRiesz.cor_weak_conclusions | (apply KineticRiesz.cor_weak_conclusions <;> assumption) | (simp only [PalomarKR14.weighted_iff, PalomarKR14.tstar_eq] at *; apply KineticRiesz.cor_weak_conclusions <;> assumption)
end PalomarKR14
end
end
end
