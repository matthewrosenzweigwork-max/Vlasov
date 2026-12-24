module
public import KineticRiesz.Frozen.LaneE.ThmFluct
public import KineticRiesz.Frozen.LaneE.LinBackwardExistsUnique
public import KineticRiesz.Frozen.LaneE.KernelLocallyIntegrable
public import KineticRiesz.Frozen.LaneE.ExistsIsRadialCutoff
public import KineticRiesz.Frozen.LaneE.ExistsIsPhaseCutoff
public import KineticRiesz.Frozen.LaneE.ExistsIsTestFamily
public import KineticRiesz.Frozen.LaneE.ProdLawIsProbabilityMeasure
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
public import Mathlib.Analysis.FunctionalSpaces.BesselPotentialSpace
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Probability.Kernel.CondDistrib
public import Mathlib.Topology.ContinuousMap.SecondCountableSpace
public import Mathlib.MeasureTheory.Function.ContinuousMapDense
public import Mathlib.MeasureTheory.Measure.SeparableMeasure
/-! Statement surface reconstructed from the independently reviewed frozen declarations of the released kinetic Riesz development. Deliberate proof holes occur only at the explicitly compared theorem declarations. Definitions are taken verbatim from the release; Solution imports the unchanged proved declarations. -/
section
set_option autoImplicit false
public section
namespace PalomarKR01
open MeasureTheory
/-- Position space `ℝ^d` (R-1). -/
abbrev Pos (d : ℕ) := EuclideanSpace ℝ (Fin d)
end PalomarKR01
end
end
section
set_option autoImplicit false
public section
namespace PalomarKR01
open MeasureTheory
/-- Phase space `𝔻 = ℝ^d × ℝ^d`, `z = (x, v)` (L119). Product (max) norm, R-2 / W-2. -/
abbrev Phase (d : ℕ) := Pos d × Pos d
end PalomarKR01
end
end
section
set_option autoImplicit false
@[expose] public section
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal
namespace PalomarKR01
/-- Configurations `𝐙 = (Z_1, …, Z_N) ∈ 𝔻^N` (𝔻 at l.119). -/
abbrev Config (d N : ℕ) := Fin N → Phase d
end PalomarKR01
end
end
section
set_option autoImplicit false
@[expose] public section
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal
namespace PalomarKR01
/-- Contiguity (l.166-169); plain measures, so subprobabilities are allowed (l.170). -/
def ContiguousTo {d : ℕ} (G P : (N : ℕ) → Measure (Config d N)) : Prop :=
  ∀ A : (N : ℕ) → Set (Config d N), (∀ N, MeasurableSet (A N)) →
    Tendsto (fun N => P N (A N)) atTop (𝓝 0) → Tendsto (fun N => G N (A N)) atTop (𝓝 0)
end PalomarKR01
end
end
section
set_option autoImplicit false
public section
namespace PalomarKR01
open MeasureTheory
/-- `eq:range` (L241-246), lane D's literal form. `d ≥ 2` (L234) and `s ≥ 0` (L240) are separate
premises at every use; for `d < 2` this predicate is `False`. -/
@[expose] def EqRange (d : ℕ) (s : ℝ) : Prop :=
  (d = 2 ∧ s < 5 - Real.sqrt 22) ∨ (d = 3 ∧ s ≤ 0.902) ∨ (d = 4 ∧ s ≤ 1.455) ∨
    (5 ≤ d ∧ s < ((d : ℝ) - 1) / 2)
end PalomarKR01
end
end
section
set_option autoImplicit false
public section
namespace PalomarKR01
open MeasureTheory Set
open scoped ENNReal NNReal
/-- `eq:weight` (L183-188): positive `C²` weight, `|∇w| + |∇²w| ≤ C w`, `∫ (1+|v|²) w < ∞`. -/
@[expose] def IsAdmissibleWeight {d : ℕ} (w : Phase d → ℝ) : Prop :=
  (∀ z, 0 < w z) ∧ ContDiff ℝ 2 w ∧
  (∃ C : ℝ, ∀ z, ‖fderiv ℝ w z‖ + ‖iteratedFDeriv ℝ 2 w z‖ ≤ C * w z) ∧
  Integrable (fun z : Phase d => (1 + ‖z.2‖ ^ 2) * w z)
end PalomarKR01
end
end
section
set_option autoImplicit false
public section
namespace PalomarKR01
open MeasureTheory
/-- Probability density on phase space. -/
@[expose] def IsProbDensity {d : ℕ} (f₀ : Phase d → ℝ) : Prop :=
  (∀ z, 0 ≤ f₀ z) ∧ Integrable f₀ ∧ ∫ z, f₀ z = 1
end PalomarKR01
end
end
section
set_option autoImplicit false
public section
namespace PalomarKR01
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
end PalomarKR01
end
end
section
set_option autoImplicit false
@[expose] public section
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal
namespace PalomarKR01
/-- Pair field `𝐙 ↦ (v_i, c ∑_{j ≠ i} K(x_i - x_j))_i`. -/
noncomputable def pairField {d N : ℕ} (c : ℝ) (K : Pos d → Pos d) (Z : Config d N) : Config d N :=
  fun i => ((Z i).2, c • ∑ j ∈ Finset.univ.filter (· ≠ i), K ((Z i).1 - (Z j).1))
end PalomarKR01
end
end
section
set_option autoImplicit false
@[expose] public section
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal
namespace PalomarKR01
/-- eq:newton (l.158-160): normalization `1/(N-1)`, general force `K`. -/
noncomputable def newtonField {d N : ℕ} (K : Pos d → Pos d) : Config d N → Config d N :=
  pairField ((N : ℝ) - 1)⁻¹ K
end PalomarKR01
end
end
section
set_option autoImplicit false
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology SchwartzMap BesselPotentialSpace Set
open scoped ENNReal NNReal
namespace PalomarKR01
/-- [BDJ26, Def. A.1(i)], `α = 0`: given `T` and `ΦT ∈ L^∞(D^N)`, `Φ` is a global bounded weak
solution on `(-∞,T]` of the backward Liouville equation (A.1) with the `1/(N-1)` normalization and
final data `ΦT`: `Φ ∈ L^∞((-∞,T] × D^N) ∩ C_{w*}(-∞,T; L^∞(D^N))`,
`‖Φ‖_{L^∞((-∞,T]×D^N)} ≤ ‖ΦT‖_{L^∞(D^N)}`, and (A.1) holds in the distributional sense against every
`G ∈ C_c^∞((-∞,T] × D^N)`. Scalar field `𝕜 = ℝ` (BDJ) or `ℂ` (DJ26b B.1(iv)).
`K ∈ L¹_loc` is BDJ's standing assumption; here it is a proved fact (node `kernel_locallyIntegrable`),
not part of the predicate. -/
def IsBackwardWeakSol {d N : ℕ} {𝕜 : Type*} [RCLike 𝕜] (K : Pos d → Pos d) (T : ℝ)
    (ΦT : Config d N → 𝕜) (Φ : ℝ → Config d N → 𝕜) : Prop :=
  (AEStronglyMeasurable ΦT volume ∧ eLpNorm ΦT ∞ volume < ∞) ∧
  AEStronglyMeasurable (Function.uncurry Φ) ((volume.restrict (Iic T)).prod volume) ∧
  eLpNorm (Function.uncurry Φ) ∞ ((volume.restrict (Iic T)).prod volume) ≤ eLpNorm ΦT ∞ volume ∧
  (∀ t ∈ Iic T, AEStronglyMeasurable (Φ t) volume ∧ eLpNorm (Φ t) ∞ volume < ∞) ∧
  (∀ ψ : Config d N → 𝕜, Integrable ψ →
    ContinuousOn (fun t => ∫ Z, ψ Z * Φ t Z) (Iic T)) ∧
  Φ T =ᵐ[volume] ΦT ∧
  ∀ G : ℝ × Config d N → ℝ, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) G → HasCompactSupport G →
    Integrable (fun p : ℝ × Config d N => (fderiv ℝ G p (1, newtonField K p.2) : 𝕜) * Φ p.1 p.2)
      ((volume.restrict (Iic T)).prod volume) ∧
    (∫ p, (fderiv ℝ G p (1, newtonField K p.2) : 𝕜) * Φ p.1 p.2
        ∂((volume.restrict (Iic T)).prod volume)) - ∫ Z, (G (T, Z) : 𝕜) * ΦT Z = 0
end PalomarKR01
end
end
end
section
set_option autoImplicit false
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology SchwartzMap BesselPotentialSpace Set
open scoped ENNReal NNReal
namespace PalomarKR01
/-- `h` is symmetric under permutations of the particle labels (as an a.e. class). -/
def IsSymmFn {d N : ℕ} {β : Type*} (h : Config d N → β) : Prop :=
  ∀ σ : Equiv.Perm (Fin N), (fun Z => h (Z ∘ σ)) =ᵐ[volume] h
end PalomarKR01
end
end
end
section
set_option autoImplicit false
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology SchwartzMap BesselPotentialSpace Set
open scoped ENNReal NNReal
namespace PalomarKR01
/-- [BDJ26, Def. A.1(ii)], `α = 0`: `F ∈ L^∞_loc(ℝ_+; L¹(D^N))` is a global weak duality solution of the
Liouville equation with initial data `F0 ∈ L¹(D^N)`: `F ∈ C(ℝ_+; wL¹_loc(D^N))` and for every `T > 0`
and `ΦT ∈ L^∞(D^N)` there is a global bounded weak backward solution with final data `ΦT` such that
`∫ ΦT F(T) = ∫ Φ(0) F0` (A.2). -/
def IsWeakDualitySol {d N : ℕ} (K : Pos d → Pos d) (F0 : Config d N → ℝ)
    (F : ℝ → Config d N → ℝ) : Prop :=
  Integrable F0 ∧
  (∀ t ∈ Ici (0 : ℝ), Integrable (F t)) ∧
  (∀ T : ℝ, ∃ C : ℝ≥0∞, C < ∞ ∧ ∀ t ∈ Icc 0 T, eLpNorm (F t) 1 volume ≤ C) ∧
  (∀ φ : Config d N → ℝ, Measurable φ → (∃ C : ℝ, ∀ Z, |φ Z| ≤ C) → HasCompactSupport φ →
    ContinuousOn (fun t => ∫ Z, φ Z * F t Z) (Ici 0)) ∧
  ∀ T : ℝ, 0 < T → ∀ ΦT : Config d N → ℝ, AEStronglyMeasurable ΦT volume →
    eLpNorm ΦT ∞ volume < ∞ →
    ∃ Φ : ℝ → Config d N → ℝ, IsBackwardWeakSol K T ΦT Φ ∧
      ∫ Z, ΦT Z * F T Z = ∫ Z, Φ 0 Z * F0 Z
end PalomarKR01
end
end
end
section
set_option autoImplicit false
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology SchwartzMap BesselPotentialSpace Set
open scoped ENNReal NNReal
namespace PalomarKR01
/-- [BDJ26, after Def. A.1]: for symmetric `F0`, `F` is a symmetric weak duality solution if `F(t)` is
symmetric for all `t` and for every `T` and symmetric final data the dual solution in (ii) can be
chosen symmetric. -/
def IsSymmWeakDualitySol {d N : ℕ} (K : Pos d → Pos d) (F0 : Config d N → ℝ)
    (F : ℝ → Config d N → ℝ) : Prop :=
  IsWeakDualitySol K F0 F ∧ IsSymmFn F0 ∧ (∀ t ∈ Ici (0 : ℝ), IsSymmFn (F t)) ∧
  ∀ T : ℝ, 0 < T → ∀ ΦT : Config d N → ℝ, AEStronglyMeasurable ΦT volume →
    eLpNorm ΦT ∞ volume < ∞ → IsSymmFn ΦT →
    ∃ Φ : ℝ → Config d N → ℝ, IsBackwardWeakSol K T ΦT Φ ∧ (∀ t ∈ Iic T, IsSymmFn (Φ t)) ∧
      ∫ Z, ΦT Z * F T Z = ∫ Z, Φ 0 Z * F0 Z
end PalomarKR01
end
end
end
section
set_option autoImplicit false
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology SchwartzMap BesselPotentialSpace Set
open scoped ENNReal NNReal
namespace PalomarKR01
/-- [DJ26b, Def. B.1], standing data: `F ∈ L^∞(ℝ_+; L¹_+(D^N))` is a symmetric global weak duality
solution in the sense of [BDJ26, App. A] with initial condition `F0 ∈ P ∩ L¹(D^N)`. -/
def IsDJBaseSol {d N : ℕ} (K : Pos d → Pos d) (F0 : Config d N → ℝ)
    (F : ℝ → Config d N → ℝ) : Prop :=
  IsSymmWeakDualitySol K F0 F ∧
  (∀ t ∈ Ici (0 : ℝ), 0 ≤ᵐ[volume] F t) ∧
  (∃ C : ℝ≥0∞, C < ∞ ∧ ∀ t ∈ Ici (0 : ℝ), eLpNorm (F t) 1 volume ≤ C) ∧
  0 ≤ᵐ[volume] F0 ∧ ∫ Z, F0 Z = 1
end PalomarKR01
end
end
end
section
set_option autoImplicit false
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology SchwartzMap BesselPotentialSpace Set
open scoped ENNReal NNReal
namespace PalomarKR01
/-- [DJ26b, Def. B.1]: `Γ` is a consistent multi-time weak-duality extension of `F`: nonnegative
finite measures `Γ^{t_1..t_m}` on `(D^N)^m`, `0 ≤ t_1 < … < t_m`, `m ≥ 1` (`Γ m t` is constrained only
for such `m, t`), with (i) one-time laws, (ii) exchangeability, (iii) consistency (B.1), and
(iv) iterated duality with `ℂ`-valued symmetric `h_j ∈ C_b(D^N; ℂ)`, recursive final data (B.2) and
(B.3). Finite, not probability, measures (mass loss allowed). -/
def IsMultiTimeExtension {d N : ℕ} (K : Pos d → Pos d) (F0 : Config d N → ℝ)
    (F : ℝ → Config d N → ℝ) (Γ : (m : ℕ) → (Fin m → ℝ) → Measure (Fin m → Config d N)) :
    Prop :=
  IsDJBaseSol K F0 F ∧
  (∀ (m : ℕ) (t : Fin m → ℝ), 1 ≤ m → StrictMono t → (∀ j, 0 ≤ t j) →
    IsFiniteMeasure (Γ m t)) ∧
  (∀ t : ℝ, 0 ≤ t →
    (Γ 1 (fun _ => t)).map (fun Y => Y 0) =
      volume.withDensity (fun Z => ENNReal.ofReal (F t Z))) ∧
  (∀ (m : ℕ) (t : Fin m → ℝ), 1 ≤ m → StrictMono t → (∀ j, 0 ≤ t j) →
    ∀ σ : Equiv.Perm (Fin N), (Γ m t).map (fun Y j => Y j ∘ σ) = Γ m t) ∧
  (∀ (m m' : ℕ) (t : Fin m → ℝ) (e : Fin m' ↪o Fin m), 1 ≤ m' → StrictMono t →
    (∀ j, 0 ≤ t j) → (Γ m t).map (fun Y => Y ∘ e) ≤ Γ m' (t ∘ e)) ∧
  ∀ (m : ℕ) (t : Fin m → ℝ) (h : Fin m → BoundedContinuousFunction (Config d N) ℂ)
    (hm : 1 ≤ m), StrictMono t → (∀ j, 0 ≤ t j) → (∀ j (σ : Equiv.Perm (Fin N)) Z,
      h j (Z ∘ σ) = h j Z) →
    ∃ Φ : Fin m → ℝ → Config d N → ℂ,
      (∀ j, ∀ r ∈ Iic (t j), IsSymmFn (Φ j r)) ∧
      (∀ j : Fin m, IsBackwardWeakSol K (t j)
        (fun Z => if hj : (j : ℕ) + 1 < m then h j Z * Φ ⟨(j : ℕ) + 1, hj⟩ (t j) Z else h j Z)
        (Φ j)) ∧
      ∫ Y, ∏ j, h j (Y j) ∂(Γ m t) = ∫ Z, Φ ⟨0, hm⟩ 0 Z * (F0 Z : ℂ)
end PalomarKR01
end
end
end
section
set_option autoImplicit false
public section
namespace PalomarKR01
open MeasureTheory Set
open scoped ENNReal NNReal
/-- `eq:vlasov` (L162-164): `F(x) = ∫_𝔻 K(x - y) f(y, w) dy dw`. -/
@[expose] noncomputable def vlasovForce {d : ℕ} (K : Pos d → Pos d) (f : Phase d → ℝ)
    (x : Pos d) : Pos d :=
  ∫ p, f p • K (x - p.1)
end PalomarKR01
end
end
section
set_option autoImplicit false
public section
namespace PalomarKR01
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
end PalomarKR01
end
end
section
set_option autoImplicit false
public section
namespace PalomarKR01
open MeasureTheory Set
open scoped ENNReal NNReal
/-- Sheared weight `w_t(x, v) = w(x - t v, v)` (L228). -/
@[expose] def shearWeight {d : ℕ} (w : Phase d → ℝ) (t : ℝ) (z : Phase d) : ℝ :=
  w (z.1 - t • z.2, z.2)
end PalomarKR01
end
end
section
set_option autoImplicit false
public section
namespace PalomarKR01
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
end PalomarKR01
end
end
section
set_option autoImplicit false
public section
namespace PalomarKR01
open MeasureTheory
/-- `eq:K` (L236-239): for `j = 0,1,2`, `|∇^j K(y)| ≤ C_K |y|^{-1-s-j}` for `0 < |y| ≤ 1`, and
`sup_{|y| ≥ 1} |∇^j K(y)| ≤ C_K`. The regularity `K ∈ C²(ℝ^d∖{0})` is a separate premise. -/
@[expose] def KernelBounds {d : ℕ} (s CK : ℝ) (K : Pos d → Pos d) : Prop :=
  ∀ j : ℕ, j ≤ 2 →
    (∀ y : Pos d, 0 < ‖y‖ → ‖y‖ ≤ 1 →
      ‖iteratedFDeriv ℝ j K y‖ ≤ CK * ‖y‖ ^ (-(1 + s + j))) ∧
    (∀ y : Pos d, 1 ≤ ‖y‖ → ‖iteratedFDeriv ℝ j K y‖ ≤ CK)
end PalomarKR01
end
end
section
set_option autoImplicit false
@[expose] public section
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal
namespace PalomarKR01
/-- The measure with density `f` (identification of l.119). -/
noncomputable def densMeas {d : ℕ} (f : Phase d → ℝ) : Measure (Phase d) :=
  volume.withDensity fun z => ENNReal.ofReal (f z)
end PalomarKR01
end
end
section
set_option autoImplicit false
@[expose] public section
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal
namespace PalomarKR01
/-- `f^{⊗N}` as a measure on `𝔻^N` (`P_t = f_t^{⊗N}`, l.166). -/
noncomputable def prodLaw {d : ℕ} (f : Phase d → ℝ) (N : ℕ) : Measure (Config d N) :=
  Measure.pi fun _ : Fin N => densMeas f
end PalomarKR01
end
end
section
set_option autoImplicit false
public section
namespace PalomarKR01
open MeasureTheory Set
open scoped ENNReal NNReal
/-- `T_*` (L228-232): sup of the horizons `T` carrying a class solution on `[0,T]`.
The supremum ranges over solutions `IsWeightedCharSol` with these initial data. -/
@[expose] noncomputable def vlasovTStar {d : ℕ} (K : Pos d → Pos d) (w f₀ : Phase d → ℝ) :
    ℝ≥0∞ :=
  ⨆ (T : ℝ≥0) (_ : ∃ f Φ, IsWeightedCharSol K w f₀ T f Φ), (T : ℝ≥0∞)
end PalomarKR01
end
end
section
set_option autoImplicit false
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology SchwartzMap BesselPotentialSpace Set
open scoped ENNReal NNReal
namespace PalomarKR01
/-- Euclidean `ℝ^{2d}`, the carrier of `H^{-q}(𝔻)`. -/
abbrev Fluct.PhaseE (d : ℕ) := EuclideanSpace ℝ (Fin (d + d))
end PalomarKR01
end
end
end
section
set_option autoImplicit false
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology SchwartzMap BesselPotentialSpace Set
open scoped ENNReal NNReal
namespace PalomarKR01
/-- `H^{-q}(𝔻)` (l.3214). -/
abbrev Fluct.Hq (d : ℕ) (q : ℝ) := H^{-q}(PhaseE d)
end PalomarKR01
end
end
end
section
set_option autoImplicit false
public section
namespace PalomarKR01
open MeasureTheory
/-- R-E4: the canonical linear isometric equivalence between phase space with its Euclidean
`ℝ^{2d}` structure, `WithLp 2 (Phase d)` (the norm `(|x|² + |v|²)^{1/2}`), and
`EuclideanSpace ℝ (Fin (d + d))`, with `x ↦` the first `d` coordinates and `v ↦` the last `d`
(`Fin.append` order via `finSumFinEquiv`). It is built from Mathlib's `PiLp.sumPiLpEquivProdLpPiLp`
and `LinearIsometryEquiv.piLpCongrLeft`. The bare carrier `Phase d` keeps the max norm (R-1, R-2), so the
isometry is stated on `WithLp 2 (Phase d)`. As a linear map it is the identity on coordinates. -/
@[expose] noncomputable def phaseEuclidEquiv (d : ℕ) :
    WithLp 2 (Phase d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (d + d)) :=
  (PiLp.sumPiLpEquivProdLpPiLp (𝕜 := ℝ) 2 (fun _ : Fin d ⊕ Fin d => ℝ)).symm.trans
    (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ finSumFinEquiv)
end PalomarKR01
end
end
section
set_option autoImplicit false
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology SchwartzMap BesselPotentialSpace Set
open scoped ENNReal NNReal
namespace PalomarKR01
/-- Linear identification `𝔻 → ℝ^{2d}` (`phaseEuclidEquiv` composed with `WithLp.toLp`). -/
def Fluct.toE (d : ℕ) : Phase d ≃L[ℝ] PhaseE d :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ (Pos d) (Pos d)).symm.trans
    (phaseEuclidEquiv d).toContinuousLinearEquiv
end PalomarKR01
end
end
end
section
set_option autoImplicit false
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology SchwartzMap BesselPotentialSpace Set
open scoped ENNReal NNReal
namespace PalomarKR01
/-- A real `C_c^∞` test on `𝔻`, as a complex Schwartz function on `ℝ^{2d}`. -/
def Fluct.realTest {d : ℕ} (g : Phase d → ℝ) (hg : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) g)
    (hc : HasCompactSupport g) : 𝓢(PhaseE d, ℂ) :=
  ((hc.comp_homeomorph (toE d).symm.toHomeomorph).comp_left Complex.ofReal_zero).toSchwartzMap
    (Complex.ofRealCLM.contDiff.comp (hg.comp (toE d).symm.contDiff))
end PalomarKR01
end
end
end
section
set_option autoImplicit false
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology SchwartzMap BesselPotentialSpace Set
open scoped ENNReal NNReal
namespace PalomarKR01
/-- Real pairing of a tempered distribution with a test (A8). -/
def Fluct.pairing {d : ℕ} (u : 𝓢'(PhaseE d, ℂ)) (φ : 𝓢(PhaseE d, ℂ)) : ℝ := (u φ).re
end PalomarKR01
end
end
end
section
set_option autoImplicit false
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology SchwartzMap BesselPotentialSpace Set
open scoped ENNReal NNReal
namespace PalomarKR01
/-- `[0,t]`-valued clamp of a real time (identity on `[0,t]`). -/
def Fluct.clampSub {T : ℝ≥0} (t : Icc (0 : ℝ) T) (b : ℝ) : Icc (0 : ℝ) t :=
  projIcc (0 : ℝ) (t : ℝ) t.2.1 b
end PalomarKR01
end
end
end
section
set_option autoImplicit false
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology SchwartzMap BesselPotentialSpace Set
open scoped ENNReal NNReal
namespace PalomarKR01
/-- `[0,T]`-valued clamp of a real time (identity on `[0,T]`). -/
def Fluct.clampT (T : ℝ≥0) (b : ℝ) : Icc (0 : ℝ) T := projIcc (0 : ℝ) (T : ℝ) T.2 b
end PalomarKR01
end
end
end
section
set_option autoImplicit false
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology SchwartzMap BesselPotentialSpace Set
open scoped ENNReal NNReal
namespace PalomarKR01
/-- `B_a h(z) = -∫ K(x'-x)·∇_{v'} f_a(z') h(z') dz'`. -/
def Fluct.linSource {d : ℕ} (K : Pos d → Pos d) (fa h : Phase d → ℝ) (z : Phase d) : ℝ :=
  -∫ z', fderiv ℝ fa z' (0, K (z'.1 - z.1)) * h z'
end PalomarKR01
end
end
end
section
set_option autoImplicit false
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology SchwartzMap BesselPotentialSpace Set
open scoped ENNReal NNReal
namespace PalomarKR01
/-- Duhamel characterization (A9) of `a ↦ U_{a,t} g` on `[0,t]`, for a solution `f` and its two-time
flow `Zf` (`Zf b a z = Z_{b,a}(z)`) on `[0,T]`. -/
def Fluct.BackwardSolves {d : ℕ} (K : Pos d → Pos d) (T : ℝ≥0) (f : Icc (0 : ℝ) T → Phase d → ℝ)
    (Zf : Icc (0 : ℝ) T → Icc (0 : ℝ) T → Phase d → Phase d) (t : Icc (0 : ℝ) T)
    (g : Phase d → ℝ) (G : Icc (0 : ℝ) t → Phase d → ℝ) : Prop :=
  (∀ a, ContDiff ℝ 1 (G a)) ∧
  (∃ C : ℝ, ∀ a z, |G a z| ≤ C ∧ ‖fderiv ℝ (G a) z‖ ≤ C) ∧
  Measurable (Function.uncurry G) ∧
  ∀ (a : Icc (0 : ℝ) t) (z : Phase d),
    (∀ b ∈ Icc (a : ℝ) t, Integrable (fun z' =>
      fderiv ℝ (f (clampT T b)) z'
          (0, K (z'.1 - (Zf (clampT T b) (clampT T a) z).1)) *
        G (clampSub t b) z')) ∧
    IntervalIntegrable (fun b => linSource K (f (clampT T b)) (G (clampSub t b))
      (Zf (clampT T b) (clampT T a) z)) volume a t ∧
    G a z = g (Zf t (clampT T a) z) +
      ∫ b in (a : ℝ)..t, linSource K (f (clampT T b)) (G (clampSub t b))
        (Zf (clampT T b) (clampT T a) z)
end PalomarKR01
end
end
end
section
set_option autoImplicit false
@[expose] public section
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal
namespace PalomarKR01
/-- Distinct positions (`Ω_N`, l.971). -/
def NoCollision {d N : ℕ} (Z : Config d N) : Prop :=
  ∀ i j, i ≠ j → (Z i).1 ≠ (Z j).1
end PalomarKR01
end
end
section
set_option autoImplicit false
@[expose] public section
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal
namespace PalomarKR01
/-- `z` is a classical collision-free solution of `ż = F(z)` on `[0,T]` with `z 0 = Z₀`. -/
def IsCFSolution {d N : ℕ} (F : Config d N → Config d N) (T : ℝ) (Z₀ : Config d N)
    (z : ℝ → Config d N) : Prop :=
  z 0 = Z₀ ∧ (∀ t ∈ Icc (0 : ℝ) T, NoCollision (z t)) ∧
    ∀ t ∈ Icc (0 : ℝ) T, HasDerivWithinAt z (F (z t)) (Icc 0 T) t
end PalomarKR01
end
end
section
set_option autoImplicit false
@[expose] public section
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal
namespace PalomarKR01
/-- Existence together with uniqueness on `[0,T]` (the guard of `particlePath`).
For fields locally Lipschitz on `Ω_N` it is equivalent to `SurvivesOn`
(admission obligation `survivesUniquelyOn_iff_survivesOn`). -/
def SurvivesUniquelyOn {d N : ℕ} (F : Config d N → Config d N) (T : ℝ) (Z₀ : Config d N) : Prop :=
  ∃ z, IsCFSolution F T Z₀ z ∧ ∀ z', IsCFSolution F T Z₀ z' → EqOn z z' (Icc 0 T)
end PalomarKR01
end
end
section
set_option autoImplicit false
@[expose] public section
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal
namespace PalomarKR01
/-- The particle path on `[0,T]`: the unique collision-free solution, and the whole path equal to
zero otherwise (l.268, ruling R-B1). -/
noncomputable def particlePath {d N : ℕ} (F : Config d N → Config d N) (T : ℝ)
    (Z₀ : Config d N) : Icc (0 : ℝ) T → Config d N :=
  open Classical in
  if h : SurvivesUniquelyOn F T Z₀ then fun t => Classical.choose h t else fun _ => 0
end PalomarKR01
end
end
section
set_option autoImplicit false
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology SchwartzMap BesselPotentialSpace Set
open scoped ENNReal NNReal
namespace PalomarKR01
/-- `ζ_N(t)` tested against `φ`, along the `1/(N-1)` particle path; whole path zero on breakdown
(l.3208-3209). -/
def Fluct.empFluct {d : ℕ} (K : Pos d → Pos d) (f : ℝ → Phase d → ℝ) (T : ℝ≥0) (N : ℕ)
    (Z : Config d N) (t : Icc (0 : ℝ) T) (φ : 𝓢(PhaseE d, ℂ)) : ℂ :=
  open Classical in
  if SurvivesUniquelyOn (newtonField K) T Z then
    ((Real.sqrt N)⁻¹ : ℂ) * ∑ i, (φ (toE d (particlePath (newtonField K) T Z t i)) -
      ∫ y, φ (toE d y) * (f t y : ℂ))
  else 0
end PalomarKR01
end
end
end
section
set_option autoImplicit false
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology SchwartzMap BesselPotentialSpace Set
open scoped ENNReal NNReal
namespace PalomarKR01
/-- Fixed-time fluctuation `N^{-1/2} ∑_i (δ_{Z_i} - f_t)` of a configuration, tested against `φ`. -/
def Fluct.configFluct {d : ℕ} (f : ℝ → Phase d → ℝ) (N : ℕ) (t : ℝ) (Z : Config d N)
    (φ : 𝓢(PhaseE d, ℂ)) : ℂ :=
  ((Real.sqrt N)⁻¹ : ℂ) * ∑ i, (φ (toE d (Z i)) - ∫ y, φ (toE d y) * (f t y : ℂ))
end PalomarKR01
end
end
end
section
set_option autoImplicit false
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology SchwartzMap BesselPotentialSpace Set
open scoped ENNReal NNReal
namespace PalomarKR01
/-- Initial fluctuation at the original points (l.3210). -/
def Fluct.initFluct {d : ℕ} (f₀ : Phase d → ℝ) (N : ℕ) (g : Phase d → ℝ) (Z : Config d N) : ℝ :=
  (Real.sqrt N)⁻¹ * ∑ i, (g (Z i) - ∫ y, g y * f₀ y)
end PalomarKR01
end
end
end
section
set_option autoImplicit false
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology SchwartzMap BesselPotentialSpace Set
open scoped ENNReal NNReal
namespace PalomarKR01
/-- Covariance of the i.i.d. limit (l.3221-3222). -/
def Fluct.fluctCov {d : ℕ} (f₀ u u' : Phase d → ℝ) : ℝ :=
  (∫ z, u z * u' z * f₀ z) - (∫ z, u z * f₀ z) * (∫ z, u' z * f₀ z)
end PalomarKR01
end
end
end
@[expose] public section
noncomputable section
open MeasureTheory Set
open scoped ENNReal NNReal
namespace PalomarKR01
private theorem weighted_iff {d : ℕ} (K : Pos d → Pos d) (w f₀ : Phase d → ℝ) (T : ℝ)
    (f : ℝ → Phase d → ℝ) (Φ : ℝ → Phase d → Phase d) :
    IsWeightedCharSol K w f₀ T f Φ ↔ KineticRiesz.IsWeightedCharSol K w f₀ T f Φ := by
  constructor
  · rintro ⟨ha,hb,hc,hd,he,hf,hg,hh⟩; exact ⟨ha,hb,hc,hd,he,hf,hg,hh⟩
  · rintro ⟨ha,hb,hc,hd,he,hf,hg,hh⟩; exact ⟨ha,hb,hc,hd,he,hf,hg,hh⟩
private theorem tstar_eq {d : ℕ} (K : Pos d → Pos d) (w f₀ : Phase d → ℝ) :
    vlasovTStar K w f₀ = KineticRiesz.vlasovTStar K w f₀ := by
  simp only [vlasovTStar, KineticRiesz.vlasovTStar, weighted_iff]
end PalomarKR01
end
end


section
set_option autoImplicit false
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology SchwartzMap BesselPotentialSpace Set
open scoped ENNReal NNReal
namespace PalomarKR01
open Fluct
theorem thm_fluct {d : ℕ} (hd : 2 ≤ d) (K : Pos d → Pos d) (hK2 : ContDiffOn ℝ 2 K {0}ᶜ)
    (s CK : ℝ) (hs : 0 ≤ s) (hKb : KernelBounds s CK K) (hr : EqRange d s)
    (w f₀ : Phase d → ℝ) (hw : IsAdmissibleWeight w) (hf : IsLengthAdmissible w f₀)
    (T : ℝ≥0) (hT0 : 0 < T) (hT : (T : ℝ≥0∞) < vlasovTStar K w f₀)
    (Q : (N : ℕ) → Measure (Config d N)) [∀ N, IsProbabilityMeasure (Q N)]
    (hQ : ContiguousTo Q (fun N => prodLaw f₀ N))
    (hinit : ∀ (m : ℕ) (g : Fin m → Phase d → ℝ),
      (∀ k, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (g k)) → (∀ k, HasCompactSupport (g k)) →
      ∃ (Ω₀ : Type) (_ : MeasurableSpace Ω₀) (P₀ : Measure Ω₀) (_ : IsProbabilityMeasure P₀)
        (Y : Ω₀ → (Fin m → ℝ)),
        TendstoInDistribution (fun N Z k => initFluct f₀ N (g k) Z) atTop Y Q P₀)
    (q : ℝ) (hq : (d : ℝ) < q) :
    ∃ (f : ℝ → Phase d → ℝ) (Φ : ℝ → Phase d → Phase d), IsWeightedCharSol K w f₀ T f Φ ∧
      (∀ f' Φ', IsWeightedCharSol K w f₀ T f' Φ' → ∀ t ∈ Icc (0 : ℝ) T, f' t = f t ∧ Φ' t = Φ t) ∧
    ∃ Zf : Icc (0 : ℝ) T → Icc (0 : ℝ) T → Phase d → Phase d,
      IsVlasovTwoTimeFlowOn K T (fun t => f t) Zf ∧
      (∀ Z', IsVlasovTwoTimeFlowOn K T (fun t => f t) Z' → Z' = Zf) ∧
    ∃ ζN : (N : ℕ) → Config d N → C(Icc (0 : ℝ) T, Hq d q),
      (∀ N Z t φ, ((ζN N Z t : Hq d q) : 𝓢'(PhaseE d, ℂ)) φ = empFluct K f T N Z t φ) ∧
    ∃ ηN : (N : ℕ) → Icc (0 : ℝ) T → Config d N → Hq d q,
      (∀ N t, Continuous (ηN N t)) ∧
      (∀ N t Z φ, ((ηN N t Z : Hq d q) : 𝓢'(PhaseE d, ℂ)) φ = configFluct f N t Z φ) ∧
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (ζ : Ω → C(Icc (0 : ℝ) T, Hq d q)),
      -- C1
      TendstoInDistribution ζN atTop ζ Q P ∧
      -- C2
      (∀ (t : Icc (0 : ℝ) T) (g : Phase d → ℝ) (hg : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) g)
          (hgc : HasCompactSupport g),
        ∃ G : Icc (0 : ℝ) t → Phase d → ℝ, BackwardSolves K T (fun t => f t) Zf t g G ∧
          (∀ G', BackwardSolves K T (fun t => f t) Zf t g G' → G' = G) ∧
          (∃ u : ℕ → Phase d → ℝ, (∀ j, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (u j)) ∧
            (∀ j, HasCompactSupport (u j)) ∧
            Tendsto (fun j => eLpNorm (fun z => u j z - G ⟨0, le_rfl, t.2.1⟩ z) 2 (densMeas f₀))
              atTop (𝓝 0)) ∧
          ∀ (u : ℕ → Phase d → ℝ) (hu : ∀ j, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (u j))
            (huc : ∀ j, HasCompactSupport (u j)),
            Tendsto (fun j => eLpNorm (fun z => u j z - G ⟨0, le_rfl, t.2.1⟩ z) 2 (densMeas f₀))
              atTop (𝓝 0) →
            TendstoInMeasure P
              (fun j ω => pairing ((ζ ω ⟨0, le_rfl, T.2⟩ : Hq d q) : 𝓢'(PhaseE d, ℂ))
                (realTest (u j) (hu j) (huc j)))
              atTop
              (fun ω => pairing ((ζ ω t : Hq d q) : 𝓢'(PhaseE d, ℂ)) (realTest g hg hgc))) ∧
      -- C3 (i.i.d. data)
      ((∀ N, Q N = prodLaw f₀ N) →
        ∀ (m : ℕ) (t : Fin m → Icc (0 : ℝ) T) (g : Fin m → Phase d → ℝ)
          (hg : ∀ k, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (g k)) (hgc : ∀ k, HasCompactSupport (g k)),
          ∃ G : (k : Fin m) → Icc (0 : ℝ) (t k) → Phase d → ℝ,
            (∀ k, BackwardSolves K T (fun t => f t) Zf (t k) (g k) (G k) ∧
              ∀ G', BackwardSolves K T (fun t => f t) Zf (t k) (g k) G' → G' = G k) ∧
            (Matrix.of fun k l =>
              fluctCov f₀ (G k ⟨0, le_rfl, (t k).2.1⟩) (G l ⟨0, le_rfl, (t l).2.1⟩)).PosSemidef ∧
            P.map (fun ω => WithLp.toLp 2 (fun k =>
                pairing ((ζ ω (t k) : Hq d q) : 𝓢'(PhaseE d, ℂ)) (realTest (g k) (hg k) (hgc k)))) =
              multivariateGaussian 0 (Matrix.of fun k l =>
                fluctCov f₀ (G k ⟨0, le_rfl, (t k).2.1⟩) (G l ⟨0, le_rfl, (t l).2.1⟩))) ∧
      -- C4 (DJ26b Def. B.1 extensions, same ζ)
      (∀ (F0 : (N : ℕ) → Config d N → ℝ) (F : (N : ℕ) → ℝ → Config d N → ℝ)
          (Γ : (N : ℕ) → (m : ℕ) → (Fin m → ℝ) → Measure (Fin m → Config d N)),
        (∀ N, Q N = volume.withDensity (fun Z => ENNReal.ofReal (F0 N Z))) →
        (∀ N, IsMultiTimeExtension K (F0 N) (F N) (Γ N)) →
        ∀ (m : ℕ) (t : Fin m → Icc (0 : ℝ) T), 1 ≤ m → StrictMono t →
          ∀ φ : BoundedContinuousFunction (Fin m → Hq d q) ℝ,
            Tendsto (fun N => ∫ Y, φ (fun j => ηN N (t j) (Y j)) ∂(Γ N m (fun j => (t j : ℝ))))
              atTop (𝓝 (∫ ω, φ (fun j => ζ ω (t j)) ∂P))) :=
  by
    first | exact KineticRiesz.thm_fluct | (apply KineticRiesz.thm_fluct <;> assumption) | (simp only [PalomarKR01.weighted_iff, PalomarKR01.tstar_eq] at *; apply KineticRiesz.thm_fluct <;> assumption)
end PalomarKR01
end
end
end
section
set_option autoImplicit false
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology SchwartzMap BesselPotentialSpace Set
open scoped ENNReal NNReal
namespace PalomarKR01
open Fluct
/-- Internal node (well-posedness of eq:backlin, proof l.3237-3265). -/
theorem linBackward_existsUnique {d : ℕ} (hd : 2 ≤ d) {K : Pos d → Pos d}
    (hK2 : ContDiffOn ℝ 2 K {0}ᶜ) {s CK : ℝ} (hs : 0 ≤ s) (hKb : KernelBounds s CK K)
    (hr : EqRange d s) {w f₀ : Phase d → ℝ} (hw : IsAdmissibleWeight w)
    (hf : IsLengthAdmissible w f₀) {T : ℝ≥0} (hT : (T : ℝ≥0∞) < vlasovTStar K w f₀)
    {f : ℝ → Phase d → ℝ} {Φ : ℝ → Phase d → Phase d} (hsol : IsWeightedCharSol K w f₀ T f Φ)
    {Zf : Icc (0 : ℝ) T → Icc (0 : ℝ) T → Phase d → Phase d}
    (hZ : IsVlasovTwoTimeFlowOn K T (fun t => f t) Zf) (t : Icc (0 : ℝ) T) (g : Phase d → ℝ)
    (hg : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) g) (hgc : HasCompactSupport g) :
    ∃! G : Icc (0 : ℝ) t → Phase d → ℝ, BackwardSolves K T (fun t => f t) Zf t g G :=
  by
    first | exact KineticRiesz.linBackward_existsUnique | (apply KineticRiesz.linBackward_existsUnique <;> assumption) | (simp only [PalomarKR01.weighted_iff, PalomarKR01.tstar_eq] at *; apply KineticRiesz.linBackward_existsUnique <;> assumption)
end PalomarKR01
end
end
end
section
set_option autoImplicit false
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology SchwartzMap BesselPotentialSpace Set
open scoped ENNReal NNReal
namespace PalomarKR01
/-- X2 node: `K ∈ L¹_loc` under eq:K and eq:range (`1 + s < d`). -/
theorem kernel_locallyIntegrable {d : ℕ} (hd : 2 ≤ d) {K : Pos d → Pos d}
    (hK2 : ContDiffOn ℝ 2 K {0}ᶜ) {s CK : ℝ} (hs : 0 ≤ s) (hKb : KernelBounds s CK K)
    (hr : EqRange d s) : LocallyIntegrable K :=
  by
    first | exact KineticRiesz.kernel_locallyIntegrable | (apply KineticRiesz.kernel_locallyIntegrable <;> assumption) | (simp only [PalomarKR01.weighted_iff, PalomarKR01.tstar_eq] at *; apply KineticRiesz.kernel_locallyIntegrable <;> assumption)
end PalomarKR01
end
end
end
section
set_option autoImplicit false
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology SchwartzMap BesselPotentialSpace Set
open scoped ENNReal NNReal
namespace PalomarKR01
/-- Smooth radial nonincreasing cutoff, one on the unit ball, zero outside the ball of radius two
(l.1165-1166). -/
def Fluct.IsRadialCutoff {d : ℕ} (χ : Pos d → ℝ) : Prop :=
  ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) χ ∧
  (∃ χr : ℝ → ℝ, AntitoneOn χr (Ici 0) ∧ ∀ y, χ y = χr ‖y‖) ∧
  (∀ y, ‖y‖ ≤ 1 → χ y = 1) ∧ (∀ y, 2 < ‖y‖ → χ y = 0)
end PalomarKR01
end
end
end
section
set_option autoImplicit false
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology SchwartzMap BesselPotentialSpace Set
open scoped ENNReal NNReal
namespace PalomarKR01
open Fluct
/-- N1 node. -/
theorem exists_isRadialCutoff (d : ℕ) : ∃ χ : Pos d → ℝ, IsRadialCutoff χ :=
  by
    first | exact KineticRiesz.exists_isRadialCutoff | (apply KineticRiesz.exists_isRadialCutoff <;> assumption) | (simp only [PalomarKR01.weighted_iff, PalomarKR01.tstar_eq] at *; apply KineticRiesz.exists_isRadialCutoff <;> assumption)
end PalomarKR01
end
end
end
section
set_option autoImplicit false
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology SchwartzMap BesselPotentialSpace Set
open scoped ENNReal NNReal
namespace PalomarKR01
/-- Smooth phase-space cutoff `0 ≤ ψ ≤ 1`, one on the unit ball, supported in the ball of radius two
(l.3468-3470); radii in the Euclidean norm `(|x|² + |v|²)^{1/2}` (R-E11, W-2). -/
def Fluct.IsPhaseCutoff {d : ℕ} (ψ : Phase d → ℝ) : Prop :=
  ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ψ ∧ (∀ z, 0 ≤ ψ z ∧ ψ z ≤ 1) ∧
  (∀ z : Phase d, Real.sqrt (‖z.1‖ ^ 2 + ‖z.2‖ ^ 2) ≤ 1 → ψ z = 1) ∧
  tsupport ψ ⊆ {z : Phase d | Real.sqrt (‖z.1‖ ^ 2 + ‖z.2‖ ^ 2) ≤ 2}
end PalomarKR01
end
end
end
section
set_option autoImplicit false
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology SchwartzMap BesselPotentialSpace Set
open scoped ENNReal NNReal
namespace PalomarKR01
open Fluct
/-- N1 node. -/
theorem exists_isPhaseCutoff (d : ℕ) : ∃ ψ : Phase d → ℝ, IsPhaseCutoff ψ :=
  by
    first | exact KineticRiesz.exists_isPhaseCutoff | (apply KineticRiesz.exists_isPhaseCutoff <;> assumption) | (simp only [PalomarKR01.weighted_iff, PalomarKR01.tstar_eq] at *; apply KineticRiesz.exists_isPhaseCutoff <;> assumption)
end PalomarKR01
end
end
end
section
set_option autoImplicit false
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology SchwartzMap BesselPotentialSpace Set
open scoped ENNReal NNReal
namespace PalomarKR01
/-- Smooth approximants `K^{(λ)}`, `λ = 2^{-n}`, of the truncation `K(1 - χ(·/λ))` (telescoped
`K_far + ∑_{r>λ} K_r`, T-A4), uniformly within `λ`, with bounded derivatives of all orders
(l.3464-3467). Broad class (R-E7); `n : ℕ` (R-E9). -/
def Fluct.IsSmoothTruncation {d : ℕ} (K : Pos d → Pos d) (χ : Pos d → ℝ) (Kl : ℕ → Pos d → Pos d) :
    Prop :=
  ∀ n, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (Kl n) ∧
    (∀ j : ℕ, ∃ C : ℝ, ∀ y, ‖iteratedFDeriv ℝ j (Kl n) y‖ ≤ C) ∧
    ∀ y, ‖Kl n y - (1 - χ ((2 : ℝ) ^ n • y)) • K y‖ ≤ (1 / 2 : ℝ) ^ n
end PalomarKR01
end
end
end
section
set_option autoImplicit false
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology SchwartzMap BesselPotentialSpace Set
open scoped ENNReal NNReal
namespace PalomarKR01
/-- The test family `z ↦ ψ(z/R) K^{(λ_n)}(y - x)_c` as Schwartz functions (pinning predicate). -/
def Fluct.IsTestFamily {d : ℕ} (ψ : Phase d → ℝ) (Kl : ℕ → Pos d → Pos d)
    (φ : ℕ → ℝ → Pos d → Fin d → 𝓢(PhaseE d, ℂ)) : Prop :=
  ∀ n (R : ℝ), 0 < R → ∀ (y : Pos d) (c : Fin d) (z : Phase d),
    φ n R y c (toE d z) = ((ψ (R⁻¹ • z) * (Kl n (y - z.1)).ofLp c : ℝ) : ℂ)
end PalomarKR01
end
end
end
section
set_option autoImplicit false
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology SchwartzMap BesselPotentialSpace Set
open scoped ENNReal NNReal
namespace PalomarKR01
open Fluct
/-- N1 node (φ-pinning family). -/
theorem exists_isTestFamily {d : ℕ} {ψ : Phase d → ℝ} (hψ : IsPhaseCutoff ψ)
    {Kl : ℕ → Pos d → Pos d} {χ : Pos d → ℝ} {K : Pos d → Pos d}
    (hKl : IsSmoothTruncation K χ Kl) :
    ∃ φ : ℕ → ℝ → Pos d → Fin d → 𝓢(PhaseE d, ℂ), IsTestFamily ψ Kl φ :=
  by
    first | exact KineticRiesz.exists_isTestFamily | (apply KineticRiesz.exists_isTestFamily <;> assumption) | (simp only [PalomarKR01.weighted_iff, PalomarKR01.tstar_eq] at *; apply KineticRiesz.exists_isTestFamily <;> assumption)
end PalomarKR01
end
end
end
section
set_option autoImplicit false
public section
open MeasureTheory
namespace PalomarKR01
/-- R-E6: `P_0 = f₀^{⊗N}` is a probability measure (proved from eq:length's "probability density"). -/
theorem prodLaw_isProbabilityMeasure {d : ℕ} {f₀ : Phase d → ℝ} (hf : IsProbDensity f₀)
    (N : ℕ) : IsProbabilityMeasure (prodLaw f₀ N) :=
  by
    first | exact KineticRiesz.prodLaw_isProbabilityMeasure | (apply KineticRiesz.prodLaw_isProbabilityMeasure <;> assumption) | (simp only [PalomarKR01.weighted_iff, PalomarKR01.tstar_eq] at *; apply KineticRiesz.prodLaw_isProbabilityMeasure <;> assumption)
end PalomarKR01
end
end
