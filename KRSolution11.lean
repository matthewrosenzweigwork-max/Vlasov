module
public import KineticRiesz.Frozen.LaneE.ProdLawIsProbabilityMeasure
public import KineticRiesz.Frozen.LaneE.StandardBorelTagSpace
public import KineticRiesz.Frozen.LaneE.BorelSpaceTagSpace
public import KineticRiesz.Frozen.LaneE.SecondCountableTagSpace
public import KineticRiesz.Frozen.LaneE.ThmTagged
public import KineticRiesz.Frozen.LaneE.ExistsIsSmoothTruncation
public import KineticRiesz.Frozen.LaneB.PropCriterion
public import KineticRiesz.Frozen.LaneC.ThmMain
public import KineticRiesz.Frozen.LaneC.ThmMainEasyImpliesLength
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
public import Mathlib.Topology.MetricSpace.Holder
/-! Statement surface reconstructed from the independently reviewed frozen declarations of the released kinetic Riesz development. Deliberate proof holes occur only at the explicitly compared theorem declarations. Definitions are taken verbatim from the release; Solution imports the unchanged proved declarations. -/
section
set_option autoImplicit false
public section
namespace PalomarKR11
open MeasureTheory
/-- Position space `ℝ^d` (R-1). -/
abbrev Pos (d : ℕ) := EuclideanSpace ℝ (Fin d)
end PalomarKR11
end
end
section
set_option autoImplicit false
public section
namespace PalomarKR11
open MeasureTheory
/-- Phase space `𝔻 = ℝ^d × ℝ^d`, `z = (x, v)` (L119). Product (max) norm, R-2 / W-2. -/
abbrev Phase (d : ℕ) := Pos d × Pos d
end PalomarKR11
end
end
section
set_option autoImplicit false
@[expose] public section
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal
namespace PalomarKR11
/-- Configurations `𝐙 = (Z_1, …, Z_N) ∈ 𝔻^N` (𝔻 at l.119). -/
abbrev Config (d N : ℕ) := Fin N → Phase d
end PalomarKR11
end
end
section
set_option autoImplicit false
public section
namespace PalomarKR11
open MeasureTheory
/-- `eq:range` (L241-246), lane D's literal form. `d ≥ 2` (L234) and `s ≥ 0` (L240) are separate
premises at every use; for `d < 2` this predicate is `False`. -/
@[expose] def EqRange (d : ℕ) (s : ℝ) : Prop :=
  (d = 2 ∧ s < 5 - Real.sqrt 22) ∨ (d = 3 ∧ s ≤ 0.902) ∨ (d = 4 ∧ s ≤ 1.455) ∨
    (5 ≤ d ∧ s < ((d : ℝ) - 1) / 2)
end PalomarKR11
end
end
section
set_option autoImplicit false
public section
namespace PalomarKR11
open MeasureTheory Set
open scoped ENNReal NNReal
/-- `eq:weight` (L183-188): positive `C²` weight, `|∇w| + |∇²w| ≤ C w`, `∫ (1+|v|²) w < ∞`. -/
@[expose] def IsAdmissibleWeight {d : ℕ} (w : Phase d → ℝ) : Prop :=
  (∀ z, 0 < w z) ∧ ContDiff ℝ 2 w ∧
  (∃ C : ℝ, ∀ z, ‖fderiv ℝ w z‖ + ‖iteratedFDeriv ℝ 2 w z‖ ≤ C * w z) ∧
  Integrable (fun z : Phase d => (1 + ‖z.2‖ ^ 2) * w z)
end PalomarKR11
end
end
section
set_option autoImplicit false
public section
namespace PalomarKR11
open MeasureTheory
/-- Probability density on phase space. -/
@[expose] def IsProbDensity {d : ℕ} (f₀ : Phase d → ℝ) : Prop :=
  (∀ z, 0 ≤ f₀ z) ∧ Integrable f₀ ∧ ∫ z, f₀ z = 1
end PalomarKR11
end
end
section
set_option autoImplicit false
public section
namespace PalomarKR11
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
end PalomarKR11
end
end
section
set_option autoImplicit false
public section
namespace PalomarKR11
open MeasureTheory Set
open scoped ENNReal NNReal
/-- `eq:vlasov` (L162-164): `F(x) = ∫_𝔻 K(x - y) f(y, w) dy dw`. -/
@[expose] noncomputable def vlasovForce {d : ℕ} (K : Pos d → Pos d) (f : Phase d → ℝ)
    (x : Pos d) : Pos d :=
  ∫ p, f p • K (x - p.1)
end PalomarKR11
end
end
section
set_option autoImplicit false
public section
namespace PalomarKR11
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
end PalomarKR11
end
end
section
set_option autoImplicit false
public section
namespace PalomarKR11
open MeasureTheory Set
open scoped ENNReal NNReal
/-- Sheared weight `w_t(x, v) = w(x - t v, v)` (L228). -/
@[expose] def shearWeight {d : ℕ} (w : Phase d → ℝ) (t : ℝ) (z : Phase d) : ℝ :=
  w (z.1 - t • z.2, z.2)
end PalomarKR11
end
end
section
set_option autoImplicit false
public section
namespace PalomarKR11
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

end PalomarKR11
end
end
section
set_option autoImplicit false
public section
namespace PalomarKR11
open MeasureTheory
/-- `eq:K` (L236-239): for `j = 0,1,2`, `|∇^j K(y)| ≤ C_K |y|^{-1-s-j}` for `0 < |y| ≤ 1`, and
`sup_{|y| ≥ 1} |∇^j K(y)| ≤ C_K`. The regularity `K ∈ C²(ℝ^d∖{0})` is a separate premise. -/
@[expose] def KernelBounds {d : ℕ} (s CK : ℝ) (K : Pos d → Pos d) : Prop :=
  ∀ j : ℕ, j ≤ 2 →
    (∀ y : Pos d, 0 < ‖y‖ → ‖y‖ ≤ 1 →
      ‖iteratedFDeriv ℝ j K y‖ ≤ CK * ‖y‖ ^ (-(1 + s + j))) ∧
    (∀ y : Pos d, 1 ≤ ‖y‖ → ‖iteratedFDeriv ℝ j K y‖ ≤ CK)
end PalomarKR11
end
end
section
set_option autoImplicit false
@[expose] public section
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal
namespace PalomarKR11
/-- Distinct positions (`Ω_N`, l.971). -/
def NoCollision {d N : ℕ} (Z : Config d N) : Prop :=
  ∀ i j, i ≠ j → (Z i).1 ≠ (Z j).1
end PalomarKR11
end
end
section
set_option autoImplicit false
@[expose] public section
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal
namespace PalomarKR11
/-- `z` is a classical collision-free solution of `ż = F(z)` on `[0,T]` with `z 0 = Z₀`. -/
def IsCFSolution {d N : ℕ} (F : Config d N → Config d N) (T : ℝ) (Z₀ : Config d N)
    (z : ℝ → Config d N) : Prop :=
  z 0 = Z₀ ∧ (∀ t ∈ Icc (0 : ℝ) T, NoCollision (z t)) ∧
    ∀ t ∈ Icc (0 : ℝ) T, HasDerivWithinAt z (F (z t)) (Icc 0 T) t
end PalomarKR11
end
end
section
set_option autoImplicit false
@[expose] public section
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal
namespace PalomarKR11
/-- Existence together with uniqueness on `[0,T]` (the guard of `particlePath`).
For fields locally Lipschitz on `Ω_N` it is equivalent to `SurvivesOn`
(admission obligation `survivesUniquelyOn_iff_survivesOn`). -/
def SurvivesUniquelyOn {d N : ℕ} (F : Config d N → Config d N) (T : ℝ) (Z₀ : Config d N) : Prop :=
  ∃ z, IsCFSolution F T Z₀ z ∧ ∀ z', IsCFSolution F T Z₀ z' → EqOn z z' (Icc 0 T)
end PalomarKR11
end
end
section
set_option autoImplicit false
@[expose] public section
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal
namespace PalomarKR11
/-- Pair field `𝐙 ↦ (v_i, c ∑_{j ≠ i} K(x_i - x_j))_i`. -/
noncomputable def pairField {d N : ℕ} (c : ℝ) (K : Pos d → Pos d) (Z : Config d N) : Config d N :=
  fun i => ((Z i).2, c • ∑ j ∈ Finset.univ.filter (· ≠ i), K ((Z i).1 - (Z j).1))
end PalomarKR11
end
end
section
set_option autoImplicit false
@[expose] public section
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal
namespace PalomarKR11
/-- eq:newton (l.158-160): normalization `1/(N-1)`, general force `K`. -/
noncomputable def newtonField {d N : ℕ} (K : Pos d → Pos d) : Config d N → Config d N :=
  pairField ((N : ℝ) - 1)⁻¹ K
end PalomarKR11
end
end
section
set_option autoImplicit false
@[expose] public section
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal
namespace PalomarKR11
/-- The particle path on `[0,T]`: the unique collision-free solution, and the whole path equal to
zero otherwise (l.268, ruling R-B1). -/
noncomputable def particlePath {d N : ℕ} (F : Config d N → Config d N) (T : ℝ)
    (Z₀ : Config d N) : Icc (0 : ℝ) T → Config d N :=
  open Classical in
  if h : SurvivesUniquelyOn F T Z₀ then fun t => Classical.choose h t else fun _ => 0
end PalomarKR11
end
end
section
set_option autoImplicit false
@[expose] public section
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal
namespace PalomarKR11
/-- The measure with density `f` (identification of l.119). -/
noncomputable def densMeas {d : ℕ} (f : Phase d → ℝ) : Measure (Phase d) :=
  volume.withDensity fun z => ENNReal.ofReal (f z)
end PalomarKR11
end
end
section
set_option autoImplicit false
@[expose] public section
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal
namespace PalomarKR11
/-- `f^{⊗N}` as a measure on `𝔻^N` (`P_t = f_t^{⊗N}`, l.166). -/
noncomputable def prodLaw {d : ℕ} (f : Phase d → ℝ) (N : ℕ) : Measure (Config d N) :=
  Measure.pi fun _ : Fin N => densMeas f
end PalomarKR11
end
end
section
set_option autoImplicit false
public section
open MeasureTheory
namespace PalomarKR11
/-- R-E6: `P_0 = f₀^{⊗N}` is a probability measure (proved from eq:length's "probability density"). -/
theorem prodLaw_isProbabilityMeasure {d : ℕ} {f₀ : Phase d → ℝ} (hf : IsProbDensity f₀)
    (N : ℕ) : IsProbabilityMeasure (prodLaw f₀ N) :=
  by
    first | exact KineticRiesz.prodLaw_isProbabilityMeasure | (apply KineticRiesz.prodLaw_isProbabilityMeasure <;> assumption) | (simp only [PalomarKR11.weighted_iff] at *; apply KineticRiesz.prodLaw_isProbabilityMeasure <;> assumption)
end PalomarKR11
end
end
section
set_option autoImplicit false
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology SchwartzMap BesselPotentialSpace Set
open scoped ENNReal NNReal
namespace PalomarKR11
/-- Borel σ-algebra on `L¹(0,T; ℝ^d)` (l.3462). -/
@[instance] def Fluct.lpOneMeasurableSpace (d : ℕ) (T : ℝ) :
    MeasurableSpace (Lp (Pos d) 1 (volume.restrict (Icc (0 : ℝ) T))) :=
  borel _
end PalomarKR11
end
end
end
section
set_option autoImplicit false
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology SchwartzMap BesselPotentialSpace Set
open scoped ENNReal NNReal
namespace PalomarKR11
/-- `L¹(0,T; ℝ^d) × (ℝ^d)^m` (l.3462). -/
abbrev Fluct.VelSpace (d : ℕ) (T : ℝ) (m : ℕ) :=
  Lp (Pos d) 1 (volume.restrict (Icc (0 : ℝ) T)) × (Fin m → Pos d)
end PalomarKR11
end
end
end
section
set_option autoImplicit false
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology SchwartzMap BesselPotentialSpace Set
open scoped ENNReal NNReal
namespace PalomarKR11
/-- Tagged deviation space: uniform norm on positions, `‖·‖_*` on velocities. -/
abbrev Fluct.TagSpace (d : ℕ) (T : ℝ) (m : ℕ) := C(Icc (0 : ℝ) T, Pos d) × VelSpace d T m
end PalomarKR11
end
end
end
section
set_option autoImplicit false
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology SchwartzMap BesselPotentialSpace Set
open scoped ENNReal NNReal
namespace PalomarKR11
/-- `TagSpace` is standard Borel (thm:tagged's `condDistrib`). -/
@[instance] theorem Fluct.standardBorel_tagSpace (d : ℕ) (T : ℝ) (m : ℕ) :
    StandardBorelSpace (TagSpace d T m) :=
  by
    first | exact KineticRiesz.Fluct.standardBorel_tagSpace | (apply KineticRiesz.Fluct.standardBorel_tagSpace <;> assumption) | (simp only [PalomarKR11.weighted_iff] at *; apply KineticRiesz.Fluct.standardBorel_tagSpace <;> assumption)
end PalomarKR11
end
end
end
section
set_option autoImplicit false
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology SchwartzMap BesselPotentialSpace Set
open scoped ENNReal NNReal
namespace PalomarKR11
/-- `TagSpace` carries its Borel σ-algebra. -/
@[instance] theorem Fluct.borelSpace_tagSpace (d : ℕ) (T : ℝ) (m : ℕ) : BorelSpace (TagSpace d T m) :=
  by
    first | exact KineticRiesz.Fluct.borelSpace_tagSpace | (apply KineticRiesz.Fluct.borelSpace_tagSpace <;> assumption) | (simp only [PalomarKR11.weighted_iff] at *; apply KineticRiesz.Fluct.borelSpace_tagSpace <;> assumption)
end PalomarKR11
end
end
end
section
set_option autoImplicit false
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology SchwartzMap BesselPotentialSpace Set
open scoped ENNReal NNReal
namespace PalomarKR11
/-- `TagSpace` is second countable (product laws in thm:tagged's T1). -/
@[instance] theorem Fluct.secondCountable_tagSpace (d : ℕ) (T : ℝ) (m : ℕ) :
    SecondCountableTopology (TagSpace d T m) :=
  by
    first | exact KineticRiesz.Fluct.secondCountable_tagSpace | (apply KineticRiesz.Fluct.secondCountable_tagSpace <;> assumption) | (simp only [PalomarKR11.weighted_iff] at *; apply KineticRiesz.Fluct.secondCountable_tagSpace <;> assumption)
end PalomarKR11
end
end
end
section
set_option autoImplicit false
public section
namespace PalomarKR11
open MeasureTheory Set
open scoped ENNReal NNReal
/-- `T_*` (L228-232): sup of the horizons `T` carrying a class solution on `[0,T]`.
The supremum ranges over solutions `IsWeightedCharSol` with these initial data. -/
@[expose] noncomputable def vlasovTStar {d : ℕ} (K : Pos d → Pos d) (w f₀ : Phase d → ℝ) :
    ℝ≥0∞ :=
  ⨆ (T : ℝ≥0) (_ : ∃ f Φ, IsWeightedCharSol K w f₀ T f Φ), (T : ℝ≥0∞)
private theorem tstar_eq {d : ℕ} (K : Pos d → Pos d) (w f₀ : Phase d → ℝ) :
    vlasovTStar K w f₀ = KineticRiesz.vlasovTStar K w f₀ := by
  simp only [vlasovTStar, KineticRiesz.vlasovTStar, PalomarKR11.weighted_iff]

end PalomarKR11
end
end
section
set_option autoImplicit false
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology SchwartzMap BesselPotentialSpace Set
open scoped ENNReal NNReal
namespace PalomarKR11
/-- Euclidean `ℝ^{2d}`, the carrier of `H^{-q}(𝔻)`. -/
abbrev Fluct.PhaseE (d : ℕ) := EuclideanSpace ℝ (Fin (d + d))
end PalomarKR11
end
end
end
section
set_option autoImplicit false
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology SchwartzMap BesselPotentialSpace Set
open scoped ENNReal NNReal
namespace PalomarKR11
/-- `H^{-q}(𝔻)` (l.3214). -/
abbrev Fluct.Hq (d : ℕ) (q : ℝ) := H^{-q}(PhaseE d)
end PalomarKR11
end
end
end
section
set_option autoImplicit false
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology SchwartzMap BesselPotentialSpace Set
open scoped ENNReal NNReal
namespace PalomarKR11
/-- Real pairing of a tempered distribution with a test (A8). -/
def Fluct.pairing {d : ℕ} (u : 𝓢'(PhaseE d, ℂ)) (φ : 𝓢(PhaseE d, ℂ)) : ℝ := (u φ).re
end PalomarKR11
end
end
end
section
set_option autoImplicit false
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology SchwartzMap BesselPotentialSpace Set
open scoped ENNReal NNReal
namespace PalomarKR11
/-- `[0,T]`-valued clamp of a real time (identity on `[0,T]`). -/
def Fluct.clampT (T : ℝ≥0) (b : ℝ) : Icc (0 : ℝ) T := projIcc (0 : ℝ) (T : ℝ) T.2 b
end PalomarKR11
end
end
end
section
set_option autoImplicit false
public section
namespace PalomarKR11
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
end PalomarKR11
end
end
section
set_option autoImplicit false
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology SchwartzMap BesselPotentialSpace Set
open scoped ENNReal NNReal
namespace PalomarKR11
/-- Linear identification `𝔻 → ℝ^{2d}` (`phaseEuclidEquiv` composed with `WithLp.toLp`). -/
def Fluct.toE (d : ℕ) : Phase d ≃L[ℝ] PhaseE d :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ (Pos d) (Pos d)).symm.trans
    (phaseEuclidEquiv d).toContinuousLinearEquiv
end PalomarKR11
end
end
end
section
set_option autoImplicit false
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology SchwartzMap BesselPotentialSpace Set
open scoped ENNReal NNReal
namespace PalomarKR11
/-- `ζ_N(t)` tested against `φ`, along the `1/(N-1)` particle path; whole path zero on breakdown
(l.3208-3209). -/
def Fluct.empFluct {d : ℕ} (K : Pos d → Pos d) (f : ℝ → Phase d → ℝ) (T : ℝ≥0) (N : ℕ)
    (Z : Config d N) (t : Icc (0 : ℝ) T) (φ : 𝓢(PhaseE d, ℂ)) : ℂ :=
  open Classical in
  if SurvivesUniquelyOn (newtonField K) T Z then
    ((Real.sqrt N)⁻¹ : ℂ) * ∑ i, (φ (toE d (particlePath (newtonField K) T Z t i)) -
      ∫ y, φ (toE d y) * (f t y : ℂ))
  else 0
end PalomarKR11
end
end
end
section
set_option autoImplicit false
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology SchwartzMap BesselPotentialSpace Set
open scoped ENNReal NNReal
namespace PalomarKR11
/-- `‖Y - V‖_*` (l.3458-3460). -/
def Fluct.starDist {d : ℕ} {T : ℝ} {m : ℕ} (tν : Fin m → ℝ) (Y : ℝ → Pos d) (V : VelSpace d T m) :
    ℝ≥0∞ :=
  (∫⁻ t in Icc (0 : ℝ) T, ‖Y t - (V.1 : ℝ → Pos d) t‖ₑ) + ∑ ν, ‖Y (tν ν) - V.2 ν‖ₑ
end PalomarKR11
end
end
end
section
set_option autoImplicit false
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology SchwartzMap BesselPotentialSpace Set
open scoped ENNReal NNReal
namespace PalomarKR11
/-- Smooth radial nonincreasing cutoff, one on the unit ball, zero outside the ball of radius two
(l.1165-1166). -/
def Fluct.IsRadialCutoff {d : ℕ} (χ : Pos d → ℝ) : Prop :=
  ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) χ ∧
  (∃ χr : ℝ → ℝ, AntitoneOn χr (Ici 0) ∧ ∀ y, χ y = χr ‖y‖) ∧
  (∀ y, ‖y‖ ≤ 1 → χ y = 1) ∧ (∀ y, 2 < ‖y‖ → χ y = 0)
end PalomarKR11
end
end
end
section
set_option autoImplicit false
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology SchwartzMap BesselPotentialSpace Set
open scoped ENNReal NNReal
namespace PalomarKR11
/-- Smooth phase-space cutoff `0 ≤ ψ ≤ 1`, one on the unit ball, supported in the ball of radius two
(l.3468-3470); radii in the Euclidean norm `(|x|² + |v|²)^{1/2}` (R-E11, W-2). -/
def Fluct.IsPhaseCutoff {d : ℕ} (ψ : Phase d → ℝ) : Prop :=
  ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ψ ∧ (∀ z, 0 ≤ ψ z ∧ ψ z ≤ 1) ∧
  (∀ z : Phase d, Real.sqrt (‖z.1‖ ^ 2 + ‖z.2‖ ^ 2) ≤ 1 → ψ z = 1) ∧
  tsupport ψ ⊆ {z : Phase d | Real.sqrt (‖z.1‖ ^ 2 + ‖z.2‖ ^ 2) ≤ 2}
end PalomarKR11
end
end
end
section
set_option autoImplicit false
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology SchwartzMap BesselPotentialSpace Set
open scoped ENNReal NNReal
namespace PalomarKR11
/-- Smooth approximants `K^{(λ)}`, `λ = 2^{-n}`, of the truncation `K(1 - χ(·/λ))` (telescoped
`K_far + ∑_{r>λ} K_r`, T-A4), uniformly within `λ`, with bounded derivatives of all orders
(l.3464-3467). Broad class (R-E7); `n : ℕ` (R-E9). -/
def Fluct.IsSmoothTruncation {d : ℕ} (K : Pos d → Pos d) (χ : Pos d → ℝ) (Kl : ℕ → Pos d → Pos d) :
    Prop :=
  ∀ n, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (Kl n) ∧
    (∀ j : ℕ, ∃ C : ℝ, ∀ y, ‖iteratedFDeriv ℝ j (Kl n) y‖ ≤ C) ∧
    ∀ y, ‖Kl n y - (1 - χ ((2 : ℝ) ^ n • y)) • K y‖ ≤ (1 / 2 : ℝ) ^ n
end PalomarKR11
end
end
end
section
set_option autoImplicit false
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology SchwartzMap BesselPotentialSpace Set
open scoped ENNReal NNReal
namespace PalomarKR11
/-- The test family `z ↦ ψ(z/R) K^{(λ_n)}(y - x)_c` as Schwartz functions (pinning predicate). -/
def Fluct.IsTestFamily {d : ℕ} (ψ : Phase d → ℝ) (Kl : ℕ → Pos d → Pos d)
    (φ : ℕ → ℝ → Pos d → Fin d → 𝓢(PhaseE d, ℂ)) : Prop :=
  ∀ n (R : ℝ), 0 < R → ∀ (y : Pos d) (c : Fin d) (z : Phase d),
    φ n R y c (toE d z) = ((ψ (R⁻¹ • z) * (Kl n (y - z.1)).ofLp c : ℝ) : ℂ)
end PalomarKR11
end
end
end
section
set_option autoImplicit false
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology SchwartzMap BesselPotentialSpace Set
open scoped ENNReal NNReal
namespace PalomarKR11
open Fluct
theorem thm_tagged {d : ℕ} (hd : 2 ≤ d) (K : Pos d → Pos d) (hK2 : ContDiffOn ℝ 2 K {0}ᶜ)
    (s CK : ℝ) (hs : 0 ≤ s) (hKb : KernelBounds s CK K) (hr : EqRange d s)
    (w f₀ : Phase d → ℝ) (hw : IsAdmissibleWeight w) (hf : IsLengthAdmissible w f₀)
    (T : ℝ≥0) (hT0 : 0 < T) (hT : (T : ℝ≥0∞) < vlasovTStar K w f₀)
    (k m : ℕ) (tν : Fin m → ℝ) (htν : ∀ ν, tν ν ∈ Icc (0 : ℝ) T)
    (q : ℝ) (hq : (d : ℝ) < q) :
    letI := fun N => prodLaw_isProbabilityMeasure hf.1 N
    ∃ (f : ℝ → Phase d → ℝ) (Φ : ℝ → Phase d → Phase d), IsWeightedCharSol K w f₀ T f Φ ∧
      (∀ f' Φ', IsWeightedCharSol K w f₀ T f' Φ' → ∀ t ∈ Icc (0 : ℝ) T, f' t = f t ∧ Φ' t = Φ t) ∧
    ∃ Zf : Icc (0 : ℝ) T → Icc (0 : ℝ) T → Phase d → Phase d,
      IsVlasovTwoTimeFlowOn K T (fun t => f t) Zf ∧
      (∀ Z', IsVlasovTwoTimeFlowOn K T (fun t => f t) Z' → Z' = Zf) ∧
    ∃ ζN : (n : ℕ) → Config d (k + n) → C(Icc (0 : ℝ) T, Hq d q),
      (∀ n Z t φ, ((ζN n Z t : Hq d q) : 𝓢'(PhaseE d, ℂ)) φ = empFluct K f T (k + n) Z t φ) ∧
    ∃ devN : (n : ℕ) → Config d (k + n) → Fin k → TagSpace d T m,
      (∀ n Z i (t : Icc (0 : ℝ) T), (devN n Z i).1 t =
        open Classical in if SurvivesUniquelyOn (newtonField K) T Z then
          Real.sqrt (k + n : ℕ) • ((particlePath (newtonField K) T Z t (Fin.castAdd n i)).1 -
            (Zf t ⟨0, le_rfl, T.2⟩ (Z (Fin.castAdd n i))).1) else 0) ∧
      (∀ n Z i, ((devN n Z i).2.1 : ℝ → Pos d) =ᵐ[volume.restrict (Icc (0 : ℝ) T)]
        fun t => open Classical in if SurvivesUniquelyOn (newtonField K) T Z then
          Real.sqrt (k + n : ℕ) •
            ((particlePath (newtonField K) T Z (clampT T t) (Fin.castAdd n i)).2 -
              (Zf (clampT T t) ⟨0, le_rfl, T.2⟩ (Z (Fin.castAdd n i))).2) else 0) ∧
      (∀ n Z i ν, (devN n Z i).2.2 ν =
        open Classical in if SurvivesUniquelyOn (newtonField K) T Z then
          Real.sqrt (k + n : ℕ) •
            ((particlePath (newtonField K) T Z (clampT T (tν ν)) (Fin.castAdd n i)).2 -
              (Zf (clampT T (tν ν)) ⟨0, le_rfl, T.2⟩ (Z (Fin.castAdd n i))).2) else 0) ∧
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (Z0 : Ω → Fin k → Phase d) (ζ : Ω → C(Icc (0 : ℝ) T, Hq d q))
      (ab : Ω → Fin k → TagSpace d T m),
      -- T1
      TendstoInDistribution (fun n Z => ((fun i => Z (Fin.castAdd n i)), ζN n Z, devN n Z)) atTop
        (fun ω => (Z0 ω, ζ ω, ab ω)) (fun n => prodLaw f₀ (k + n)) P ∧
      -- T2
      IndepFun ζ Z0 P ∧
      -- T4
      (∀ᵐ ω ∂P, IsGaussian (condDistrib ab Z0 P (Z0 ω)) ∧
        ∀ L : StrongDual ℝ (Fin k → TagSpace d T m), ∫ x, L x ∂(condDistrib ab Z0 P (Z0 ω)) = 0) ∧
      -- T5, first identity
      (∀ᵐ ω ∂P, ∀ i (t : Icc (0 : ℝ) T),
        (ab ω i).1 t = ∫ u in (0 : ℝ)..t, ((ab ω i).2.1 : ℝ → Pos d) u) ∧
      -- T3 + T5, second identity
      ∀ (χ : Pos d → ℝ) (_ : IsRadialCutoff χ) (ψ : Phase d → ℝ) (_ : IsPhaseCutoff ψ)
        (Kl : ℕ → Pos d → Pos d) (_ : IsSmoothTruncation K χ Kl)
        (φ : ℕ → ℝ → Pos d → Fin d → 𝓢(PhaseE d, ℂ)) (_ : IsTestFamily ψ Kl φ) (i : Fin k),
        (∀ n (R : ℝ), 0 < R → ∀ᵐ ω ∂P, IntervalIntegrable (fun u => (WithLp.toLp 2 (fun c =>
            pairing ((ζ ω (clampT T u) : Hq d q) : 𝓢'(PhaseE d, ℂ))
              (φ n R (Zf (clampT T u) ⟨0, le_rfl, T.2⟩ (Z0 ω i)).1 c)) : Pos d))
            volume 0 T) ∧
        (∀ᵐ ω ∂P, IntervalIntegrable (fun u =>
            fderiv ℝ (vlasovForce K (f (clampT T u)))
              (Zf (clampT T u) ⟨0, le_rfl, T.2⟩ (Z0 ω i)).1
              ((ab ω i).1 (clampT T u))) volume 0 T) ∧
        ∃ Y : ℕ → Ω → VelSpace d T m,
          (∀ n, ∀ ε > (0 : ℝ), Tendsto (fun R : ℝ => P {ω | ENNReal.ofReal ε ≤ starDist tν
              (fun t => ∫ u in (0 : ℝ)..t, (WithLp.toLp 2 (fun c =>
                pairing ((ζ ω (clampT T u) : Hq d q) : 𝓢'(PhaseE d, ℂ))
                  (φ n R (Zf (clampT T u) ⟨0, le_rfl, T.2⟩ (Z0 ω i)).1 c)) : Pos d))
              (Y n ω)}) atTop (𝓝 0)) ∧
          ∀ ε > (0 : ℝ), Tendsto (fun n => P {ω | ENNReal.ofReal ε ≤ starDist tν
              (fun t => ∫ u in (0 : ℝ)..t,
                fderiv ℝ (vlasovForce K (f (clampT T u)))
                  (Zf (clampT T u) ⟨0, le_rfl, T.2⟩ (Z0 ω i)).1
                  ((ab ω i).1 (clampT T u)))
              ((ab ω i).2 - Y n ω)}) atTop (𝓝 0) :=
  by
    first | exact KineticRiesz.thm_tagged | (apply KineticRiesz.thm_tagged <;> assumption) | (simp only [PalomarKR11.weighted_iff, PalomarKR11.tstar_eq] at *; apply KineticRiesz.thm_tagged <;> assumption)
end PalomarKR11
end
end
end
section
set_option autoImplicit false
@[expose] public section
noncomputable section
open Set
namespace PalomarKR11
open Fluct
/-- Every admissible radial cutoff admits a smooth truncation of the given kernel. -/
theorem exists_isSmoothTruncation {d : ℕ} {K : Pos d → Pos d} (hK2 : ContDiffOn ℝ 2 K {0}ᶜ)
    {s CK : ℝ} (hKb : KernelBounds s CK K) {χ : Pos d → ℝ} (hχ : IsRadialCutoff χ) :
    ∃ Kl : ℕ → Pos d → Pos d, IsSmoothTruncation K χ Kl :=
  by
    first | exact KineticRiesz.exists_isSmoothTruncation | (apply KineticRiesz.exists_isSmoothTruncation <;> assumption) | (simp only [PalomarKR11.weighted_iff, PalomarKR11.tstar_eq] at *; apply KineticRiesz.exists_isSmoothTruncation <;> assumption)
end PalomarKR11
end
end
end
section
set_option autoImplicit false
@[expose] public section
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal
namespace PalomarKR11
/-- Contiguity (l.166-169); plain measures, so subprobabilities are allowed (l.170). -/
def ContiguousTo {d : ℕ} (G P : (N : ℕ) → Measure (Config d N)) : Prop :=
  ∀ A : (N : ℕ) → Set (Config d N), (∀ N, MeasurableSet (A N)) →
    Tendsto (fun N => P N (A N)) atTop (𝓝 0) → Tendsto (fun N => G N (A N)) atTop (𝓝 0)
end PalomarKR11
end
end
section
set_option autoImplicit false
@[expose] public section
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal
namespace PalomarKR11
/-- Symmetric law. -/
def IsSymmetric {d N : ℕ} (μ : Measure (Config d N)) : Prop :=
  ∀ σ : Equiv.Perm (Fin N), μ.map (fun Z => Z ∘ σ) = μ
end PalomarKR11
end
end
section
set_option autoImplicit false
@[expose] public section
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal
namespace PalomarKR11
/-- "The classical particle solution exists without collisions on `[0,T]`" (l.251-252). -/
def SurvivesOn {d N : ℕ} (F : Config d N → Config d N) (T : ℝ) (Z₀ : Config d N) : Prop :=
  ∃ z, IsCFSolution F T Z₀ z
end PalomarKR11
end
end
section
set_option autoImplicit false
@[expose] public section
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal
namespace PalomarKR11
/-- `Q_N(t)`: the law at time `t ∈ [0,T]` of the particles started from the law `Q`. -/
noncomputable def lawAt {d N : ℕ} (F : Config d N → Config d N) (T : ℝ)
    (Q : Measure (Config d N)) (t : Icc (0 : ℝ) T) : Measure (Config d N) :=
  Q.map fun Z => particlePath F T Z t
end PalomarKR11
end
end
section
set_option autoImplicit false
@[expose] public section
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal
namespace PalomarKR11
/-- `D_N log Q` along the field `F`, including the time derivative, set to zero on `{Q = 0}`
(l.840, l.964). -/
noncomputable def logDerivAlong {d N : ℕ} (F : Config d N → Config d N)
    (Q : ℝ → Config d N → ℝ) (t : ℝ) (Z : Config d N) : ℝ :=
  open Classical in
  if Q t Z = 0 then 0 else (fderiv ℝ (fun p : ℝ × Config d N => Q p.1 p.2) (t, Z) (1, F Z)) / Q t Z
end PalomarKR11
end
end
section
set_option autoImplicit false
@[expose] public section
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal
namespace PalomarKR11
/-- Law of the first `k ≤ N` particles (for `k = k_N` varying with `N`). -/
noncomputable def margLE {d N : ℕ} (k : ℕ) (hk : k ≤ N) (μ : Measure (Config d N)) :
    Measure (Config d k) :=
  μ.map fun Z i => Z (Fin.castLE hk i)
end PalomarKR11
end
end
section
set_option autoImplicit false
@[expose] public section
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal
namespace PalomarKR11
/-- Pointwise product density `∏_i f(z_i)`. -/
noncomputable def prodDensity {d N : ℕ} (f : Phase d → ℝ) (Z : Config d N) : ℝ :=
  ∏ i, f (Z i)
end PalomarKR11
end
end
section
set_option autoImplicit false
@[expose] public section
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal
namespace PalomarKR11
variable {d : ℕ}
/-- prop:criterion (l.954-969). Under the hypotheses of thm:main (R-6b amended template, as in
`thm_main`), if for every integer `m ≥ 1` there are nonnegative locally Lipschitz `Q_{N,m}` on
`[0,T] × 𝔻^N` with `e^{-m} P_t ≤ Q_{N,m}(t) ≤ e^m P_t` and eq:criterion (`D_N` along eq:newton,
including `∂_t`, set to `0` on `{Q = 0}`), with `A, B ≥ 1` independent of `m, N`, then the conclusions
of thm:main hold (both normalizations), and for eq:newton the time integral of any nonnegative
Borel `G_N` along the particle path tends to zero in `Q_N`-probability whenever
`∫_0^T 𝔼_t G_N dt → 0`. `m : ℕ` (E, P2); TV is `etvDist` (unhalved, l.682; R-1/R-F5 amended). -/
theorem prop_criterion (hd : 2 ≤ d) (K : Pos d → Pos d) (s : ℝ) (hs0 : 0 ≤ s)
    (hKreg : ContDiffOn ℝ 2 K {0}ᶜ) (CK : ℝ) (hK : KernelBounds s CK K) (hrange : EqRange d s)
    (w f₀ : Phase d → ℝ) (hw : IsAdmissibleWeight w) (hf₀ : IsLengthAdmissible w f₀)
    (T : ℝ) (hT0 : 0 < T) (hT : ENNReal.ofReal T < vlasovTStar K w f₀)
    (Q : (N : ℕ) → Measure (Config d N)) (hQ1 : ∀ N, IsProbabilityMeasure (Q N))
    (hQ : ContiguousTo Q (prodLaw f₀)) :
    ∃ f : ℝ → Phase d → ℝ, ∃ Φ : ℝ → Phase d → Phase d,
      IsWeightedCharSol K w f₀ T f Φ ∧
      (∀ f' Φ', IsWeightedCharSol K w f₀ T f' Φ' →
        ∀ t ∈ Set.Icc (0 : ℝ) T, f' t = f t ∧ Φ' t = Φ t) ∧
      ((∃ A B : ℝ, 1 ≤ A ∧ 1 ≤ B ∧ ∀ m : ℕ, 1 ≤ m →
        ∃ Qm : (N : ℕ) → ℝ → Config d N → ℝ,
          (∀ N, ∀ t ∈ Icc (0 : ℝ) T, ∀ Z, 0 ≤ Qm N t Z) ∧
          (∀ N, LocallyLipschitzOn (Icc (0 : ℝ) T ×ˢ univ)
            (fun p : ℝ × Config d N => Qm N p.1 p.2)) ∧
          (∀ N, ∀ t ∈ Icc (0 : ℝ) T, ∀ Z,
            Real.exp (-(m : ℝ)) * prodDensity (f t) Z ≤ Qm N t Z ∧
              Qm N t Z ≤ Real.exp (m : ℝ) * prodDensity (f t) Z) ∧
          limsup (fun N => ∫⁻ t in Icc (0 : ℝ) T, ∫⁻ Z,
              ENNReal.ofReal (|logDerivAlong (newtonField K) (Qm N) t Z| - A * m)
                ∂(prodLaw (f t) N)) atTop ≤ ENNReal.ofReal (B * Real.exp (-6 * (m : ℝ)))) →
      (∀ κ : ℕ → ℝ, ((κ = fun N : ℕ => ((N : ℝ) - 1)⁻¹) ∨ (κ = fun N : ℕ => (N : ℝ)⁻¹)) →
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
              (prodLaw (f t) (k N)) ≤ ε)) ∧
      (∀ G : (N : ℕ) → ℝ × Config d N → ℝ, (∀ N, Measurable (G N)) → (∀ N p, 0 ≤ G N p) →
        Tendsto (fun N => ∫⁻ t in Icc (0 : ℝ) T, ∫⁻ Z, ENNReal.ofReal (G N (t, Z))
          ∂(prodLaw (f t) N)) atTop (𝓝 0) →
        ∀ ε : ℝ≥0∞, 0 < ε → Tendsto (fun N => Q N {Z | ε ≤ ∫⁻ t in Icc (0 : ℝ) T,
            (if h : t ∈ Icc (0 : ℝ) T then
              ENNReal.ofReal (G N (t, particlePath (newtonField K) T Z ⟨t, h⟩))
            else 0)}) atTop (𝓝 0))) :=
  by
    first | exact KineticRiesz.prop_criterion | (apply KineticRiesz.prop_criterion <;> assumption) | (simp only [PalomarKR11.weighted_iff, PalomarKR11.tstar_eq] at *; apply KineticRiesz.prop_criterion <;> assumption)
end PalomarKR11
end
end
section
set_option autoImplicit false
@[expose] public section
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal
namespace PalomarKR11
variable {d : ℕ}
/-- v3 anchor 1: thm:main (l.233-266), R-6b (amended) form. -/
theorem thm_main (hd : 2 ≤ d) (K : Pos d → Pos d) (s : ℝ) (hs0 : 0 ≤ s)
    (hKreg : ContDiffOn ℝ 2 K {0}ᶜ) (CK : ℝ) (hK : KernelBounds s CK K) (hrange : EqRange d s)
    (w f₀ : Phase d → ℝ) (hw : IsAdmissibleWeight w) (hf₀ : IsLengthAdmissible w f₀)
    (T : ℝ) (hT0 : 0 < T) (hT : ENNReal.ofReal T < vlasovTStar K w f₀)
    (Q : (N : ℕ) → Measure (Config d N)) (hQ1 : ∀ N, IsProbabilityMeasure (Q N))
    (hQ : ContiguousTo Q (prodLaw f₀)) :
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
    first | exact KineticRiesz.thm_main | (apply KineticRiesz.thm_main <;> assumption) | (simp only [PalomarKR11.weighted_iff, PalomarKR11.tstar_eq] at *; apply KineticRiesz.thm_main <;> assumption)
end PalomarKR11
end
end
section
set_option autoImplicit false
@[expose] public section
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal
namespace PalomarKR11
variable {d : ℕ}
/-- `C_b^{2,1/2}` (l.194-196). -/
@[expose] def IsCb2Half (d : ℕ) (g : Phase d → ℝ) : Prop :=
  ContDiff ℝ 2 g ∧ (∃ B : ℝ, ∀ z, |g z| ≤ B ∧ ‖fderiv ℝ g z‖ ≤ B ∧ ‖iteratedFDeriv ℝ 2 g z‖ ≤ B) ∧
    ∃ Hc : ℝ≥0, HolderWith Hc (1 / 2) (iteratedFDeriv ℝ 2 g)
end PalomarKR11
end
end
section
set_option autoImplicit false
@[expose] public section
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal
namespace PalomarKR11
variable {d : ℕ}
/-- eq:easy (l.190-192). -/
@[expose] def EasyHyp (d : ℕ) (w f₀ : Phase d → ℝ) : Prop :=
  ∃ g : Phase d → ℝ, (∀ z, 0 ≤ g z) ∧ IsCb2Half d g ∧ (∀ z, f₀ z = w z * g z) ∧ ∫ z, f₀ z = 1
end PalomarKR11
end
end
section
set_option autoImplicit false
@[expose] public section
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal
namespace PalomarKR11
variable {d : ℕ}
/-- v3 anchor 2: eq:easy ⇒ eq:length (proof l.856-899). -/
theorem thm_main_easy_implies_length (w f₀ : Phase d → ℝ) (hw : IsAdmissibleWeight w)
    (hf₀ : EasyHyp d w f₀) : IsLengthAdmissible w f₀ :=
  by
    first | exact KineticRiesz.thm_main_easy_implies_length | (apply KineticRiesz.thm_main_easy_implies_length <;> assumption) | (simp only [PalomarKR11.weighted_iff, PalomarKR11.tstar_eq] at *; apply KineticRiesz.thm_main_easy_implies_length <;> assumption)
end PalomarKR11
end
end
