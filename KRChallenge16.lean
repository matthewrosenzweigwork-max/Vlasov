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
public import Mathlib.Topology.MetricSpace.Holder
/-! Statement surface for the propagation-of-chaos theorem. Definitions copied from the released development in a separate namespace; the Solution proves the same proposition by kernel-checked transport from the existing theorem. -/
section
set_option autoImplicit false
public section
namespace PalomarKineticRiesz
open MeasureTheory
/-- Position space `ℝ^d` (R-1). -/
abbrev Pos (d : ℕ) := EuclideanSpace ℝ (Fin d)
end PalomarKineticRiesz
end
end
section
set_option autoImplicit false
public section
namespace PalomarKineticRiesz
open MeasureTheory
/-- Phase space `𝔻 = ℝ^d × ℝ^d`, `z = (x, v)` (L119). Product (max) norm, R-2 / W-2. -/
abbrev Phase (d : ℕ) := Pos d × Pos d
end PalomarKineticRiesz
end
end
section
set_option autoImplicit false
@[expose] public section
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal
namespace PalomarKineticRiesz
/-- Configurations `𝐙 = (Z_1, …, Z_N) ∈ 𝔻^N` (𝔻 at l.119). -/
abbrev Config (d N : ℕ) := Fin N → Phase d
end PalomarKineticRiesz
end
end
section
set_option autoImplicit false
@[expose] public section
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal
namespace PalomarKineticRiesz
/-- Contiguity (l.166-169); plain measures, so subprobabilities are allowed (l.170). -/
def ContiguousTo {d : ℕ} (G P : (N : ℕ) → Measure (Config d N)) : Prop :=
  ∀ A : (N : ℕ) → Set (Config d N), (∀ N, MeasurableSet (A N)) →
    Tendsto (fun N => P N (A N)) atTop (𝓝 0) → Tendsto (fun N => G N (A N)) atTop (𝓝 0)
end PalomarKineticRiesz
end
end
section
set_option autoImplicit false
public section
namespace PalomarKineticRiesz
open MeasureTheory
/-- `eq:range` (L241-246), lane D's literal form. `d ≥ 2` (L234) and `s ≥ 0` (L240) are separate
premises at every use; for `d < 2` this predicate is `False`. -/
@[expose] def EqRange (d : ℕ) (s : ℝ) : Prop :=
  (d = 2 ∧ s < 5 - Real.sqrt 22) ∨ (d = 3 ∧ s ≤ 0.902) ∨ (d = 4 ∧ s ≤ 1.455) ∨
    (5 ≤ d ∧ s < ((d : ℝ) - 1) / 2)
end PalomarKineticRiesz
end
end
section
set_option autoImplicit false
public section
namespace PalomarKineticRiesz
open MeasureTheory Set
open scoped ENNReal NNReal
/-- `eq:weight` (L183-188): positive `C²` weight, `|∇w| + |∇²w| ≤ C w`, `∫ (1+|v|²) w < ∞`. -/
@[expose] def IsAdmissibleWeight {d : ℕ} (w : Phase d → ℝ) : Prop :=
  (∀ z, 0 < w z) ∧ ContDiff ℝ 2 w ∧
  (∃ C : ℝ, ∀ z, ‖fderiv ℝ w z‖ + ‖iteratedFDeriv ℝ 2 w z‖ ≤ C * w z) ∧
  Integrable (fun z : Phase d => (1 + ‖z.2‖ ^ 2) * w z)
end PalomarKineticRiesz
end
end
section
set_option autoImplicit false
public section
namespace PalomarKineticRiesz
open MeasureTheory
/-- Probability density on phase space. -/
@[expose] def IsProbDensity {d : ℕ} (f₀ : Phase d → ℝ) : Prop :=
  (∀ z, 0 ≤ f₀ z) ∧ Integrable f₀ ∧ ∫ z, f₀ z = 1
end PalomarKineticRiesz
end
end
section
set_option autoImplicit false
public section
namespace PalomarKineticRiesz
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
end PalomarKineticRiesz
end
end
section
set_option autoImplicit false
@[expose] public section
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal
namespace PalomarKineticRiesz
/-- Symmetric law. -/
def IsSymmetric {d N : ℕ} (μ : Measure (Config d N)) : Prop :=
  ∀ σ : Equiv.Perm (Fin N), μ.map (fun Z => Z ∘ σ) = μ
end PalomarKineticRiesz
end
end
section
set_option autoImplicit false
public section
namespace PalomarKineticRiesz
open MeasureTheory Set
open scoped ENNReal NNReal
/-- Sheared weight `w_t(x, v) = w(x - t v, v)` (L228). -/
@[expose] def shearWeight {d : ℕ} (w : Phase d → ℝ) (t : ℝ) (z : Phase d) : ℝ :=
  w (z.1 - t • z.2, z.2)
end PalomarKineticRiesz
end
end
section
set_option autoImplicit false
public section
namespace PalomarKineticRiesz
open MeasureTheory Set
open scoped ENNReal NNReal
/-- `eq:vlasov` (L162-164): `F(x) = ∫_𝔻 K(x - y) f(y, w) dy dw`. -/
@[expose] noncomputable def vlasovForce {d : ℕ} (K : Pos d → Pos d) (f : Phase d → ℝ)
    (x : Pos d) : Pos d :=
  ∫ p, f p • K (x - p.1)
end PalomarKineticRiesz
end
end
section
set_option autoImplicit false
public section
namespace PalomarKineticRiesz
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
end PalomarKineticRiesz
end
end
section
set_option autoImplicit false
public section
namespace PalomarKineticRiesz
open MeasureTheory
/-- `eq:K` (L236-239): for `j = 0,1,2`, `|∇^j K(y)| ≤ C_K |y|^{-1-s-j}` for `0 < |y| ≤ 1`, and
`sup_{|y| ≥ 1} |∇^j K(y)| ≤ C_K`. The regularity `K ∈ C²(ℝ^d∖{0})` is a separate premise. -/
@[expose] def KernelBounds {d : ℕ} (s CK : ℝ) (K : Pos d → Pos d) : Prop :=
  ∀ j : ℕ, j ≤ 2 →
    (∀ y : Pos d, 0 < ‖y‖ → ‖y‖ ≤ 1 →
      ‖iteratedFDeriv ℝ j K y‖ ≤ CK * ‖y‖ ^ (-(1 + s + j))) ∧
    (∀ y : Pos d, 1 ≤ ‖y‖ → ‖iteratedFDeriv ℝ j K y‖ ≤ CK)
end PalomarKineticRiesz
end
end
section
set_option autoImplicit false
@[expose] public section
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal
namespace PalomarKineticRiesz
/-- Distinct positions (`Ω_N`, l.971). -/
def NoCollision {d N : ℕ} (Z : Config d N) : Prop :=
  ∀ i j, i ≠ j → (Z i).1 ≠ (Z j).1
end PalomarKineticRiesz
end
end
section
set_option autoImplicit false
@[expose] public section
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal
namespace PalomarKineticRiesz
/-- `z` is a classical collision-free solution of `ż = F(z)` on `[0,T]` with `z 0 = Z₀`. -/
def IsCFSolution {d N : ℕ} (F : Config d N → Config d N) (T : ℝ) (Z₀ : Config d N)
    (z : ℝ → Config d N) : Prop :=
  z 0 = Z₀ ∧ (∀ t ∈ Icc (0 : ℝ) T, NoCollision (z t)) ∧
    ∀ t ∈ Icc (0 : ℝ) T, HasDerivWithinAt z (F (z t)) (Icc 0 T) t
end PalomarKineticRiesz
end
end
section
set_option autoImplicit false
@[expose] public section
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal
namespace PalomarKineticRiesz
/-- "The classical particle solution exists without collisions on `[0,T]`" (l.251-252). -/
def SurvivesOn {d N : ℕ} (F : Config d N → Config d N) (T : ℝ) (Z₀ : Config d N) : Prop :=
  ∃ z, IsCFSolution F T Z₀ z
end PalomarKineticRiesz
end
end
section
set_option autoImplicit false
@[expose] public section
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal
namespace PalomarKineticRiesz
/-- Existence together with uniqueness on `[0,T]` (the guard of `particlePath`).
For fields locally Lipschitz on `Ω_N` it is equivalent to `SurvivesOn`
(admission obligation `survivesUniquelyOn_iff_survivesOn`). -/
def SurvivesUniquelyOn {d N : ℕ} (F : Config d N → Config d N) (T : ℝ) (Z₀ : Config d N) : Prop :=
  ∃ z, IsCFSolution F T Z₀ z ∧ ∀ z', IsCFSolution F T Z₀ z' → EqOn z z' (Icc 0 T)
end PalomarKineticRiesz
end
end
section
set_option autoImplicit false
@[expose] public section
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal
namespace PalomarKineticRiesz
/-- The particle path on `[0,T]`: the unique collision-free solution, and the whole path equal to
zero otherwise (l.268, ruling R-B1). -/
noncomputable def particlePath {d N : ℕ} (F : Config d N → Config d N) (T : ℝ)
    (Z₀ : Config d N) : Icc (0 : ℝ) T → Config d N :=
  open Classical in
  if h : SurvivesUniquelyOn F T Z₀ then fun t => Classical.choose h t else fun _ => 0
end PalomarKineticRiesz
end
end
section
set_option autoImplicit false
@[expose] public section
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal
namespace PalomarKineticRiesz
/-- `Q_N(t)`: the law at time `t ∈ [0,T]` of the particles started from the law `Q`. -/
noncomputable def lawAt {d N : ℕ} (F : Config d N → Config d N) (T : ℝ)
    (Q : Measure (Config d N)) (t : Icc (0 : ℝ) T) : Measure (Config d N) :=
  Q.map fun Z => particlePath F T Z t
end PalomarKineticRiesz
end
end
section
set_option autoImplicit false
@[expose] public section
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal
namespace PalomarKineticRiesz
/-- Law of the first `k ≤ N` particles (for `k = k_N` varying with `N`). -/
noncomputable def margLE {d N : ℕ} (k : ℕ) (hk : k ≤ N) (μ : Measure (Config d N)) :
    Measure (Config d k) :=
  μ.map fun Z i => Z (Fin.castLE hk i)
end PalomarKineticRiesz
end
end
section
set_option autoImplicit false
@[expose] public section
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal
namespace PalomarKineticRiesz
/-- Pair field `𝐙 ↦ (v_i, c ∑_{j ≠ i} K(x_i - x_j))_i`. -/
noncomputable def pairField {d N : ℕ} (c : ℝ) (K : Pos d → Pos d) (Z : Config d N) : Config d N :=
  fun i => ((Z i).2, c • ∑ j ∈ Finset.univ.filter (· ≠ i), K ((Z i).1 - (Z j).1))
end PalomarKineticRiesz
end
end
section
set_option autoImplicit false
@[expose] public section
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal
namespace PalomarKineticRiesz
/-- The measure with density `f` (identification of l.119). -/
noncomputable def densMeas {d : ℕ} (f : Phase d → ℝ) : Measure (Phase d) :=
  volume.withDensity fun z => ENNReal.ofReal (f z)
end PalomarKineticRiesz
end
end
section
set_option autoImplicit false
@[expose] public section
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal
namespace PalomarKineticRiesz
/-- `f^{⊗N}` as a measure on `𝔻^N` (`P_t = f_t^{⊗N}`, l.166). -/
noncomputable def prodLaw {d : ℕ} (f : Phase d → ℝ) (N : ℕ) : Measure (Config d N) :=
  Measure.pi fun _ : Fin N => densMeas f
end PalomarKineticRiesz
end
end
section
set_option autoImplicit false
public section
namespace PalomarKineticRiesz
open MeasureTheory Set
open scoped ENNReal NNReal
/-- `T_*` (L228-232): sup of the horizons `T` carrying a class solution on `[0,T]`.
The supremum ranges over solutions `IsWeightedCharSol` with these initial data. -/
@[expose] noncomputable def vlasovTStar {d : ℕ} (K : Pos d → Pos d) (w f₀ : Phase d → ℝ) :
    ℝ≥0∞ :=
  ⨆ (T : ℝ≥0) (_ : ∃ f Φ, IsWeightedCharSol K w f₀ T f Φ), (T : ℝ≥0∞)
end PalomarKineticRiesz
end
end
section
set_option autoImplicit false
@[expose] public section
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal
namespace PalomarKineticRiesz
/-- Exact mathematical statement of manuscript Theorem 1.2, with independently copied definitions. -/
def MainStatement : Prop :=
  ∀ {d : ℕ} (hd : 2 ≤ d) (K : Pos d → Pos d) (s : ℝ) (hs0 : 0 ≤ s)
    (hKreg : ContDiffOn ℝ 2 K {0}ᶜ) (CK : ℝ) (hK : KernelBounds s CK K) (hrange : EqRange d s)
    (w f₀ : Phase d → ℝ) (hw : IsAdmissibleWeight w) (hf₀ : IsLengthAdmissible w f₀)
    (T : ℝ) (hT0 : 0 < T) (hT : ENNReal.ofReal T < vlasovTStar K w f₀)
    (Q : (N : ℕ) → Measure (Config d N)) (hQ1 : ∀ N, IsProbabilityMeasure (Q N))
    (hQ : ContiguousTo Q (prodLaw f₀)),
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
              (prodLaw (f t) (k N)) ≤ ε)
end PalomarKineticRiesz
end
end

public section
/-- Propagation of chaos (Theorem 1.2 of the manuscript). -/
theorem PalomarKineticRiesz.thm_main : PalomarKineticRiesz.MainStatement := by sorry
