module

public import KineticRiesz.Ext.KRTight.Wave
public import KineticRiesz.Frozen.LaneE.ClampT
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! Derivative and uniform frequency bound for the Fourier plane waves. -/
set_option autoImplicit false
@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal

namespace KineticRiesz.Pro.Fluct
open KineticRiesz.Fluct
variable {d N : ℕ}

def planeArg (ξ : PhaseE d) : Phase d →L[ℝ] ℂ :=
  (((-2 * Real.pi) : ℝ) • (innerSL ℝ ξ).comp (toE d).toContinuousLinearMap).smulRight Complex.I

theorem planeArg_apply (ξ : PhaseE d) (x : Phase d) :
    planeArg ξ x = (↑(-2 * Real.pi * inner ℝ ξ (toE d x)) * Complex.I) := by
  simp only [planeArg, ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.comp_apply, innerSL_apply_apply, smul_eq_mul, Complex.real_smul]
  rfl

def planeDeriv (ξ : PhaseE d) (x : Phase d) : Phase d →L[ℝ] ℂ :=
  plane ξ x • planeArg ξ

theorem planeDeriv_apply (ξ : PhaseE d) (x h : Phase d) :
    planeDeriv ξ x h = plane ξ x * (↑(-2 * Real.pi * inner ℝ ξ (toE d h)) * Complex.I) := by
  rw [planeDeriv, ContinuousLinearMap.smul_apply, planeArg_apply, smul_eq_mul]

theorem planeDeriv_hasFDerivAt (ξ : PhaseE d) (x : Phase d) :
    HasFDerivAt (plane ξ) (planeDeriv ξ x) x := by
  have he : plane ξ = fun y => Complex.exp (planeArg ξ y) := by
    ext y : 1
    rw [planeArg_apply,plane]
  rw [planeDeriv,he]
  exact ((planeArg ξ).hasFDerivAt (x := x)).cexp

theorem planeDeriv_norm_le (d : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (ξ : PhaseE d) (x : Phase d),
      ‖planeDeriv ξ x‖ ≤ C * (1 + ‖ξ‖ ^ 2) := by
  let L := (toE d).toContinuousLinearMap
  refine ⟨|-2 * Real.pi| * ‖L‖ + 1, by positivity, fun ξ x => ?_⟩
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) (fun h => ?_)
  have h1 : ‖plane ξ x‖ = 1 := by rw [plane, Complex.norm_exp_ofReal_mul_I]
  rw [planeDeriv_apply, norm_mul, h1, one_mul, norm_mul, Complex.norm_I, mul_one,
    Complex.norm_real, Real.norm_eq_abs, abs_mul]
  calc
    _ ≤ |-2 * Real.pi| * (‖ξ‖ * (‖L‖ * ‖h‖)) := by
      gcongr
      exact (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left (L.le_opNorm h)
        (norm_nonneg _))
    _ = (|-2 * Real.pi| * ‖L‖) * ‖ξ‖ * ‖h‖ := by ring
    _ ≤ _ := by
      gcongr
      · exact le_add_of_nonneg_right zero_le_one
      · nlinarith [sq_nonneg (‖ξ‖ - 1)]

def coefDeriv (K : Pos d → Pos d) (ρ : Phase d → ℝ) (ξ : PhaseE d)
    (Z : Config d N) : ℂ :=
  ((Real.sqrt N)⁻¹ : ℂ) * ∑ i, (planeDeriv ξ (Z i) (newtonField K Z i) -
    ∫ y, planeDeriv ξ y (y.2, vlasovForce K ρ y.1) ∂densMeas ρ)

#print axioms planeDeriv_hasFDerivAt
#print axioms planeDeriv_norm_le
end KineticRiesz.Pro.Fluct
