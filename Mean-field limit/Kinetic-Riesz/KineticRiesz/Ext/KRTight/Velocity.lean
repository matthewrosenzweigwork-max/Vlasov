module
public import KineticRiesz.Impl.LaneC.ShiftsWeight
public import KineticRiesz.Frozen.Shared.densMeas

/-! The shear preserves Lebesgue measure and the velocity coordinate. -/
set_option autoImplicit false
@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal
namespace KineticRiesz.Pro.Fluct
open KineticRiesz.Impl.LaneC.ShiftsAux
variable {d : ℕ} {K : Pos d → Pos d} {w f₀ : Phase d → ℝ}
  {T : ℝ} {f : ℝ → Phase d → ℝ} {Φ : ℝ → Phase d → Phase d}

theorem velocity_second (hw : IsAdmissibleWeight w) (hsol : IsWeightedCharSol K w f₀ T f Φ) :
    ∃ B : ℝ≥0∞, B ≠ ⊤ ∧ ∀ t ∈ Icc (0:ℝ) T, ∫⁻ z, ‖z.2‖ₑ ^ 2 ∂densMeas (f t) ≤ B := by
  obtain ⟨C,hC⟩ := hsol.weighted
  let D := max C 0
  have hD : 0 ≤ D := le_max_right _ _
  let H := fun y : Phase d => ENNReal.ofReal ((1 + ‖y.2‖ ^ 2) * w y)
  have hH : Measurable H :=
    ((continuous_const.add (continuous_snd.norm.pow 2)).mul hw.2.1.continuous).measurable.ennreal_ofReal
  have ht : (∫⁻ y, H y) ≠ ⊤ := by
    dsimp only [H,Pi.mul_apply]
    rw [← ofReal_integral_eq_lintegral_ofReal hw.2.2.2
      (Eventually.of_forall fun y => mul_nonneg (by positivity) (hw.1 y).le)]
    exact ENNReal.ofReal_ne_top
  refine ⟨ENNReal.ofReal D * ∫⁻ y, H y, ENNReal.mul_ne_top ENNReal.ofReal_ne_top ht,?_⟩
  intro t h
  have hm : Measurable (fun z : Phase d => ‖z.2‖ₑ ^ 2) := by fun_prop
  rw [densMeas,lintegral_withDensity_eq_lintegral_mul _
    (hsol.regular t h).1.continuous.measurable.ennreal_ofReal hm,
    ← lintegral_shear_eq t hH, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun z => ?_
  dsimp only [H,Pi.mul_apply]
  rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _),
    ← ENNReal.ofReal_mul (hsol.nonneg t h z), ← ENNReal.ofReal_mul hD]
  have hh : f t z ≤ D * w (z.1 - t • z.2,z.2) :=
    ((hC t h).1 z).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (hw.1 _).le)
  apply ENNReal.ofReal_le_ofReal
  calc
    _ ≤ (D * w (z.1 - t • z.2,z.2)) * (1 + ‖z.2‖^2) :=
      mul_le_mul hh (le_add_of_nonneg_left zero_le_one) (sq_nonneg _) ((hsol.nonneg t h z).trans hh)
    _ = _ := by ring

#print axioms velocity_second
end KineticRiesz.Pro.Fluct
