module
public import KineticRiesz.Pro.GradPairSplit

/-! # Exact second-range pair identities with the two density factors
Source lines 2637–2652. The left and right score cases use the same time,
exterior configuration and two velocity shifts throughout. -/

set_option autoImplicit false
@[expose] public section
noncomputable section
namespace KineticRiesz.Pro.GradPair

open MeasureTheory Set Filter Topology KineticRiesz KineticRiesz.LaneC.Sec2 KineticRiesz.Exponents
open KineticRiesz.Impl.LaneC.LemFieldderAux KineticRiesz.Impl.LaneC.ShiftsAux
open KineticRiesz.Impl.LaneC.PropGradientAux KineticRiesz.Impl.LaneB.Vacuum
open scoped ENNReal NNReal InnerProductSpace

variable {d N : ℕ} {K : Pos d → Pos d} {χ : Pos d → ℝ} {ψ : ℝ → ℝ}
  {s CK Ca : ℝ} {w f₀ a₀ : Phase d → ℝ} {T : ℝ≥0}
  {f : ℝ → Phase d → ℝ} {Φ : ℝ → Phase d → Phase d}
  {Zf : Icc (0 : ℝ) T → Icc (0 : ℝ) T → Phase d → Phase d}

open KineticRiesz.Pro.GradMean

theorem split_left (hsol : IsWeightedCharSol K w f₀ T f Φ) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T)
    {i j : Fin N} (hij : i ≠ j) (χ : Pos d → ℝ) (ψ : ℝ → ℝ) (r₀ M δ H α r b ζ : ℝ)
    (a₀ : Phase d → ℝ) (Zf : Icc (0 : ℝ) T → Icc (0 : ℝ) T → Phase d → Phase d)
    (keep I₂ : Finset (Fin N)) (ξ : ℝ → ℝ) (P : ℝ → Phase d → Mat d) (Achoice orient : Bool)
    (u : ℝ) (Z : Config d N) :
    (∫ a, ∫ c, let Y := Function.update (Function.update Z i a) j c
               qIntegrand K χ ψ r₀ M δ H α r b t ζ f a₀ Zf keep ξ P true orient Y i j
                 (Afield K χ r₀ M δ H α f Zf I₂ Y i j t Achoice) u ∂densAt f t ∂densAt f t) =
      ∫ a, ∫ c, leftMap
        (oriented K χ r orient (shiftedX K χ r₀ M δ H α f Zf keep Z i j ζ t u a -
          shiftedX K χ r₀ M δ H α f Zf keep Z j i ζ t u c))
        (f t c) (leftArg (ξ u • f t a • score f Zf t ψ b a₀ u a)
          (coeff K χ r₀ M δ H α f Zf t I₂ Z i j Achoice P u a)) := by
  rw [integral_densAt_eq hsol ht]
  refine integral_congr_ae (Eventually.of_forall fun a => ?_)
  dsimp only
  rw [integral_densAt_eq hsol ht, smul_eq_mul, ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun c => ?_)
  simp only [qIntegrand,leftMap_eq,score,regScore,oriented_sub,
    X_left K χ r₀ M δ H α f Zf keep Z ζ t hij,
    X_right K χ r₀ M δ H α f Zf keep Z ζ t hij,
    A_left K χ r₀ M δ H α f Zf I₂ Z t hij, Function.update_self, Function.update_of_ne hij,
    ite_true, coeff, real_inner_smul_left,
    smul_eq_mul]
  ring

theorem split_right (hsol : IsWeightedCharSol K w f₀ T f Φ) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T)
    {i j : Fin N} (hij : i ≠ j) (χ : Pos d → ℝ) (ψ : ℝ → ℝ) (r₀ M δ H α r b ζ : ℝ)
    (a₀ : Phase d → ℝ) (Zf : Icc (0 : ℝ) T → Icc (0 : ℝ) T → Phase d → Phase d)
    (keep I₂ : Finset (Fin N)) (ξ : ℝ → ℝ) (P : ℝ → Phase d → Mat d) (Achoice orient : Bool)
    (u : ℝ) (Z : Config d N) :
    (∫ a, ∫ c, let Y := Function.update (Function.update Z i a) j c
               qIntegrand K χ ψ r₀ M δ H α r b t ζ f a₀ Zf keep ξ P false orient Y i j
                 (Afield K χ r₀ M δ H α f Zf I₂ Y i j t Achoice) u ∂densAt f t ∂densAt f t) =
      ∫ a, ∫ c, rightMap
        (oriented K χ r orient (shiftedX K χ r₀ M δ H α f Zf keep Z i j ζ t u a -
          shiftedX K χ r₀ M δ H α f Zf keep Z j i ζ t u c))
        (f t c • score f Zf t ψ b a₀ u c) (ξ u • f t a •
          (coeff K χ r₀ M δ H α f Zf t I₂ Z i j Achoice P u a)) := by
  rw [integral_densAt_eq hsol ht]
  refine integral_congr_ae (Eventually.of_forall fun a => ?_)
  dsimp only
  rw [integral_densAt_eq hsol ht, smul_eq_mul, ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun c => ?_)
  dsimp only
  rw [rightMap_eq]
  simp only [qIntegrand,score,regScore,oriented_sub,
    X_left K χ r₀ M δ H α f Zf keep Z ζ t hij,
    X_right K χ r₀ M δ H α f Zf keep Z ζ t hij,
    A_left K χ r₀ M δ H α f Zf I₂ Z t hij, Function.update_self, Function.update_of_ne hij,
    Bool.false_eq_true, ite_false, coeff, map_smul, real_inner_smul_left,
    real_inner_smul_right, smul_eq_mul]
  ring

#print axioms split_left
#print axioms split_right
end KineticRiesz.Pro.GradPair
end
