module
public import KineticRiesz.Pro.GradMeanKernel
public import KineticRiesz.Impl.LaneC.PropGradientRemove
public import KineticRiesz.Impl.LaneC.PropGradientTwohitParts
public import KineticRiesz.Impl.LaneM.Grad.QAsmSliceCov

/-! # The two endpoints of the second-range conditional integral
Source lines 2637–2652. We use the update invariances of PropGradientRemove
and PropGradientTwohitParts as in the first-range argument in PropGradientFinePairAux.
The score may be attached to either endpoint. Both orientations of the kernel
are allowed, including a kernel with no parity assumption. -/

set_option autoImplicit false
@[expose] public section
noncomputable section
namespace KineticRiesz.Pro.GradPair

open MeasureTheory Set Filter Topology KineticRiesz KineticRiesz.LaneC.Sec2 KineticRiesz.Exponents
open KineticRiesz.Impl.LaneC.LemFieldderAux KineticRiesz.Impl.LaneC.ShiftsAux
open KineticRiesz.Impl.LaneC.PropGradientAux KineticRiesz.Impl.LaneB.Vacuum
open scoped ENNReal NNReal InnerProductSpace

variable {d N : ℕ} {K : Pos d → Pos d} {χ : Pos d → ℝ} {ψ : ℝ → ℝ}
  {r₀ M δ H α : ℝ}
  {s CK Ca : ℝ} {w f₀ a₀ : Phase d → ℝ} {T : ℝ≥0}
  {f : ℝ → Phase d → ℝ} {Φ : ℝ → Phase d → Phase d}
  {Zf : Icc (0 : ℝ) T → Icc (0 : ℝ) T → Phase d → Phase d}

open KineticRiesz.Pro.GradMean KineticRiesz.Impl.LaneM.Grad.QAsmSliceCov

abbrev Mat (d : ℕ) := Pos d →L[ℝ] Pos d
abbrev MatDual (d : ℕ) := Mat d →L[ℝ] ℝ

-- Use the existing dual space instances without unfolding every nested map.
local instance {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] :
    NormedAddCommGroup (X →L[ℝ] ℝ) := inferInstance
local instance {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] :
    NormedSpace ℝ (X →L[ℝ] ℝ) := inferInstance

def leftMap {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] :
    F →L[ℝ] ℝ →L[ℝ] (F →L[ℝ] ℝ) →L[ℝ] ℝ :=
  (ContinuousLinearMap.lsmul ℝ ℝ).flip.comp (ContinuousLinearMap.apply ℝ ℝ)

def leftArg (v w : Pos d) : MatDual d :=
  (innerSL ℝ v).comp (ContinuousLinearMap.apply ℝ (Pos d) w)

def rightMap {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] :
    (E →L[ℝ] E) →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ :=
  ((ContinuousLinearMap.compL ℝ E (E →L[ℝ] ℝ) (E →L[ℝ] ℝ)).flip
    (innerSL ℝ)).comp (ContinuousLinearMap.compL ℝ E E ℝ).flip

theorem leftMap_eq (D : Mat d) (b : ℝ) (v w : Pos d) :
    leftMap D b (leftArg v w) = b * inner ℝ v (D w) := rfl

theorem rightMap_eq (D : Mat d) (v w : Pos d) :
    rightMap D v w = inner ℝ v (D w) := rfl

variable (K χ) (r₀ M δ H α) (f Zf) (keep : Finset (Fin N)) (Z : Config d N)
  (i j : Fin N) (ζ t : ℝ)

def vShift (x v : Pos d) : Pos d :=
  -ζ • Ushift K χ r₀ M δ H α f Zf keep (Function.update Z i (x,v)) i j t

def shiftedX (u : ℝ) (a : Phase d) : Pos d :=
  (flowAt Zf u t (slicePhi (vShift K χ r₀ M δ H α f Zf keep Z i j ζ t) a)).1

theorem X_single (a : Phase d) (u : ℝ) :
    Xtilde K χ r₀ M δ H α f Zf keep (Function.update Z i a) i j ζ t u =
      shiftedX K χ r₀ M δ H α f Zf keep Z i j ζ t u a := by
  simp only [Xtilde, Function.update_self, shiftedX, slicePhi, vShift, neg_smul, sub_eq_add_neg]

variable {i j}
theorem X_left (hij : i ≠ j) (a c : Phase d) (u : ℝ) :
    Xtilde K χ r₀ M δ H α f Zf keep (Function.update (Function.update Z i a) j c) i j ζ t u =
      shiftedX K χ r₀ M δ H α f Zf keep Z i j ζ t u a := by
  rw [Xtilde_update_fixed K χ r₀ M δ H α f Zf keep _ hij, X_single]

theorem X_right (hij : i ≠ j) (a c : Phase d) (u : ℝ) :
    Xtilde K χ r₀ M δ H α f Zf keep (Function.update (Function.update Z i a) j c) j i ζ t u =
      shiftedX K χ r₀ M δ H α f Zf keep Z j i ζ t u c := by
  rw [Function.update_comm hij, X_left K χ r₀ M δ H α f Zf keep Z ζ t hij.symm]

theorem A_left (hij : i ≠ j) (a c : Phase d) (ch : Bool) :
    Afield K χ r₀ M δ H α f Zf keep (Function.update (Function.update Z i a) j c) i j t ch =
      Afield K χ r₀ M δ H α f Zf keep (Function.update Z i a) i j t ch :=
  Afield_congr K χ r₀ M δ H α f Zf (Function.update_of_ne hij _ _) (fun _ _ _ ne =>
    Function.update_of_ne ne _ _) _ _

def coeff (I₂ : Finset (Fin N)) (Z : Config d N) (i j : Fin N) (Achoice : Bool)
    (P : ℝ → Phase d → Mat d) (u : ℝ) (a : Phase d) : Pos d :=
  P u a (Afield K χ r₀ M δ H α f Zf I₂ (Function.update Z i a) i j t Achoice)

def score (ψ : ℝ → ℝ) (b : ℝ) (a₀ : Phase d → ℝ) (u : ℝ) (c : Phase d) :=
  regScore ψ b (aAt a₀ Zf u) (f u) (flowAt Zf u t c)

end KineticRiesz.Pro.GradPair
end
