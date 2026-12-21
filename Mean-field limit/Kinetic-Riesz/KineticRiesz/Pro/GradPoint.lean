module
public import KineticRiesz.Pro.GradBoth
public import KineticRiesz.Pro.GradPairBound

/-! Apply the pair estimate with its scalar and vector second endpoint. -/
set_option autoImplicit false
@[expose] public section
noncomputable section
namespace KineticRiesz.Pro.GradPair
open MeasureTheory Set Filter Topology KineticRiesz KineticRiesz.LaneC.Sec2 KineticRiesz.Exponents
open KineticRiesz.Impl.LaneC.LemFieldderAux KineticRiesz.Impl.LaneC.ShiftsAux
open KineticRiesz.Impl.LaneC.PropGradientAux KineticRiesz.Impl.LaneB.Vacuum
open KineticRiesz.Impl.LaneM.Grad.QAsmSliceCov
open scoped ENNReal NNReal InnerProductSpace
variable {d : ℕ} {K : Pos d → Pos d} {χ : Pos d → ℝ}
  {s CK : ℝ} {w f₀ : Phase d → ℝ} {T : ℝ≥0}
  {f : ℝ → Phase d → ℝ} {Φ : ℝ → Phase d → Phase d}
  {Zf : Icc (0 : ℝ) T → Icc (0 : ℝ) T → Phase d → Phase d}


open KineticRiesz.Pro.GradMean

local instance : NormedAddCommGroup (Mat d) := inferInstance
local instance : NormedSpace ℝ (Mat d) := inferInstance
local instance : NormedAddCommGroup (MatDual d) := inferInstance
local instance : NormedSpace ℝ (MatDual d) := inferInstance


local instance {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] :
    NormedAddCommGroup (X →L[ℝ] ℝ) := inferInstance
local instance {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] :
    NormedSpace ℝ (X →L[ℝ] ℝ) := inferInstance


variable {a₀ : Phase d → ℝ} {Ca : ℝ} {ψ : ℝ → ℝ}

theorem q_pointwise (hd : 2 ≤ d) (hs : 0 ≤ s) (hK2 : ContDiffOn ℝ 2 K {0}ᶜ)
    (hKb : KernelBounds s CK K) (hr : EqRange d s) (hχ : IsRadialCutoff χ)
    (hw : IsAdmissibleWeight w) (hf₀ : IsLengthAdmissible w f₀) (ha₀ : IsLengthWitness w f₀ a₀ Ca)
    (hT : ENNReal.ofReal T < vlasovTStar K w f₀) (hsol : IsWeightedCharSol K w f₀ T f Φ)
    (hZ : IsVlasovTwoTimeFlowOn K T (fun t : Icc (0 : ℝ) T => f t) Zf) (hψ : IsScoreCutoff ψ) :
    QPointwise s K χ ψ f w a₀ Zf := by
  refine q_both hd hs hK2 hKb hr hχ hw hf₀ ha₀ hT hsol hZ hψ ?_ ?_
  · intro Cim C Cw L Ck hfin hC hCw hL hk
    exact pair_bound d (leftMap (F := Mat d)) hfin hC hC hCw hL hk hC
  · intro Cim C Cw L Ck hfin hC hCw hL hk
    exact pair_bound d (rightMap (E := Pos d)) hfin hC hC hCw hL hk hC

#print axioms q_pointwise
end KineticRiesz.Pro.GradPair
