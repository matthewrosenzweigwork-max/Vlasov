module
public import KineticRiesz.Pro.GradApply
public import KineticRiesz.Pro.GradVel
public import KineticRiesz.Pro.GradMeanDet
public import KineticRiesz.Pro.GradOuterPoint

/-! Uniformity for both possible score locations, with a common constant and
a common size threshold chosen before all particle, time and cutoff choices. -/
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

theorem q_both (hd : 2 ≤ d) (hs : 0 ≤ s) (hK2 : ContDiffOn ℝ 2 K {0}ᶜ)
    (hKb : KernelBounds s CK K) (hr : EqRange d s) (hχ : IsRadialCutoff χ)
    (hw : IsAdmissibleWeight w) (hf₀ : IsLengthAdmissible w f₀) (ha₀ : IsLengthWitness w f₀ a₀ Ca)
    (hT : ENNReal.ofReal T < vlasovTStar K w f₀) (hsol : IsWeightedCharSol K w f₀ T f Φ)
    (hZ : IsVlasovTwoTimeFlowOn K T (fun t : Icc (0 : ℝ) T => f t) Zf) (hψ : IsScoreCutoff ψ)
    (hleft : ∀ {Cim : ℝ≥0∞} {C Cw L Ck : ℝ}, Cim ≠ ⊤ → 0 ≤ C → 0 ≤ Cw → 0 ≤ L → 0 ≤ Ck →
      PairInputs (leftMap (F := Mat d)) Cim C C Cw L Ck C)
    (hright : ∀ {Cim : ℝ≥0∞} {C Cw L Ck : ℝ}, Cim ≠ ⊤ → 0 ≤ C → 0 ≤ Cw → 0 ≤ L → 0 ≤ Ck →
      PairInputs (rightMap (E := Pos d)) Cim C C Cw L Ck C) :
    QPointwise s K χ ψ f w a₀ Zf := by
  refine ⟨1,zero_lt_one,?_⟩
  intro r₀ hr₀ _ e κ K₀ hκ hαs _ _ δ hδ _
  obtain ⟨R,Cw,hR,hCw,Cim,hfin,hV⟩ :=
    vShift_bounds hd hs hK2 hKb hr hχ hw hf₀ hsol hZ hαs hr₀ hδ
  obtain ⟨C,hC,hdets⟩ := deterministic hψ hd hs hK2 hKb hr hw hf₀ ha₀ hT hsol hZ hχ hαs hR
  have hv : ShiftInputs K χ f w Zf e r₀ δ R Cw Cim := hV
  obtain ⟨D₁,hD₁,N₁,h₁⟩ := applied_of_data hd hs hK2 hKb hr hχ hw hf₀ hsol hZ hαs hr₀
    hCw hC hv (leftMap (F := Mat d)) (fun _ _ => hleft hfin hC hCw.le)
  obtain ⟨D₂,_,N₂,h₂⟩ := applied_of_data hd hs hK2 hKb hr hχ hw hf₀ hsol hZ hαs hr₀
    hCw hC hv (rightMap (E := Pos d)) (fun _ _ => hright hfin hC hCw.le)
  refine ⟨max D₁ D₂,hD₁.trans (le_max_left _ _),max N₁ N₂,?_⟩
  intro N hN H M hrng t ht b hb keep I₂ p q hij _ _ _ _ _ ζ hζ r hrr ξ _ hξ P hPm hP ch sc o u hu A U
  have hu' : u ∈ Icc (0 : ℝ) T := ⟨(le_max_right _ _).trans hu.1,hu.2.trans ht.2⟩
  obtain ⟨hL,hR'⟩ := hdets b hb.1 u hu' t ht r hrr o ξ hξ P hPm hP
  cases sc
  · obtain ⟨a,ha,hb',hi⟩ := h₂ _ (le_max_right D₁ D₂) N ((le_max_right _ _).trans hN)
      κ K₀ H M hκ hrng t ht u hu' keep (keep \ pairSet q) I₂ Finset.sdiff_subset
      p.1 p.2 ζ hζ r hrr o ch _ _ hR'
    refine ⟨a,ha,hb',fun Z hz => ?_⟩
    rw [split_right hsol ht hij]
    exact hi Z hz
  · obtain ⟨a,ha,hb',hi⟩ := h₁ _ (le_max_left D₁ D₂) N ((le_max_left _ _).trans hN)
      κ K₀ H M hκ hrng t ht u hu' keep (keep \ pairSet q) I₂ Finset.sdiff_subset
      p.1 p.2 ζ hζ r hrr o ch _ _ hL
    refine ⟨a,ha,hb',fun Z hz => ?_⟩
    rw [split_left hsol ht hij]
    exact hi Z hz

#print axioms q_both
end KineticRiesz.Pro.GradPair
