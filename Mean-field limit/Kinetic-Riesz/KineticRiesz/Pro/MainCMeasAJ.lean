module
public import KineticRiesz.Pro.MainCMeasA
public import KineticRiesz.Pro.MainCMeasJ

set_option autoImplicit false
@[expose] public section
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal
namespace KineticRiesz.Pro.MainC
open KineticRiesz.LaneC.Sec2 KineticRiesz.Impl.LaneC.LemPairAux
open KineticRiesz.Impl.LaneB.Vacuum
variable {d N : ℕ} {K : Pos d → Pos d} {w f₀ : Phase d → ℝ}
    {f : ℝ → Phase d → ℝ} {Φ : ℝ → Phase d → Phase d}
    {χ : Pos d → ℝ}

variable {a : ℝ → Phase d → ℝ} {ψ : ℝ → ℝ} {r b R h t : ℝ} {c : Bool}
    {Q : ℝ → Phase d × Phase d → ℝ → Phase d × Phase d}
    {T L LR : ℝ≥0}

variable {M LG : ℝ≥0}


open KineticRiesz.Exponents KineticRiesz.Impl.LaneD.PairParams
open KineticRiesz.Impl.LaneE.Criterion KineticRiesz.Impl.LaneC.LemFieldderAux

open KineticRiesz.Impl.LaneC.ShiftsAux

open KineticRiesz.Impl.LaneB.LemStats

open KineticRiesz.Impl.LaneA.ForceC1

attribute [local instance] sigmaFinite_volume_pos isAddHaarMeasure_volume_pos isAddHaarMeasure_volume_phase

variable {U : ℝ × Phase d × Phase d → ℝ} {C : ℝ}

open KineticRiesz.Impl.LaneC.PairFlow
variable {Z : Icc (0 : ℝ) T → Icc (0 : ℝ) T → Phase d → Phase d}
    {P : ℕ → ℝ → Phase d × Phase d → ℝ → Phase d × Phase d}

theorem meas_AJ (hd : 2 ≤ d) (hK2 : ContDiffOn ℝ 2 K {0}ᶜ)
    {s CK : ℝ} (hs : 0 ≤ s) (hKb : KernelBounds s CK K) (hr : EqRange d s)
    (hw : IsAdmissibleWeight w) (hf₀ : IsLengthAdmissible w f₀)
    {a₀ : Phase d → ℝ} {Ca : ℝ} (ha₀ : IsLengthWitness w f₀ a₀ Ca)
    (hT : ENNReal.ofReal T < vlasovTStar K w f₀)
    (hsol : IsWeightedCharSol K w f₀ T f Φ)
    {Z : Icc (0 : ℝ) T → Icc (0 : ℝ) T → Phase d → Phase d}
    (hZ : IsVlasovTwoTimeFlowOn K T (fun t : Icc (0 : ℝ) T => f t) Z)
    (hχ : IsRadialCutoff χ) (hψ : IsScoreCutoff ψ)
    {e c₀ l C : ℝ} {Cp : ℝ → ℝ}
    (hN : 2 ≤ N) (hQ : WindowBounds K χ ψ f (aAt a₀ Z) T N e c₀ r R b l h C Cp Q) :
    let μ := fun t => densMeas (f t)
    let U := project μ (A K χ ψ f (aAt a₀ Z) r b l h (inRange1 N c₀ r) Q)
    let V := project μ (B K χ ψ f (aAt a₀ Z) r b l h (inRange1 N c₀ r) Q)
    Measurable (fun p : ℝ × Phase d × Phase d => U (projIcc 0 (T:ℝ) T.2 p.1,p.2)) ∧
      Measurable (fun p : ℝ × Phase d × Phase d =>
        weakJ K f V (projIcc 0 (T:ℝ) T.2 p.1) p.2.1 p.2.2) := by
  intro μ U V
  obtain ⟨L,M,hL,hM⟩ := KineticRiesz.LaneA.weightedCharSol_force_lip_bdd hd hK2 hKb
    (s_lt_of_eqRange hr) hw hsol
  have hc := f_proj_continuous hf₀ hsol hZ hL hM
    (measurable_of_continuousOn_compl_singleton 0 hK2.continuousOn)
  have hA := meas_A hd hK2 hs hKb hr hw hf₀ ha₀ hT hsol hZ hχ hψ hN hQ
  obtain ⟨_,hV,_⟩ := projected_transport hd hK2 hs hKb hr hw hf₀ ha₀ hT hsol hZ hχ hψ hQ.hr
    (hQ.hl.trans_le hQ.hlb) hN hQ.hR hQ.hR1 hQ.hh hQ.hh1 hQ.hr1 hQ.hb1 hQ.hl
    (inRange1 N c₀ r) hQ.path
  refine ⟨?_,meas_J hd hK2 hs hKb hr hw hf₀ hsol hZ hV⟩
  exact dens_recenter_meas (f := fun t => f (projIcc 0 (T:ℝ) T.2 t))
    (U := fun t x y => A K χ ψ f (aAt a₀ Z) r b l h (inRange1 N c₀ r) Q
      (projIcc 0 (T:ℝ) T.2 t,x,y)) hc.measurable hA

#print axioms meas_AJ
end KineticRiesz.Pro.MainC
