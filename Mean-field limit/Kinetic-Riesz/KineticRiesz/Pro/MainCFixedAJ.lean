module
public import KineticRiesz.Pro.MainCMeasA
public import KineticRiesz.Pro.MainCFixedBA
public import KineticRiesz.Pro.MainCFixedSq
public import KineticRiesz.Pro.MainCFixedJ
public import KineticRiesz.Pro.MainCFixedProj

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

theorem fixed_ABJ (hd : 2 ≤ d) (hK2 : ContDiffOn ℝ 2 K {0}ᶜ)
    {s CK : ℝ} (hs : 0 ≤ s) (hKb : KernelBounds s CK K) (hr : EqRange d s)
    (hw : IsAdmissibleWeight w) (hf₀ : IsLengthAdmissible w f₀)
    {a₀ : Phase d → ℝ} {Ca : ℝ} (ha₀ : IsLengthWitness w f₀ a₀ Ca)
    (hT : ENNReal.ofReal T < vlasovTStar K w f₀)
    (hsol : IsWeightedCharSol K w f₀ T f Φ)
    {Z : Icc (0 : ℝ) T → Icc (0 : ℝ) T → Phase d → Phase d}
    (hZ : IsVlasovTwoTimeFlowOn K T (fun t : Icc (0 : ℝ) T => f t) Z)
    (hχ : IsRadialCutoff χ) (hψ : IsScoreCutoff ψ)
    (ht : t ∈ Icc (0:ℝ) T) {e κ c₀ : ℝ} {Cp : ℝ → ℝ}
    (hQ : ∀ᶠ N in atTop, 2 ≤ N ∧ WindowBounds K χ ψ f (aAt a₀ Z) T N e c₀ r R
      (bb d e κ N r) (lam d e κ N r) h C Cp (P N)) :
    let cut := fun N => inRange1 N c₀ r
    let μ := fun t => densMeas (f t)
    let AN := fun N : ℕ => A K χ ψ f (aAt a₀ Z) r (bb d e κ N r) (lam d e κ N r) h (cut N) (P N)
    let BN := fun N : ℕ => B K χ ψ f (aAt a₀ Z) r (bb d e κ N r) (lam d e κ N r) h (cut N) (P N)
    let A₀ := fun N x y => project μ (AN N) (t,x,y)
    let B₀ := fun N x y => project μ (BN N) (t,x,y)
    let J₀ := fun N => weakJ K f (project μ (BN N)) t
    let ν := (μ t).prod (μ t)
    (∃ A' J' : Phase d → Phase d → ℝ,
      AEStronglyMeasurable (Function.uncurry A') ν ∧ AEStronglyMeasurable (Function.uncurry J') ν ∧
      Tendsto (fun N => eLpNorm (Function.uncurry (A₀ N) - Function.uncurry A') 2 ν) atTop (𝓝 0) ∧
      Tendsto (fun N => eLpNorm (Function.uncurry (J₀ N) - Function.uncurry J') 2 ν) atTop (𝓝 0)) ∧
    (∃ B' : Phase d → Phase d → ℝ, AEStronglyMeasurable (Function.uncurry B') ν ∧
      Tendsto (fun N => eLpNorm (Function.uncurry (B₀ N) - Function.uncurry B') 2 ν) atTop (𝓝 0)) := by
  intro cut μ AN BN A₀ B₀ J₀ ν
  have hμ : IsProbabilityMeasure (densMeas (f t)) := isProbabilityMeasure_densMeas_sol hf₀ hsol ht
  obtain ⟨⟨D,hD⟩,hl⟩ := fixed_BA hd hK2 hs hKb hr hw hf₀ ha₀ hT hsol hZ hχ hψ ht hQ
  have hm : ∀ᶠ N in atTop, Measurable (fun p => AN N (t,p)) ∧ Measurable (fun p => BN N (t,p)) := by
    filter_upwards [hQ] with N hN
    obtain ⟨hN,hW⟩ := hN
    have hA := meas_A hd hK2 hs hKb hr hw hf₀ ha₀ hT hsol hZ hχ hψ hN hW
    have he : (projIcc 0 (T:ℝ) T.2 t : ℝ) = t := congrArg Subtype.val (projIcc_of_mem T.2 ht)
    obtain ⟨hB,_,_⟩ := projected_transport hd hK2 hs hKb hr hw hf₀ ha₀ hT hsol hZ hχ hψ hW.hr
      (hW.hl.trans_le hW.hlb) hN hW.hR hW.hR1 hW.hh hW.hh1 hW.hr1 hW.hb1 hW.hl (cut N) hW.path
    refine ⟨?_,(hB.continuousOn.comp_continuous (continuous_const.prodMk continuous_id)
      (fun p => ⟨ht,mem_univ _⟩)).measurable⟩
    have h' := hA.comp (show Measurable fun p : Phase d × Phase d => (t,p)
      from measurable_prodMk_left)
    simpa only [Function.comp_def,he] using h'
  let A' := A K χ ψ f (aAt a₀ Z) r (r ^ beta e) 1 h false (freePair Z)
  let B' := B K χ ψ f (aAt a₀ Z) r (r ^ beta e) 1 h false (freePair Z)
  obtain ⟨hAm,hAl⟩ := recenter_limit (μ := μ t) (G := fun n x y => AN n (t,x,y))
    (G' := fun x y => A' (t,x,y)) (hm.mono fun n hn => hn.1)
    (hD.mono fun n hn x y => (hn (x,y)).1) (hl.mono fun p hp => hp.1)
  obtain ⟨hBm,hBl⟩ := recenter_limit (μ := μ t) (G := fun n x y => BN n (t,x,y))
    (G' := fun x y => B' (t,x,y)) (hm.mono fun n hn => hn.2)
    (hD.mono fun n hn x y => (hn (x,y)).2) (hl.mono fun p hp => hp.2)
  obtain ⟨D',hD',hscore⟩ := score_sigma_total hd hK2 hs hKb hr hw hf₀ ha₀ hT hsol hZ
  obtain ⟨_,_,hG⟩ := glaeser hd hK2 hs hKb hr hw hf₀ ha₀ hT hsol hZ
  obtain ⟨_,_,hLip,_⟩ := KineticRiesz.LaneA.weightedCharSol_force_lip_bdd hd hK2 hKb
    (s_lt_of_eqRange hr) hw hsol
  have hFm := measurable_fluct (hsol.regular t ht).1
    (measurable_of_continuousOn_compl_singleton 0 hK2.continuousOn)
    (hLip t ht).continuous.measurable
  have hsc (z) : ∫⁻ x, ‖fluct K (f t) x z‖ₑ ∂μ t ≤ D' := by
    refine le_trans ?_ (hscore t ht 1 one_pos z)
    refine lintegral_mono fun x => le_mul_of_one_le_right zero_le ?_
    rw [ENNReal.one_le_ofReal]
    exact le_add_of_nonneg_right (inv_nonneg.mpr (add_nonneg
      (((hG t ht).2.1.2.1 x).1) zero_le_one))
  obtain ⟨⟨D₁,hJb⟩,hJl⟩ := weakJ_limit hFm hD' hsc (V := fun n => project μ (BN n))
    (U := project μ B') hBm hBl
  have hJm : ∀ᶠ n in atTop, Measurable (Function.uncurry (J₀ n)) :=
    hBm.mono fun n hn => weakJ_meas hFm (U := project μ (BN n)) hn.1
  obtain ⟨ham,hal⟩ := bounded_sq_limit (F := fun n => Function.uncurry (A₀ n))
    (F' := fun p => project μ A' (t,p)) (hAm.mono fun _ hn => hn.1)
    (hAm.mono fun _ hn => hn.2) hAl
  obtain ⟨hjm,hjl⟩ := bounded_sq_limit (F' := Function.uncurry (weakJ K f (project μ B') t))
    hJm hJb hJl
  refine ⟨⟨fun x y => project μ A' (t,x,y),weakJ K f (project μ B') t,ham,hjm,hal,hjl⟩,
    fun x y => project μ B' (t,x,y),?_⟩
  exact bounded_sq_limit (F := fun n => Function.uncurry (B₀ n))
    (F' := fun p => project μ B' (t,p)) (hBm.mono fun _ hn => hn.1)
    (hBm.mono fun _ hn => hn.2) hBl

theorem fixed_AJ (hd : 2 ≤ d) (hK2 : ContDiffOn ℝ 2 K {0}ᶜ)
    {s CK : ℝ} (hs : 0 ≤ s) (hKb : KernelBounds s CK K) (hr : EqRange d s)
    (hw : IsAdmissibleWeight w) (hf₀ : IsLengthAdmissible w f₀)
    {a₀ : Phase d → ℝ} {Ca : ℝ} (ha₀ : IsLengthWitness w f₀ a₀ Ca)
    (hT : ENNReal.ofReal T < vlasovTStar K w f₀)
    (hsol : IsWeightedCharSol K w f₀ T f Φ)
    {Z : Icc (0 : ℝ) T → Icc (0 : ℝ) T → Phase d → Phase d}
    (hZ : IsVlasovTwoTimeFlowOn K T (fun t : Icc (0 : ℝ) T => f t) Z)
    (hχ : IsRadialCutoff χ) (hψ : IsScoreCutoff ψ)
    (ht : t ∈ Icc (0:ℝ) T) {e κ c₀ : ℝ} {Cp : ℝ → ℝ}
    (hQ : ∀ᶠ N in atTop, 2 ≤ N ∧ WindowBounds K χ ψ f (aAt a₀ Z) T N e c₀ r R
      (bb d e κ N r) (lam d e κ N r) h C Cp (P N)) :
    let cut := fun N => inRange1 N c₀ r
    let μ := fun t => densMeas (f t)
    let AN := fun N : ℕ => A K χ ψ f (aAt a₀ Z) r (bb d e κ N r) (lam d e κ N r) h (cut N) (P N)
    let BN := fun N : ℕ => B K χ ψ f (aAt a₀ Z) r (bb d e κ N r) (lam d e κ N r) h (cut N) (P N)
    let A₀ := fun N x y => project μ (AN N) (t,x,y)
    let J₀ := fun N => weakJ K f (project μ (BN N)) t
    let ν := (μ t).prod (μ t)
    ∃ A' J' : Phase d → Phase d → ℝ,
      AEStronglyMeasurable (Function.uncurry A') ν ∧ AEStronglyMeasurable (Function.uncurry J') ν ∧
      Tendsto (fun N => eLpNorm (Function.uncurry (A₀ N) - Function.uncurry A') 2 ν) atTop (𝓝 0) ∧
      Tendsto (fun N => eLpNorm (Function.uncurry (J₀ N) - Function.uncurry J') 2 ν) atTop (𝓝 0) :=
  (fixed_ABJ hd hK2 hs hKb hr hw hf₀ ha₀ hT hsol hZ hχ hψ ht hQ).1

#print axioms fixed_AJ
end KineticRiesz.Pro.MainC
