module
public import KineticRiesz.Pro.MainCEqualRaw
public import KineticRiesz.Pro.MainCBSpatial
public import KineticRiesz.Pro.MainCHMoment
set_option autoImplicit false
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
namespace KineticRiesz.Pro.MainC.Equal
open KineticRiesz.LaneC.Sec2 KineticRiesz.Impl.LaneC.LemPairAux
open KineticRiesz.Impl.LaneB.Vacuum KineticRiesz.Impl.LaneB.LemStats
open KineticRiesz.Exponents KineticRiesz.Impl.LaneD.PairParams
open KineticRiesz.Impl.LaneE.Criterion KineticRiesz.Impl.LaneC.PairFlow

variable {d N : ℕ} {K : Pos d → Pos d} {w f₀ : Phase d → ℝ}
    {f : ℝ → Phase d → ℝ} {Φ : ℝ → Phase d → Phase d}
    {χ : Pos d → ℝ} {ψ : ℝ → ℝ} {r b l R h t : ℝ}
    {Q : ℝ → Phase d × Phase d → ℝ → Phase d × Phase d} {T : ℝ≥0}
    {U : ℝ × Phase d × Phase d → ℝ}


/- The two terms differentiated in the projections have different
arguments. Keep them separate all the way to the moment bound. -/
def kickRow (c : Bool) (K : Pos d → Pos d) (f : ℝ → Phase d → ℝ)
    (U : ℝ × Phase d × Phase d → ℝ) (t : ℝ) (x y z : Phase d) :=
  if c then spatial U t (x,y) (kick K (f t) x z,0)
  else spatial U t (y,x) (0,kick K (f t) x z)

def row (c : Bool) (K : Pos d → Pos d) (f : ℝ → Phase d → ℝ)
    (U : ℝ × Phase d × Phase d → ℝ) (t : ℝ) (x z : Phase d) :=
  ∫ y, kickRow c K f U t x y z ∂densMeas (f t)

def drift (K : Pos d → Pos d) (f : ℝ → Phase d → ℝ)
    (U : ℝ × Phase d × Phase d → ℝ) (t : ℝ) (x y : Phase d) :=
  velocity U t (x,y) (vlasovForce K (f t) x.1,vlasovForce K (f t) y.1)

def correction (K : Pos d → Pos d) (f : ℝ → Phase d → ℝ)
    (U : ℝ × Phase d × Phase d → ℝ) (t : ℝ) (x y : Phase d) :=
  drift K f U t x y + row true K f U t x y + row false K f U t y x

def defect (K : Pos d → Pos d) (χ : Pos d → ℝ) (R : ℝ)
    (f : ℝ → Phase d → ℝ) (U : ℝ × Phase d × Phase d → ℝ) (t : ℝ)
    (x y : Phase d) :=
  partnerDeriv K χ R U t x y - recenter (densMeas (f t)) (partnerDeriv K χ R U t) x y

theorem defect_eq_zero (hd : d ≠ 2) (K : Pos d → Pos d) (χ : Pos d → ℝ) (R : ℝ)
    (f : ℝ → Phase d → ℝ) (U : ℝ × Phase d × Phase d → ℝ) (t : ℝ) :
    defect K χ R f U t = 0 := by
  have h (x y) : partnerDeriv K χ R U t x y = 0 := by
    unfold partnerDeriv partner
    simp only [KR, if_neg hd]
    exact map_zero (fderiv ℝ U (t,x,y))
  funext x y
  simp [defect,recenter,h]

theorem decompose {s CK e c₀ C : ℝ} {Cp : ℝ → ℝ}
    (hd : 2 ≤ d) (hK2 : ContDiffOn ℝ 2 K {0}ᶜ)
    (hs : 0 ≤ s) (hKb : KernelBounds s CK K) (hr : EqRange d s)
    (hw : IsAdmissibleWeight w) (hf₀ : IsLengthAdmissible w f₀)
    {a₀ : Phase d → ℝ} {Ca : ℝ} (ha₀ : IsLengthWitness w f₀ a₀ Ca)
    (hT : ENNReal.ofReal T < vlasovTStar K w f₀)
    (hsol : IsWeightedCharSol K w f₀ T f Φ)
    {Z : Icc (0 : ℝ) T → Icc (0 : ℝ) T → Phase d → Phase d}
    (hZ : IsVlasovTwoTimeFlowOn K T (fun t : Icc (0 : ℝ) T => f t) Z)
    (hχ : IsRadialCutoff χ) (hψ : IsScoreCutoff ψ)

    (hN : 2 ≤ N) (hQ : WindowBounds K χ ψ f (aAt a₀ Z) T N e c₀ r R b l h C Cp Q) :
    let U := B K χ ψ f (aAt a₀ Z) r b l h (inRange1 N c₀ r) Q
    let μ := fun t => densMeas (f t)
    ∀ᵐ t ∂volume.restrict (Icc (0:ℝ) T), ∀ᵐ z ∂(μ t).prod (μ t),
      equalKernel K χ R f U t z.1 z.2 =
        raw K χ R U t z.1 z.2 - correction K f U t z.1 z.2 + defect K χ R f U t z.1 z.2 := by
  intro U μ
  have hU := (projected_transport hd hK2 hs hKb hr hw hf₀ ha₀ hT hsol hZ hχ hψ hQ.hr
    (hQ.hl.trans_le hQ.hlb) hN hQ.hR hQ.hR1 hQ.hh hQ.hh1 hQ.hr1 hQ.hb1 hQ.hl
    (inRange1 N c₀ r) hQ.path).1
  have hP := pairB_spatial_projection hd hK2 hs hKb hr hw hf₀ ha₀ hT hsol hZ hχ hψ hQ.hr
    (hQ.hl.trans_le hQ.hlb) hN hQ.hR hQ.hR1 hQ.hh hQ.hh1 hQ.hr1 hQ.hb1 hQ.hl
    (inRange1 N c₀ r) hQ.path
  filter_upwards [pair_ae hsol hU,hP] with t ht ht'
  filter_upwards [ht.2,ht'] with z hz hz'
  let x := z.1
  let y := z.2
  let F := (K (x.1-y.1),K (y.1-x.1))
  let G := (vlasovForce K (f t) x.1,vlasovForce K (f t) y.1)
  let P := (KR K χ R (x.1-y.1),KR K χ R (y.1-x.1))
  have he : velocity U t z (F-G) = spatial U t z (kick K (f t) x y,kick K (f t) y x) :=
    velocity_apply hz (F-G)
  have he' : velocity U t z P = partnerDeriv K χ R U t x y := velocity_apply hz P
  have hA : samePair K f (project μ U) t x y = velocity U t z (F-G) -
      row false K f U t y x - row true K f U t x y := by
    rw [he]
    exact (hz' (kick K (f t) x y) (kick K (f t) y x)).2.2
  change samePair K f (project μ U) t x y - recenter (μ t) (partnerDeriv K χ R U t) x y =
    velocity U t z (F-P) - (velocity U t z G +
      row true K f U t x y + row false K f U t y x) + (partnerDeriv K χ R U t x y -
      recenter (μ t) (partnerDeriv K χ R U t) x y)
  rw [hA,map_sub,map_sub,he']
  ring

#print axioms decompose
#print axioms defect_eq_zero
end KineticRiesz.Pro.MainC.Equal
