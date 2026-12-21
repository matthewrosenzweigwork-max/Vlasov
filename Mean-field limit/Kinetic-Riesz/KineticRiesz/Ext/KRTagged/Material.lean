module
public import KineticRiesz.Ext.KRTagged.Track
public import KineticRiesz.Ext.KRTagged.Pullback

set_option autoImplicit false
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Metric Topology
open scoped Interval NNReal ENNReal
namespace KineticRiesz.Pro.Tagged
open KineticRiesz.Pro.SF KineticRiesz.Fluct KineticRiesz.Pro.Fluct

variable {d : ℕ} {K : Pos d → Pos d} {w f₀ : Phase d → ℝ}
    {T : ℝ≥0} {f : ℝ → Phase d → ℝ} {Φ : ℝ → Phase d → Phase d}
    {Zf : Icc (0:ℝ) T → Icc (0:ℝ) T → Phase d → Phase d}
    {L : ℝ≥0} {χ : Pos d → ℝ} {r h : ℝ}


theorem material_pair (hd : 2 ≤ d) (hK2 : ContDiffOn ℝ 2 K {0}ᶜ) {s CK : ℝ}
    (hs : 0 ≤ s) (hKb : KernelBounds s CK K) (hr : EqRange d s)
    (hw : IsAdmissibleWeight w) (hf : IsLengthAdmissible w f₀)
    (hT : (T : ℝ≥0∞) < vlasovTStar K w f₀)
    (hsol : IsWeightedCharSol K w f₀ T f Φ)
    (hZ : IsVlasovTwoTimeFlowOn K T (fun a => f a) Zf)
    (hχ : KineticRiesz.Fluct.IsRadialCutoff χ) (hr₀ : 0 < r) (hh : 0 < h) :
    ∀ N, 2 ≤ N → ∀ i j : Fin N, i ≠ j → ∀ Z : Config d N, SurvivesOn (newtonField K) T Z →
    let path := fun (u:ℝ) => particlePath (newtonField K) T Z (clampT T u)
    let B := fun u => centerSecond (f (clampT T u)) (scoreFreeB K χ Zf r h (clampT T u))
    let A := fun u => centerSecond (f (clampT T u)) (scoreFreeA K χ Zf r h (clampT T u))
    let G := fun (_u:ℝ) (x y : Phase d) => dyadicPiece K χ r (x.1-y.1)
    let L := fun u => centerSecond (f (clampT T u)) (G u)
    let U := fun u (l:Fin N) => (newtonField K (path u) l).2 - vlasovForce K (f (clampT T u)) (path u l).1
    let Y := fun u => velPairFDeriv (B u) (path u i) (path u j) (U u i,U u j)
    let H := fun u => A u (path u i) (path u j)
    let J := fun u => L u (path u i) (path u j)
    IntervalIntegrable H volume 0 T ∧ IntervalIntegrable Y volume 0 T ∧ IntervalIntegrable J volume 0 T ∧
    ∀ t ∈ Icc (0:ℝ) T, (∫ u in (0:ℝ)..t, J u) =
     B t (path t i) (path t j) + (∫ u in (0:ℝ)..t, H u) - (∫ u in (0:ℝ)..t, Y u) := by
  haveI : ContinuousSMul ℝ (Phase d × Phase d) := Prod.continuousSMul
  obtain ⟨L,_,hL,_⟩ := LaneA.weightedCharSol_force_lip_bdd hd hK2 hKb
    (by linarith only [LaneA.one_add_lt_of_eqRange hr]) hw hsol
  have hv : ∀ a ∈ Icc (0:ℝ) T, LipschitzWith (max 1 L) (phaseFieldAt K f a) :=
    fun a ha => LaneA.phaseField_lipschitz (F := fun u => vlasovForce K (f u)) (t := a) (hL a ha)
  obtain ⟨_,_,_,H⟩ := Material.regular hd hK2 hs hKb hr hw hf hsol hZ hv hχ hr₀
  intro N _ i j _ Z hsurv path B A G L' U Y F J
  obtain ⟨hxi,hui,hdi⟩ := Material.pullback hd hK2 hs hKb hr hw hf hT hsol hZ hsurv i
  obtain ⟨hxj,huj,hdj⟩ := Material.pullback hd hK2 hs hKb hr hw hf hT hsol hZ hsurv j
  let x := fun u => (path u i,path u j)
  let e := fun u => (((0:Pos d),U u i),((0:Pos d),U u j))
  let D := fun u => fderiv ℝ (Function.uncurry (B u)) (x u) (e u)
  have hx : ContinuousOn x (Icc (0:ℝ) T) := hxi.prodMk hxj
  have he : ContinuousOn e (Icc (0:ℝ) T) :=
    (continuousOn_const.prodMk hui).prodMk (continuousOn_const.prodMk huj)
  obtain ⟨hi,hD,hJ,h⟩ := H.material hh hx he (fun a ha => (hdi a ha).prodMk (hdj a ha))
  obtain ⟨_,hB⟩ := H.b_diff hh
  have hY : Y = D := by
    funext u
    have hdu := (hB _ (clampT T u).2).1
    rw [show clampT T (clampT T u) = clampT T u from projIcc_val _ _] at hdu
    exact Material.velocity_fderiv hdu (path u i) (path u j) (U u i) (U u j)
  rw [hY]
  exact ⟨hi,hD,hJ,h⟩

#print axioms material_pair
#check material_pair
end KineticRiesz.Pro.Tagged
