module
public import KineticRiesz.Pro.MainCCommute

/-! The identity eq:transport at manuscript lines 1301–1308.
The partner force is subtracted inside the projection, including the
two-dimensional regularized acceleration and its exact normalization. -/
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

variable {a : ℝ → Phase d → ℝ} {ψ : ℝ → ℝ} {r b lam R h t : ℝ} {c : Bool}
    {Q : ℝ → Phase d × Phase d → ℝ → Phase d × Phase d}
    {T L LR : ℝ≥0}

variable {M LG : ℝ≥0}

open KineticRiesz.Impl.LaneE.Criterion KineticRiesz.Impl.LaneB.LemStats

theorem recenter_congr_ae {E : Type*} [MeasurableSpace E] {μ : Measure E}
    [IsProbabilityMeasure μ] {V W : E × E → ℝ}
    (he : ∀ᵐ p ∂μ.prod μ, V p = W p) :
    ∀ᵐ p ∂μ.prod μ, recenter μ (fun x y => V (x,y)) p.1 p.2 =
      recenter μ (fun x y => W (x,y)) p.1 p.2 := by
  have hrow : ∀ᵐ x ∂μ, ∀ᵐ y ∂μ, V (x,y) = W (x,y) := Measure.ae_ae_of_ae_prod he
  have hcol : ∀ᵐ y ∂μ, ∀ᵐ x ∂μ, V (x,y) = W (x,y) :=
    Measure.ae_ae_of_ae_prod (p := fun p : E × E => V (p.2,p.1) = W (p.2,p.1))
      (ae_swap_of_ae (p := fun p => V p = W p) he)
  have hab : (∫ x, ∫ y, V (x,y) ∂μ ∂μ) = ∫ x, ∫ y, W (x,y) ∂μ ∂μ :=
    integral_congr_ae (hrow.mono fun _ h => integral_congr_ae h)
  filter_upwards [he,Measure.quasiMeasurePreserving_fst.ae hrow,
    Measure.quasiMeasurePreserving_snd.ae hcol] with p hp hr hc
  unfold recenter
  rw [hab,integral_congr_ae hr,integral_congr_ae hc]
  exact congrArg (fun x => x - _ - _ + _) hp

noncomputable def partner (K : Pos d → Pos d) (χ : Pos d → ℝ) (R : ℝ)
    (z : Phase d × Phase d) : Phase d × Phase d :=
  ((0, KR K χ R (z.1.1-z.2.1)),(0, KR K χ R (z.2.1-z.1.1)))

noncomputable def pairSource (K : Pos d → Pos d) (χ : Pos d → ℝ) (ψ : ℝ → ℝ)
    (f a : ℝ → Phase d → ℝ) (N : ℕ) (R r b lam h : ℝ) (cut : Bool)
    (Q : ℝ → Phase d × Phase d → ℝ → Phase d × Phase d)
    (t : ℝ) (z : Phase d × Phase d) : ℝ :=
  pairG K χ ψ r b lam cut (f t) (a t) z.1 z.2 -
    A K χ ψ f a r b lam h cut Q (t,z) -
    ((N:ℝ)-1)⁻¹ * fderiv ℝ (B K χ ψ f a r b lam h cut Q) (t,z) (0,partner K χ R z)

theorem pairMean_add_partner (K : Pos d → Pos d) (χ : Pos d → ℝ) (f : ℝ → Phase d → ℝ)
    (N : ℕ) (R t : ℝ) (z : Phase d × Phase d) :
    ((1:ℝ), pairMean K (f t) z) + ((N:ℝ)-1)⁻¹ • ((0:ℝ), partner K χ R z) =
      ((1:ℝ),KineticRiesz.Impl.LaneC.LemPairAux.pairField K χ f N R t z) := by
  simp [pairMean, partner,KineticRiesz.Impl.LaneC.LemPairAux.pairField,
    KineticRiesz.Impl.LaneC.PairFlow.pairForce, Prod.smul_mk, Prod.mk_add_mk]

theorem projected_transport (hd : 2 ≤ d) (hK2 : ContDiffOn ℝ 2 K {0}ᶜ)
    {s CK : ℝ} (hs : 0 ≤ s) (hKb : KernelBounds s CK K) (hr : EqRange d s)
    (hw : IsAdmissibleWeight w) (hf₀ : IsLengthAdmissible w f₀)
    {a₀ : Phase d → ℝ} {Ca : ℝ} (ha₀ : IsLengthWitness w f₀ a₀ Ca)
    (hT : ENNReal.ofReal T < vlasovTStar K w f₀)
    (hsol : IsWeightedCharSol K w f₀ T f Φ)
    {Z : Icc (0 : ℝ) T → Icc (0 : ℝ) T → Phase d → Phase d}
    (hZ : IsVlasovTwoTimeFlowOn K T (fun t : Icc (0 : ℝ) T => f t) Z)
    (hχ : IsRadialCutoff χ) (hψ : IsScoreCutoff ψ)
    (hr₀ : 0 < r) (hb : 0 < b)
    (hN : 2 ≤ N) (hR : 0 < R) (hR1 : R ≤ 1) (hh : 0 < h) (hh1 : h ≤ 1 / 4)
    (hr1 : r ≤ 1/2) (hb1 : b ≤ 1) (hlam : 0 < lam) (cut : Bool)
    (hQ : ∀ v ∈ Icc (0:ℝ) T, IsPairPath K χ f N R (max (v-h) 0) v (Q v)) :
    let U := B K χ ψ f (aAt a₀ Z) r b lam h cut Q
    let P := project (fun t => densMeas (f t)) U
    let V := pairSource K χ ψ f (aAt a₀ Z) N R r b lam h cut Q
    LocallyLipschitzOn (Icc (0:ℝ) T ×ˢ univ) U ∧
    LocallyLipschitzOn (Icc (0:ℝ) T ×ˢ univ) P ∧
    ∀ᵐ t ∂volume.restrict (Icc (0:ℝ) T),
      ∀ᵐ p ∂(densMeas (f t)).prod (densMeas (f t)),
      pairM K f P t p = recenter (densMeas (f t)) (fun x y => V t (x,y)) p.1 p.2 := by
  intro U P V
  obtain ⟨L,M,hL,hM⟩ := KineticRiesz.LaneA.weightedCharSol_force_lip_bdd hd hK2 hKb
    (s_lt_of_eqRange hr) hw hsol
  obtain ⟨C,hC⟩ := pull_pairB_bound hd hK2 hs hKb hr hw hf₀ ha₀ hT hsol hZ hχ hψ hr₀ hb
    hN hR hR1 hh hh1 hr1 hb1 hlam cut hQ
  obtain ⟨hU,hP⟩ := pair_regular_project hf₀ hsol hZ hL hM hC
  have hcomm := pairM_project hf₀ hsol (fun u hu => (hL u hu).continuous) hU hP hC
  refine ⟨hU,hP,?_⟩
  filter_upwards [hcomm,pair_ae hsol hU] with t ht hu
  have := isProbabilityMeasure_densMeas_sol hf₀ hsol (Ioo_subset_Icc_self hu.1)
  have hEq : ∀ᵐ z ∂(densMeas (f t)).prod (densMeas (f t)), pairM K f U t z = V t z := by
    filter_upwards [hu.2] with z hz
    have hraw := pairB_material hd hK2 hs hKb hr hw hf₀ ha₀ hT hsol hZ hχ hψ hr₀ hb hN
      hR hR1 hh hh1 hQ (Ioo_subset_Ioc_self hu.1) z hz
    rw [← pairMean_add_partner, map_add, map_smul, smul_eq_mul] at hraw
    exact eq_sub_of_add_eq hraw
  filter_upwards [ht,recenter_congr_ae hEq] with p hp he
  exact hp.trans he

#print axioms projected_transport
end KineticRiesz.Pro.MainC
