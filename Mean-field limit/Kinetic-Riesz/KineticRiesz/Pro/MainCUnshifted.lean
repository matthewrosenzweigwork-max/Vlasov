module
public import KineticRiesz.Pro.MainCLift

/-! Differentiation of S=U(ΠB) in the full Newton direction, with
the stochastic force discrepancy retained separately. -/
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

theorem pairStatistic_material_ae
    (hf₀ : IsLengthAdmissible w f₀) (hsol : IsWeightedCharSol K w f₀ T f Φ)
    {P : ℝ × Phase d × Phase d → ℝ} {W : ℝ → Phase d → Phase d → ℝ}
    (hP : LocallyLipschitzOn (Icc (0:ℝ) T ×ˢ univ) P)
    (h : ∀ᵐ t ∂volume.restrict (Icc (0:ℝ) T),
      ∀ᵐ p ∂(densMeas (f t)).prod (densMeas (f t)), pairM K f P t p = W t p.1 p.2) (N : ℕ) :
    ∀ᵐ t ∂volume.restrict (Icc (0:ℝ) T), ∀ᵐ z ∂prodLaw (f t) N,
      material K (pairStatistic P) t z = ustat (W t) z + pairForceError K f P t z := by
  filter_upwards [h,pair_ae hsol hP] with t ht hpt
  have := isProbabilityMeasure_densMeas_sol hf₀ hsol (Ioo_subset_Icc_self hpt.1)
  let s := {q : Fin N × Fin N | q.1 ≠ q.2}
  have hp (q : Fin N × Fin N) (hq : q ∈ s) : ∀ᵐ z ∂prodLaw (f t) N,
      DifferentiableAt ℝ P (t,z q.1,z q.2) ∧
      pairM K f P t (z q.1,z q.2) = W t (z q.1) (z q.2) :=
    (measurePreserving_pair (densMeas (f t)) (show q.1 ≠ q.2 from hq)).quasiMeasurePreserving.ae
      (hpt.2.and ht)
  filter_upwards [(ae_ball_iff (Set.toFinite s).countable).mpr hp] with z hz
  exact pairStatistic_material K f z (fun i j hij => hz (i,j) hij)

theorem unshifted_primitive (hd : 2 ≤ d) (hK2 : ContDiffOn ℝ 2 K {0}ᶜ)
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
    let W := fun t => recenter (densMeas (f t)) (fun x y => V t (x,y))
    LocallyLipschitzOn (Icc (0:ℝ) T ×ˢ univ) (pairStatistic (N := N) P) ∧
    ∀ᵐ t ∂volume.restrict (Icc (0:ℝ) T), ∀ᵐ z ∂prodLaw (f t) N,
      material K (pairStatistic P) t z = ustat (W t) z + pairForceError K f P t z := by
  obtain ⟨_, hP, hW⟩ := projected_transport hd hK2 hs hKb hr hw hf₀ ha₀ hT hsol hZ hχ hψ
    hr₀ hb hN hR hR1 hh hh1 hr1 hb1 hlam cut hQ
  exact ⟨pairStatistic_lip hP N, pairStatistic_material_ae hf₀ hsol hP hW N⟩

#print axioms unshifted_primitive
end KineticRiesz.Pro.MainC
