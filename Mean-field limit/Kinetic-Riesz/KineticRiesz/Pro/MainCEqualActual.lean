module
public import KineticRiesz.Pro.MainCEqualCombine
public import KineticRiesz.Pro.MainCEqualRawSum
public import KineticRiesz.Pro.MainCEqualCorrectionSum
public import KineticRiesz.Pro.MainCEqualReduction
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


/- Lines 1555–1574, including the full equal-label term when d ≠ 2.  In d=2
the remaining difference is exactly the partner projection defect. -/
def principal (K : Pos d → Pos d) (χ : Pos d → ℝ) (R : ℝ)
    (f : ℝ → Phase d → ℝ) (U : ℝ × Phase d × Phase d → ℝ) (t : ℝ) :=
  equalKernel K χ R f U t - defect K χ R f U t

theorem principal_eq (hd : d ≠ 2) (K : Pos d → Pos d) (χ : Pos d → ℝ) (R : ℝ)
    (f : ℝ → Phase d → ℝ) (U : ℝ × Phase d × Phase d → ℝ) (t : ℝ) :
    principal K χ R f U t = equalKernel K χ R f U t := by
  rw [principal,defect_eq_zero hd,sub_zero]

theorem principal_sum {s CK xs e₂ ε e a c₀ c₁ c₂ κ p ξ γ : ℝ}
    (hd : 2 ≤ d) (hK2 : ContDiffOn ℝ 2 K {0}ᶜ)
    (hs : 0 ≤ s) (hKb : KernelBounds s CK K) (hr : EqRange d s)
    (hw : IsAdmissibleWeight w) (hf₀ : IsLengthAdmissible w f₀)
    {a₀ : Phase d → ℝ} {Ca : ℝ} (ha₀ : IsLengthWitness w f₀ a₀ Ca)
    (hT : ENNReal.ofReal T < vlasovTStar K w f₀)
    (hsol : IsWeightedCharSol K w f₀ T f Φ)
    {Z : Icc (0 : ℝ) T → Icc (0 : ℝ) T → Phase d → Phase d}
    (hZ : IsVlasovTwoTimeFlowOn K T (fun t : Icc (0 : ℝ) T => f t) Z)
    (hχ : IsRadialCutoff χ) (hψ : IsScoreCutoff ψ)
    (hrow : IsTableRow d e₂ xs ε e a c₀ c₁ c₂)
    (hp : AllPowers d s xs e a c₀ c₁ c₂ κ p ξ γ) (hκ : 0 ≤ κ) :
    ∃ H > 0, ∀ h₀ ∈ Ioc (0:ℝ) H,
    ∀ (i N₀ : ℕ) (C : ℝ) (Cp : ℝ → ℝ)
      (Q : ℕ → ℕ → ℝ → Phase d × Phase d → ℝ → Phase d × Phase d),
    let r := fun n : ℕ => (2:ℝ)^(-(n:ℝ))
    let R := fun n => r n ^ (0.46:ℝ)
    let b := fun (N : ℕ) n => bb d e κ N (r n)
    let l := fun (N : ℕ) n => lam d e κ N (r n)
    let h := fun n => h₀ * r n ^ a
    let cut := fun N n => inRange1 N c₀ (r n)
    let U := fun N n => B K χ ψ f (aAt a₀ Z) (r n) (b N n) (l N n) (h n) (cut N n) (Q N n)
    let μ := fun t => densMeas (f t)
    let E := fun N n => principal K χ (R n) f (U N n)
    (∀ N, ∀ n ∈ kept i N₀ N c₁,
      WindowBounds K χ ψ f (aAt a₀ Z) T N e c₀ (r n) (R n) (b N n) (l N n) (h n) C Cp (Q N n)) →

    ∃ m ≥ (0:ℝ), ∃ u : ℕ → ℕ → ℝ → ℝ,
      (∀ N, ∀ n ∈ kept i N₀ N c₁, ∀ᵐ t ∂volume.restrict (Icc (0:ℝ) T),
        u N n t = scalar N (μ t) (E N n t)) ∧
      (∀ N, ∀ n ∉ kept i N₀ N c₁, u N n = 0) ∧
      (∀ N n t, |u N n t| ≤ m) ∧
      (∀ N t, |∑ n ∈ kept i N₀ N c₂, u N n t| ≤ m) ∧
      Tendsto (fun N => ∫⁻ t in Icc (0:ℝ) T, ∫⁻ z,
        ∑ n ∈ kept i N₀ N c₁, ‖sameDev (μ t) (E N n t) z‖ₑ ∂prodLaw (f t) N) atTop (𝓝 0) := by
  obtain ⟨D,δ,hD,hδ,H,hH,hx⟩ :=
    raw_sum hd hK2 hs hKb hr hw hf₀ ha₀ hT hsol hZ hχ hψ hrow hp hκ
  refine ⟨H,hH,?_⟩
  intro h₀ hh₀ i N₀ C Cp Q r R b l h cut U μ E hQ
  obtain ⟨hX,_,hXL⟩ := hx h₀ hh₀ i N₀ C Cp Q hQ
  obtain ⟨A,hA,hA0,hY,_,hYL⟩ := correction_sum hd hK2 hs hKb hr hw hf₀ ha₀ hT
    hsol hZ hχ hψ hp hh₀.1 i N₀ C Cp Q hQ
  let X := fun N n => raw K χ (R n) (U N n)
  let Y := fun N n => correction K f (U N n)
  let S := fun N => kept i N₀ N c₁
  let W := fun n => 2 * (D * r n ^ δ) + 2 * A n
  have hW : Summable W :=
    ((canon_geometric (D := D) hδ).mul_left 2).add (hA.mul_left 2)
  have hW0 (n) : 0 ≤ W n := by
    have := hA0 n
    unfold W r
    positivity
  have he (N n) (hn : n ∈ S N) :
      ∀ᵐ t ∂volume.restrict (Icc (0:ℝ) T), Function.uncurry (E N n t) =ᵐ[(μ t).prod (μ t)]
        Function.uncurry (fun x y => X N n t x y - Y N n t x y) := by
    filter_upwards [decompose hd hK2 hs hKb hr hw hf₀ ha₀ hT hsol hZ hχ hψ
      (mem_kept.mp hn).1 (hQ N n hn)] with t ht
    filter_upwards [ht] with z hz
    change equalKernel K χ (R n) f (U N n) t z.1 z.2 - defect K χ (R n) f (U N n) t z.1 z.2 = _
    exact (congrArg (· - defect K χ (R n) f (U N n) t z.1 z.2) hz).trans (add_sub_cancel_right _ _)
  have hb (N n) (hn : n ∈ S N) :
      ∀ᵐ t ∂volume.restrict (Icc (0:ℝ) T), |scalar N (μ t) (E N n t)| ≤ W n := by
    filter_upwards [ae_restrict_mem measurableSet_Icc,he N n hn,hY N n hn] with t ht he' hy
    have : IsProbabilityMeasure (μ t) := isProbabilityMeasure_densMeas_sol hf₀ hsol ht
    have hx := hX N n hn t ht
    have hN := (mem_kept.mp hn).1
    rw [(sub_ae N (μ t) hx.1 hy.1 he').1]
    exact (abs_sub _ _).trans (add_le_add (scalar_bound _ hN hx.2) (scalar_bound _ hN hy.2))
  obtain ⟨m,hm,u,hu,hu0,hu1,hu2⟩ := scalar_envelope c₂ hW hW0 hb
  refine ⟨m,hm,u,hu,hu0,hu1,hu2,combine (F := X) (G := Y) hf₀ hsol ?_ ?_ hXL hYL⟩
  · intro N n hn
    have hw' := hQ N n hn
    have hU := (projected_transport hd hK2 hs hKb hr hw hf₀ ha₀ hT hsol hZ hχ hψ hw'.hr
      (hw'.hl.trans_le hw'.hlb) (mem_kept.mp hn).1 hw'.hR hw'.hR1 hw'.hh hw'.hh1 hw'.hr1 hw'.hb1
      hw'.hl (cut N n) hw'.path).1
    obtain ⟨_,_,hKR⟩ := lipschitz_KR hd hs hK2 hKb hχ
    exact raw_slab (measurable_of_continuousOn_compl_singleton 0 hK2.continuousOn)
      (hKR _ hw'.hR hw'.hR1).continuous.measurable hU
  · intro N n hn
    filter_upwards [ae_restrict_mem measurableSet_Icc,he N n hn,hY N n hn] with t ht he' hy
    exact ⟨(hX N n hn t ht).1,hy.1,he'⟩

#print axioms principal_eq
#print axioms principal_sum
end KineticRiesz.Pro.MainC.Equal
