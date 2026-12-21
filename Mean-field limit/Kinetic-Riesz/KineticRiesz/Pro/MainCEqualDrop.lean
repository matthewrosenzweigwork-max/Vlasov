module
public import KineticRiesz.Pro.MainCEqualDefectSum
public import KineticRiesz.Pro.MainCActualSplit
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


open KineticRiesz.Impl.LaneC.LemFieldderAux KineticRiesz.Impl.LaneC.ShiftsAux

/- Remove the centered partner contribution under the time integral.
The other summand can be arbitrary because the partner contribution
itself is measurable after clamping to the slab. -/
theorem defect_drop {s CK xs e₂ ε e a c₀ c₁ c₂ κ p ξ γ : ℝ}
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
    let E := fun N n => defect K χ (R n) f (U N n)
    (∀ N, ∀ n ∈ kept i N₀ N c₁,
      WindowBounds K χ ψ f (aAt a₀ Z) T N e c₀ (r n) (R n) (b N n) (l N n) (h n) C Cp (Q N n)) →

    ∀ (V : (N : ℕ) → ℝ → Config d N → ℝ≥0∞),
    limsup (fun N => ∫⁻ t in Icc (0:ℝ) T, ∫⁻ z,
      (∑ n ∈ kept i N₀ N c₁, ‖sameDev (μ t) (E N n t) z‖ₑ) + V N t z ∂prodLaw (f t) N) atTop ≤
      limsup (fun N => ∫⁻ t in Icc (0:ℝ) T, ∫⁻ z, V N t z ∂prodLaw (f t) N) atTop := by
  obtain ⟨H,hH,he⟩ := defect_sum hd hK2 hs hKb hr hw hf₀ ha₀ hT hsol hZ hχ hψ hrow hp hκ
  refine ⟨H,hH,?_⟩
  intro h₀ hh₀ i N₀ C Cp Q r R b l h cut U μ E hQ V
  obtain ⟨_,_,hKR⟩ := lipschitz_KR hd hs hK2 hKb hχ
  refine limsup_drop_zero (he h₀ hh₀ i N₀ C Cp Q hQ) (Eventually.of_forall fun N => ?_)
  let A := fun t (z : Config d N) => ∑ n ∈ kept i N₀ N c₁, ‖sameDev (μ t) (E N n t) z‖ₑ
  have hm : Measurable (fun p : ℝ × Config d N => A (projIcc 0 (T:ℝ) T.2 p.1) p.2) := by
    refine Finset.measurable_sum _ fun n hn => ?_
    have hq := hQ N n hn
    exact (sameDev_slab N hf₀ hsol (E:=E N n) (defect_slab hd hK2 hs hKb hr hw hf₀ hsol hZ
      (hKR _ hq.hR hq.hR1).continuous.measurable (U N n))).enorm
  exact (add_time_cost hsol hf₀ (U:=A) hm (V N)).le

#print axioms defect_drop
end KineticRiesz.Pro.MainC.Equal
