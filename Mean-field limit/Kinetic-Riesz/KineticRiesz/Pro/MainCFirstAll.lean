module
public import KineticRiesz.Pro.MainCEndpoint
public import KineticRiesz.Pro.MainCThreeFinal

/-! Line 233, first range, including the endpoint in dimension three.
The window chosen by first_range_sum is also the window in mixed_three_sum.
The dimension-three estimate imposes a lower bound on the starting
dyadic index, independent of the particle number and of the clipping level. -/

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

theorem first_range_all (hd : 2 ≤ d) (hK2 : ContDiffOn ℝ 2 K {0}ᶜ)
    {s CK : ℝ} (hs : 0 ≤ s) (hKb : KernelBounds s CK K) (hr : EqRange d s)
    (hw : IsAdmissibleWeight w) (hf₀ : IsLengthAdmissible w f₀)
    {a₀ : Phase d → ℝ} {Ca : ℝ} (ha₀ : IsLengthWitness w f₀ a₀ Ca)
    (hT0 : 0 < (T:ℝ)) (hT : ENNReal.ofReal T < vlasovTStar K w f₀)
    (hsol : IsWeightedCharSol K w f₀ T f Φ)
    {Z : Icc (0 : ℝ) T → Icc (0 : ℝ) T → Phase d → Phase d}
    (hZ : IsVlasovTwoTimeFlowOn K T (fun t : Icc (0 : ℝ) T => f t) Z)
    (hχ : IsRadialCutoff χ) (hψ : IsScoreCutoff ψ) :
    ∃ e₂ xs ε e a c₀ c₁ c₂ κ p ξ γ : ℝ,
      IsTableRow d e₂ xs ε e a c₀ c₁ c₂ ∧ FirstPowers d s e a c₀ c₁ c₂ κ p ξ γ ∧
      0 < κ ∧ 0 < ε ∧
    ∃ C : ℝ, ∃ Cp : ℝ → ℝ,
    ∃ h0bar > 0, ∀ h₀ ∈ Ioc (0 : ℝ) h0bar,
    ∃ i₀ N₀ : ℕ, ∀ i : ℕ, i₀ ≤ i →
    ∃ Q : ℕ → ℕ → ℝ → Phase d × Phase d → ℝ → Phase d × Phase d,
    let r := fun n : ℕ => (2 : ℝ) ^ (-(n : ℝ))
    let R := fun n => r n ^ (0.46 : ℝ)
    let b := fun (N : ℕ) n => bb d e κ N (r n)
    let l := fun (N : ℕ) n => lam d e κ N (r n)
    let h := fun n => h₀ * r n ^ a
    let cut := fun N n => inRange1 N c₀ (r n)
    let U := fun N n => B K χ ψ f (aAt a₀ Z) (r n) (b N n) (l N n) (h n) (cut N n) (Q N n)
    let μ := fun t => densMeas (f t)
    let P := fun N n => project μ (U N n)
    let V := fun N n => pairSource K χ ψ f (aAt a₀ Z) N (R n) (r n) (b N n) (l N n) (h n)
      (cut N n) (Q N n)
    let W := fun N n t => recenter (μ t) (fun x y => V N n t (x,y))
    let J := fun N n t => contract (μ t) (H K f (P N n) t)
    let G := fun N n t => remainder (μ t) (H K f (P N n) t)
    (∀ N, ∀ n ∈ kept i N₀ N c₁,
      WindowBounds K χ ψ f (aAt a₀ Z) T N e c₀ (r n) (R n) (b N n) (l N n) (h n) C Cp (Q N n) ∧
      LocallyLipschitzOn (Icc (0:ℝ) T ×ˢ univ) (pairStatistic (N := N) (P N n)) ∧
      ∀ᵐ t ∂volume.restrict (Icc (0:ℝ) T),
        IsCentered (μ t) (μ t) (J N n t) ∧ CanonicalThree (μ t) (G N n t) ∧
        ∀ᵐ z ∂prodLaw (f t) N,
          material K (pairStatistic (P N n)) t z =
            ustat (W N n t) z + ((N:ℝ)-1)⁻¹ * ustat (samePair K f (P N n) t) z +
            ((N:ℝ)-2) / (N-1) * ustat (J N n t) z + tripleStatistic (G N n t) z) ∧
    (Tendsto (fun N => ∫⁻ t in Icc (0:ℝ) T, ∫⁻ z,
      ∑ n ∈ kept i N₀ N c₀, ‖tripleStatistic (G N n t) z‖ₑ ∂prodLaw (f t) N) atTop (𝓝 0)) ∧
    (∀ N m, ∑ n ∈ kept i N₀ N c₂, 2 * amplitude ξ m n ≤ (m:ℝ)) ∧
    (∀ (a' : ℕ → ℕ → ℝ → Phase d → Phase d → ℝ) (m' : ℕ → ℕ → ℝ → ℝ) (M : ℝ),
      (∀ N, ∀ t ∈ Icc (0 : ℝ) T, |∑ j ∈ kept i N₀ N c₂, m' N j t| ≤ M) →
      Tendsto (fun N => ∫⁻ t in Icc (0 : ℝ) T, ∫⁻ Z',
        ENNReal.ofReal (|ustat (fluct K (f t)) Z' -
          ustat (finiteKernel K χ f i (endpoint i N₀ N c₂) (a' N) t) Z' -
          (∑ j ∈ kept i N₀ N c₂, scaleForce K χ f (a' N) (m' N) j t Z')| - M)
            ∂prodLaw (f t) N) atTop (𝓝 0)) := by

  obtain ⟨e₂,xs,ε,e,a,c₀,c₁,c₂,κ,p,ξ,γ,hrow,hpow,hκ,hε,C,Cp,H',hH,hwin⟩ :=
    first_range_sum hd hK2 hs hKb hr hw hf₀ ha₀ hT0 hT hsol hZ hχ hψ
  refine ⟨e₂,xs,ε,e,a,c₀,c₁,c₂,κ,p,ξ,γ,hrow,hpow,hκ,hε,C,Cp,H',hH,fun h₀ hh₀ => ?_⟩
  obtain ⟨i₀,N₀,hscale⟩ := hwin h₀ hh₀
  by_cases h3 : d = 3
  · obtain ⟨j,hj⟩ := mixed_three_sum hd hK2 hs hKb hr hw hf₀ ha₀ hT0 hT hsol hZ hχ hψ
      h3 hrow hpow hh₀.1
    refine ⟨max i₀ j,N₀,fun i hi => ?_⟩
    obtain ⟨hi₀,hij⟩ := max_le_iff.mp hi
    obtain ⟨Q,hQ,-,hclip,htail⟩ := hscale i hi₀
    exact ⟨Q,hQ,hj i hij N₀ C Cp Q (fun N n hn => (hQ N n hn).1),hclip,htail⟩
  · refine ⟨i₀,N₀,fun i hi => ?_⟩
    obtain ⟨Q,hQ,hG,hclip,htail⟩ := hscale i hi
    exact ⟨Q,hQ,hG h3,hclip,htail⟩

#print axioms first_range_all
end KineticRiesz.Pro.MainC
