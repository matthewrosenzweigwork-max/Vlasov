module
public import KineticRiesz.Pro.MainCParams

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


open KineticRiesz.Impl.LaneB.LemStats
open KineticRiesz.Exponents KineticRiesz.Impl.LaneD.PairParams
open KineticRiesz.Impl.LaneE.Criterion KineticRiesz.Impl.LaneC.LemFieldderAux


theorem first_range_derivative (hd : 2 ≤ d) (hK2 : ContDiffOn ℝ 2 K {0}ᶜ)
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
    ∃ C : ℝ, ∃ Cp : ℝ → ℝ, ∃ C₃ D : ℝ,
    ∃ h0bar > 0, ∀ h₀ ∈ Ioc (0 : ℝ) h0bar,
    ∃ rbar > 0, ∃ N₀ : ℕ,
    ∀ N : ℕ, N₀ ≤ N → 2 ≤ N → ∀ n : ℕ, (2 : ℝ) ^ (-(n : ℝ)) ≤ rbar →
      (N : ℝ) ^ (-c₁) ≤ (2 : ℝ) ^ (-(n : ℝ)) →
      let r := (2 : ℝ) ^ (-(n : ℝ))
      let R := r ^ (0.46 : ℝ)
      let b := bb d e κ N r
      let l := lam d e κ N r
      let h := h₀ * r ^ a
      ∃ Q, WindowBounds K χ ψ f (aAt a₀ Z) T N e c₀ r R b l h C Cp Q ∧
      let cut := inRange1 N c₀ r
      let U := B K χ ψ f (aAt a₀ Z) r b l h cut Q
      let μ := fun t => densMeas (f t)
      let P := project μ U
      let V := pairSource K χ ψ f (aAt a₀ Z) N R r b l h cut Q
      let W := fun t => recenter (μ t) (fun x y => V t (x,y))
      let J := fun t => contract (μ t) (H K f P t)
      let G := fun t => remainder (μ t) (H K f P t)
      LocallyLipschitzOn (Icc (0:ℝ) T ×ˢ univ) (pairStatistic (N := N) P) ∧
      (∀ᵐ t ∂volume.restrict (Icc (0:ℝ) T),
        IsCentered (μ t) (μ t) (J t) ∧ CanonicalThree (μ t) (G t) ∧
        ∀ᵐ z ∂prodLaw (f t) N,
          material K (pairStatistic P) t z =
            ustat (W t) z + ((N:ℝ)-1)⁻¹ * ustat (samePair K f P t) z +
            ((N:ℝ)-2) / (N-1) * ustat (J t) z + tripleStatistic (G t) z) ∧
      (∀ᵐ t ∂volume.restrict (Icc (0:ℝ) T),
        eLpNorm (tripleStatistic (N := N) (G t)) (ENNReal.ofReal p) (prodLaw (f t) N) ≤
          thirdCost C₃ D N p (ENNReal.ofReal (BpCost d e r b h p Cp))) ∧
      (d ≠ 3 → (N:ℝ) ^ (-c₀) ≤ r →
        ∀ᵐ t ∂volume.restrict (Icc (0:ℝ) T),
        eLpNorm (tripleStatistic (N := N) (G t)) (ENNReal.ofReal p) (prodLaw (f t) N) ≤
          ENNReal.ofReal (tripleConst C₃ D h₀ p Cp * (N:ℝ)^(-γ))) := by
  obtain ⟨C₃,hC₃,D,θ₁,hθ₁,hθ⟩ := pair_scale_cost hd hK2 hs hKb hr hw hf₀ ha₀ hT0 hT hsol hZ hχ hψ
  obtain ⟨e₂,xs,h₂,h₅,hex⟩ := choose_powers hd hr hθ₁
  obtain ⟨ε₁,hε₁,hε'⟩ := hθ e₂ xs h₂ h₅
  obtain ⟨ε,hε,e,a,c₀,c₁,c₂,hrow,hparams⟩ := hex ε₁ hε₁
  obtain ⟨κ₁,hκ₁,hκ'⟩ := hε' ε hε e a c₀ c₁ c₂ hrow
  obtain ⟨κ,hκ,p,ξ,γ,hpow⟩ := hparams κ₁ hκ₁
  obtain ⟨C,Cp,H',hH,hwin⟩ := hκ' κ hκ
  refine ⟨e₂,xs,ε,e,a,c₀,c₁,c₂,κ,p,ξ,γ,hrow,hpow,hκ.1,hε.1,C,Cp,C₃,D p,H',hH,fun h₀ hh₀ => ?_⟩
  obtain ⟨rb,hrb,N₀,hscale⟩ := hwin h₀ hh₀
  refine ⟨rb,hrb,N₀,fun N hN₀ hN n hn hNr => ?_⟩
  intro r R b l h
  obtain ⟨Q,hQ,hlip,hd',hcost⟩ := hscale N hN₀ hN n hn hNr
  have hc := hcost p hpow.hp hpow.hpd
  refine ⟨Q,hQ,?_⟩
  intro cut U μ P V W J G
  refine ⟨hlip,hd',hc,fun hd3 hNr₀ => ?_⟩
  filter_upwards [hc] with t ht
  refine ht.trans (thirdCost_decay hN hh₀.1.le hC₃.le (lt_trans zero_lt_one hpow.hp.1) Cp ?_
    hQ.hr (by linarith [hQ.hr1]) hNr₀)
  exact fun c hc => ⟨(hpow.hbound c ⟨hc.1,hc.2.trans hpow.hc1⟩).1,hpow.hcoarse hd3 c hc⟩

#print axioms first_range_derivative
end KineticRiesz.Pro.MainC
