module
public import KineticRiesz.Pro.MainCPairStats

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

theorem pair_scale_cost (hd : 2 ≤ d) (hK2 : ContDiffOn ℝ 2 K {0}ᶜ)
    {s CK : ℝ} (hs : 0 ≤ s) (hKb : KernelBounds s CK K) (hr : EqRange d s)
    (hw : IsAdmissibleWeight w) (hf₀ : IsLengthAdmissible w f₀)
    {a₀ : Phase d → ℝ} {Ca : ℝ} (ha₀ : IsLengthWitness w f₀ a₀ Ca)
    (hT0 : 0 < (T:ℝ)) (hT : ENNReal.ofReal T < vlasovTStar K w f₀)
    (hsol : IsWeightedCharSol K w f₀ T f Φ)
    {Z : Icc (0 : ℝ) T → Icc (0 : ℝ) T → Phase d → Phase d}
    (hZ : IsVlasovTwoTimeFlowOn K T (fun t : Icc (0 : ℝ) T => f t) Z)
    (hχ : IsRadialCutoff χ) (hψ : IsScoreCutoff ψ) :
    ∃ C₃ : ℝ, 0 < C₃ ∧ ∃ D : ℝ → ℝ,
    ∃ θ₁ > 0, ∀ e₂ xs : ℝ,
      (d = 2 → s ≤ e₂ ∧ 5 - Real.sqrt 22 - θ₁ < e₂ ∧ e₂ < 5 - Real.sqrt 22) →
      (5 ≤ d → 0 < xs ∧ xs < θ₁ ∧ s ≤ ((d : ℝ) - 1) / 2 - xs) →
    ∃ ε₁ > 0, ∀ ε ∈ Ioo (0 : ℝ) ε₁, ∀ e a c₀ c₁ c₂ : ℝ, IsTableRow d e₂ xs ε e a c₀ c₁ c₂ →
    ∃ κ₁ > 0, ∀ κ ∈ Ioo (0 : ℝ) κ₁,
    ∃ C : ℝ, ∃ Cp : ℝ → ℝ,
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
      ∀ p ∈ Ioo (1 : ℝ) 2, (1+s)*p < d →
        ∀ᵐ t ∂volume.restrict (Icc (0:ℝ) T),
        eLpNorm (tripleStatistic (N := N) (G t)) (ENNReal.ofReal p) (prodLaw (f t) N) ≤
          thirdCost C₃ (D p) N p (ENNReal.ofReal (BpCost d e r b h p Cp)) := by
  classical
  obtain ⟨C₃,hC₃,hstat⟩ := canonical_three_estimate d
  choose! D _ hD using fun p (hp : 1 ≤ p) hpd =>
    centered_kernel_moment hd hK2 hs hKb hr hw hsol hZ hp hpd
  obtain ⟨θ,hθ,hθ'⟩ := pair_windows hd hK2 hs hKb hr hw hf₀ ha₀ hT0 hT hsol hZ hχ hψ
  refine ⟨C₃,hC₃,D,θ,hθ,fun e₂ xs h2 h5 => ?_⟩
  obtain ⟨ε₁,hε₁,hε'⟩ := hθ' e₂ xs h2 h5
  refine ⟨ε₁,hε₁,fun ε hε e a c₀ c₁ c₂ hrow => ?_⟩
  obtain ⟨κ₁,hκ₁,hκ'⟩ := hε' ε hε e a c₀ c₁ c₂ hrow
  refine ⟨κ₁,hκ₁,fun κ hκ => ?_⟩
  obtain ⟨C,Cp,H',hH,hwin⟩ := hκ' κ hκ
  refine ⟨C,Cp,H',hH,fun h₀ hh₀ => ?_⟩
  obtain ⟨rb,hrb,N₀,hscale⟩ := hwin h₀ hh₀
  refine ⟨rb,hrb,N₀,fun N hN₀ hN n hn hNr => ?_⟩
  intro r R b l h
  obtain ⟨Q,hQ⟩ := hscale N hN₀ hN n hn hNr
  refine ⟨Q,hQ,?_⟩
  intro cut U μ P V W J G
  obtain ⟨hlip,hd'⟩ := unshifted_derivative hd hK2 hs hKb hr hw hf₀ ha₀ hT hsol hZ hχ hψ hQ.hr
    (hQ.hl.trans_le hQ.hlb) hN hQ.hR hQ.hR1 hQ.hh hQ.hh1 hQ.hr1 hQ.hb1 hQ.hl cut hQ.path
  refine ⟨hlip,hd',fun p hp hpd => ?_⟩
  have ht' := H_triple_bound hd hK2 hs hKb hr hw hf₀ ha₀ hT hsol hZ hχ hψ hQ.hr
    (hQ.hl.trans_le hQ.hlb) hN hQ.hR hQ.hR1 hQ.hh hQ.hh1 hQ.hr1 hQ.hb1 hQ.hl cut hQ.path
    hp.1.le hp.2.le (hD p hp.1.le hpd) hstat
  filter_upwards [ae_restrict_mem measurableSet_Icc,ht'] with t ht hcost
  refine hcost.trans ?_
  unfold thirdCost
  exact mul_le_mul_right (mul_le_mul_right (mul_le_mul_left
    (mul_le_mul_right (hQ.Bp t ht p hp) 2) _) 4) _

#print axioms pair_scale_cost
end KineticRiesz.Pro.MainC
