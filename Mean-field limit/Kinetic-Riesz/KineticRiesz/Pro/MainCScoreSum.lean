module
public import KineticRiesz.Pro.MainCScoreApprox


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

open KineticRiesz.Impl.LaneC.PropGradientAux KineticRiesz.Impl.LaneC.PairFlow
open Metric

variable {s CK e a' c₀ c₁ c₂ κ p ξ γ : ℝ}

theorem score_sum (hd : 2 ≤ d) (hK2 : ContDiffOn ℝ 2 K {0}ᶜ)
    (hs : 0 ≤ s) (hKb : KernelBounds s CK K) (hr : EqRange d s)
    (hw : IsAdmissibleWeight w) (hf₀ : IsLengthAdmissible w f₀)
    {a₀ : Phase d → ℝ} {Ca : ℝ} (ha₀ : IsLengthWitness w f₀ a₀ Ca)
    (hT0 : 0 < (T:ℝ)) (hT : ENNReal.ofReal T < vlasovTStar K w f₀)
    (hsol : IsWeightedCharSol K w f₀ T f Φ)
    {Z : Icc (0 : ℝ) T → Icc (0 : ℝ) T → Phase d → Phase d}
    (hZ : IsVlasovTwoTimeFlowOn K T (fun t : Icc (0 : ℝ) T => f t) Z)
    (hχ : IsRadialCutoff χ) (hψ : IsScoreCutoff ψ) (hpow : FirstPowers d s e a' c₀ c₁ c₂ κ p ξ γ) (hβ : 0 ≤ beta e)
    (N₀ i : ℕ) (hi : 1 ≤ i) :
    let r := fun n : ℕ => (2 : ℝ) ^ (-(n : ℝ))
    let b := fun (N : ℕ) n => bb d e κ N (r n)
    let l := fun (N : ℕ) n => lam d e κ N (r n)
    let cut := fun N n => inRange1 N c₀ (r n)
    let G := fun N n t => pairG K χ ψ (r n) (b N n) (l N n) (cut N n) (f t) (aAt a₀ Z t)
    Tendsto (fun N => ∫⁻ t in Icc (0:ℝ) T, ∫⁻ P,
      ∑ n ∈ kept i N₀ N c₁, ‖ustat (fluct (Kr K χ (r n)) (f t)) P -
        ustat (scoreA K χ ψ e (r n) f (aAt a₀ Z) T t) P -
        ustat (recenter (densMeas (f t)) (G N n t)) P‖ₑ ∂prodLaw (f t) N) atTop (𝓝 0) := by
  intro r b l cut G
  obtain ⟨C,δ,hδ,h⟩ := score_approx hd hK2 hs hKb hr hw hf₀ ha₀ hT0 hT hsol hZ hχ hψ hpow hβ
  let U := fun N n t (P : Config d N) => ustat (fluct (Kr K χ (r n)) (f t)) P -
    ustat (scoreA K χ ψ e (r n) f (aAt a₀ Z) T t) P - ustat (recenter (densMeas (f t)) (G N n t)) P
  refine dyadic_decay_tendsto (U := U) (S := fun N => kept i N₀ N c₁) (C := C)
    (hpow.hc.trans_le (hpow.hc1.trans hpow.hc2)) hδ (p := 1) le_rfl hf₀ hsol ?_
  filter_upwards with N
  intro n hn
  obtain ⟨hN,_,hn',hNr⟩ := mem_kept.mp (kept_mono hpow.hc2 hn)
  refine ⟨hNr,?_⟩
  have hR : r n ∈ Ioc (0:ℝ) (1/2) := by
    refine ⟨by unfold r; positivity, ?_⟩
    exact ((dyadic_le_iff n 1).mpr (hi.trans hn')).trans (by norm_num [Real.rpow_neg])
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
  rw [ENNReal.ofReal_one]
  exact h N hN (r n) hR hNr t ht (cut N n)

#print axioms score_sum
end KineticRiesz.Pro.MainC
