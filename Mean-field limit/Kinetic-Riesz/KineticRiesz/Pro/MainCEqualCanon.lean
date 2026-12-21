module
public import KineticRiesz.Pro.MainCCanonClipping
public import KineticRiesz.Pro.MainCActualSplit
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

variable {Q' : ℕ → ℕ → ℝ → Phase d × Phase d → ℝ → Phase d × Phase d}
    {h₀ C : ℝ} {Cp : ℝ → ℝ} {N₀ i : ℕ}

namespace Equal

/- The canonical piece of the force is summable without restricting to
the clipped event. On this range the full dyadic power is a negative
power of N, with exponent c₀ δ. -/
theorem mid_canon_sum (hd : 2 ≤ d) (hK2 : ContDiffOn ℝ 2 K {0}ᶜ)
    (hs : 0 ≤ s) (hKb : KernelBounds s CK K) (hr : EqRange d s)
    (hw : IsAdmissibleWeight w) (hf₀ : IsLengthAdmissible w f₀)
    {a₀ : Phase d → ℝ} {Ca : ℝ} (ha₀ : IsLengthWitness w f₀ a₀ Ca)
    (hT0 : 0 < (T:ℝ)) (hT : ENNReal.ofReal T < vlasovTStar K w f₀)
    (hsol : IsWeightedCharSol K w f₀ T f Φ)
    {Z : Icc (0 : ℝ) T → Icc (0 : ℝ) T → Phase d → Phase d}
    (hZ : IsVlasovTwoTimeFlowOn K T (fun t : Icc (0 : ℝ) T => f t) Z)
    (hχ : IsRadialCutoff χ) (hψ : IsScoreCutoff ψ) (hpow : FirstPowers d s e a' c₀ c₁ c₂ κ p ξ γ)
    (hh₀ : 0 < h₀)
    (hQ : ∀ N, ∀ n ∈ kept i N₀ N c₁,
      let r := (2 : ℝ) ^ (-(n : ℝ))
      WindowBounds K χ ψ f (aAt a₀ Z) T N e c₀ r (r ^ (0.46:ℝ))
        (bb d e κ N r) (lam d e κ N r) (h₀ * r^a') C Cp (Q' N n)) :
    let W := activeCanon K χ ψ e c₀ c₁ κ a' h₀ f (aAt a₀ Z) T Q' i N₀
    Tendsto (fun N => ∫⁻ t in Icc (0:ℝ) T, ∫⁻ z,
      ∑ n ∈ kept i N₀ N c₁ \ kept i N₀ N c₀, ‖ustat (W N n t) z‖ₑ
      ∂prodLaw (f t) N) atTop (𝓝 0) := by
  intro W
  have hβ := beta_of_windows (hpow.hc.trans_le hpow.hc1) hQ
  obtain ⟨D,δ,hD,hδ,hW⟩ :=
    canon_decay hd hK2 hs hKb hr hw hf₀ ha₀ hT0 hT hsol hZ hχ hψ hpow hβ hh₀ hQ
  refine dyadic_decay_tendsto (U:=fun N n t => ustat (N:=N) (W N n t))
    (C:=2*D) (γ:=c₀*δ) (p:=2) (hpow.hc.trans_le hpow.hc1)
    (mul_pos hpow.hc hδ) (by norm_num) hf₀ hsol ?_
  refine Eventually.of_forall fun N n hn => ?_
  obtain ⟨hn₁,hn₀⟩ := Finset.mem_sdiff.mp hn
  obtain ⟨hN,hN₀,hi,hr₁⟩ := mem_kept.mp hn₁
  let r := (2:ℝ)^(-(n:ℝ))
  have hr₀ : r < (N:ℝ)^(-c₀) := lt_of_not_ge fun h => hn₀ (mem_kept.mpr ⟨hN,hN₀,hi,h⟩)
  have hx : r^δ ≤ (N:ℝ)^(-(c₀*δ)) := by
    rw [← neg_mul,Real.rpow_mul (by positivity : (0:ℝ) ≤ N)]
    exact Real.rpow_le_rpow (by unfold r; positivity) hr₀.le hδ.le
  refine ⟨hr₁,?_⟩
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
  have hμ := isProbabilityMeasure_densMeas_sol hf₀ hsol ht
  obtain ⟨hc,h₂⟩ := hW N n hn₁ t ht
  unfold W activeCanon
  rw [if_pos hn₁,ENNReal.ofReal_ofNat,mul_assoc,ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 2),
    ENNReal.ofReal_ofNat]
  exact ((lem_stats (d:=d)).1 N _ _ hc).trans (mul_le_mul_right (h₂.trans
    (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hx hD))) _)

#print axioms mid_canon_sum
end Equal
end KineticRiesz.Pro.MainC
