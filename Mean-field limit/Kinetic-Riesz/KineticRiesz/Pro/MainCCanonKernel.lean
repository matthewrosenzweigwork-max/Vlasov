module
public import KineticRiesz.Pro.MainCCanonDecay
public import KineticRiesz.Pro.MainCCanonAggregate
public import KineticRiesz.Pro.MainCCanonPoint
public import KineticRiesz.Pro.MainCCanonMeas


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

theorem canon_kernel (hd : 2 ≤ d) (hK2 : ContDiffOn ℝ 2 K {0}ᶜ)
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
    let bN := fun N (t : ℝ) => finiteKernel K χ f i (endpoint i N₀ N c₂) (W N)
      (projIcc 0 (T:ℝ) T.2 t)
    ∃ b : ℝ → Phase d → Phase d → ℝ, ∃ L : ℝ, 0 ≤ L ∧
      (∀ N, Measurable (fun z : ℝ × Phase d × Phase d => bN N z.1 z.2.1 z.2.2)) ∧
      (∀ t ∈ Icc (0 : ℝ) T,
        (∀ N, IsCentered (densMeas (f t)) (densMeas (f t)) (bN N t) ∧
          eLpNorm (Function.uncurry (bN N t)) 2
            ((densMeas (f t)).prod (densMeas (f t))) ≤ ENNReal.ofReal L) ∧
        AEStronglyMeasurable (Function.uncurry (b t)) ((densMeas (f t)).prod (densMeas (f t))) ∧
        Tendsto (fun N => eLpNorm (Function.uncurry (bN N t) - Function.uncurry (b t)) 2
            ((densMeas (f t)).prod (densMeas (f t)))) atTop (𝓝 0) ∧
        eLpNorm (Function.uncurry (b t)) 2
          ((densMeas (f t)).prod (densMeas (f t))) ≤ ENNReal.ofReal L) := by
  intro W bN
  have hc := hpow.hc.trans_le hpow.hc1
  have hβ := beta_of_windows hc hQ
  obtain ⟨D,δ,hD,hδ,hbound⟩ :=
    canon_decay hd hK2 hs hKb hr hw hf₀ ha₀ hT0 hT hsol hZ hχ hψ hpow hβ hh₀ hQ
  obtain ⟨M,hM,hfar⟩ := far_square hd hK2 hs hKb hr hw hf₀ hT hsol hχ
    (r := (2:ℝ)^(-(i:ℝ))) (by positivity)
  let L := M + ∑' j : ℕ, D * ((2:ℝ)^(-(j:ℝ)))^δ
  have hL : 0 ≤ L := add_nonneg hM (tsum_nonneg fun _ => by positivity)
  have h (t : ℝ) (ht : t ∈ Icc (0:ℝ) T) :
      let μ := densMeas (f t)
      ∃ g : Phase d → Phase d → ℝ,
        (∀ N, IsCentered μ μ (bN N t) ∧
          eLpNorm (Function.uncurry (bN N t)) 2 (μ.prod μ) ≤ ENNReal.ofReal L) ∧
        AEStronglyMeasurable (Function.uncurry g) (μ.prod μ) ∧
        Tendsto (fun N => eLpNorm (Function.uncurry (bN N t) - Function.uncurry g) 2
          (μ.prod μ)) atTop (𝓝 0) ∧
        eLpNorm (Function.uncurry g) 2 (μ.prod μ) ≤ ENNReal.ofReal L := by
    intro μ
    have hμ : IsProbabilityMeasure μ := isProbabilityMeasure_densMeas_sol hf₀ hsol ht
    have hπ : (projIcc 0 (T:ℝ) T.2 t : ℝ) = t := congrArg Subtype.val (projIcc_of_mem T.2 ht)
    let U := fun N n => W N n t
    have hU : ∀ N n, IsCentered μ μ (U N n) ∧ eLpNorm (Function.uncurry (U N n)) 2
        (μ.prod μ) ≤ ENNReal.ofReal (D * ((2:ℝ)^(-(n:ℝ)))^δ) := by
      intro N n
      unfold U W activeCanon
      by_cases hn : n ∈ kept i N₀ N c₁
      · rw [ite_eq_left hn]
        exact hbound N n hn t ht
      · rw [ite_eq_right hn]
        refine ⟨center_zero,?_⟩
        change eLpNorm (0 : Phase d × Phase d → ℝ) 2 _ ≤ _
        simp
    have hS : ∀ N n, n ∉ kept i N₀ N c₂ → U N n = 0 := by
      intro N n hn
      unfold U W activeCanon
      rw [ite_eq_right (show n ∉ kept i N₀ N c₁ from fun h => hn (kept_mono hpow.hc2 h))]
      rfl
    have hl := canon_point hd hK2 hs hKb hr hw hf₀ ha₀ hT hsol hZ hχ hψ hc hQ ht
    unfold bN
    simp only [hπ]
    exact canon_aggregate (μ := μ) (fun N => kept i N₀ N c₂) hM hD hδ (hfar t ht) hU hS hl
  choose! g hg using h
  exact ⟨g,L,hL,canon_kernel_meas hd hK2 hs hKb hr hw hf₀ ha₀ hT0 hT hsol hZ hχ hψ hQ c₂,hg⟩

#print axioms canon_kernel
end KineticRiesz.Pro.MainC
