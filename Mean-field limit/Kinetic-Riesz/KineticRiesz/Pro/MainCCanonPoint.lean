module
public import KineticRiesz.Pro.MainCCanon
public import KineticRiesz.Pro.MainCCanonFixed
public import KineticRiesz.Pro.MainCFixedAJ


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

theorem canon_point (hd : 2 ≤ d) (hK2 : ContDiffOn ℝ 2 K {0}ᶜ)
    (hs : 0 ≤ s) (hKb : KernelBounds s CK K) (hr : EqRange d s)
    (hw : IsAdmissibleWeight w) (hf₀ : IsLengthAdmissible w f₀)
    {a₀ : Phase d → ℝ} {Ca : ℝ} (ha₀ : IsLengthWitness w f₀ a₀ Ca)
    (hT : ENNReal.ofReal T < vlasovTStar K w f₀)
    (hsol : IsWeightedCharSol K w f₀ T f Φ)
    {Z : Icc (0 : ℝ) T → Icc (0 : ℝ) T → Phase d → Phase d}
    (hZ : IsVlasovTwoTimeFlowOn K T (fun t : Icc (0 : ℝ) T => f t) Z)
    (hχ : IsRadialCutoff χ) (hψ : IsScoreCutoff ψ)
    (hc : 0 < c₁) 
    (hQ : ∀ N, ∀ n ∈ kept i N₀ N c₁,
      let r := (2 : ℝ) ^ (-(n : ℝ))
      WindowBounds K χ ψ f (aAt a₀ Z) T N e c₀ r (r ^ (0.46:ℝ))
        (bb d e κ N r) (lam d e κ N r) (h₀ * r^a') C Cp (Q' N n))
    (ht : t ∈ Icc (0:ℝ) T) (n : ℕ) :
    let μ := densMeas (f t)
    let W := activeCanon K χ ψ e c₀ c₁ κ a' h₀ f (aAt a₀ Z) T Q' i N₀
    ∃ q : Phase d × Phase d → ℝ,
      Tendsto (fun N => eLpNorm (Function.uncurry (W N n t) - q) 2 (μ.prod μ)) atTop (𝓝 0) := by
  intro μ W
  by_cases hn : i ≤ n
  · let r := (2:ℝ)^(-(n:ℝ))
    let h := h₀ * r^a'
    let P := fun N => Q' N n
    let S := scoreA K χ ψ e r f (aAt a₀ Z) T t
    let BN := fun N : ℕ => B K χ ψ f (aAt a₀ Z) r (bb d e κ N r) (lam d e κ N r)
      h (inRange1 N c₀ r) (P N)
    let J := fun N => weakJ K f (project (fun u => densMeas (f u)) (BN N)) t
    have he : ∀ᶠ N in atTop, 2 ≤ N ∧ WindowBounds K χ ψ f (aAt a₀ Z) T N e c₀ r
        (r^(0.46:ℝ)) (bb d e κ N r) (lam d e κ N r) h C Cp (P N) := by
      filter_upwards [kept_eventually hn hc N₀] with N hN
      exact ⟨(mem_kept.mp hN).1,hQ N n hN⟩
    obtain ⟨A',J',_,_,h₁,h₂⟩ := fixed_AJ hd hK2 hs hKb hr hw hf₀ ha₀ hT hsol hZ hχ hψ ht he
    obtain ⟨D,_,hJ⟩ := J_estimate hd hK2 hs hKb hr hw hf₀ ha₀ hT hsol hZ hχ hψ
    have hB : ∀ᶠ N in atTop, eLpNorm (Function.uncurry (J N)) 2 (μ.prod μ) ≤
        ENNReal.ofReal (D * (4 * (|C| * r^xStar e * Real.sqrt h))) := by
      filter_upwards [he] with N hN
      exact ((hJ hN.1 hN.2).1 t ht).2
    refine ⟨Function.uncurry S + Function.uncurry A' - Function.uncurry J',?_⟩
    refine (combination_limit (U := Function.uncurry S) hB h₁ h₂).congr' ?_
    filter_upwards [kept_eventually hn hc N₀] with N hN
    unfold W activeCanon
    rw [if_pos hN]
    rfl
  · refine ⟨0,?_⟩
    have h (N) : n ∉ kept i N₀ N c₁ := fun h => hn (mem_kept.mp h).2.2.1
    have he (N) : Function.uncurry (W N n t) = 0 := by
      unfold W activeCanon
      rw [if_neg (h N)]
      rfl
    simp only [he, sub_zero, eLpNorm_zero]
    exact tendsto_const_nhds

#print axioms canon_point
end KineticRiesz.Pro.MainC
