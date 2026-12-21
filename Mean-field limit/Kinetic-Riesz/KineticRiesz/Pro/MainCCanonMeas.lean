module
public import KineticRiesz.Pro.MainCCanon
public import KineticRiesz.Pro.MainCMeasAJ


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

theorem far_meas (hd : 2 ≤ d) (hK2 : ContDiffOn ℝ 2 K {0}ᶜ)
    (hs : 0 ≤ s) (hKb : KernelBounds s CK K) (hr : EqRange d s)
    (hw : IsAdmissibleWeight w) (hf₀ : IsLengthAdmissible w f₀)

    (hsol : IsWeightedCharSol K w f₀ T f Φ)
    {Z : Icc (0 : ℝ) T → Icc (0 : ℝ) T → Phase d → Phase d}
    (hZ : IsVlasovTwoTimeFlowOn K T (fun t : Icc (0 : ℝ) T => f t) Z)
    (hχ : IsRadialCutoff χ) (hr₀ : 0 < r) :
    Measurable (fun p : ℝ × Phase d × Phase d =>
      fluct (Kfar K χ r) (f (projIcc 0 (T:ℝ) T.2 p.1)) p.2.1 p.2.2) := by
  obtain ⟨L, B, hL, hB⟩ := KineticRiesz.LaneA.weightedCharSol_force_lip_bdd hd hK2 hKb
    (s_lt_of_eqRange hr) hw hsol
  have hc := f_proj_continuous hf₀ hsol hZ hL hB
    (measurable_of_continuousOn_compl_singleton 0 hK2.continuousOn)
  let F := fun t => f (projIcc 0 (T:ℝ) T.2 t)
  have hS : Measurable fun p : ℝ × Phase d => velScore (F p.1) p.2 :=
    velScore_proj_measurable hc fun t ht => (hsol.regular t ht).1.differentiable one_ne_zero
  have hk := (Kfar_contDiff hχ hK2 hr₀).continuous.measurable
  have hF : Measurable fun p : ℝ × Pos d => vlasovForce (Kfar K χ r) (F p.1) p.2 := by
    have h : Measurable fun p : (ℝ × Pos d) × Phase d =>
        F p.1.1 p.2 • Kfar K χ r (p.1.2-p.2.1) :=
      (hc.measurable.comp (by fun_prop : Measurable fun p : (ℝ × Pos d) × Phase d =>
        (p.1.1,p.2))).smul (hk.comp (by fun_prop : Measurable fun p : (ℝ × Pos d) × Phase d => p.1.2-p.2.1))
    exact h.stronglyMeasurable.integral_prod_right'.measurable
  have hM : Measurable fun p : ℝ × Phase d × Phase d => fluct (Kfar K χ r) (F p.1)
      p.2.1 p.2.2 := by
    have he (t : ℝ) := fluct_eq_scoreR (hsol.regular _ (projIcc 0 (T:ℝ) T.2 t).2).1
      (hsol.nonneg _ (projIcc 0 (T:ℝ) T.2 t).2) (Kfar K χ r)
    have h1 : Measurable fun p : ℝ × Phase d × Phase d =>
        Kfar K χ r (p.2.1.1-p.2.2.1) :=
      hk.comp (by fun_prop : Measurable fun p : ℝ × Phase d × Phase d => p.2.1.1-p.2.2.1)
    have h2 : Measurable fun p : ℝ × Phase d × Phase d =>
        vlasovForce (Kfar K χ r) (F p.1) p.2.1.1 :=
      hF.comp (by fun_prop : Measurable fun p : ℝ × Phase d × Phase d => (p.1,p.2.1.1))
    have h3 : Measurable fun p : ℝ × Phase d × Phase d => velScore (F p.1) p.2.1 :=
      hS.comp (by fun_prop : Measurable fun p : ℝ × Phase d × Phase d => (p.1,p.2.1))
    have heq : (fun p : ℝ × Phase d × Phase d => fluct (Kfar K χ r) (F p.1)
        p.2.1 p.2.2) = fun p => scoreR (Kfar K χ r) (F p.1) (velScore (F p.1)) p.2.1 p.2.2 := by
      funext p
      exact congrFun (congrFun (he p.1) p.2.1) p.2.2
    rw [heq]
    exact (h1.sub h2).inner h3
  exact hM

theorem canon_meas (hd : 2 ≤ d) (hK2 : ContDiffOn ℝ 2 K {0}ᶜ)
    (hs : 0 ≤ s) (hKb : KernelBounds s CK K) (hr : EqRange d s)
    (hw : IsAdmissibleWeight w) (hf₀ : IsLengthAdmissible w f₀)
    {a₀ : Phase d → ℝ} {Ca : ℝ} (ha₀ : IsLengthWitness w f₀ a₀ Ca)
    (hT0 : 0 < (T:ℝ)) (hT : ENNReal.ofReal T < vlasovTStar K w f₀)
    (hsol : IsWeightedCharSol K w f₀ T f Φ)
    {Z : Icc (0 : ℝ) T → Icc (0 : ℝ) T → Phase d → Phase d}
    (hZ : IsVlasovTwoTimeFlowOn K T (fun t : Icc (0 : ℝ) T => f t) Z)
    (hχ : IsRadialCutoff χ) (hψ : IsScoreCutoff ψ) 
    (hQ : ∀ N, ∀ n ∈ kept i N₀ N c₁,
      let r := (2 : ℝ) ^ (-(n : ℝ))
      WindowBounds K χ ψ f (aAt a₀ Z) T N e c₀ r (r ^ (0.46:ℝ))
        (bb d e κ N r) (lam d e κ N r) (h₀ * r^a') C Cp (Q' N n))
    (N n : ℕ) :
    Measurable (fun p : ℝ × Phase d × Phase d =>
      activeCanon K χ ψ e c₀ c₁ κ a' h₀ f (aAt a₀ Z) T Q' i N₀ N n
        (projIcc 0 (T:ℝ) T.2 p.1) p.2.1 p.2.2) := by
  unfold activeCanon
  by_cases hn : n ∈ kept i N₀ N c₁
  · rw [if_pos hn]
    have h := hQ N n hn
    have hs' := scoreA_meas hd hK2 hs hKb hr hw hf₀ ha₀ hT0 hT hsol hZ hχ hψ e h.hr
    have hπ : Measurable fun p : ℝ × Phase d × Phase d =>
        ((projIcc 0 (T:ℝ) T.2 p.1 : ℝ),p.2) :=
      ((continuous_subtype_val.comp (continuous_projIcc.comp continuous_fst)).prodMk
        continuous_snd).measurable
    obtain ⟨hA,hJ⟩ := meas_AJ hd hK2 hs hKb hr hw hf₀ ha₀ hT hsol hZ hχ hψ (mem_kept.mp hn).1 h
    exact ((hs'.comp hπ).add hA).sub (hJ.const_mul (((N:ℝ)-2)/((N:ℝ)-1)))
  · rw [if_neg hn]
    exact measurable_const

theorem canon_kernel_meas (hd : 2 ≤ d) (hK2 : ContDiffOn ℝ 2 K {0}ᶜ)
    (hs : 0 ≤ s) (hKb : KernelBounds s CK K) (hr : EqRange d s)
    (hw : IsAdmissibleWeight w) (hf₀ : IsLengthAdmissible w f₀)
    {a₀ : Phase d → ℝ} {Ca : ℝ} (ha₀ : IsLengthWitness w f₀ a₀ Ca)
    (hT0 : 0 < (T:ℝ)) (hT : ENNReal.ofReal T < vlasovTStar K w f₀)
    (hsol : IsWeightedCharSol K w f₀ T f Φ)
    {Z : Icc (0 : ℝ) T → Icc (0 : ℝ) T → Phase d → Phase d}
    (hZ : IsVlasovTwoTimeFlowOn K T (fun t : Icc (0 : ℝ) T => f t) Z)
    (hχ : IsRadialCutoff χ) (hψ : IsScoreCutoff ψ) 
    (hQ : ∀ N, ∀ n ∈ kept i N₀ N c₁,
      let r := (2 : ℝ) ^ (-(n : ℝ))
      WindowBounds K χ ψ f (aAt a₀ Z) T N e c₀ r (r ^ (0.46:ℝ))
        (bb d e κ N r) (lam d e κ N r) (h₀ * r^a') C Cp (Q' N n))
    (c₂ : ℝ) (N : ℕ) :
    let W := activeCanon K χ ψ e c₀ c₁ κ a' h₀ f (aAt a₀ Z) T Q' i N₀
    Measurable (fun p : ℝ × Phase d × Phase d =>
      finiteKernel K χ f i (endpoint i N₀ N c₂) (W N)
        (projIcc 0 (T:ℝ) T.2 p.1) p.2.1 p.2.2) := by
  intro W
  have hF := far_meas hd hK2 hs hKb hr hw hf₀ hsol hZ hχ
    (r := (2:ℝ)^(-(i:ℝ))) (by positivity)
  exact hF.add (Finset.measurable_sum _ fun n _ =>
    canon_meas hd hK2 hs hKb hr hw hf₀ ha₀ hT0 hT hsol hZ hχ hψ hQ N n)

#print axioms canon_kernel_meas
end KineticRiesz.Pro.MainC
