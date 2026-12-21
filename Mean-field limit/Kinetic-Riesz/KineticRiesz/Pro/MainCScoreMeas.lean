module
public import KineticRiesz.Pro.MainCScoreRaw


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

theorem dens_int_meas {α : Type*} [MeasurableSpace α] {g : α → Phase d → ℝ}
    {U : α → Phase d → ℝ} (hg : Measurable (Function.uncurry g))
    (hU : Measurable (Function.uncurry U)) :
    Measurable (fun p => ∫ y, U p y ∂densMeas (g p)) := by
  let H := fun p : α × Phase d => (ENNReal.ofReal (g p.1 p.2)).toReal • U p.1 p.2
  have hH : Measurable H := hg.ennreal_ofReal.ennreal_toReal.smul hU
  have h : (fun p => ∫ y, U p y ∂densMeas (g p)) = fun p => ∫ y, H (p,y) := by
    funext p
    have hm : Measurable (g p) := hg.comp measurable_prodMk_left
    rw [densMeas,integral_withDensity_eq_integral_toReal_smul hm.ennreal_ofReal
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  rw [h]
  exact hH.stronglyMeasurable.integral_prod_right'.measurable

theorem dens_recenter_meas {U : ℝ → Phase d → Phase d → ℝ}
    (hf : Measurable (Function.uncurry f))
    (hU : Measurable (fun p : ℝ × Phase d × Phase d => U p.1 p.2.1 p.2.2)) :
    Measurable (fun p : ℝ × Phase d × Phase d =>
      recenter (densMeas (f p.1)) (U p.1) p.2.1 p.2.2) := by
  have hR : Measurable fun p : ℝ × Phase d => ∫ y, U p.1 p.2 y ∂densMeas (f p.1) := by
    apply dens_int_meas (g := fun p : ℝ × Phase d => f p.1) (U := fun p => U p.1 p.2)
    · exact hf.comp (by fun_prop : Measurable fun p : (ℝ × Phase d) × Phase d => (p.1.1,p.2))
    · exact hU.comp (by fun_prop : Measurable fun p : (ℝ × Phase d) × Phase d => (p.1.1,p.1.2,p.2))
  have hL : Measurable fun p : ℝ × Phase d => ∫ x, U p.1 x p.2 ∂densMeas (f p.1) := by
    apply dens_int_meas (g := fun p : ℝ × Phase d => f p.1) (U := fun p x => U p.1 x p.2)
    · exact hf.comp (by fun_prop : Measurable fun p : (ℝ × Phase d) × Phase d => (p.1.1,p.2))
    · exact hU.comp (by fun_prop : Measurable fun p : (ℝ × Phase d) × Phase d => (p.1.1,p.2,p.1.2))
  have hC := dens_int_meas (U := fun t x => ∫ y, U t x y ∂densMeas (f t)) hf hR
  exact ((hU.sub (hL.comp (measurable_fst.prodMk (measurable_snd.comp measurable_snd)))).sub
    (hR.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd)))).add
      (hC.comp measurable_fst)

noncomputable def scoreA (K : Pos d → Pos d) (χ : Pos d → ℝ) (ψ : ℝ → ℝ) (e r : ℝ)
    (f a : ℝ → Phase d → ℝ) (T : ℝ≥0) (t : ℝ) (z y : Phase d) : ℝ :=
  let g := f (projIcc 0 (T:ℝ) T.2 t)
  fluct (Kr K χ r) g z y - recenter (densMeas g)
    (pairG K χ ψ r (r ^ beta e) 1 false g (a t)) z y

theorem scoreA_meas (hd : 2 ≤ d) (hK2 : ContDiffOn ℝ 2 K {0}ᶜ)
    (hs : 0 ≤ s) (hKb : KernelBounds s CK K) (hr : EqRange d s)
    (hw : IsAdmissibleWeight w) (hf₀ : IsLengthAdmissible w f₀)
    {a₀ : Phase d → ℝ} {Ca : ℝ} (ha₀ : IsLengthWitness w f₀ a₀ Ca)
    (_hT0 : 0 < (T:ℝ)) (hT : ENNReal.ofReal T < vlasovTStar K w f₀)
    (hsol : IsWeightedCharSol K w f₀ T f Φ)
    {Z : Icc (0 : ℝ) T → Icc (0 : ℝ) T → Phase d → Phase d}
    (hZ : IsVlasovTwoTimeFlowOn K T (fun t : Icc (0 : ℝ) T => f t) Z)
    (hχ : IsRadialCutoff χ) (hψ : IsScoreCutoff ψ)
    (e : ℝ) (hr₀ : 0 < r) :
    Measurable (fun p : ℝ × Phase d × Phase d =>
      scoreA K χ ψ e r f (aAt a₀ Z) T p.1 p.2.1 p.2.2) := by
  obtain ⟨L, B, hL, hB⟩ := KineticRiesz.LaneA.weightedCharSol_force_lip_bdd hd hK2 hKb
    (s_lt_of_eqRange hr) hw hsol
  have hc := f_proj_continuous hf₀ hsol hZ hL hB
    (measurable_of_continuousOn_compl_singleton 0 hK2.continuousOn)
  let F := fun t => f (projIcc 0 (T:ℝ) T.2 t)
  have hS : Measurable fun p : ℝ × Phase d => velScore (F p.1) p.2 :=
    velScore_proj_measurable hc fun t ht => (hsol.regular t ht).1.differentiable one_ne_zero
  have hk := (Kr_continuous hχ hK2.continuousOn hr₀).measurable
  have hF : Measurable fun p : ℝ × Pos d => vlasovForce (Kr K χ r) (F p.1) p.2 := by
    have h : Measurable fun p : (ℝ × Pos d) × Phase d =>
        F p.1.1 p.2 • Kr K χ r (p.1.2-p.2.1) :=
      (hc.measurable.comp (by fun_prop : Measurable fun p : (ℝ × Pos d) × Phase d =>
        (p.1.1,p.2))).smul (hk.comp (by fun_prop : Measurable fun p : (ℝ × Pos d) × Phase d => p.1.2-p.2.1))
    exact h.stronglyMeasurable.integral_prod_right'.measurable
  have hM : Measurable fun p : ℝ × Phase d × Phase d => fluct (Kr K χ r) (F p.1)
      p.2.1 p.2.2 := by
    have he (t : ℝ) := fluct_eq_scoreR (hsol.regular _ (projIcc 0 (T:ℝ) T.2 t).2).1
      (hsol.nonneg _ (projIcc 0 (T:ℝ) T.2 t).2) (Kr K χ r)
    have h1 : Measurable fun p : ℝ × Phase d × Phase d =>
        Kr K χ r (p.2.1.1-p.2.2.1) :=
      hk.comp (by fun_prop : Measurable fun p : ℝ × Phase d × Phase d => p.2.1.1-p.2.2.1)
    have h2 : Measurable fun p : ℝ × Phase d × Phase d =>
        vlasovForce (Kr K χ r) (F p.1) p.2.1.1 :=
      hF.comp (by fun_prop : Measurable fun p : ℝ × Phase d × Phase d => (p.1,p.2.1.1))
    have h3 : Measurable fun p : ℝ × Phase d × Phase d => velScore (F p.1) p.2.1 :=
      hS.comp (by fun_prop : Measurable fun p : ℝ × Phase d × Phase d => (p.1,p.2.1))
    have heq : (fun p : ℝ × Phase d × Phase d => fluct (Kr K χ r) (F p.1)
        p.2.1 p.2.2) = fun p => scoreR (Kr K χ r) (F p.1) (velScore (F p.1)) p.2.1 p.2.2 := by
      funext p
      exact congrFun (congrFun (he p.1) p.2.1) p.2.2
    rw [heq]
    exact (h1.sub h2).inner h3
  exact hM.sub (dens_recenter_meas (f := F) (U := fun t => pairG K χ ψ r (r ^ beta e) 1 false
    (F t) (aAt a₀ Z t)) hc.measurable
      (pairG_continuous_joint hd hK2 hs hKb hr hw hf₀ ha₀ hT hsol hZ hχ hψ hr₀
        (Real.rpow_pos_of_pos hr₀ (beta e)) 1 false).measurable)

#print axioms scoreA_meas
end KineticRiesz.Pro.MainC
