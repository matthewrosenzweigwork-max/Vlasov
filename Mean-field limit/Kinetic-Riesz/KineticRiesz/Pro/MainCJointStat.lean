module
public import KineticRiesz.Pro.MainCMeasJ
public import KineticRiesz.Pro.MainCEqualReduction

/-! Space-time measurability of both the equal-label and distinct-label
statistics on the clamped slab. All derivatives are taken before clamping. -/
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

open KineticRiesz.Impl.LaneA.ForceC1

attribute [local instance] sigmaFinite_volume_pos isAddHaarMeasure_volume_pos isAddHaarMeasure_volume_phase

variable {U : ℝ × Phase d × Phase d → ℝ} {C : ℝ}

open KineticRiesz.Impl.LaneC.PairFlow
variable {Z : Icc (0 : ℝ) T → Icc (0 : ℝ) T → Phase d → Phase d}
    {P : ℕ → ℝ → Phase d × Phase d → ℝ → Phase d × Phase d}


open KineticRiesz.Impl.LaneC.PropGradientAux


theorem measurable_spatial_eval {X : Type*} [MeasurableSpace X]
    (U : ℝ × Phase d × Phase d → ℝ)
    {g : X → ℝ × Phase d × Phase d} (hg : Measurable g)
    {v : X → Phase d × Phase d} (hv : Measurable v) :
    Measurable (fun x => spatial U (g x).1 (g x).2 (v x)) :=
  isBoundedBilinearMap_apply.continuous.measurable.comp
    (((measurable_fderiv ℝ U).comp hg).prodMk (measurable_const.prodMk hv))

theorem kick_slab (hd : 2 ≤ d) (hK2 : ContDiffOn ℝ 2 K {0}ᶜ)
    {s CK : ℝ} (hs : 0 ≤ s) (hKb : KernelBounds s CK K) (hr : EqRange d s)
    (hw : IsAdmissibleWeight w) (hf₀ : IsLengthAdmissible w f₀)
    (hsol : IsWeightedCharSol K w f₀ T f Φ)
    {Z : Icc (0 : ℝ) T → Icc (0 : ℝ) T → Phase d → Phase d}
    (hZ : IsVlasovTwoTimeFlowOn K T (fun t : Icc (0 : ℝ) T => f t) Z)
    :
    Measurable (fun p : ℝ × Phase d × Phase d =>
      kick K (f (projIcc 0 (T:ℝ) T.2 p.1)) p.2.1 p.2.2) := by
  obtain ⟨L, B, hL, hB⟩ := KineticRiesz.LaneA.weightedCharSol_force_lip_bdd hd hK2 hKb
    (s_lt_of_eqRange hr) hw hsol
  have hc := f_proj_continuous hf₀ hsol hZ hL hB
    (measurable_of_continuousOn_compl_singleton 0 hK2.continuousOn)
  let F := fun t => f (projIcc 0 (T:ℝ) T.2 t)
  have hk := measurable_of_continuousOn_compl_singleton 0 hK2.continuousOn
  have hF : Measurable fun p : ℝ × Pos d => vlasovForce K (F p.1) p.2 := by
    have h : Measurable fun p : (ℝ × Pos d) × Phase d =>
        F p.1.1 p.2 • K (p.1.2-p.2.1) :=
      (hc.measurable.comp (by fun_prop : Measurable fun p : (ℝ × Pos d) × Phase d =>
        (p.1.1,p.2))).smul (hk.comp (by fun_prop : Measurable fun p : (ℝ × Pos d) × Phase d => p.1.2-p.2.1))
    exact h.stronglyMeasurable.integral_prod_right'.measurable

  exact measurable_const.prodMk
    ((hk.comp (measurable_snd.fst.fst.sub measurable_snd.snd.fst)).sub
      (hF.comp (measurable_fst.prodMk measurable_snd.fst.fst)))


theorem equal_slab (hd : 2 ≤ d) (hK2 : ContDiffOn ℝ 2 K {0}ᶜ)
    {s CK : ℝ} (hs : 0 ≤ s) (hKb : KernelBounds s CK K) (hr : EqRange d s)
    (hw : IsAdmissibleWeight w) (hf₀ : IsLengthAdmissible w f₀)
    (hsol : IsWeightedCharSol K w f₀ T f Φ)
    {Z : Icc (0 : ℝ) T → Icc (0 : ℝ) T → Phase d → Phase d}
    (hZ : IsVlasovTwoTimeFlowOn K T (fun t : Icc (0 : ℝ) T => f t) Z)
    (hR : Measurable (KR K χ R)) (U : ℝ × Phase d × Phase d → ℝ) :
    Measurable (fun p : ℝ × Phase d × Phase d =>
      Equal.equalKernel K χ R f U (projIcc 0 (T:ℝ) T.2 p.1) p.2.1 p.2.2) := by
  obtain ⟨L, B, hL, hB⟩ := KineticRiesz.LaneA.weightedCharSol_force_lip_bdd hd hK2 hKb
    (s_lt_of_eqRange hr) hw hsol
  have hc := f_proj_continuous hf₀ hsol hZ hL hB
    (measurable_of_continuousOn_compl_singleton 0 hK2.continuousOn)
  let F := fun t => f (projIcc 0 (T:ℝ) T.2 t)

  let π := fun t => (projIcc 0 (T:ℝ) T.2 t : ℝ)
  have hπ : Measurable π := (continuous_subtype_val.comp continuous_projIcc).measurable
  have hD : Measurable (fun p : ℝ × Phase d × Phase d => (π p.1,p.2)) :=
    (hπ.comp measurable_fst).prodMk measurable_snd
  have hk := kick_slab hd hK2 hs hKb hr hw hf₀ hsol hZ
  have hD' : Measurable (fun p : ℝ × Phase d × Phase d => (p.1,p.2.2,p.2.1)) := by fun_prop
  have hB : Measurable (fun p : ℝ × Phase d × Phase d => partner K χ R p.2) :=
    (measurable_const.prodMk (hR.comp (measurable_snd.fst.fst.sub measurable_snd.snd.fst))).prodMk
      (measurable_const.prodMk (hR.comp (measurable_snd.snd.fst.sub measurable_snd.fst.fst)))
  exact (measurable_spatial_eval (project (fun t => densMeas (f t)) U) hD
    (hk.prodMk (hk.comp hD'))).sub (dens_recenter_meas (f := F)
      (U := fun t => Equal.partnerDeriv K χ R U (π t)) hc.measurable
      (measurable_spatial_eval U hD hB))


theorem triple_meas {D : ℝ → Phase d → Phase d → Phase d → ℝ}
    (hD : Measurable (fun p : (ℝ × Phase d × Phase d) × Phase d =>
      D p.1.1 p.2 p.1.2.1 p.1.2.2)) (N : ℕ) :
    Measurable (fun p : ℝ × Config d N => tripleStatistic (D p.1) p.2) := by
  have hx (i : Fin N) : Measurable (fun p : ℝ × Config d N => p.2 i) :=
    (measurable_pi_apply i).comp measurable_snd
  unfold tripleStatistic
  exact measurable_const.mul (Finset.measurable_sum _ fun q _ =>
    Finset.measurable_sum _ fun k _ => hD.comp
      ((measurable_fst.prodMk ((hx q.2).prodMk (hx k))).prodMk (hx q.1)))

theorem H_slab (π : ℝ → ℝ) (hπ : Measurable π) (U : ℝ × Phase d × Phase d → ℝ)
    (hk : Measurable (fun p : ℝ × Phase d × Phase d => kick K (f (π p.1)) p.2.1 p.2.2)) :
    Measurable (fun p : (ℝ × Phase d × Phase d) × Phase d =>
      H K f U (π p.1.1) p.2 p.1.2.1 p.1.2.2) := by
  have hK : Measurable (fun p : (ℝ × Phase d × Phase d) × Phase d =>
      kick K (f (π p.1.1)) p.2 p.1.2.2) :=
    hk.comp (measurable_fst.fst.prodMk (measurable_snd.prodMk measurable_fst.snd.snd))
  have hD : Measurable (fun p : (ℝ × Phase d × Phase d) × Phase d => π p.1.1) :=
    hπ.comp measurable_fst.fst
  unfold H
  exact (measurable_spatial_eval U
      (hD.prodMk (measurable_snd.prodMk measurable_fst.snd.fst))
      (hK.prodMk measurable_const)).add (measurable_spatial_eval U
      (hD.prodMk (measurable_fst.snd.fst.prodMk measurable_snd))
      (measurable_const.prodMk hK))

theorem triple_slab (hd : 2 ≤ d) (hK2 : ContDiffOn ℝ 2 K {0}ᶜ)
    {s CK : ℝ} (hs : 0 ≤ s) (hKb : KernelBounds s CK K) (hr : EqRange d s)
    (hw : IsAdmissibleWeight w) (hf₀ : IsLengthAdmissible w f₀)
    (hsol : IsWeightedCharSol K w f₀ T f Φ)
    {Z : Icc (0 : ℝ) T → Icc (0 : ℝ) T → Phase d → Phase d}
    (hZ : IsVlasovTwoTimeFlowOn K T (fun t : Icc (0 : ℝ) T => f t) Z)
    (U : ℝ × Phase d × Phase d → ℝ) (N : ℕ) :
    Measurable (fun p : ℝ × Config d N =>
      let t := (projIcc 0 (T:ℝ) T.2 p.1 : ℝ)
      tripleStatistic (remainder (densMeas (f t)) (H K f U t)) p.2) := by
  obtain ⟨L, B, hL, hB⟩ := KineticRiesz.LaneA.weightedCharSol_force_lip_bdd hd hK2 hKb
    (s_lt_of_eqRange hr) hw hsol
  have hc := f_proj_continuous hf₀ hsol hZ hL hB
    (measurable_of_continuousOn_compl_singleton 0 hK2.continuousOn)
  let F := fun t => f (projIcc 0 (T:ℝ) T.2 t)

  let π := fun t => (projIcc 0 (T:ℝ) T.2 t : ℝ)
  have hπ : Measurable π := (continuous_subtype_val.comp continuous_projIcc).measurable
  have hk := kick_slab hd hK2 hs hKb hr hw hf₀ hsol hZ

  have hH := H_slab (K := K) (f := f) π hπ U hk
  have hC : Measurable (fun p : ℝ × Phase d × Phase d =>
      contract (densMeas (F p.1)) (H K f U (π p.1)) p.2.1 p.2.2) :=
    dens_int_meas (g := fun p : ℝ × Phase d × Phase d => F p.1)
      (U := fun p x => H K f U (π p.1) x p.2.1 p.2.2)
      (hc.measurable.comp (measurable_fst.fst.prodMk measurable_snd)) hH

  apply triple_meas (D := fun t => remainder (densMeas (F t)) (H K f U (π t)))
  exact hH.sub (hC.comp measurable_fst)

#print axioms equal_slab
#print axioms triple_slab
end KineticRiesz.Pro.MainC
