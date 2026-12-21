module
public import KineticRiesz.Pro.MainCJActual
public import KineticRiesz.Pro.MainCScoreMeas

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

theorem meas_J (hd : 2 ≤ d) (hK2 : ContDiffOn ℝ 2 K {0}ᶜ)
    {s CK : ℝ} (hs : 0 ≤ s) (hKb : KernelBounds s CK K) (hr : EqRange d s)
    (hw : IsAdmissibleWeight w) (hf₀ : IsLengthAdmissible w f₀)
    (hsol : IsWeightedCharSol K w f₀ T f Φ)
    {Z : Icc (0 : ℝ) T → Icc (0 : ℝ) T → Phase d → Phase d}
    (hZ : IsVlasovTwoTimeFlowOn K T (fun t : Icc (0 : ℝ) T => f t) Z)
    (hU : LocallyLipschitzOn (Icc (0:ℝ) T ×ˢ univ) U) :
    Measurable (fun p : ℝ × Phase d × Phase d =>
      weakJ K f U (projIcc 0 (T:ℝ) T.2 p.1) p.2.1 p.2.2) := by
  obtain ⟨L, B, hL, hB⟩ := KineticRiesz.LaneA.weightedCharSol_force_lip_bdd hd hK2 hKb
    (s_lt_of_eqRange hr) hw hsol
  have hc := f_proj_continuous hf₀ hsol hZ hL hB
    (measurable_of_continuousOn_compl_singleton 0 hK2.continuousOn)
  let F := fun t => f (projIcc 0 (T:ℝ) T.2 t)
  have hS : Measurable fun p : ℝ × Phase d => velScore (F p.1) p.2 :=
    velScore_proj_measurable hc fun t ht => (hsol.regular t ht).1.differentiable one_ne_zero
  have hk := measurable_of_continuousOn_compl_singleton 0 hK2.continuousOn
  have hF : Measurable fun p : ℝ × Pos d => vlasovForce K (F p.1) p.2 := by
    have h : Measurable fun p : (ℝ × Pos d) × Phase d =>
        F p.1.1 p.2 • K (p.1.2-p.2.1) :=
      (hc.measurable.comp (by fun_prop : Measurable fun p : (ℝ × Pos d) × Phase d =>
        (p.1.1,p.2))).smul (hk.comp (by fun_prop : Measurable fun p : (ℝ × Pos d) × Phase d => p.1.2-p.2.1))
    exact h.stronglyMeasurable.integral_prod_right'.measurable
  have hM : Measurable fun p : ℝ × Phase d × Phase d => fluct K (F p.1)
      p.2.1 p.2.2 := by
    have he (t : ℝ) := fluct_eq_scoreR (hsol.regular _ (projIcc 0 (T:ℝ) T.2 t).2).1
      (hsol.nonneg _ (projIcc 0 (T:ℝ) T.2 t).2) K
    have h1 : Measurable fun p : ℝ × Phase d × Phase d =>
        K (p.2.1.1-p.2.2.1) :=
      hk.comp (by fun_prop : Measurable fun p : ℝ × Phase d × Phase d => p.2.1.1-p.2.2.1)
    have h2 : Measurable fun p : ℝ × Phase d × Phase d =>
        vlasovForce K (F p.1) p.2.1.1 :=
      hF.comp (by fun_prop : Measurable fun p : ℝ × Phase d × Phase d => (p.1,p.2.1.1))
    have h3 : Measurable fun p : ℝ × Phase d × Phase d => velScore (F p.1) p.2.1 :=
      hS.comp (by fun_prop : Measurable fun p : ℝ × Phase d × Phase d => (p.1,p.2.1))
    have heq : (fun p : ℝ × Phase d × Phase d => fluct K (F p.1)
        p.2.1 p.2.2) = fun p => scoreR K (F p.1) (velScore (F p.1)) p.2.1 p.2.2 := by
      funext p
      exact congrFun (congrFun (he p.1) p.2.1) p.2.2
    rw [heq]
    exact (h1.sub h2).inner h3

  let π := fun t => (projIcc 0 (T:ℝ) T.2 t : ℝ)
  have hm : Measurable fun p : ℝ × Phase d × Phase d => U (π p.1,p.2) :=
    (hU.continuousOn.comp_continuous
      ((continuous_subtype_val.comp (continuous_projIcc.comp continuous_fst)).prodMk continuous_snd)
      (fun p => ⟨(projIcc 0 (T:ℝ) T.2 p.1).2,mem_univ _⟩)).measurable
  let g := fun p : ℝ × Phase d × Phase d => F p.1
  let G := fun (p : ℝ × Phase d × Phase d) x => fluct K (g p) x p.2.2 * symPair U (π p.1) x p.2.1
  have hg : Measurable (Function.uncurry g) :=
    hc.measurable.comp (measurable_fst.fst.prodMk measurable_snd)
  have hmG : Measurable (Function.uncurry G) :=
    (hM.comp (measurable_fst.fst.prodMk (measurable_snd.prodMk measurable_fst.snd.snd))).mul
      ((hm.comp (measurable_fst.fst.prodMk (measurable_snd.prodMk measurable_fst.snd.fst))).add
      (hm.comp (measurable_fst.fst.prodMk (measurable_fst.snd.fst.prodMk measurable_snd))))
  exact (dens_int_meas hg hmG).neg

#print axioms meas_J
end KineticRiesz.Pro.MainC
