module
public import KineticRiesz.Pro.MainCFixedPath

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

theorem vel_ae (hd : 2 ≤ d) (x : Pos d) (g : Phase d → ℝ) :
    ∀ᵐ q : Phase d ∂densMeas g, x ≠ q.2 := by
  have : Nontrivial (Pos d) := Module.nontrivial_of_finrank_pos (R := ℝ)
    (by rw [finrank_euclideanSpace_fin]; omega)
  have h : ∀ᵐ q : Phase d, x ≠ q.2 := by
    rw [ae_iff]
    have he : {a : Phase d | ¬x ≠ a.2} = (univ : Set (Pos d)) ×ˢ ({x} : Set (Pos d)) := by
      ext q; simp [eq_comm]
    rw [he, Measure.volume_eq_prod, Measure.prod_prod, measure_singleton, mul_zero]
  exact (show densMeas g ≪ volume from withDensity_absolutelyContinuous _ _).ae_le h

open KineticRiesz.Impl.LaneC.PropGradientAux

theorem free_ne (hd : 2 ≤ d) (hK2 : ContDiffOn ℝ 2 K {0}ᶜ)
    {s CK : ℝ} (hs : 0 ≤ s) (hKb : KernelBounds s CK K) (hr : EqRange d s)
    (hw : IsAdmissibleWeight w) (hf₀ : IsLengthAdmissible w f₀)
    (hsol : IsWeightedCharSol K w f₀ T f Φ)
    (hZ : IsVlasovTwoTimeFlowOn K T (fun t : Icc (0 : ℝ) T => f t) Z)
    (ht : t ∈ Icc (0:ℝ) T) (h : ℝ) :
    ∀ᵐ p ∂(densMeas (f t)).prod (densMeas (f t)),
      ∀ᵐ u ∂volume.restrict (Ioc (max (t-h) 0) t),
        (freePair Z t p u).1.2 ≠ (freePair Z t p u).2.2 := by
  have : IsProbabilityMeasure (densMeas (f t)) := isProbabilityMeasure_densMeas_sol hf₀ hsol ht
  have hc := (flowAt_regular hd hK2 hs hKb hr hw hsol hZ).2.1
  have h₁ : Continuous fun q : ℝ × Phase d × Phase d => (freePair Z t q.2 q.1).1.2 :=
    (hc.comp (continuous_fst.prodMk (continuous_const.prodMk continuous_snd.fst))).snd
  have h₂ : Continuous fun q : ℝ × Phase d × Phase d => (freePair Z t q.2 q.1).2.2 :=
    (hc.comp (continuous_fst.prodMk (continuous_const.prodMk continuous_snd.snd))).snd
  have hm := (isClosed_eq h₁ h₂).measurableSet.compl
  refine (Measure.ae_ae_comm (p := fun u p =>
    (freePair Z t p u).1.2 ≠ (freePair Z t p u).2.2) hm).1 ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
  have hu' : u ∈ Icc (0:ℝ) T := ⟨(le_max_right _ _).trans hu.1.le,hu.2.trans ht.2⟩
  have hm' : MeasurableSet {p : Phase d × Phase d |
      (freePair Z t p u).1.2 ≠ (freePair Z t p u).2.2} :=
    (measurable_const.prodMk measurable_id) hm
  have hmp : MeasurePreserving (flowAt Z u t) (densMeas (f t)) (densMeas (f u)) :=
    ⟨(flowAt_continuous hd hs hK2 hKb hr hw hsol hZ u t).measurable,
      map_flowAt_densAt hd hs hK2 hKb hr hw hsol hZ hu' ht⟩
  have hx := fun x => hmp.quasiMeasurePreserving.ae (vel_ae hd (flowAt Z u t x).2 (f u))
  exact (Measure.ae_prod_mem_iff_ae_ae_mem hm').2 (Eventually.of_forall hx)

#print axioms free_ne
end KineticRiesz.Pro.MainC
