module
public import KineticRiesz.Pro.MainCWindowRows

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

theorem weakJ_centered [IsProbabilityMeasure (densMeas (f t))]
    (hF : IsCentered (densMeas (f t)) (densMeas (f t)) (fluct K (f t)))
    (hU : Measurable fun p => U (t,p)) (hB : ∀ p, |U (t,p)| ≤ C)
    (hp : IsCentered (densMeas (f t)) (densMeas (f t)) (fun x y => U (t,x,y))) :
    IsCentered (densMeas (f t)) (densMeas (f t)) (weakJ K f U t) := by
  let μ := densMeas (f t)
  let G := fun x y z => -(fluct K (f t) x z * symPair U t x y)
  have he : weakJ K f U t = contract μ G := by
    funext y z
    unfold weakJ contract G
    rw [integral_neg]
  rw [he]
  refine (contract_centered ?_ ?_ ?_).1
  · have hmp : MeasurePreserving (fun q : Phase d × Phase d × Phase d => (q.1,q.2.2))
        (μ.prod (μ.prod μ)) (μ.prod μ) :=
      (MeasurePreserving.id μ).prod measurePreserving_snd
    have hi := hmp.integrable_comp_of_integrable hF.1
    have hm : Measurable (fun q : Phase d × Phase d × Phase d => symPair U t q.1 q.2.1) :=
      (hU.comp (measurable_fst.prodMk measurable_snd.fst)).add
        (hU.comp (measurable_snd.fst.prodMk measurable_fst))
    exact (hi.mul_bdd hm.aestronglyMeasurable (c := C+C) (ae_of_all _ fun q =>
      (Real.norm_eq_abs _).trans_le ((abs_add_le _ _).trans (add_le_add (hB _) (hB _))))).neg
  · filter_upwards [Measure.quasiMeasurePreserving_fst.ae hp.2.1,
      Measure.quasiMeasurePreserving_fst.ae hp.2.2,Measure.quasiMeasurePreserving_fst.ae hp.1.prod_right_ae,
      Measure.quasiMeasurePreserving_fst.ae hp.1.prod_left_ae] with q hr hc hr' hc'
    unfold G symPair
    rw [integral_neg,integral_const_mul,integral_add (f := fun y => U (t,q.1,y))
      (g := fun y => U (t,y,q.1)) hr' hc',hr,hc,add_zero,mul_zero,neg_zero]
  · filter_upwards [Measure.quasiMeasurePreserving_fst.ae hF.2.1] with q hq
    unfold G
    rw [integral_neg,integral_mul_const,hq,zero_mul,neg_zero]

#print axioms weakJ_centered
end KineticRiesz.Pro.MainC
