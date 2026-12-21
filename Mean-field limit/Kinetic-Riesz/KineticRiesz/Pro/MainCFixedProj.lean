module
public import KineticRiesz.Pro.MainCJActual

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

variable {E : Type*} [MeasurableSpace E] {μ : Measure E} [IsProbabilityMeasure μ]
    {G : ℕ → E → E → ℝ} {G' : E → E → ℝ}

theorem bounded_int_limit {F : ℕ → E → ℝ} {F' : E → ℝ}
    (hm : ∀ᶠ n in atTop, Measurable (F n))
    (hb : ∀ᶠ n in atTop, ∀ x, |F n x| ≤ C)
    (hl : ∀ᵐ x ∂μ, Tendsto (fun n => F n x) atTop (𝓝 (F' x))) :
    Tendsto (fun n => ∫ x, F n x ∂μ) atTop (𝓝 (∫ x, F' x ∂μ)) := by
  refine tendsto_integral_filter_of_dominated_convergence (fun _ => C)
    (hm.mono fun _ hn => hn.aestronglyMeasurable) ?_ (integrable_const _) hl
  exact hb.mono fun n hn => Eventually.of_forall fun x => by rw [Real.norm_eq_abs]; exact hn x

theorem recenter_limit
    (hm : ∀ᶠ n in atTop, Measurable (Function.uncurry (G n)))
    (hb : ∀ᶠ n in atTop, ∀ x y, |G n x y| ≤ C)
    (hl : ∀ᵐ p ∂μ.prod μ, Tendsto (fun n => G n p.1 p.2) atTop (𝓝 (G' p.1 p.2))) :
    (∀ᶠ n in atTop, Measurable (Function.uncurry (recenter μ (G n))) ∧
      ∀ p : E × E, |recenter μ (G n) p.1 p.2| ≤ 4*C) ∧
    (∀ᵐ p ∂μ.prod μ, Tendsto (fun n => recenter μ (G n) p.1 p.2) atTop
      (𝓝 (recenter μ G' p.1 p.2))) := by
  constructor
  · filter_upwards [hm,hb] with n hn hn'
    have h := recenter_props (μ := μ) hn.stronglyMeasurable C hn'
    exact ⟨h.1.measurable,fun p => h.2.1 _ _⟩
  · have hx : ∀ᵐ x ∂μ, Tendsto (fun n => ∫ y, G n x y ∂μ)
        atTop (𝓝 (∫ y, G' x y ∂μ)) := by
      filter_upwards [Measure.ae_ae_of_ae_prod hl] with x hx
      exact bounded_int_limit (hm.mono fun n hn => hn.comp measurable_prodMk_left)
        (hb.mono fun n hn => hn x) hx
    have hy : ∀ᵐ y ∂μ, Tendsto (fun n => ∫ x, G n x y ∂μ)
        atTop (𝓝 (∫ x, G' x y ∂μ)) := by
      have h := (Measure.measurePreserving_swap (μ := μ) (ν := μ)).quasiMeasurePreserving.ae hl
      filter_upwards [Measure.ae_ae_of_ae_prod h] with y hy
      exact bounded_int_limit (hm.mono fun n hn => hn.comp measurable_prodMk_right)
        (hb.mono fun n hn x => hn x y) hy
    have hmean := bounded_int_limit (F := fun n x => ∫ y, G n x y ∂μ)
      (hm.mono fun n hn => hn.stronglyMeasurable.integral_prod_right.measurable)
      (hb.mono fun n hn x => abs_integral_le_of_bound (hn x)) hx
    filter_upwards [hl,Measure.quasiMeasurePreserving_fst.ae hx,Measure.quasiMeasurePreserving_snd.ae hy]
      with p hp hpx hpy
    exact ((hp.sub hpy).sub hpx).add hmean

#print axioms recenter_limit
end KineticRiesz.Pro.MainC
