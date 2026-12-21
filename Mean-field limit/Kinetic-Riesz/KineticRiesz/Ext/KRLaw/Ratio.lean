module
public import KineticRiesz.Ext.KRLaw.Kernel
set_option autoImplicit false
public section
noncomputable section
namespace KineticRiesz.Pro.Round

open MeasureTheory ProbabilityTheory Set Filter Topology
open KineticRiesz.LaneG KineticRiesz.Impl.LaneG.Failure
open scoped ENNReal

variable {d n : ℕ}

open Metric KineticRiesz.Impl.LaneC.FailIII KineticRiesz.Impl.LaneG.FailEnt
open scoped NNReal
variable {s : ℝ} {δ : FailData d} {j k : ℕ}


@[expose] def sectionCost (δ : FailData d) (j k : ℕ) (ε : ℝ) (m : ℝ≥0) :=
  normal δ j ^ k * (ENNReal.ofReal (1+ε) ^ k * (m : ℝ≥0∞))

theorem sectionCost_finite (δ : FailData d) (j k : ℕ) (ε : ℝ) (m : ℝ≥0) :
    sectionCost δ j k ε m ≠ ∞ :=
  ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)
    (ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.ofReal_ne_top) ENNReal.coe_ne_top)

theorem weighted_section (hδ : IsFailData d s δ) (j k : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ r > 0, ∀ (o : Bool) (a : Fin k → Fin 2) (t : Fin k → Inside d)
      (S B : Set (Config d k)) (F : Config d k → Config d k) (m : ℝ≥0),
      MeasurableSet S → MeasurableSet B → Measurable F →
      (volume.restrict S).map F ≤ (m : ℝ≥0∞) • volume →
      (∀ z ∈ S, F z ∈ B) →
      (∀ z ∈ S, ∀ i, ‖(F z i).1 - (z i).1‖ < r ∧
        ‖(F z i).2 - speed o (a i) (t i) - (z i).2‖ < r) →
      Measure.pi (fun _ : Fin k => cpLaw δ j) S ≤ sectionCost δ j k ε m *
        ∫⁻ y in B, ∏ i, kernel δ o (a i) (t i) (y i) ∂(volume : Measure (Config d k)) := by
  obtain ⟨r,hr,hrat⟩ := density_ratio_pair hδ j hε
  refine ⟨r,hr,fun o a t S B F m hS hB hF hmap hmem hnear => ?_⟩
  let ψ (y : Config d k) := ∏ i, kernel δ o (a i) (t i) (y i)
  have hm : Measurable ψ := Finset.measurable_prod _ fun i _ =>
    (kernel_meas hδ o (a i)).1.comp (f := fun y : Config d k => (t i,y i))
      (measurable_const.prodMk (measurable_pi_apply i))
  rw [pi_cpLaw_eq hδ,withDensity_apply _ hS,← lintegral_indicator hB]
  unfold sectionCost
  rw [← mul_assoc]
  refine setLIntegral_le_of_map_le _ _ hS hF.aemeasurable hmap (hm.indicator hB) ?_
  intro z hz
  rw [indicator_of_mem (hmem z hz), restr_prod_eq_indicator hδ]


  by_cases hgood : z ∈ {z : Config d k | ∀ i, ‖(z i).1‖ ≤ radIn j δ.ρC ∧ ‖(z i).2‖ ≤ radIn j δ.ρP}
  · rw [indicator_of_mem hgood,mul_assoc]
    apply mul_le_mul_right
    have he : ∏ i, ENNReal.ofReal (δ.rC ‖(z i).1‖ * δ.rP ‖(z i).2‖) ≤
        ∏ i, ENNReal.ofReal (1+ε) * kernel δ o (a i) (t i) (F z i) := by
      refine Finset.prod_le_prod fun i _ => ?_
      rw [kernel,← ENNReal.ofReal_mul (by linarith)]
      exact ENNReal.ofReal_le_ofReal (hrat _ _ _ _ (hgood i).1 (hgood i).2
        (hnear z hz i).1 (hnear z hz i).2)
    rw [Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,Fintype.card_fin] at he
    exact he
  rw [indicator_of_notMem hgood]
  exact bot_le

end KineticRiesz.Pro.Round
