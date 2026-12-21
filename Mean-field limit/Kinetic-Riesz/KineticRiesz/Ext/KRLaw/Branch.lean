module
public import KineticRiesz.Ext.KRLaw.Volume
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


theorem off_meas {G : Set (Param d)} (hG : MeasurableSet G) (h B V : ℝ)
    (sel : Fin n → Prop) [DecidablePred sel] :
    MeasurableSet (off h B V G sel) :=
  (Measurable.of_eval fun i : {i // ¬ sel i} => measurable_pi_apply i.val)
    (valid_meas h B V hG {i // ¬ sel i})

theorem selected_integral (hd : 2 ≤ d) (hδ : IsFailData d s δ) {m : ℝ≥0} (hm : 1 < m)
    (j k : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ r τ : ℝ, 0 < r ∧ 0 < τ ∧ ∀ {n : ℕ} {h ρ V : ℝ} {o : Bool} {Y : Tuple d n → Config d (2*n)}
      {A : Set (Tuple d n)} {G : Set (Param d)}, 0 < h → MeasurableSet G → MeasurableSet A →
      SectionEst h r τ o Y A →
      ∀ (g : Fin k → Fin n) (_hg : Function.Injective g) (a : Fin k → Fin 2)
        {B : Set (Config d k)}, MeasurableSet B →
      (Measure.pi (fun _ : Fin n => params δ j))[|off h ρ V G (fun i => ∃ l, g l = i)]
        (A ∩ (fun q l => Y q (secIdx g a l)) ⁻¹' (turnPhase o ⁻¹' B)) ≤
      ∫⁻ t, sectionCost δ j k ε m * ∫⁻ y in turnPhase o ⁻¹' B,
        ∏ i, kernel δ o (a i) (t i) (y i) ∂(volume : Measure (Config d k))
        ∂(Measure.pi fun _ : Fin k => insideLaw δ) := by
  obtain ⟨τ,hτ,hv⟩ := piece_vol hm k d
  obtain ⟨r,hr,hc⟩ := weighted_section hδ j k hε
  refine ⟨r,τ,hr,hτ,?_⟩
  intro n h ρ V o Y A G hh hG hA H g hg a B hB
  have := inside_prob hd hδ
  have := Impl.LaneG.Failure.isProbabilityMeasure_cpLaw hδ j
  let F (q : Tuple d n) (l : Fin k) := Y q (secIdx g a l)
  have hF : Measurable F := Measurable.of_eval fun l => (measurable_pi_apply _).comp H.hm
  have hS := hA.inter (hF ((turn_meas o) hB))
  refine cond_off_le_lintegral (cpLaw δ j) (insideLaw δ) h ρ V G (fun i => ∃ l, g l = i)
    (selEquiv g hg) hS (off_meas hG _ _ _ _) ?_


  refine Eventually.of_forall fun w => Eventually.of_forall fun t => ?_
  let T := plug g hg w t ⁻¹' (A ∩ F ⁻¹' (turnPhase o ⁻¹' B))
  have hmT : MeasurableSet T := plug_meas _ _ _ _ hS
  have ht : ∀ z ∈ T, plug g hg w t z ∈ A := fun z hz => hz.1
  refine hc o a t T _ (secPiece Y g hg a w t) m hmT ((turn_meas o) hB)
    (secPiece_meas H.hm g hg a w t) (hv hh H g hg a w t hmT ht) (fun z hz => hz.2) ?_
  intro z hz i
  have hh := H.hnear _ (ht z hz) (g i) (a i)
  rw [plug_g] at hh
  exact hh

end KineticRiesz.Pro.Round
