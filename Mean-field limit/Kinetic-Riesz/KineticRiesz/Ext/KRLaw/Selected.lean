module
public import KineticRiesz.Ext.KRLaw.Branch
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

open KineticRiesz.Impl.LaneC.FailIII
local notation "sel" => Impl.LaneC.FailIII.pick

theorem selected_bound (hd : 2 ≤ d) (hδ : IsFailData d s δ) {m : ℝ≥0} (hm : 1 < m)
    (j k : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ r τ : ℝ, 0 < r ∧ 0 < τ ∧ ∀ {n : ℕ} {h ρ V : ℝ} {o : Bool} {Y : Tuple d n → Config d (2*n)}
      {A : Set (Tuple d n)} {G : Set (Param d)} {p : ℝ≥0∞}, 0 < h → MeasurableSet G →
      CanInsert (params δ j) h ρ V G n p → MeasurableSet A →
      (∀ᵐ q ∂(Measure.pi (fun _ : Fin n => params δ j))[|{ω | admitR h ρ V G ω}], q ∈ A) →
      SectionEst h r τ o Y A →
      ∀ (g : Fin k → Fin n) (_hg : Function.Injective g)
        {B : Set (Config d k)}, MeasurableSet B →
      p ^ k * ∑ a : Fin k → Fin 2,
        (((Measure.pi (fun _ : Fin n => params δ j))[|{ω | admitR h ρ V G ω}]).map
          (turnPhase o ∘ Y) |>.map (sel (secIdx g a))) B ≤
      sectionCost δ j k ε m * 2^k * prodLaw (failF δ s) k B := by
  obtain ⟨r,τ,hr,hτ,hsec⟩ := selected_integral hd hδ hm j k hε
  refine ⟨r,τ,hr,hτ,?_⟩
  intro n h ρ V o Y A G p hh hG hp hA ha H g hg B hB
  have := params_prob hd hδ j
  rw [← agg_kernel hd hδ o _ (sectionCost_finite _ _ _ _ _) hB,Finset.mul_sum]
  refine Finset.sum_le_sum fun a _ => ?_
  rw [Measure.map_map (measurable_pick _) ((turn_meas o).comp H.hm),
    Measure.map_apply ((measurable_pick _).comp ((turn_meas o).comp H.hm)) hB]


  have he : (sel (secIdx g a) ∘ turnPhase o ∘ Y) ⁻¹' B =
      (fun q l => Y q (secIdx g a l)) ⁻¹' (turnPhase o ⁻¹' B) := by
    cases o <;> rfl
  rw [he]
  let T := (fun q l => Y q (secIdx g a l)) ⁻¹' (turnPhase o ⁻¹' B)
  let μ := (Measure.pi (fun _ : Fin n => params δ j))[|{ω | admitR h ρ V G ω}]
  have hu : μ Aᶜ = 0 := ha
  have ht : μ T = μ (A ∩ T) := by rw [inter_comm,measure_inter_conull hu]
  rw [ht]
  have hdel := delete hG hp (fun i => ∃ l, g l = i) (A ∩ T)
  rw [Measure.smul_apply, smul_eq_mul,← Fintype.card_congr (selEquiv g hg),Fintype.card_fin] at hdel
  exact hdel.trans (hsec hh hG hA H g hg a hB)

end KineticRiesz.Pro.Round
