module

public import KineticRiesz.LaneH.Observed
public import KineticRiesz.Impl.LaneH.GibbsUltra.MeanKinetic

set_option autoImplicit false
@[expose] public section
namespace KineticRiesz.Impl.LaneH.GibbsUltra

open MeasureTheory Set KineticRiesz KineticRiesz.LaneH
open scoped ENNReal

theorem fillLaw_map_factor {α β γ : Type*}
    [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ]
    {P Q : Measure α} {T : α → β} {F : β → γ}
    [SigmaFinite (P.map T)] [SigmaFinite (Q.map T)]
    (hT : Measurable T) (hF : Measurable F) (ha : Q.map T ≪ P.map T) :
    (fillLaw P T Q).map (F ∘ T) = Q.map (F ∘ T) := by
  rw [← Measure.map_map hF hT, ← Measure.map_map hF hT, map_fillLaw hT ha]

theorem lastCoord_roundX {d : ℕ} (I : Finset (Fin d)) (u : ℝ) (z : Phase d) :
    lastCoord (roundX I u z).1 = lastCoord z.1 := by
  unfold lastCoord
  apply Finset.sum_congr rfl
  intro j _
  by_cases hj : j.val = d - 1
  · have hnot : ¬ roundedIndex I z.2 j := fun h => h.1 hj
    simp [roundX,hnot,hj]
  · simp only [ite_eq_right hj]

theorem lastCoord_roundV {d : ℕ} (I : Finset (Fin d)) (u : ℝ) (z : Phase d) :
    lastCoord (roundV I u z).1 = lastCoord z.1 := rfl

/-- For each exact rounding, all axial positions have the original joint law
after filling, not just the same individual marginals. In particular the axial
partner separation used by the raw paired construction survives filling. -/
theorem map_axial_eq_fill {d N : ℕ} {P Q : Measure (Config d N)}
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {D : Phase d → Phase d} (hD : Measurable D)
    (hax : ∀ z, lastCoord (D z).1 = lastCoord z.1)
    (ha : Q.map (fun Z i => D (Z i)) ≪ P.map (fun Z i => D (Z i))) :
    (fillLaw P (fun Z i => D (Z i)) Q).map (fun Z i => lastCoord (Z i).1) =
      Q.map (fun Z i => lastCoord (Z i).1) := by
  let T : Config d N → Config d N := fun Z i => D (Z i)
  let A : Config d N → (Fin N → ℝ) := fun Z i => lastCoord (Z i).1
  have hmT : Measurable T := Measurable.of_eval fun i => hD.comp (measurable_pi_apply i)
  have hmA : Measurable A := Measurable.of_eval fun i => measurable_lastCoord.comp (measurable_pi_apply i).fst
  have hf : A ∘ T = A := by
    funext Z i
    exact hax (Z i)
  change (fillLaw P T Q).map A = Q.map A
  simpa only [hf] using fillLaw_map_factor hmT hmA ha

/-- In the velocity-only observation, the entire position array, hence its
singular interaction, has the original law after filling. -/
theorem map_positions_eq_fill_roundV {d N : ℕ} {P Q : Measure (Config d N)}
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (I : Finset (Fin d)) (u : ℝ)
    (ha : Q.map (fun Z i => roundV I u (Z i)) ≪ P.map (fun Z i => roundV I u (Z i))) :
    (fillLaw P (fun Z i => roundV I u (Z i)) Q).map (fun Z i => (Z i).1) =
      Q.map (fun Z i => (Z i).1) := by
  let T : Config d N → Config d N := fun Z i => roundV I u (Z i)
  let A : Config d N → (Fin N → Pos d) := fun Z i => (Z i).1
  have hmT : Measurable T := Measurable.of_eval fun i => (measurable_roundV I u).comp (measurable_pi_apply i)
  have hmA : Measurable A := Measurable.of_eval fun i => (measurable_pi_apply i).fst
  have hf : A ∘ T = A := rfl
  change (fillLaw P T Q).map A = Q.map A
  simpa only [hf] using fillLaw_map_factor hmT hmA ha

end KineticRiesz.Impl.LaneH.GibbsUltra
