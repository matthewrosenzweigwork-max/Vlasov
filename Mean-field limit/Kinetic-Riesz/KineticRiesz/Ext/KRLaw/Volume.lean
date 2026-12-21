module
public import KineticRiesz.Ext.KRLaw.Shear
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


theorem piece_vol {m : ℝ≥0} (hm : 1 < m) (k d : ℕ) :
    ∃ τ : ℝ, 0 < τ ∧ ∀ {n : ℕ} {h ε : ℝ} {o : Bool} {Y : Tuple d n → Config d (2*n)}
      {A : Set (Tuple d n)}, 0 < h → SectionEst h ε τ o Y A →
      ∀ (g : Fin k → Fin n) (hg : Function.Injective g) (a : Fin k → Fin 2)
        (r : RestAt d g) (t : Fin k → Inside d)
        {S : Set (Config d k)}, MeasurableSet S → (∀ z ∈ S, plug g hg r t z ∈ A) →
      (volume.restrict S).map (secPiece Y g hg a r t) ≤ (m : ℝ≥0∞) • volume := by
  obtain ⟨τ,hτ,hmap⟩ := map_restrict_unscaled_le (k := k) (d := d) hm
  refine ⟨τ/2,by positivity,?_⟩
  intro n h ε o Y A hh H g hg a r t S hS hA
  rcases S.eq_empty_or_nonempty with he | ⟨z,hz⟩
  · rw [he,Measure.restrict_empty,Measure.map_zero]
    exact Measure.zero_le _
  have hc : ∀ i, |coef o (t i)| ≤ 1 := by
    intro i
    refine coef_le o _ ?_
    simpa only [plug_g] using H.hshift _ (hA z hz) (g i)
  let D := scaleC (d := d) (k := k) (2*h) (by positivity)
  let f := secPiece Y g hg a r t
  let F := fun y => D.symm (f (D y))
  have eq : ∀ z ∈ D ⁻¹' S, F z = 0 + shearK (fun i => coef o (t i)) z +
      deform Y g hg a r t hh o z := by
    intro w hw
    change F w = 0 + _ + (F w - _)
    abel
  have h := (hmap (2*h) (by positivity) _ hc 0 (D ⁻¹' S) F _ τ le_rfl
    (D.continuous.measurable hS) (deform_lip hh H g hg a r t hA) eq).2
  have he : D '' (D ⁻¹' S) = S := Set.image_preimage_eq _ D.surjective
  change (volume.restrict (D '' (D ⁻¹' S))).map (fun y => D (F (D.symm y))) ≤ _ at h
  rw [he,show (fun y => D (F (D.symm y))) = f by funext y; simp [F]] at h
  exact h

end KineticRiesz.Pro.Round
