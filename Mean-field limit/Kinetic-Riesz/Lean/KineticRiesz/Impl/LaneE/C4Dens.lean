module

public import KineticRiesz.Frozen.Shared.Phase
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# th:main approximation chain, C4.1 node H1.d.2: uniform spatial density bound (source l.5327-5329, "uniform phase bound")

A phase density `h ≤ M` vanishing outside the phase ball of radius `R` has spatial marginal at most
`M · |B_R| · dx` (`B_R` the velocity ball). In eq:unif this bounds the spatial densities of `U_t ≤ sup F₀` and of
`F^B_t = m⁻¹ B_t U_t ≤ m⁻¹ sup F₀` uniformly in the cut `B`, up to the support-exit time, as required by the field bounds
X5d.norm_rieszField_sub_le_mass and C4Lin.norm_rieszField_sub_le_dom.
-/

set_option autoImplicit false

@[expose] public section

namespace KineticRiesz.Impl.LaneE.C4

open MeasureTheory Set Metric
open scoped ENNReal NNReal

variable {d : ℕ}

theorem map_fst_le_of_bdd {h : Phase d → ℝ} {M : ℝ≥0} (hM : ∀ z, h z ≤ M)
    {R : ℝ} (hR : ∀ z, h z ≠ 0 → ‖z‖ ≤ R) :
    (volume.withDensity fun z => ENNReal.ofReal (h z)).map Prod.fst ≤
      ((M * (volume (closedBall (0 : Pos d) R)).toNNReal : ℝ≥0) : ℝ≥0∞) • volume := by
  set K : Set (Pos d) := closedBall (0 : Pos d) R with hK
  have hKm : MeasurableSet (univ ×ˢ K : Set (Phase d)) :=
    MeasurableSet.univ.prod measurableSet_closedBall
  have hpt : ∀ z, ENNReal.ofReal (h z) ≤ (univ ×ˢ K).indicator (fun _ => (M : ℝ≥0∞)) z := fun z => by
    by_cases hz : z ∈ (univ ×ˢ K : Set (Phase d))
    · rw [indicator_of_mem hz, ← ENNReal.ofReal_coe_nnreal]
      exact ENNReal.ofReal_le_ofReal (hM z)
    · have h0z : h z = 0 := by
        by_contra hne
        apply hz
        refine ⟨mem_univ _, ?_⟩
        rw [hK, mem_closedBall, dist_zero_right]
        exact (norm_snd_le z).trans (hR z hne)
      simp [h0z]
  have hle : (volume.withDensity fun z => ENNReal.ofReal (h z)) ≤
      (M : ℝ≥0∞) • (volume : Measure (Phase d)).restrict (univ ×ˢ K) := by
    calc (volume.withDensity fun z => ENNReal.ofReal (h z))
        ≤ volume.withDensity ((univ ×ˢ K).indicator (fun _ => (M : ℝ≥0∞))) :=
          withDensity_mono (Filter.Eventually.of_forall hpt)
      _ = (M : ℝ≥0∞) • (volume : Measure (Phase d)).restrict (univ ×ˢ K) := by
          rw [withDensity_indicator hKm, withDensity_const]
  have hprod : (volume : Measure (Phase d)).restrict (univ ×ˢ K) =
      ((volume : Measure (Pos d)).restrict univ).prod ((volume : Measure (Pos d)).restrict K) := by
    rw [show (volume : Measure (Phase d)) = (volume : Measure (Pos d)).prod volume from rfl,
      Measure.prod_restrict]
  have hmap : ((volume : Measure (Phase d)).restrict (univ ×ˢ K)).map Prod.fst =
      volume K • (volume : Measure (Pos d)) := by
    rw [hprod, Measure.restrict_univ, Measure.map_fst_prod, Measure.restrict_apply_univ]
  have hfin : volume K ≠ ∞ := (measure_closedBall_lt_top).ne
  calc (volume.withDensity fun z => ENNReal.ofReal (h z)).map Prod.fst
      ≤ ((M : ℝ≥0∞) • (volume : Measure (Phase d)).restrict (univ ×ˢ K)).map Prod.fst :=
        Measure.map_mono hle measurable_fst
    _ = (M : ℝ≥0∞) • (volume K • (volume : Measure (Pos d))) := by
        rw [Measure.map_smul, hmap]
        exact measurable_fst.aemeasurable
    _ = ((M * (volume K).toNNReal : ℝ≥0) : ℝ≥0∞) • volume := by
        rw [smul_smul, ENNReal.coe_mul, ENNReal.coe_toNNReal hfin]

end KineticRiesz.Impl.LaneE.C4
