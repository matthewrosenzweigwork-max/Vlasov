module
public import KineticRiesz.Ext.KRLaw.Core
public import KineticRiesz.LaneG.RoundGrid
set_option autoImplicit false
public section
noncomputable section
namespace KineticRiesz.Pro.Round

open MeasureTheory ProbabilityTheory Set Filter Topology
open KineticRiesz.LaneG KineticRiesz.Impl.LaneG.Failure
open scoped ENNReal

variable {d n : ℕ}

open KineticRiesz.Impl.LaneG.Round

@[expose] def strip (D r R : ℝ) : Set ℝ :=
  {x : ℝ | ∃ n : ℤ, |x - n * D| < r} ∩ Icc (-R) R

@[expose] def slab (D r R : ℝ) (k : Fin d) : Set (Pos d) :=
  (fun x : Pos d => x.ofLp) ⁻¹'
    univ.pi (fun i => if i = k then strip D r R else Icc (-R) R)

@[expose] def badGrid (d : ℕ) (D r R : ℝ) : Set (Pos d) :=
  ⋃ k : Fin d, slab D r R k

theorem slab_meas (D r R : ℝ) (k : Fin d) : MeasurableSet (slab D r R k) := by
  have hm : MeasurableSet (strip D r R) := by
    simp only [strip,Set.ofPred_exists]
    exact (MeasurableSet.iUnion fun n => measurableSet_lt (by fun_prop) measurable_const).inter
      measurableSet_Icc
  exact (MeasurableSet.pi (Set.to_countable _) (fun i _ => by split <;> first | exact hm | exact measurableSet_Icc)).preimage (PiLp.volume_preserving_ofLp (Fin d)).measurable

theorem badGrid_meas (d : ℕ) (D r R : ℝ) : MeasurableSet (badGrid d D r R) :=
  MeasurableSet.iUnion (slab_meas _ _ _)

theorem grid_far {D r R : ℝ} {x : Pos d} (hn : ‖x‖ ≤ R) (hq : x ∉ badGrid d D r R)
    (k : Fin d) (l : ℤ) : r ≤ |x k - l * D| := by
  refine le_of_not_gt fun h => hq (mem_iUnion.mpr ⟨k,?_⟩)
  intro i hi
  have ha : x i ∈ Icc (-R) R := abs_le.mp ((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le x i : |x i| ≤ ‖x‖).trans hn)
  dsimp only
  split
  · subst i; exact ⟨⟨l,h⟩,ha⟩
  exact ha

variable {D r R M : ℝ}

theorem slab_vol (hD : 0 < D) (hr : 0 ≤ r) (hR : 0 ≤ R) (k : Fin d) :
    volume (slab D r R k) ≤
      ENNReal.ofReal ((2 * (R + r) / D + 1) * (2 * r)) * ENNReal.ofReal (2*R)^(d-1) := by
  let T : Fin d → Set ℝ := fun i => if i = k then strip D r R else Icc (-R) R
  have hm : MeasurableSet (univ.pi T) := by
    apply MeasurableSet.pi (Set.to_countable _)
    intro i hi
    dsimp only [T]
    split
    · simp only [strip,Set.ofPred_exists]
      exact (MeasurableSet.iUnion fun n => measurableSet_lt (by fun_prop) measurable_const).inter
        measurableSet_Icc
    exact measurableSet_Icc
  change volume ((fun x : Pos d => x.ofLp) ⁻¹' univ.pi T) ≤ _
  rw [(PiLp.volume_preserving_ofLp (Fin d)).measure_preimage hm.nullMeasurableSet]
  change (Measure.pi (fun _ : Fin d => (volume : Measure ℝ))) (univ.pi T) ≤ _
  rw [Measure.pi_pi,← Finset.mul_prod_erase _ _ (Finset.mem_univ k)]
  refine mul_le_mul' (by simpa [T,strip] using volume_near_grid_le hD hr hR) (le_of_eq ?_)
  have h : ∀ i ∈ Finset.univ.erase k, volume (T i) = ENNReal.ofReal (2*R) := by
    intro i hi
    simp [T,(Finset.mem_erase.mp hi).1,Real.volume_Icc,two_mul]
  rw [Finset.prod_congr rfl h,Finset.prod_const,Finset.card_erase_of_mem (Finset.mem_univ _),
    Finset.card_univ,Fintype.card_fin]

theorem grid_vol (hD : 0 < D) (hr : 0 ≤ r) (hR : 0 ≤ R) :
    volume (badGrid d D r R) ≤
      d * (ENNReal.ofReal ((2 * (R + r) / D + 1) * (2 * r)) * ENNReal.ofReal (2*R)^(d-1)) := by
  refine (measure_iUnion_fintype_le volume (slab D r R)).trans ((Finset.sum_le_sum fun k _ =>
    slab_vol hD hr hR k).trans ?_)
  simp

end KineticRiesz.Pro.Round
