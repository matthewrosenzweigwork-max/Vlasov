module
public import KineticRiesz.Ext.KRLaw.Grid
set_option autoImplicit false
public section
noncomputable section
namespace KineticRiesz.Pro.Round

open MeasureTheory ProbabilityTheory Set Filter Topology
open KineticRiesz.LaneG KineticRiesz.Impl.LaneG.Failure
open scoped ENNReal

variable {d n : ℕ}


@[expose] def gridEvent (d : ℕ) (h Dx Dv rX rV R : ℝ) (i : Fin 2) (o : Bool) :
    Set (Param d) :=
  (fun q => turned o (broken h q i (side o * h))) ⁻¹' badGrid d Dx rX R ∪
  (fun q => turned o (velocity q i o)) ⁻¹' badGrid d Dv rV R

@[expose] def safeGrid (d : ℕ) (h Dx Dv rX rV R : ℝ) : Set (Param d) :=
  (⋃ i, ⋃ o, gridEvent d h Dx Dv rX rV R i o)ᶜ

@[expose] def good (δ : FailData d) (j : ℕ) (h Dx Dv rX rV R : ℝ) : Set (Param d) :=
  core δ j ∩ safeGrid d h Dx Dv rX rV R

theorem turn_vol (o : Bool) :
    MeasurePreserving (turned (d := d) o) volume volume := by
  cases o
  · exact MeasurePreserving.id _
  exact (srcS d).measurePreserving

theorem good_meas (hd : 2 ≤ d) {s : ℝ} {δ : FailData d} (hδ : IsFailData d s δ)
    (j : ℕ) (h Dx Dv rX rV R : ℝ) :
    MeasurableSet (good δ j h Dx Dv rX rV R) := by
  refine (core_meas hd hδ _).inter (MeasurableSet.compl (MeasurableSet.iUnion fun i =>
    MeasurableSet.iUnion fun o => ?_))
  exact ((badGrid_meas _ _ _ _).preimage ((turn_vol _).measurable.comp
    (broken_meas _ _ _))).union ((badGrid_meas _ _ _ _).preimage
    ((turn_vol _).measurable.comp (velocity_meas _ _)))

theorem good_far {δ : FailData d} {j : ℕ} {h Dx Dv rX rV R : ℝ} {q : Param d}
    (hq : q ∈ good δ j h Dx Dv rX rV R) (i : Fin 2) (o : Bool)
    (hx : ‖broken h q i (side o * h)‖ ≤ R) (hv : ‖velocity q i o‖ ≤ R) (k : Fin d) (l : ℤ) :
    rX ≤ |(turned o (broken h q i (side o * h))) k - l * Dx| ∧
      rV ≤ |(turned o (velocity q i o)) k - l * Dv| := by
  have hn : q ∉ gridEvent d h Dx Dv rX rV R i o := fun hz =>
    hq.2 (mem_iUnion.mpr ⟨i,mem_iUnion.mpr ⟨o,hz⟩⟩)
  exact ⟨grid_far (x := turned o (broken h q i (side o * h))) (by cases o <;>
    simpa [turned] using hx) (fun z => hn (Or.inl z)) k l,
    grid_far (x := turned o (velocity q i o)) (by cases o <;>
    simpa [turned] using hv) (fun z => hn (Or.inr z)) k l⟩


theorem turned_event_le {μ : Measure (Param d)} {F : Param d → Pos d}
    {M : ℝ} (hf : Measurable F) (hl : μ.map F ≤ ENNReal.ofReal M • volume)
    (o : Bool) {S : Set (Pos d)} (hS : MeasurableSet S) :
    μ ((fun q => turned o (F q)) ⁻¹' S) ≤ ENNReal.ofReal M * volume S := by
  rw [show (fun q => turned o (F q)) ⁻¹' S = F ⁻¹' (turned o ⁻¹' S) by rfl,
    ← Measure.map_apply hf (hS.preimage (turn_vol o).measurable)]
  refine (hl _).trans ?_
  rw [Measure.smul_apply,smul_eq_mul,(turn_vol o).measure_preimage hS.nullMeasurableSet]

theorem good_cost {δ : FailData d} {j : ℕ} {h Dx Dv rX rV R M : ℝ}
    (hx : ∀ i t, (params δ j).map (fun q => broken h q i t) ≤ ENNReal.ofReal M • volume)
    (hv : ∀ i o, (params δ j).map (fun q => velocity q i o) ≤ ENNReal.ofReal M • volume) :
    params δ j (core δ j) ≤ params δ j (good δ j h Dx Dv rX rV R) +
      2 * (2 * (ENNReal.ofReal M * volume (badGrid d Dx rX R) +
        ENNReal.ofReal M * volume (badGrid d Dv rV R))) := by
  let E := gridEvent d h Dx Dv rX rV R
  have ht : core δ j ⊆ good δ j h Dx Dv rX rV R ∪ (⋃ i, ⋃ o, E i o) := by
    intro q hq
    by_cases hh : q ∈ ⋃ i, ⋃ o, E i o
    · exact Or.inr hh
    exact Or.inl ⟨hq,hh⟩
  have he (i : Fin 2) (o : Bool) :
      params δ j (E i o) ≤ ENNReal.ofReal M * volume (badGrid d Dx rX R) +
        ENNReal.ofReal M * volume (badGrid d Dv rV R) :=
    (measure_union_le _ _).trans (add_le_add
      (turned_event_le (broken_meas _ _ _) (hx i _) o (badGrid_meas _ _ _ _))
      (turned_event_le (velocity_meas _ _) (hv i o) o (badGrid_meas _ _ _ _)))
  refine (measure_mono ht).trans ((measure_union_le _ _).trans (add_le_add le_rfl ?_))
  refine (measure_iUnion_fintype_le _ _).trans
    ((Finset.sum_le_sum fun i _ => (measure_iUnion_fintype_le _ _).trans
      (Finset.sum_le_sum fun o _ => he i o)).trans ?_)
  simp [nsmul_eq_mul,mul_add]

end KineticRiesz.Pro.Round
