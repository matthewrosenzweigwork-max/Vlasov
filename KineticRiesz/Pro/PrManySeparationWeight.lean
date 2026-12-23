module
public import KineticRiesz.Pro.PrManyEnergyTransfer
public import Mathlib.MeasureTheory.Measure.Continuity

set_option autoImplicit false
@[expose] public section
noncomputable section
namespace KineticRiesz.Pro.PrMany
open MeasureTheory Set Filter Topology Metric
open scoped ENNReal NNReal

variable {d N : ℕ}

def sepBad (r : ℝ) : Set (Config d N) :=
  {Z | ∃ p ∈ unorderedPairs N, gapSquare Z p < 2*r}

theorem gapSquare_continuous (p : Fin N × Fin N) : Continuous (fun Z : Config d N => gapSquare Z p) := by
  simp only [gapSquare_eq]
  have h₁ : Continuous (fun Z : Config d N => (Z p.1).1) :=
    continuous_fst.comp (continuous_apply p.1)
  have h₂ : Continuous (fun Z : Config d N => (Z p.2).1) :=
    continuous_fst.comp (continuous_apply p.2)
  exact ((h₁.sub h₂).norm).pow 2

theorem sepBad_measurable (r : ℝ) : MeasurableSet (sepBad (d := d) (N := N) r) := by
  refine (show sepBad (d := d) (N := N) r = ⋃ p ∈ (unorderedPairs N : Set (Fin N × Fin N)),
    {Z | gapSquare Z p < 2*r} by ext Z; simp [sepBad]).symm ▸ ?_
  exact MeasurableSet.biUnion (Finset.countable_toSet _) fun p _ =>
    measurableSet_lt (gapSquare_continuous p).measurable measurable_const

/-- There is no need to artificially shrink an otherwise smooth configuration law
by a uniform lower gap assumption. At a fixed size select the smooth separator
radius under the product baseline, at any prescribed polynomially small cost. -/
theorem exists_sep_radius {P : Measure (Config d N)} [IsFiniteMeasure P]
    (hP : ∀ᵐ Z ∂P, NoCollision Z) {δ : ℝ≥0∞} (hδ : 0 < δ) :
    ∃ r : ℝ, 0 < r ∧ P (sepBad r) ≤ δ := by
  let r := fun j : ℕ => 1/((j:ℝ)+1)
  have hr (j : ℕ) : 0 < r j := by dsimp [r]; positivity
  have hrt : Tendsto r atTop (𝓝 0) := by
    have h := tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right atTop 1
      (tendsto_natCast_atTop_atTop : Tendsto (fun j : ℕ => (j:ℝ)) atTop atTop))
    simpa [r,one_div,Function.comp_def] using h
  let E := fun j : ℕ => sepBad (d := d) (N := N) (r j)
  have he : Antitone E := by
    intro i j hij Z hz
    obtain ⟨p,hp,hg⟩ := hz
    have hijr : (i : ℝ) ≤ (j : ℝ) := Nat.cast_le.mpr hij
    have hir : (i : ℝ) + 1 ≤ (j : ℝ) + 1 := by linarith only [hijr]
    have hrji : r j ≤ r i := by
      simp only [r,one_div]
      exact inv_anti₀ (by positivity : 0 < (i : ℝ) + 1) hir
    exact ⟨p,hp,hg.trans_le (mul_le_mul_of_nonneg_left hrji (by norm_num))⟩
  have hz : P (⋂ j, E j) = 0 := by
    have hae : ∀ᵐ Z ∂P, Z ∉ ⋂ j, E j := by
      filter_upwards [hP] with Z hZ
      by_contra! hbad
      let I := unorderedPairs N
      by_cases hI : I.Nonempty
      · obtain ⟨p,hp,hmin⟩ := Finset.exists_min_image I (gapSquare Z) hI
        have hp' : p ∈ Finset.univ.filter (fun a : Fin N × Fin N => a.1 < a.2) := by
          simpa only [I,unorderedPairs_eq] using hp
        have hlt : p.1 < p.2 := (Finset.mem_filter.mp hp').2
        have hpos : 0 < gapSquare Z p := by
          simp only [gapSquare_eq]
          exact sq_pos_of_pos (norm_pos_iff.2 (sub_ne_zero.mpr (hZ p.1 p.2 hlt.ne)))
        obtain ⟨j,hj⟩ := (hrt.eventually_lt_const (half_pos hpos)).exists
        obtain ⟨a,ha,ha'⟩ := mem_iInter.mp hbad j
        exact (not_lt_of_ge (hmin a ha)) (ha'.trans (by linarith))
      · obtain ⟨p,hp,-⟩ := mem_iInter.mp hbad 0
        exact hI ⟨p,hp⟩
    have hset : {Z : Config d N | Z ∈ ⋂ j, E j} = ⋂ j, E j := Set.ext fun _ => Iff.rfl
    simpa only [not_not,hset] using ae_iff.mp hae
  have ht := tendsto_measure_iInter_atTop (μ := P) (s := E)
    (fun j => (sepBad_measurable (d := d) (N := N) (r j)).nullMeasurableSet)
    he ⟨0,measure_ne_top _ _⟩
  rw [hz] at ht
  obtain ⟨j,hj⟩ := (ht.eventually_lt_const hδ).exists
  exact ⟨r j,hr j,hj.le⟩

end KineticRiesz.Pro.PrMany
