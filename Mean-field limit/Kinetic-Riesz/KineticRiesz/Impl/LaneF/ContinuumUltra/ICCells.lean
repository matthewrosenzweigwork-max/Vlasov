module

public import KineticRiesz.Impl.LaneF.ContinuumUltra.ICLabelPush
public import KineticRiesz.Impl.LaneI.X7gGP6
public import Mathlib.MeasureTheory.Function.Floor
public import Mathlib.MeasureTheory.Integral.MeanInequalities

set_option autoImplicit false
public section
noncomputable section

namespace KineticRiesz.Impl.LaneF.ContinuumUltra

open MeasureTheory Set Metric KineticRiesz
open KineticRiesz.Impl.IntFlow
open scoped ENNReal NNReal

variable {d : ℕ}

@[expose] def floorIdx (z : Phase d) : Fin d → ℤ := fun i => ⌊z.2.ofLp i⌋

theorem measurable_floorIdx : Measurable (floorIdx (d := d)) := by
  refine measurable_pi_iff.mpr fun i => Int.measurable_floor.comp ?_
  have hc : Continuous (fun w : Pos d => w.ofLp i) := PiLp.continuous_apply 2 (fun _ : Fin d => ℝ) i
  exact (hc.comp (continuous_snd : Continuous (fun z : Phase d => z.2))).measurable

@[expose] def floorCell (A : Set (Phase d)) (ν : Fin d → ℤ) : Set (Phase d) :=
  {z ∈ A | floorIdx z = ν}

theorem measurableSet_floorCell {A : Set (Phase d)} (hA : MeasurableSet A) (ν : Fin d → ℤ) :
    MeasurableSet (floorCell A ν) := hA.inter (measurable_floorIdx (measurableSet_singleton ν))

theorem mem_slab_floor (z : Phase d) : z ∈ velocitySlab (floorIdx z) := by
  intro i
  have h1 := Int.floor_le (z.2.ofLp i)
  have h2 := Int.lt_floor_add_one (z.2.ofLp i)
  rw [abs_le]
  change -(1 : ℝ) ≤ z.2.ofLp i - (⌊z.2.ofLp i⌋ : ℤ) ∧
    z.2.ofLp i - (⌊z.2.ofLp i⌋ : ℤ) ≤ 1
  constructor <;> linarith

theorem norm_sub_floorCenter_le (z : Phase d) :
    ‖z.2 - WithLp.toLp 2 (fun i => (floorIdx z i : ℝ))‖ ≤ Real.sqrt d := by
  rw [EuclideanSpace.norm_eq]
  apply Real.sqrt_le_sqrt
  calc
    _ ≤ ∑ _i : Fin d, (1 : ℝ) ^ 2 := Finset.sum_le_sum fun i _ => by
      have hi := (mem_slab_floor z) i
      have h : ‖(z.2 - WithLp.toLp 2 (fun i => (floorIdx z i : ℝ))) i‖ ≤ 1 := by
        simpa [Real.norm_eq_abs] using hi
      exact pow_le_pow_left₀ (norm_nonneg _) h 2
    _ = d := by simp

theorem floorIdx_finite_on_nonzero {f₀ : Phase d → ℝ} (hcs : HasCompactSupport f₀) :
    ∃ F : Finset (Fin d → ℤ), ∀ z, f₀ z ≠ 0 → floorIdx z ∈ F := by
  obtain ⟨R, hR⟩ := hcs.isCompact.isBounded.exists_norm_le
  set m : ℕ := ⌈R⌉₊ + 2
  have hmR : R + 1 < (m : ℝ) := by
    have := Nat.le_ceil R
    push_cast [m]
    linarith
  classical
  refine ⟨Fintype.piFinset (fun _ => Finset.Icc (-(m : ℤ)) (m : ℤ)), fun z hz => ?_⟩
  rw [Fintype.mem_piFinset]
  intro i
  rw [Finset.mem_Icc]
  have hzR := hR z (subset_tsupport _ hz)
  have hzi : |z.2.ofLp i| ≤ R := (abs_coord_le _ i).trans ((norm_snd_le _).trans hzR)
  have hzi' := abs_le.1 hzi
  have hfl := abs_le.1 ((mem_slab_floor z) i)
  constructor
  · exact_mod_cast (show -((m : ℕ) : ℝ) ≤ (floorIdx z i : ℝ) by linarith)
  · exact_mod_cast (show (floorIdx z i : ℝ) ≤ (m : ℝ) by linarith)

/-- Disjoint partition: there is exactly one floor cell for each nonzero retained density. -/
theorem indicator_floor_sum {A : Set (Phase d)} {f₀ : Phase d → ℝ}
    {F : Finset (Fin d → ℤ)} (hF : ∀ z, f₀ z ≠ 0 → floorIdx z ∈ F) (z : Phase d) :
    ENNReal.ofReal (A.indicator f₀ z) = ∑ ν ∈ F, ENNReal.ofReal ((floorCell A ν).indicator f₀ z) := by
  classical
  by_cases hz : z ∈ A
  · rw [indicator_of_mem hz]
    by_cases h0 : f₀ z = 0
    · rw [h0, ENNReal.ofReal_zero]
      symm
      refine Finset.sum_eq_zero fun ν hν => ?_
      by_cases hv : z ∈ floorCell A ν <;> simp [hv, h0]
    · rw [Finset.sum_eq_single (floorIdx z)]
      · rw [indicator_of_mem (show z ∈ floorCell A (floorIdx z) from ⟨hz, rfl⟩)]
      · intro ν hν hne
        rw [indicator_of_notMem (show z ∉ floorCell A ν from fun h => hne h.2.symm), ENNReal.ofReal_zero]
      · exact fun h => False.elim (h (hF z h0))
  · rw [indicator_of_notMem hz, ENNReal.ofReal_zero]
    symm
    exact Finset.sum_eq_zero fun ν _ => by
      rw [indicator_of_notMem (show z ∉ floorCell A ν from fun h => hz h.1), ENNReal.ofReal_zero]

/-- Nonnegative moment Minkowski applied to the finite collection of actual velocity cells. -/
theorem finite_moment_minkowski {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    {F : Finset ι} {h : ι → α → ℝ≥0∞} (hm : ∀ i, Measurable (h i))
    {p : ℝ} (hp : 1 ≤ p) :
    (∫⁻ x, (∑ i ∈ F, h i x) ^ p ∂μ) ^ (1 / p) ≤
      ∑ i ∈ F, (∫⁻ x, (h i x) ^ p ∂μ) ^ (1 / p) := by
  classical
  have hp0 : 0 < p := lt_of_lt_of_le zero_lt_one hp
  induction F using Finset.induction_on with
  | empty => simp only [Finset.sum_empty, ENNReal.zero_rpow_of_pos hp0, lintegral_zero,
    ENNReal.zero_rpow_of_pos (one_div_pos.mpr hp0), le_refl]
  | insert i F hi ih =>
    simp only [Finset.sum_insert hi]
    exact (ENNReal.lintegral_Lp_add_le (hm i).aemeasurable
      (Finset.measurable_sum _ fun j _ => hm j).aemeasurable hp).trans (add_le_add_right ih _)

/-- After cellwise (L^p) estimates, the slab supremum and the cost sum carry exactly the
two complementary powers from the manuscript. -/
theorem finite_cell_holder {ι : Type*} (F : Finset ι) {B J : ι → ℝ≥0∞}
    {θ : ℝ} (hθ : 0 ≤ θ) (hθ' : θ ≤ 1) :
    ∑ i ∈ F, B i ^ θ * J i ^ (1 - θ) ≤
      (∑ i ∈ F, B i) ^ θ * (∑ i ∈ F, J i) ^ (1 - θ) := by
  classical
  let : MeasurableSpace ι := ⊤
  let μ' : Measure ι := ∑ i ∈ F, Measure.dirac i
  have hm (g : ι → ℝ≥0∞) : Measurable g := measurable_from_top
  have hval (g : ι → ℝ≥0∞) : ∫⁻ i, g i ∂μ' = ∑ i ∈ F, g i := by
    simp only [μ', lintegral_finsetSum_measure, lintegral_dirac' _ (hm _)]
  have hh := ENNReal.lintegral_mul_norm_pow_le (μ := μ') (hm B).aemeasurable (hm J).aemeasurable
    hθ (sub_nonneg.2 hθ') (show θ + (1 - θ) = 1 by ring)
  simpa only [hval] using hh

end KineticRiesz.Impl.LaneF.ContinuumUltra
