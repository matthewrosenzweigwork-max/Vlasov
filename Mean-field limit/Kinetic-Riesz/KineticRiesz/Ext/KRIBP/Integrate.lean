module
public import KineticRiesz.Ext.KRIBP.Moving
set_option autoImplicit false
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Metric Topology
open scoped Interval NNReal
namespace KineticRiesz.Pro.Fluct

theorem compensated_ftc {t : ℝ} (ht : 0 ≤ t) (G B S : ℝ → ℝ)
    (hi : IntervalIntegrable S volume 0 t)
    (hd : ∀ a ∈ Icc (0:ℝ) t,
      HasDerivWithinAt (fun b => G b + ∫ u in (0:ℝ)..b, S u) (B a) (Icc 0 t) a)
    {M : ℝ} (hb : ∀ a ∈ Icc (0:ℝ) t, ‖B a‖ ≤ M) :
    IntervalIntegrable (fun a => B a - S a) volume 0 t ∧
      G t - G 0 = ∫ a in (0:ℝ)..t, B a - S a := by
  let H (a : ℝ) := G a + ∫ u in (0:ℝ)..a, S u
  have hc : ContinuousOn H (Icc 0 t) := fun a ha => (hd a ha).continuousWithinAt
  have hd' (a : ℝ) (ha : a ∈ Ioo 0 t) : HasDerivAt H (B a) a :=
    (hd a (Ioo_subset_Icc_self ha)).hasDerivAt (Icc_mem_nhds ha.1 ha.2)
  have hint : IntervalIntegrable B volume 0 t := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ht]
    have hm : AEStronglyMeasurable B (volume.restrict (Ioc 0 t)) := by
      refine (measurable_deriv H).aestronglyMeasurable.congr ?_
      have hn : ∀ᵐ a : ℝ ∂volume, a ≠ t := by rw [ae_iff]; simp
      filter_upwards [ae_restrict_mem measurableSet_Ioc, ae_restrict_of_ae hn] with a ha hn
      exact (hd' a ⟨ha.1,lt_of_le_of_ne ha.2 hn⟩).deriv
    refine (integrableOn_const (C := M) (measure_Ioc_lt_top.ne)).mono' hm ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with a ha
    exact hb a (Ioc_subset_Icc_self ha)
  refine ⟨hint.sub hi, ?_⟩
  have h := intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le ht hc
    (fun a ha => (hd' a ha).hasDerivWithinAt) hint
  rw [intervalIntegral.integral_sub hint hi,h]
  simp only [H, intervalIntegral.integral_same]
  ring

#print axioms compensated_ftc
end KineticRiesz.Pro.Fluct
