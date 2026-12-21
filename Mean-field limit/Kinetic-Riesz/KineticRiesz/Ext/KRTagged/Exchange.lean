module
public import KineticRiesz.Ext.KRTagged.FlowCenter

set_option autoImplicit false
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Metric Topology
open scoped Interval NNReal ENNReal
namespace KineticRiesz.Pro.Tagged.Material
open KineticRiesz.Pro.SF KineticRiesz.Fluct KineticRiesz.Pro.Fluct

variable {d : ℕ} {K : Pos d → Pos d} {w f₀ : Phase d → ℝ}
    {T : ℝ≥0} {f : ℝ → Phase d → ℝ} {Φ : ℝ → Phase d → Phase d}
    {Zf : Icc (0:ℝ) T → Icc (0:ℝ) T → Phase d → Phase d}
    {L : ℝ≥0} {χ : Pos d → ℝ} {r h : ℝ}


theorem exchange {μ : Measure (Phase d)} [IsProbabilityMeasure μ] {a t : ℝ} (ha : a ≤ t)
    {q : ℝ → ℝ} (hq : Continuous q) {G : ℝ → Phase d → Pos d}
    (hg : Continuous (Function.uncurry G)) {M : ℝ} (hb : ∀ u y, ‖G u y‖ ≤ M)
    {V : ℝ → Pos d} (hc : Continuous V) :
    (∫ u in a..t, q u • V u) - (∫ y, (∫ u in a..t, q u • G u y) ∂μ) =
    ∫ u in a..t, q u • (V u - ∫ y, G u y ∂μ) := by
  have hgc : Continuous (fun u => ∫ y, G u y ∂μ) :=
    continuous_of_dominated (F := G)
      (fun u => (hg.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
      (fun _ => Eventually.of_forall fun _ => hb _ _) (integrable_const M)
      (Eventually.of_forall fun _ => hg.comp (continuous_id.prodMk continuous_const))
  let ν := volume.restrict (Ioc a t)
  haveI : IsFiniteMeasure ν := ⟨by simp [ν,Measure.restrict_apply,Real.volume_Ioc]⟩
  have hgq : Integrable (Function.uncurry (fun u y => q u • G u y)) (ν.prod μ) := by
    obtain ⟨C,hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (hq.continuousOn (s := Icc a t))
    have hqm : Continuous (fun p : ℝ × Phase d => q p.1 • G p.1 p.2) := (hq.comp continuous_fst).smul hg
    refine Integrable.of_bound hqm.aestronglyMeasurable (C*M) ?_
    have hm : ∀ᵐ p : ℝ × Phase d ∂ν.prod μ, p.1 ∈ Ioc a t :=
      Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioc)
    filter_upwards [hm] with p hpu
    change ‖q p.1 • G p.1 p.2‖ ≤ _
    rw [norm_smul]
    exact mul_le_mul (hC p.1 (Ioc_subset_Icc_self hpu)) (hb _ _) (norm_nonneg _)
      ((norm_nonneg _).trans (hC p.1 (Ioc_subset_Icc_self hpu)))

  simp_rw [smul_sub]
  rw [intervalIntegral.integral_sub (f := fun u => q u • V u)
    (g := fun u => q u • ∫ y, G u y ∂μ) ((hq.smul hc).intervalIntegrable _ _)
    ((hq.smul hgc).intervalIntegrable _ _)]
  simp only [intervalIntegral.integral_of_le ha]
  simp_rw [← integral_smul]
  exact congrArg (fun x => (∫ u in Ioc a t, q u • V u) - x) (integral_integral_swap hgq).symm

#print axioms exchange
end KineticRiesz.Pro.Tagged.Material
