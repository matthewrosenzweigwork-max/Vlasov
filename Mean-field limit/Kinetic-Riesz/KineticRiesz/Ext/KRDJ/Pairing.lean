module
public import KineticRiesz.Ext.KRDJ.Slice
public import KineticRiesz.Ext.KRDJFlow.Trace
set_option autoImplicit false
@[expose] public section
noncomputable section
open MeasureTheory Filter Set Metric Topology
open scoped ENNReal ComplexConjugate
namespace KineticRiesz.Pro.DJ
open KineticRiesz.Impl.LaneE.Criterion
attribute [local instance] sigmaFinite_volume_pos isAddHaarMeasure_volume_pos
  isAddHaarMeasure_volume_phase isAddHaarMeasure_volume_rconfig isAddHaarMeasure_volume_config


variable {d N : ℕ} {K : Pos d → Pos d} {T : ℝ}
  {uT : Config d N → ℂ} {u : ℝ → Config d N → ℂ}
local notation "Y" => Config d N
local notation "Z" => ℝ × Config d N


variable {V : Config d N → Config d N} {ψ : Config d N → ℝ}
namespace GlobalFlow
variable (X : GlobalFlow V)
def slice (ψ : Y → ℝ) (t : ℝ) (z : Y) : ℂ := X.test ψ (t,z)

theorem slice_cont (hψ : ContDiff ℝ 1 ψ) (t : ℝ) :
    Continuous (X.slice ψ t) :=
  Complex.continuous_ofReal.comp
    ((X.test_c1 hψ).continuous.comp (continuous_const.prodMk continuous_id))

theorem slice_int (hψ : ContDiff ℝ 1 ψ) (hc : HasCompactSupport ψ) (t : ℝ) :
    Integrable (X.slice ψ t) := by
  apply (X.slice_cont hψ t).integrable_of_hasCompactSupport
  apply HasCompactSupport.of_support_subset_isCompact (hc.isCompact.image (X.cont t))
  intro z hz
  refine ⟨X.X (-t) z,subset_tsupport _ ?_,X.inverse' t z⟩
  exact fun h => hz (by simp [slice,test,h])

theorem slice_change (hψ : ContDiff ℝ 1 ψ) (hc : HasCompactSupport ψ) (s : ℝ) :
    Tendsto (fun t => ∫ z, ‖X.slice ψ t z - X.slice ψ s z‖) (𝓝 s) (𝓝 0) := by
  let S := Icc (s-1) (s+1)
  have hs : s ∈ S := ⟨by linarith,by linarith⟩
  let L := Prod.snd '' (tsupport (X.test ψ) ∩ (S ×ˢ univ))
  have hL : IsCompact L := (X.test_compact hc isCompact_Icc).image continuous_snd
  have hsub (t : ℝ) (ht : t ∈ S) (z : Y) (hz : z ∉ L) : X.slice ψ t z = 0 := by
    have he : X.test ψ (t,z) = 0 := by
      by_contra hn
      exact hz ⟨(t,z),⟨subset_tsupport _ hn,ht,mem_univ _⟩,rfl⟩
    simp [slice,he]
  obtain ⟨B,hB⟩ := hc.exists_bound_of_continuous hψ.continuous
  have hb (t : ℝ) (z : Y) : ‖X.slice ψ t z‖ ≤ B := by
    rw [slice,Complex.norm_real]
    exact hB _
  have hi : Integrable (L.indicator (fun _ : Y => B+B)) :=
    (integrableOn_const hL.measure_ne_top).integrable_indicator hL.measurableSet
  have he := tendsto_integral_filter_of_dominated_convergence
    (l := 𝓝 s) (F := fun t z => ‖X.slice ψ t z - X.slice ψ s z‖) (f:=fun _ => 0)
    (L.indicator (fun _ : Y => B+B)) (Eventually.of_forall fun t =>
      ((X.slice_cont hψ t).sub (X.slice_cont hψ s)).norm.aestronglyMeasurable)
    (by
      filter_upwards [Icc_mem_nhds (show s-1<s by linarith) (show s<s+1 by linarith)] with t ht
      filter_upwards with z
      by_cases hz : z ∈ L
      · rw [indicator_of_mem hz, norm_norm]
        exact (norm_sub_le _ _).trans (add_le_add (hb _ _) (hb _ _))
      · simp [hz,hsub t ht z hz,hsub s hs z hz])
    hi (Eventually.of_forall fun z => by
      have h : Continuous (fun t => X.slice ψ t z) :=
        Complex.continuous_ofReal.comp
          ((X.test_c1 hψ).continuous.comp (continuous_id.prodMk continuous_const))
      simpa using (((h.tendsto s).sub (tendsto_const_nhds (x := X.slice ψ s z))).norm))
  simpa using he

theorem weak_cont (hu : IsBackwardWeakSol K T uT u)
    (hψ : ContDiff ℝ 1 ψ) (hc : HasCompactSupport ψ) :
    ContinuousOn (fun t => ∫ z, X.slice ψ t z * u t z) (Iic T) := by
  intro s hs
  have h0 := hu.2.2.2.2.1 (X.slice ψ s) (X.slice_int hψ hc s) s hs
  let C := (eLpNorm uT ∞ volume).toReal
  have h := (X.slice_change hψ hc s).const_mul C
  have he : Tendsto (fun t => (∫ z, X.slice ψ t z * u t z) -
      ∫ z, X.slice ψ s z * u t z) (𝓝[Iic T] s) (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_
      (show Tendsto (fun t => C * ∫ z, ‖X.slice ψ t z - X.slice ψ s z‖)
        (𝓝[Iic T] s) (𝓝 0) from (by simpa using h.mono_left nhdsWithin_le_nhds))
    filter_upwards [self_mem_nhdsWithin] with t ht
    have hi (r : ℝ) : Integrable (fun z => X.slice ψ r z * u t z) :=
      (X.slice_int hψ hc r).mul_bdd (hu.2.2.2.1 t ht).1 (slice_bound hu ht)
    rw [← integral_sub (hi t) (hi s),← integral_const_mul]
    refine norm_integral_le_of_norm_le
      (((X.slice_int hψ hc t).sub (X.slice_int hψ hc s)).norm.const_mul C) ?_
    filter_upwards [slice_bound hu ht] with z hz
    rw [← sub_mul,norm_mul,mul_comm]
    exact mul_le_mul_of_nonneg_right hz (norm_nonneg _)
  simpa [ContinuousWithinAt] using he.add h0
end GlobalFlow
#print axioms GlobalFlow.weak_cont
end KineticRiesz.Pro.DJ
