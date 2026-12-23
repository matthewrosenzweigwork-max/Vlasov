module
public import KineticRiesz.Ext.KRCycles.Factor
public import KineticRiesz.Ext.KRCycles.Bridge
set_option autoImplicit false
public section
noncomputable section
namespace KRCycles
open KineticRiesz KineticRiesz.LaneG KineticRiesz.LaneH KRObs
open MeasureTheory Set Metric Filter Topology
open scoped ENNReal
variable {d : ℕ}

theorem pair_dom (V : Bool) (I : Finset (Fin d)) {K : Set (Active d)} (hK : MeasurableSet K)
    {w : Active d → ℝ≥0∞} {M : ℝ} (hM : 0 < M) (hw : ∀ x ∈ K, w x ≤ ENNReal.ofReal M)
    {f : Phase d → ℝ≥0∞} (hf : Measurable f)
    {h u r C : ℝ} (hh : 0 < h) (hu : 0 < u/side V h) (hr : 0 < r) (hC : 0 < C)
    (hx : ∀ x ∈ K, ∀ z : Duo d, dist z (broken h x) ≤ (d+1) * (u/side V h) →
      ENNReal.ofReal r ≤ f z.1 ∧ ENNReal.ofReal r ≤ f z.2)
    (hv : ∀ {s : Set (Active d)} {t : Set (Duo d)}, MeasurableSet s → MeasurableSet t →
      (scaleA h '' s ⊆ K) →
      (∀ p ∈ s, ∀ y : Duo d,
        observe V I u (scaleZ h y) = observe V I u (broken h (scaleA h p)) →
        dist (scaleZ h y) (broken h (scaleA h p)) ≤ (d+1) * (u/side V h) → y ∈ t) →
      volume s * (ENNReal.ofReal (u/side V h))^(d-1) ≤ ENNReal.ofReal C * volume t) :
    let J := ((volume.withDensity w).restrict K).map (observe V I u ∘ broken h)
    let P := (volume.withDensity f).map (obs V I u)
    J ≤ ENNReal.ofReal (M*C/(r*r)/(h^d*(u/side V h)^(d-1))) • P.prod P := by
  intro J P
  refine Measure.le_iff.mpr fun A hA => ?_
  let S := (observe V I u ∘ broken h) ⁻¹' A ∩ K
  let T := {z : Duo d | ENNReal.ofReal r ≤ f z.1 ∧ ENNReal.ofReal r ≤ f z.2} ∩
    observe V I u ⁻¹' A
  have m := (measurable_observe V I u).comp (measurable_broken h)
  have mS : MeasurableSet S := (m hA).inter hK
  have mT : MeasurableSet T := ((measurableSet_le measurable_const (hf.comp measurable_fst)).inter
    (measurableSet_le measurable_const (hf.comp measurable_snd))).inter (measurable_observe V I u hA)
  have hS : J A ≤ ENNReal.ofReal M * volume S := by
    unfold J
    rw [Measure.map_apply m hA, Measure.restrict_apply (m hA),
      withDensity_apply _ mS, ← setLIntegral_const]
    exact lintegral_mono_ae ((ae_restrict_mem mS).mono fun x h => hw x h.2)
  have hT : ENNReal.ofReal (r*r) * volume T ≤ P.prod P A := by
    refine prod_lower V I u hf mT hA inter_subset_right ?_
    intro z hz
    rw [ENNReal.ofReal_mul hr.le]
    exact mul_le_mul' hz.1.1 hz.1.2
  have hX := hv (meas_A h mS) (meas_Z h mT)
    (fun _ ⟨x,hx,e⟩ => e ▸ hx.2) fun p hp y hy hd => by
      change scaleZ h y ∈ T
      refine ⟨hx _ hp.2 _ hd,?_⟩
      rw [mem_preimage,hy]
      exact hp.1
  rw [scaleA_vol hh mS, ← ENNReal.ofReal_pow hh.le] at hS
  rw [scaleZ_vol hh mT, ← ENNReal.ofReal_pow hh.le] at hT
  rw [← ENNReal.ofReal_pow hu.le] at hX
  rw [Measure.smul_apply,smul_eq_mul]
  exact factor hM hC (pow_pos hh d) (pow_pos hu _) (mul_pos hr hr) hS hT hX
end KRCycles
end
