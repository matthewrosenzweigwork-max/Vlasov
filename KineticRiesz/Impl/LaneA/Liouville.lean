module

public import KineticRiesz.Impl.IntFlowInv

/-!
# A: Liouville node N1b (G's C1b)

For an integral-form characteristic flow with Lipschitz, bounded force (B's hypotheses of
`intFlow_measurePreserving`):
* the pushforward of `f dz` by `Φ t` has density `f ∘ Ψ`, where `Ψ` is any right inverse of `Φ t`
  (`pushDensity_eq_withDensity_inv`);
* its `x`-marginal has density `x ↦ ∫ f (Ψ (x, v)) dv` (`pushDensity_map_fst_eq`).

Route: measure preservation of `Φ t` (B's `intFlow_measurePreserving`, phase-volume Liouville in
integral form). This replaces the Jacobi-formula route `det DΦ = 1` of plan_B2_v2 §6 C1b; the conclusions
used downstream (N3, N7) are the two identities above. No slab or regularity condition on `f` is needed.
-/

set_option autoImplicit false

public section

namespace KineticRiesz.LaneA

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

variable {d : ℕ} {T : ℝ} {F : ℝ → Pos d → Pos d} {Φ : ℝ → Phase d → Phase d} {L B : ℝ≥0}

/-- Any right inverse of the time-`t` flow is a measurable, measure-preserving left inverse. -/
theorem flow_inv_props
    (hLip : ∀ t ∈ Icc (0 : ℝ) T, LipschitzWith L (F t))
    (hB : ∀ t ∈ Icc (0 : ℝ) T, ∀ x, ‖F t x‖ ≤ B)
    (hmeas : ∀ x, AEStronglyMeasurable (fun t => F t x) (volume.restrict (Icc (0 : ℝ) T)))
    (hint : ∀ z, ∀ t ∈ Icc (0 : ℝ) T,
      IntervalIntegrable (fun u => ((Φ u z).2, F u (Φ u z).1)) volume 0 t)
    (heq : ∀ z, ∀ t ∈ Icc (0 : ℝ) T, Φ t z = z + ∫ u in (0 : ℝ)..t, ((Φ u z).2, F u (Φ u z).1))
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T) {Ψ : Phase d → Phase d} (hΨ : Function.RightInverse Ψ (Φ t)) :
    Measurable (Φ t) ∧ MeasurePreserving (Φ t) volume volume ∧ Function.LeftInverse Ψ (Φ t) ∧
      Measurable Ψ ∧ MeasurePreserving Ψ volume volume := by
  obtain ⟨hc, hinj, hmp⟩ :=
    KineticRiesz.Impl.IntFlow.intFlow_measurePreserving hLip hB hmeas hint heq t ht
  obtain ⟨Ψ₀, -, hΨ₀, hΨ₀L⟩ :=
    KineticRiesz.Impl.IntFlow.intFlow_lipschitz_inverse hLip hB hmeas hint heq t ht
  have hleft : Function.LeftInverse Ψ (Φ t) := fun z => hinj (hΨ (Φ t z))
  have hΨeq : Ψ = Ψ₀ := funext fun y => hinj ((hΨ y).trans (hΨ₀ y).symm)
  have hΨm : Measurable Ψ := hΨeq ▸ hΨ₀L.continuous.measurable
  refine ⟨hc.measurable, hmp, hleft, hΨm, ⟨hΨm, ?_⟩⟩
  conv_lhs => rw [← hmp.map_eq]
  rw [Measure.map_map hΨm hc.measurable]
  have : Ψ ∘ Φ t = id := funext hleft
  rw [this, Measure.map_id]

/-- **N1b (i).** The pushforward of `f dz` by the time-`t` flow has density `f ∘ Ψ`. -/
theorem pushDensity_eq_withDensity_inv
    (hLip : ∀ t ∈ Icc (0 : ℝ) T, LipschitzWith L (F t))
    (hB : ∀ t ∈ Icc (0 : ℝ) T, ∀ x, ‖F t x‖ ≤ B)
    (hmeas : ∀ x, AEStronglyMeasurable (fun t => F t x) (volume.restrict (Icc (0 : ℝ) T)))
    (hint : ∀ z, ∀ t ∈ Icc (0 : ℝ) T,
      IntervalIntegrable (fun u => ((Φ u z).2, F u (Φ u z).1)) volume 0 t)
    (heq : ∀ z, ∀ t ∈ Icc (0 : ℝ) T, Φ t z = z + ∫ u in (0 : ℝ)..t, ((Φ u z).2, F u (Φ u z).1))
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T) {Ψ : Phase d → Phase d} (hΨ : Function.RightInverse Ψ (Φ t))
    {f : Phase d → ℝ} (hfm : Measurable f) :
    pushDensity f Φ t = volume.withDensity (fun z => ENNReal.ofReal (f (Ψ z))) := by
  obtain ⟨hΦm, hmp, hleft, hΨm, -⟩ := flow_inv_props hLip hB hmeas hint heq ht hΨ
  have hfm' : Measurable fun z => ENNReal.ofReal (f z) := ENNReal.measurable_ofReal.comp hfm
  ext A hA
  unfold pushDensity
  rw [Measure.map_apply hΦm hA, withDensity_apply _ (hΦm hA), withDensity_apply _ hA,
    ← lintegral_indicator (hΦm hA), ← lintegral_indicator hA]
  have hg : Measurable (A.indicator fun z => ENNReal.ofReal (f (Ψ z))) :=
    (hfm'.comp hΨm).indicator hA
  rw [← hmp.lintegral_comp hg]
  congr 1; funext z
  by_cases hz : Φ t z ∈ A
  · rw [indicator_of_mem hz, indicator_of_mem (show z ∈ Φ t ⁻¹' A from hz), hleft z]
  · rw [indicator_of_notMem hz, indicator_of_notMem (show z ∉ Φ t ⁻¹' A from hz)]

/-- **N1b (ii).** The spatial marginal of the pushforward has density `x ↦ ∫ f (Ψ (x, v)) dv`. -/
theorem pushDensity_map_fst_eq
    (hLip : ∀ t ∈ Icc (0 : ℝ) T, LipschitzWith L (F t))
    (hB : ∀ t ∈ Icc (0 : ℝ) T, ∀ x, ‖F t x‖ ≤ B)
    (hmeas : ∀ x, AEStronglyMeasurable (fun t => F t x) (volume.restrict (Icc (0 : ℝ) T)))
    (hint : ∀ z, ∀ t ∈ Icc (0 : ℝ) T,
      IntervalIntegrable (fun u => ((Φ u z).2, F u (Φ u z).1)) volume 0 t)
    (heq : ∀ z, ∀ t ∈ Icc (0 : ℝ) T, Φ t z = z + ∫ u in (0 : ℝ)..t, ((Φ u z).2, F u (Φ u z).1))
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T) {Ψ : Phase d → Phase d} (hΨ : Function.RightInverse Ψ (Φ t))
    {f : Phase d → ℝ} (hfm : Measurable f) (hf0 : ∀ z, 0 ≤ f z) (hfi : Integrable f) :
    (pushDensity f Φ t).map Prod.fst =
      volume.withDensity (fun x => ENNReal.ofReal (∫ v, f (Ψ (x, v)))) := by
  obtain ⟨-, -, -, hΨm, hmpΨ⟩ := flow_inv_props hLip hB hmeas hint heq ht hΨ
  have hfΨi : Integrable (f ∘ Ψ) := hmpΨ.integrable_comp_of_integrable hfi
  have hfm' : Measurable fun z => ENNReal.ofReal (f (Ψ z)) :=
    ENNReal.measurable_ofReal.comp (hfm.comp hΨm)
  rw [pushDensity_eq_withDensity_inv hLip hB hmeas hint heq ht hΨ hfm]
  -- slices are integrable for a.e. `x`
  have hae : (fun x => ∫⁻ v, ENNReal.ofReal (f (Ψ (x, v)))) =ᵐ[volume]
      fun x => ENNReal.ofReal (∫ v, f (Ψ (x, v))) := by
    have hsl : ∀ᵐ x ∂(volume : Measure (Pos d)), Integrable (fun v => (f ∘ Ψ) (x, v)) :=
      hfΨi.prod_right_ae
    filter_upwards [hsl] with x hx
    exact (ofReal_integral_eq_lintegral_ofReal hx (ae_of_all _ fun v => hf0 _)).symm
  rw [← withDensity_congr_ae hae]
  ext A hA
  rw [Measure.map_apply measurable_fst hA, withDensity_apply _ (measurable_fst hA),
    withDensity_apply _ hA, ← prod_univ,
    show (volume : Measure (Phase d)) = (volume : Measure (Pos d)).prod volume from rfl,
    setLIntegral_prod _ hfm'.aemeasurable]
  simp only [Measure.restrict_univ]

end KineticRiesz.LaneA
