module
public import KineticRiesz.Impl.LaneH.Packet.Scale
public import KineticRiesz.Pro.Tail

/-! Return to unit coupling, manuscript lines 7650–7652. Apply the existing
pushforward lemma with spatial factor A and velocity factor one. -/
set_option autoImplicit false
public section
namespace KineticRiesz.Impl.LaneH.Packet
open MeasureTheory Set Filter Topology KineticRiesz
open scoped ContDiff
variable {d : ℕ}

open KineticRiesz.Impl.LaneG.Failure

theorem scaleDatum_push {A : ℝ} (hA : 0 < A) (q : Phase d → ℝ) :
    scaleDatum A q = pushDens (phaseScale d hA.ne' one_ne_zero) q := by
  let L := phaseScale d hA.ne' one_ne_zero
  have e : ((L : Phase d →L[ℝ] Phase d) : Phase d →ₗ[ℝ] Phase d) =
      LinearMap.prodMap (A • LinearMap.id : Pos d →ₗ[ℝ] Pos d) (LinearMap.id : Pos d →ₗ[ℝ] Pos d) := by
    refine LinearMap.ext fun z => ?_
    change (A • z.1, (1 : ℝ) • z.2) = (A • z.1, z.2)
    rw [one_smul]
  have hdet : LinearMap.det ((L : Phase d →L[ℝ] Phase d) : Phase d →ₗ[ℝ] Phase d) = A ^ d := by
    rw [e, LinearMap.det_prodMap, LinearMap.det_smul, LinearMap.det_id,
      finrank_euclideanSpace_fin, mul_one, mul_one]
  funext z
  have e' : L.symm z = scaleLs d A z := by
    change (A⁻¹ • z.1, (1 : ℝ)⁻¹ • z.2) = (A⁻¹ • z.1, z.2)
    rw [inv_one, one_smul]
  change _ = pushDens L q z
  rw [pushDens, hdet, abs_of_pos (inv_pos.mpr (pow_pos hA _)), e']
  rfl

theorem scaleDatum_regular {A : ℝ} (hA : 0 < A) {q : Phase d → ℝ}
    (hs : ContDiff ℝ ∞ q) (hc : HasCompactSupport q) (hp : IsProbDensity q) :
    ContDiff ℝ ∞ (scaleDatum A q) ∧ HasCompactSupport (scaleDatum A q) ∧
      IsProbDensity (scaleDatum A q) := by
  have : (volume : Measure (Phase d)).IsAddHaarMeasure := Measure.prod.instIsAddHaarMeasure volume volume
  rw [scaleDatum_push hA]
  obtain ⟨h1,h2,h3,h4⟩ := isCcProbDensity_pushDens (phaseScale d hA.ne' one_ne_zero)
    (q := q) ⟨hs,hc,hp.1,hp.2.2⟩
  exact ⟨h1,h2,h3,h1.continuous.integrable_of_hasCompactSupport h2,h4⟩

theorem integral_scaleDatum {A : ℝ} (hA : 0 < A) {q : Phase d → ℝ} (hq : Measurable q)
    (F : Phase d → ℝ) (hF : Continuous F) :
    ∫ z, F (scaleLs d A z) ∂(densMeas (scaleDatum A q)) = ∫ z, F z ∂(densMeas q) := by
  have : (volume : Measure (Phase d)).IsAddHaarMeasure := Measure.prod.instIsAddHaarMeasure volume volume
  let L := phaseScale d hA.ne' one_ne_zero
  have hμ : densMeas (scaleDatum A q) = (densMeas q).map L := by
    rw [scaleDatum_push hA]
    exact densLaw_pushDens L hq
  rw [hμ, integral_map (f := fun z => F (scaleLs d A z)) L.continuous.aemeasurable
    (hF.comp (scaleLs d A).continuous).aestronglyMeasurable]
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  change F (A⁻¹ • A • z.1, (1 : ℝ) • z.2) = F z
  simp [smul_smul, inv_mul_cancel₀ hA.ne']

theorem scaleDatum_support {A : ℝ} {q : Phase d → ℝ} :
    MapsTo (scaleLs d A) (tsupport (scaleDatum A q)) (tsupport q) := by
  apply closure_minimal _ ((isClosed_tsupport q).preimage (scaleLs d A).continuous)
  intro z hz
  exact subset_tsupport q (Function.mem_support.mpr (right_ne_zero_of_mul
    (show (A ^ d)⁻¹ * q (scaleLs d A z) ≠ 0 from hz)))

theorem scale_uniform {A : ℝ} {q : Phase d → ℝ} {Φ : ℝ → Phase d → Phase d}
    {U : Phase d → Pos d} {l : Filter ℝ} (ht : Tendsto (fun t => t / A) l l)
    (h : TendstoUniformlyOn (fun t z => (Φ t z).2) U l (tsupport q)) :
    TendstoUniformlyOn (fun t z => (flowScale A Φ t z).2)
      (U ∘ scaleLs d A) l (tsupport (scaleDatum A q)) := by
  refine Metric.tendstoUniformlyOn_iff.mpr (fun ε hε => ?_)
  filter_upwards [ht.eventually (Metric.tendstoUniformlyOn_iff.mp h ε hε)] with t h' z hz
  exact h' _ (scaleDatum_support hz)

#print axioms scaleDatum_regular
#print axioms integral_scaleDatum
#print axioms scale_uniform

theorem scale_density_decay {A C : ℝ} (hA : 1 ≤ A) {f : ℝ → Phase d → ℝ}
    (hρ : ∀ t x, |spatialDensity (f t) x| ≤ C * (1 + |t|) ^ (-(d : ℝ))) :
    ∀ t x, |spatialDensity (packetScale A f t) x| ≤ |C| * (1 + |t|) ^ (-(d : ℝ)) := by
  intro t x
  have ha := zero_lt_one.trans_le hA
  have h := (hρ (t / A) (A⁻¹ • x)).trans
    (mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity))
  rw [packetScale, spatialDensity_scaleDatum, abs_mul, abs_of_pos (by positivity : 0 < (A^d)⁻¹)]
  refine (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ (A^d)⁻¹)).trans ?_
  rw [mul_left_comm, abs_div, abs_of_pos ha, Real.rpow_neg (by positivity),
    Real.rpow_neg (by positivity), Real.rpow_natCast, Real.rpow_natCast]
  rw [← mul_inv, ← mul_pow]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg C)
  apply inv_anti₀ (by positivity)
  apply pow_le_pow_left₀ (by positivity)
  rw [mul_add, mul_one, mul_div_cancel₀ _ ha.ne']
  exact add_le_add_left hA _

#print axioms scale_density_decay
end KineticRiesz.Impl.LaneH.Packet
