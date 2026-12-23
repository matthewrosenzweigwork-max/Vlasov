module
public import KineticRiesz.Ext.KRObs.Rescale
public import KineticRiesz.Ext.KRCycles.Bridge
set_option autoImplicit false
public section
noncomputable section
namespace KRCycles
open KineticRiesz KineticRiesz.LaneG KineticRiesz.LaneH KRObs
open MeasureTheory Set Metric Filter Topology
open scoped ENNReal
variable {d : ℕ}

theorem factor {S T L R : ℝ≥0∞} {M C h w r : ℝ}
    (hM : 0 < M) (_hC : 0 < C) (hh : 0 < h) (hw : 0 < w) (hr : 0 < r)
    (hL : L ≤ ENNReal.ofReal M * (ENNReal.ofReal h * S))
    (hR : ENNReal.ofReal r * (ENNReal.ofReal h * ENNReal.ofReal h * T) ≤ R)
    (hT : S * ENNReal.ofReal w ≤ ENNReal.ofReal C * T) :
    L ≤ ENNReal.ofReal (M*C/r/(h*w)) * R := by
  have a : 0 < r * (h*w) := by positivity
  have A := (ENNReal.ofReal_pos.mpr a).ne'
  rw [show M*C/r/(h*w) = M*C/(r * (h*w)) by ring,
    ENNReal.ofReal_div_of_pos a, ENNReal.ofReal_mul hM.le]
  refine hL.trans ?_
  apply (ENNReal.mul_le_mul_iff_right A ENNReal.ofReal_ne_top).mp
  rw [div_eq_mul_inv, ← mul_assoc _ (_ * _⁻¹), mul_left_comm _ _ (_⁻¹), ENNReal.mul_inv_cancel A
    ENNReal.ofReal_ne_top, mul_one]
  refine le_trans ?_ (mul_le_mul' le_rfl hR)
  rw [ENNReal.ofReal_mul hr.le, ENNReal.ofReal_mul hh.le]
  calc
    _ = ENNReal.ofReal M * (ENNReal.ofReal r * (ENNReal.ofReal h * ENNReal.ofReal h) *
        (S * ENNReal.ofReal w)) := by ac_rfl
    _ ≤ _ := (mul_le_mul' le_rfl (mul_le_mul' le_rfl hT)).trans (le_of_eq (by ac_rfl))

theorem scaleA_vol {h : ℝ} (hh : 0 < h) {S : Set (Active d)} (hS : MeasurableSet S) :
    volume S = (ENNReal.ofReal h)^d * volume (scaleA h ⁻¹' S) := by
  have m := meas_A h hS
  rw [← smul_eq_mul, ← Measure.smul_apply, ← map_scaleA hh, Measure.map_apply (meas_A _) m,
    preimage_preimage, show (fun x : Active d => scaleA h (scaleA h⁻¹ x)) = id from funext (scaleA_inv hh.ne'),
    preimage_id]

theorem scaleZ_vol {h : ℝ} (hh : 0 < h) {T : Set (Duo d)} (hT : MeasurableSet T) :
    volume T = ((ENNReal.ofReal h)^d * (ENNReal.ofReal h)^d) * volume (scaleZ h ⁻¹' T) := by
  have m := meas_Z h hT
  rw [← smul_eq_mul, ← Measure.smul_apply, ← map_scaleZ hh, Measure.map_apply (meas_Z _) m,
    preimage_preimage, show (fun x : Duo d => scaleZ h (scaleZ h⁻¹ x)) = id from funext (scaleZ_inv hh.ne'),
    preimage_id]

theorem prod_lower (V : Bool) (I : Finset (Fin d)) (u : ℝ)
    {f : Phase d → ℝ≥0∞} (hf : Measurable f)
    {T A : Set (Duo d)} (hT : MeasurableSet T) (hA : MeasurableSet A)
    (hTA : T ⊆ observe V I u ⁻¹' A) {r : ℝ≥0∞} (h : ∀ z ∈ T, r ≤ f z.1 * f z.2) :
    let P := (volume.withDensity f).map (obs V I u)
    r * volume T ≤ P.prod P A := by
  have m := measurable_obs V I u
  dsimp only
  rw [Measure.map_prod_map _ _ m m, Measure.map_apply (m.prodMap m) hA]
  refine le_trans ?_ (measure_mono hTA)
  rw [prod_withDensity hf hf, ← Measure.volume_eq_prod, withDensity_apply _ hT,
    ← setLIntegral_const]
  exact lintegral_mono_ae ((ae_restrict_mem hT).mono h)
end KRCycles
end
