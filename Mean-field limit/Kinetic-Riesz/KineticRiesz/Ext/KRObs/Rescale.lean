module
public import Mathlib.MeasureTheory.Constructions.Pi
public import KineticRiesz.Ext.KRObs.Scale
public import KineticRiesz.Ext.KRObs.Volume
set_option autoImplicit false
@[expose] public section
noncomputable section
open MeasureTheory Set Metric Filter Topology Module
open scoped ENNReal NNReal
namespace KRObs
open KineticRiesz KineticRiesz.LaneH
variable {d : ℕ}

theorem map_scale_left {E : Type*} [MeasureSpace E] [SigmaFinite (volume : Measure E)]
    {h : ℝ} (hh : 0 < h) :
    volume.map (fun x : Pos d × E => (h⁻¹ • x.1,x.2)) =
      (ENNReal.ofReal h) ^ d • volume := by
  have hs : volume.map (fun x : Pos d => h⁻¹ • x) = (ENNReal.ofReal h) ^ d • volume := by
    ext s hs
    rw [Measure.map_apply (by fun_prop) hs, Measure.addHaar_preimage_smul volume
      (inv_ne_zero hh.ne'),Measure.smul_apply,smul_eq_mul]
    simp [finrank_euclideanSpace,inv_pow,abs_of_pos (pow_pos hh d), ENNReal.ofReal_pow hh.le]
  rw [Measure.volume_eq_prod]
  have hm := Measure.map_prod_map (volume : Measure (Pos d)) (volume : Measure E)
    (show Measurable (fun x : Pos d => h⁻¹ • x) by fun_prop) measurable_id
  rw [hs,Measure.map_id,Measure.prod_smul_left] at hm
  exact hm.symm

theorem map_scaleA {h : ℝ} (hh : 0 < h) :
    volume.map (scaleA (d := d) h⁻¹) = (ENNReal.ofReal h) ^ d • volume :=
  map_scale_left hh

theorem map_scaleZ {h : ℝ} (hh : 0 < h) :
    volume.map (scaleZ (d := d) h⁻¹) =
      ((ENNReal.ofReal h) ^ d * (ENNReal.ofReal h) ^ d) • volume := by
  have hs : volume.map (scaleP (d := d) h⁻¹) = (ENNReal.ofReal h) ^ d • volume :=
    map_scale_left hh
  have hm := Measure.map_prod_map (volume : Measure (Phase d)) volume
    (meas_P (d := d) h⁻¹) (meas_P (d := d) h⁻¹)
  rw [hs,Measure.prod_smul_left,Measure.prod_smul_right,smul_smul] at hm
  exact hm.symm

def normalize {n : ℕ} (h : ℝ) (p : Fin n → Active d) : Fin n → Active d :=
  fun i => scaleA h⁻¹ (p i)

@[fun_prop] theorem meas_normalize {n : ℕ} (h : ℝ) : Measurable (normalize (n := n) (d := d) h) :=
  measurable_pi_iff.mpr fun i => (meas_A _).comp (measurable_pi_apply i)

theorem map_norm {h : ℝ} (hh : 0 < h) (n : ℕ) :
    (Measure.pi (fun _ : Fin n => (volume : Measure (Active d)))).map (normalize h) = ((ENNReal.ofReal h) ^ d) ^ n • Measure.pi (fun _ : Fin n => (volume : Measure (Active d))) := by
  have hsf : ∀ _ : Fin n, SigmaFinite (volume.map (scaleA (d := d) h⁻¹)) := by
    intro _
    rw [map_scaleA hh]
    rw [← ENNReal.coe_toNNReal (ENNReal.pow_ne_top (n := d) (ENNReal.ofReal_ne_top (r := h))), ← ENNReal.smul_def]
    infer_instance
  unfold normalize
  rw [Measure.pi_map_pi (f := fun _ => scaleA h⁻¹)
      (hμ := hsf) (fun _ => (meas_A _).aemeasurable)]
  refine @Measure.pi_eq (Fin n) (fun _ => Active d) _ _ (fun _ => volume.map (scaleA h⁻¹)) hsf _ ?_
  intro S hS
  rw [Measure.smul_apply,smul_eq_mul,@Measure.pi_pi (Fin n) (fun _ => Active d) _ _ (fun _ => (volume : Measure (Active d))) (fun _ => inferInstance)]
  simp [map_scaleA hh, Measure.smul_apply, smul_eq_mul, Finset.prod_mul_distrib]

end KRObs
