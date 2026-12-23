module
public import KineticRiesz.Ext.KRObs.Rescale
public import KineticRiesz.Ext.KRObs.ScaledWeight
set_option autoImplicit false
@[expose] public section
noncomputable section
open MeasureTheory Set Metric Filter Topology Module
open scoped ENNReal NNReal
namespace KRObs
open KineticRiesz KineticRiesz.LaneH
variable {d : ℕ}

variable {n : ℕ}
abbrev Arr (d n : ℕ) := Fin n → Active d

theorem norm_left {h : ℝ} (hh : 0 < h) :
    Function.LeftInverse (normalize (d := d) (n := n) h⁻¹) (normalize h) := by
  intro p
  funext i
  simp only [normalize,inv_inv,scaleA_inv hh.ne']

theorem norm_right {h : ℝ} (hh : 0 < h) :
    Function.LeftInverse (normalize (d := d) (n := n) h) (normalize h⁻¹) := by
  simpa only [inv_inv] using norm_left (d := d) (n := n) (inv_pos.mpr hh)

theorem active_haar : (volume : Measure (Active d)).IsAddHaarMeasure := by
  have h : (volume : Measure (Pos d × ℝ)).IsAddHaarMeasure :=
    Measure.prod.instIsAddHaarMeasure (volume : Measure (Pos d)) (volume : Measure ℝ)
  have h' : (volume : Measure (Faces d)).IsAddHaarMeasure :=
    Measure.prod.instIsAddHaarMeasure (volume : Measure (Pos d)) (volume : Measure (Pos d × ℝ))
  exact Measure.prod.instIsAddHaarMeasure (volume : Measure (Pos d)) (volume : Measure (Faces d))

theorem weight_pi {s t : Set (Arr d n)} (hs : MeasurableSet s) (ht : MeasurableSet t)
    {h : ℝ} (hh : 0 < h) {w : Active d → ℝ≥0∞} (hw : Measurable w)
    [IsProbabilityMeasure (volume.withDensity w)] {A : ℝ≥0∞} {k : ℝ≥0}
    {f : Arr d n → Arr d n} (hf : Measurable f) (hin : MapsTo f s t)
    (hdis : ∀ x ∈ s, ∀ y ∈ s,
      dist (normalize h x) (normalize h y) ≤ (k:ℝ) * dist (normalize h (f x)) (normalize h (f y)))
    (hW : ∀ x ∈ s, ∀ i, w (x i) ≤ A * w (f x i)) :
    Measure.pi (fun _ : Fin n => volume.withDensity w) s ≤
      A^n * (k:ℝ≥0∞)^(n*(d+(d+(d+1)))) * Measure.pi (fun _ : Fin n => volume.withDensity w) t := by
  let ν := (volume : Measure (Active d))
  have hf' : finrank ℝ (Arr d n) = n * (d + (d + (d+1))) := by
    simp [Arr,Active,Pos,Module.finrank_pi_fintype,Module.finrank_prod]
  rw [pi_density volume hw n,← hf']
  have c₀ := ENNReal.ofReal_pos.mpr (inv_pos.mpr hh)
  have c₁ : ((ENNReal.ofReal h⁻¹) ^ d) ^ n ≠ ⊤ :=
    ENNReal.pow_ne_top (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)
  have hν : ν.IsAddHaarMeasure := active_haar
  have hM : MeasurableAdd (Active d) := by infer_instance
  have hπ : (Measure.pi (fun _ : Fin n => ν)).IsAddHaarMeasure := by
    have hf : SigmaFinite ν := by unfold ν; infer_instance
    exact Measure.pi.isAddHaarMeasure _
  refine scaled_change (Measure.pi fun _ : Fin n => ν) hs ht
    (w := fun x => ∏ i, w (x i)) (by fun_prop) (meas_normalize h) (meas_normalize h⁻¹)
    (map_norm (inv_pos.mpr hh) _) (pow_ne_zero _ (pow_ne_zero _ c₀.ne')) c₁
    (norm_right hh) (norm_left hh) hf hin hdis ?_
  intro x hx
  calc
    _ ≤ ∏ i, (A * w (f x i)) := Finset.prod_le_prod (fun i _ => hW x hx i)
    _ = _ := by rw [Finset.prod_mul_distrib]; simp

theorem exp_factor {ε : ℝ} (d n : ℕ) :
    (ENNReal.ofReal (Real.exp ε))^n *
      (ENNReal.ofReal (Real.exp (ε / (d+(d+(d+1:ℝ))))))^(n*(d+(d+(d+1)))) =
      ENNReal.ofReal (Real.exp (ε*(2*n))) := by
  rw [← ENNReal.ofReal_pow (Real.exp_pos _).le, ← ENNReal.ofReal_pow (Real.exp_pos _).le,
    ←ENNReal.ofReal_mul (by positivity),←Real.exp_nat_mul,←Real.exp_nat_mul,←Real.exp_add]
  push_cast
  have h0 : ((d:ℝ)+(d+(d+1))) ≠ 0 := by positivity
  congr 2
  field_simp
  ring

end KRObs

