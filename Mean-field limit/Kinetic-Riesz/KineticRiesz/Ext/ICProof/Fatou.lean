module
public import KineticRiesz.Ext.ICProof.Mollify
public import Mathlib.Analysis.Matrix.Order
set_option autoImplicit false
@[expose] public section
noncomputable section
open MeasureTheory Set Metric Filter Topology ContinuousLinearMap
open scoped ENNReal NNReal ContDiff
namespace KineticRiesz.Pro.IC
variable {n : ℕ}
local notation "X" => EuclideanSpace ℝ (Fin n)
local notation "Mat" => Matrix (Fin n) (Fin n) ℝ

variable {A : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}

def approxBump (n k : ℕ) : ContDiffBump (0:EuclideanSpace ℝ (Fin n)) :=
  ⟨(1 / ((k:ℝ)+1))/2, 1 / ((k:ℝ)+1), by positivity, by
    have h : 0 < 1/((k:ℝ)+1) := by positivity
    linarith⟩

theorem ae_smoothMat (ha : ∀ i j, Integrable fun y => A y i j) :
    ∀ᵐ p ∂volume, Tendsto (fun k => smoothMat (approxBump n k) A p) atTop (𝓝 (A p)) := by
  have hφ : Tendsto (fun k => (approxBump n k).rOut) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have hratio : ∀ᶠ k in atTop, (approxBump n k).rOut ≤ 2 * (approxBump n k).rIn :=
    Eventually.of_forall fun k => by dsimp [approxBump]; linarith
  have h (i j) := ContDiffBump.ae_convolution_tendsto_right_of_locallyIntegrable
    hφ hratio (ha i j).locallyIntegrable
  filter_upwards [ae_all_iff.2 (fun i => ae_all_iff.2 (h i))] with x hx
  exact tendsto_pi_nhds.mpr (fun i => tendsto_pi_nhds.mpr (fun j => hx i j))

theorem determinant_fatou (ha : ∀ i j, Integrable fun y => A y i j) {s : ℝ} (hs : 0 < s)
    {B : ℝ≥0∞}
    (hb : ∀ k, (∫⁻ p, ENNReal.ofReal ((smoothMat (approxBump n k) A p).det ^ s)) ≤ B) :
    (∫⁻ p, ENNReal.ofReal ((A p).det ^ s)) ≤ B := by
  let f := fun k p => ENNReal.ofReal ((smoothMat (approxBump n k) A p).det ^ s)
  have hm (k) : Measurable (f k) :=
    ((smoothMat_cont (approxBump n k) ha).matrix_det.measurable.pow_const s).ennreal_ofReal
  refine le_trans ?_ ((lintegral_liminf_le (u := atTop) (f := f) hm).trans
    (liminf_le_of_frequently_le (Eventually.frequently (Eventually.of_forall hb))))
  · apply lintegral_mono_ae
    filter_upwards [ae_smoothMat ha] with p hp
    have h : Tendsto (fun k => f k p) atTop (𝓝 (ENNReal.ofReal ((A p).det ^ s))) :=
      ENNReal.tendsto_ofReal ((((show Continuous (fun A : Mat => A) from continuous_id).matrix_det.tendsto _).comp hp).rpow_const (Or.inr hs.le))
    exact h.liminf_eq.symm.le

#print axioms ae_smoothMat
#print axioms determinant_fatou
end KineticRiesz.Pro.IC
