module
public import KineticRiesz.Ext.KRTight.Rows
public import KineticRiesz.Frozen.LaneE.CenterSecond
set_option autoImplicit false
@[expose] public section
noncomputable section
open MeasureTheory Filter Set Topology
open scoped ENNReal NNReal
namespace KineticRiesz.Pro.Fluct
open KineticRiesz.Fluct

theorem centerRows_scaled {d : ℕ} {ρ : Phase d → ℝ} (hρ : IsProbDensity ρ)
    (B : Phase d → Phase d → Pos d) (h : ℝ) (hh : 0 < h) {L : ℝ≥0}
    (hB : LipschitzWith L (Function.uncurry (fun z z' => h • B z z')))
    {C : ℝ} (hbd : ∀ z z', ‖h • B z z'‖ ≤ C) {A : ℝ≥0∞}
    (hrow : ∀ z, eLpNorm (fun z' => h • B z z') 2 (densMeas ρ) +
      eLpNorm (fun z' => h • B z' z) 2 (densMeas ρ) ≤ A) :
    let μ := densMeas ρ
    let b := centerSecond ρ B
    (∀ z, Integrable (fun z' => ρ z' • B z z')) ∧
    AEStronglyMeasurable (Function.uncurry b) (μ.prod μ) ∧
    (∀ z, AEStronglyMeasurable (fun z' => h • b z z') μ ∧
      AEStronglyMeasurable (fun z' => h • b z' z) μ) ∧
    (∀ z, eLpNorm (fun z' => h • b z z') 2 μ +
      eLpNorm (fun z' => h • b z' z) 2 μ ≤ 4*A) ∧
    ENNReal.ofReal h * eLpNorm (Function.uncurry b) 2 (μ.prod μ) ≤ 4*A := by
  intro μ b
  have he : centerSecond ρ (fun z y => h • B z y) = fun z y => h • b z y := by
    funext z y
    unfold b centerSecond
    rw [smul_sub, ← integral_smul]
    congr 1
    exact integral_congr_ae (Eventually.of_forall fun y' => smul_comm (ρ y') h _)
  have hu := centerRows hρ (fun z y => h • B z y) hB hbd hrow
  dsimp only at hu
  rw [he] at hu
  obtain ⟨hi, hm, ht, hr, ha⟩ := hu
  refine ⟨fun z => ?_, ?_, ht, hr, ?_⟩
  · refine ((hi z).smul h⁻¹).congr (Eventually.of_forall fun y => ?_)
    change h⁻¹ • ρ y • h • B z y = ρ y • B z y
    rw [smul_comm h⁻¹ (ρ y), inv_smul_smul₀ hh.ne']
  · refine (hm.const_smul h⁻¹).congr (Eventually.of_forall fun p => ?_)
    exact inv_smul_smul₀ hh.ne' (b p.1 p.2)
  · rw [← Real.enorm_eq_ofReal hh.le, ← eLpNorm_const_smul]
    exact ha
#print axioms centerRows_scaled
end KineticRiesz.Pro.Fluct
