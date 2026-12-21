module
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.MeasureTheory.Covering.Vitali
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.InnerProductSpace.PiL2

set_option autoImplicit false
@[expose] public section
noncomputable section
open MeasureTheory Set Metric
open scoped ENNReal NNReal Function
namespace KineticRiesz.Pro.IC
variable {n : ℕ}
local notation "X" => EuclideanSpace ℝ (Fin n)
local notation "Mat" => Matrix (Fin n) (Fin n) ℝ

/-- Positive definiteness is open relative to the symmetric matrices.
Test positivity on a single compact unit sphere. -/
theorem icPSD_near (A : X → Mat) (hc : Continuous A)
    (hp : ∀ y, (A y).PosSemidef) (x : X) (hd : 0 < (A x).det) :
    ∃ U : Set X, IsOpen U ∧ x ∈ U ∧
      ∀ y ∈ U, (A y - (1/2 : ℝ) • A x).PosSemidef := by
  let D : X → Mat := fun y => A y - (1/2 : ℝ) • A x
  have hD : Continuous D := hc.sub continuous_const
  have hx : (D x).PosDef := by
    have e : D x = (1/2 : ℝ) • A x := by
      ext i j
      simp only [D, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
      ring
    rw [e]
    exact ((hp x).posDef_iff_det_ne_zero.mpr hd.ne').smul (by norm_num : (0 : ℝ) < 1/2)
  let O := {p : X × (Fin n → ℝ) | (0 : ℝ) < p.2 ⬝ᵥ (D p.1).mulVec p.2}
  have hO : IsOpen O :=
    isOpen_lt continuous_const (continuous_snd.dotProduct
      ((hD.comp continuous_fst).matrix_mulVec continuous_snd))
  have hsub : ({x} : Set X) ×ˢ sphere (0 : Fin n → ℝ) 1 ⊆ O := by
    rintro ⟨a,v⟩ ⟨ha,hv⟩
    change a = x at ha
    subst a
    change v ∈ sphere (0 : Fin n → ℝ) 1 at hv
    have hv0 : v ≠ 0 := by
      rintro rfl
      simp at hv
    simpa only [O,mem_ofPred_eq, star_trivial] using hx.dotProduct_mulVec_pos hv0
  obtain ⟨U,W,hU,_,hxU,hW,hw⟩ :=
    generalized_tube_lemma isCompact_singleton (isCompact_sphere _ _) hO hsub
  refine ⟨U,hU,hxU rfl,?_⟩
  intro y hy
  change (D y).PosSemidef
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    ((hp y).isHermitian.sub ((hp x).isHermitian.smul (by exact star_trivial _))) ?_
  intro v
  rw [star_trivial]
  by_cases hv : v = 0
  · simp [hv]
  let w := ‖v‖⁻¹ • v
  have hn := norm_pos_iff.mpr hv
  have hs : w ∈ sphere (0 : Fin n → ℝ) 1 := by
    rw [mem_sphere, dist_zero_right, show w = ‖v‖⁻¹ • v from rfl, norm_smul, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr hn), inv_mul_cancel₀ hn.ne']
  have hz : (0:ℝ) < w ⬝ᵥ (D y).mulVec w := hw (a := (y,w)) ⟨hy,hW hs⟩
  calc
    _ = ‖v‖ * (‖v‖ * (w ⬝ᵥ (D y).mulVec w)) := by
      conv_lhs =>
        rw [show v = ‖v‖ • w by exact (smul_inv_smul₀ hn.ne' v).symm]
      rw [Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]
    _ ≥ 0 := (mul_pos hn (mul_pos hn hz)).le

#print axioms icPSD_near
end KineticRiesz.Pro.IC
