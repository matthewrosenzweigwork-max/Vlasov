module
public import KineticRiesz.Ext.KRTag.Increment
public import KineticRiesz.Ext.KRTag.ForceTaylor
set_option autoImplicit false
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
namespace KineticRiesz.Pro.Tagged
open KineticRiesz.Fluct
variable {d N m : ℕ} {T : ℝ≥0} {K : Pos d → Pos d}
    {f : ℝ → Phase d → ℝ} {Zf : Icc (0:ℝ) T → Icc (0:ℝ) T → Phase d → Phase d}
local notation "I" => Icc (0:ℝ) T

theorem feedback_bounds {C : ℝ≥0} (hL : ∀ t ∈ I,
      ContDiff ℝ 1 (vlasovForce K (f t)) ∧
      (∀ x, ‖vlasovForce K (f t) x‖ ≤ C ∧ ‖fderiv ℝ (vlasovForce K (f t)) x‖ ≤ C) ∧
      LipschitzWith C (fderiv ℝ (vlasovForce K (f t))))
    (hc : Continuous fun p : I × I × Phase d => Zf p.1 p.2.1 p.2.2)
    (Z : Config d N) (i : Fin N) (u : ℝ) :
    let x := coordPath K hc Prod.fst continuous_fst Z i (clampT T u)
    let Q := feedback K f Zf Z i u
    ‖Q‖ ≤ C * ‖x‖ ∧
      ‖Q - tagCoeff K f Zf (Z i) u x‖ ≤ (C:ℝ) / Real.sqrt N * ‖x‖ ^ 2 := by
  classical
  let t := clampT T u
  obtain ⟨hd,hb,hl⟩ := hL t t.2
  have hF : LipschitzWith C (vlasovForce K (f t)) :=
    lipschitzWith_of_nnnorm_fderiv_le (hd.differentiable one_ne_zero) (fun x => by
      rw [← NNReal.coe_le_coe,coe_nnnorm]
      exact (hb x).2)
  have hN : 0 < Real.sqrt N :=
    Real.sqrt_pos.mpr (Nat.cast_pos.mpr (Nat.zero_le i.val |>.trans_lt i.isLt))
  by_cases hs : SurvivesUniquelyOn (newtonField K) T Z
  swap
  · simp [coordPath,feedback,hs]
  simp only [coordPath,ContinuousMap.coe_mk,feedback,ite_eq_left hs,tagCoeff]
  constructor
  · let x := (particlePath (newtonField K) T Z t i).1
    let y := (Zf t ⟨0,le_rfl,T.2⟩ (Z i)).1
    have hv := hF.dist_le_mul x y
    rw [dist_eq_norm,dist_eq_norm] at hv
    rw [norm_smul,norm_smul,mul_left_comm (C:ℝ)]
    exact mul_le_mul_of_nonneg_left hv (norm_nonneg _)
  · exact force_scaled_taylor (hd.differentiable one_ne_zero) hl _ _ hN

#print axioms feedback_bounds
end KineticRiesz.Pro.Tagged
