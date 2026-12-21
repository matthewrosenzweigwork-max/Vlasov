module
public import KineticRiesz.Ext.KRTag.RawLinear
public import KineticRiesz.Ext.KRTag.Observe
public import KineticRiesz.Ext.KRTag.Star

/-! Linear tagged response to an arbitrary L¹ impulse with listed observations. -/
set_option autoImplicit false
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal Interval
namespace KineticRiesz.Pro.Tagged
open KineticRiesz.Fluct KineticRiesz.Impl.Holtsmark
variable {d m : ℕ} {T : ℝ≥0} {L : ℝ}
local notation "I" => Icc (0:ℝ) T
local notation "μ" => (volume.restrict I : Measure ℝ)
local notation "V" => VelSpace d T m
local notation "P" => TagSpace d T m

def response (tν : Fin m → ℝ) {A : ℝ → Pos d →L[ℝ] Pos d}
    (hm : Measurable A) (hb : ∀ s, ‖A s‖ ≤ L) : V →L[ℝ] P :=
  ContinuousLinearMap.inr ℝ C(I,Pos d) V +
    (observeL d T tν).comp ((rawL hm hb T).comp (impulsePrimL d m T))

variable (tν : Fin m → ℝ) {A : ℝ → Pos d →L[ℝ] Pos d}
    (hm : Measurable A) (hb : ∀ s, ‖A s‖ ≤ L)

theorem response_eq (J : V) :
    response tν hm hb J =
      (0,J) + observe tν (rawPath hm hb (impulsePrim J)) := rfl

theorem response_pos (J : V) :
    (response tν hm hb J).1 = pathPos (rawPath hm hb (impulsePrim J)) := by
  rw [response_eq]
  exact zero_add _

theorem response_vel (J : V) :
    (response tν hm hb J).2 =
      J + velRecord tν (pathVel (rawPath hm hb (impulsePrim J))) := rfl

theorem response_bound (J : V) :
    ‖response tν hm hb J‖ ≤ (1 + max 1 (T:ℝ) * Real.exp (max 1 L * T)) * ‖J‖ := by
  have hp : ‖impulsePrim J‖ ≤ ‖J‖ :=
    ((impulsePrim J).norm_le (norm_nonneg _)).mpr (impulsePrim_le J)
  have he : ‖((0,J) : P)‖ ≤ ‖J‖ := by simp [Prod.norm_def]
  rw [response_eq,add_mul,one_mul,mul_assoc]
  exact (norm_add_le _ _).trans (add_le_add he
    ((observe_bound tν _).trans (mul_le_mul_of_nonneg_left
      ((rawPath_bound hm hb _).trans (mul_le_mul_of_nonneg_left hp (Real.exp_pos _).le))
      (le_trans zero_le_one (le_max_left _ _)))))

theorem response_stability (J K : V) :
    ‖response tν hm hb J - response tν hm hb K‖ ≤
      (1 + max 1 (T:ℝ) * Real.exp (max 1 L * T)) * ‖J-K‖ := by
  rw [← map_sub]
  exact response_bound tν hm hb _

#print axioms response_stability
end KineticRiesz.Pro.Tagged
