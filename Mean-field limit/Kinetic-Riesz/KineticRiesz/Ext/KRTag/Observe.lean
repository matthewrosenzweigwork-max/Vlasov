module
public import KineticRiesz.Ext.KRTag.Primitive
public import KineticRiesz.Frozen.Shared.Phase
/-! Converting a continuous correction to the frozen observation space. -/
set_option autoImplicit false
@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal NNReal
namespace KineticRiesz.Pro.Tagged
open KineticRiesz.Fluct

variable {d m : ℕ} {T : ℝ≥0}
local notation "I" => Icc (0:ℝ) T
local notation "μ" => (volume.restrict I : Measure ℝ)

theorem velRecord_add (tν : Fin m → ℝ) (v w : C(I,Pos d)) :
    velRecord tν (v+w) = velRecord tν v + velRecord tν w := by
  refine Prod.ext ?_ rfl
  change velL1 (v+w) = velL1 v + velL1 w
  exact (vel_mem v).toLp_add (vel_mem w)

theorem velRecord_smul (tν : Fin m → ℝ) (c : ℝ) (v : C(I,Pos d)) :
    velRecord tν (c • v) = c • velRecord tν v := by
  refine Prod.ext ?_ rfl
  change velL1 (c • v) = c • velL1 v
  apply Lp.ext
  filter_upwards [velL1_ae (c • v),Lp.coeFn_smul c (velL1 v),velL1_ae v] with s hs ht hu
  rw [hs,ht,Pi.smul_apply,hu]
  rfl

lemma velL1_bound (v : C(I,Pos d)) : ‖velL1 v‖ ≤ (T:ℝ) * ‖v‖ := by
  have hl : eLpNorm (fun t => v (clampT T t)) 1 μ ≤ μ univ * ENNReal.ofReal ‖v‖ := by
    simpa using eLpNorm_le_of_ae_bound (p := 1) (vel_mem v).aestronglyMeasurable
      (Eventually.of_forall fun t => v.norm_coe_le_norm (clampT T t))
  have ht := ENNReal.toReal_mono (ENNReal.mul_ne_top (measure_ne_top μ univ)
    ENNReal.ofReal_ne_top) hl
  rw [velL1,Lp.norm_toLp]
  simpa [ENNReal.toReal_mul,ENNReal.toReal_ofReal (norm_nonneg _),Real.volume_Icc] using ht

lemma velRecord_bound (tν : Fin m → ℝ) (v : C(I,Pos d)) :
    ‖velRecord tν v‖ ≤ max 1 (T:ℝ) * ‖v‖ := by
  rw [Prod.norm_def]
  refine max_le ((velL1_bound v).trans
    (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))) ?_
  refine le_trans ?_ (le_mul_of_one_le_left (norm_nonneg v) (le_max_left _ _))
  exact (pi_norm_le_iff_of_nonneg (norm_nonneg v)).mpr fun _ => v.norm_coe_le_norm _

def pathPos (Y : C(I,Phase d)) : C(I,Pos d) :=
  ⟨fun t => (Y t).1,Y.continuous.fst⟩
def pathVel (Y : C(I,Phase d)) : C(I,Pos d) :=
  ⟨fun t => (Y t).2,Y.continuous.snd⟩

def observe (tν : Fin m → ℝ) (Y : C(I,Phase d)) : TagSpace d T m :=
  (pathPos Y,velRecord tν (pathVel Y))

lemma observe_bound (tν : Fin m → ℝ) (Y : C(I,Phase d)) :
    ‖observe tν Y‖ ≤ max 1 (T:ℝ) * ‖Y‖ := by
  have hp : ‖pathPos Y‖ ≤ ‖Y‖ := ((pathPos Y).norm_le (norm_nonneg _)).mpr fun t =>
    le_trans (show ‖(Y t).1‖ ≤ ‖Y t‖ from by rw [Prod.norm_def]; exact le_max_left _ _)
      (Y.norm_coe_le_norm t)
  have hv : ‖pathVel Y‖ ≤ ‖Y‖ := ((pathVel Y).norm_le (norm_nonneg _)).mpr fun t =>
    le_trans (show ‖(Y t).2‖ ≤ ‖Y t‖ from by rw [Prod.norm_def]; exact le_max_right _ _)
      (Y.norm_coe_le_norm t)
  rw [Prod.norm_def]
  exact max_le (hp.trans (le_mul_of_one_le_left (norm_nonneg _) (le_max_left _ _)))
    ((velRecord_bound tν (pathVel Y)).trans (mul_le_mul_of_nonneg_left hv (by positivity)))

def observeL (d : ℕ) (T : ℝ≥0) (tν : Fin m → ℝ) :
    C(Icc (0:ℝ) T,Phase d) →L[ℝ] TagSpace d T m :=
  let F : C(Icc (0:ℝ) T,Phase d) →ₗ[ℝ] TagSpace d T m := {
    toFun := observe tν
    map_add' := fun x y => Prod.ext rfl (velRecord_add tν (pathVel x) (pathVel y))
    map_smul' := fun c x => Prod.ext rfl (velRecord_smul tν c (pathVel x))
  }
  F.mkContinuous (max 1 (T:ℝ)) (observe_bound tν)

#print axioms observeL
end KineticRiesz.Pro.Tagged
