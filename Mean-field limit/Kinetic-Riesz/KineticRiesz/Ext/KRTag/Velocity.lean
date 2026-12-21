module
public import KineticRiesz.Frozen.LaneE.BorelSpaceTagSpace
public import KineticRiesz.Frozen.LaneE.SecondCountableTagSpace
public import KineticRiesz.Frozen.LaneE.StarDist
public import KineticRiesz.Frozen.LaneE.ClampT

/-! Tagged deviations, manuscript lines 3458–3481. Embed a continuous velocity
path in the product of an L¹ class and its separately recorded observations. -/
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

theorem vel_mem (v : C(I,Pos d)) : MemLp (fun t => v (clampT T t)) 1 μ := by
  have hc : Continuous (clampT T) := continuous_projIcc (h := T.2)
  exact MemLp.of_bound (v.continuous.comp hc).aestronglyMeasurable ‖v‖
    (Eventually.of_forall fun _ => v.norm_coe_le_norm _)

def velL1 (v : C(I,Pos d)) : Lp (Pos d) 1 μ :=
  (vel_mem v).toLp _

theorem velL1_ae (v : C(I,Pos d)) :
    (velL1 v : ℝ → Pos d) =ᵐ[μ] fun t => v (clampT T t) := (vel_mem v).coeFn_toLp

theorem velL1_cont : Continuous (velL1 (d := d) (T := T)) := by
  let C : ℝ≥0 := (μ univ).toNNReal
  refine (LipschitzWith.of_dist_le_mul (K := C) fun v w => ?_).continuous
  let f (t : ℝ) := v (clampT T t)
  let g (t : ℝ) := w (clampT T t)
  have hd : MemLp (f-g) 1 μ := (vel_mem v).sub (vel_mem w)
  have hl : eLpNorm (f-g) 1 μ ≤ μ univ * ENNReal.ofReal ‖v-w‖ := by
    have hb : ∀ᵐ t ∂μ, ‖(f-g) t‖ ≤ ‖v-w‖ :=
      Eventually.of_forall fun t => (v-w).norm_coe_le_norm (clampT T t)
    simpa using eLpNorm_le_of_ae_bound (p := 1) hd.aestronglyMeasurable hb
  rw [dist_eq_norm,dist_eq_norm,velL1,velL1,← (vel_mem v).toLp_sub (vel_mem w),Lp.norm_toLp]
  have ht := ENNReal.toReal_mono (ENNReal.mul_ne_top (measure_ne_top μ univ)
    ENNReal.ofReal_ne_top) hl
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (norm_nonneg _)] at ht
  exact ht

def velRecord (tν : Fin m → ℝ) (v : C(I,Pos d)) : VelSpace d T m :=
  (velL1 v, fun ν => v (clampT T (tν ν)))

theorem velRecord_cont (tν : Fin m → ℝ) :
    Continuous (velRecord (d := d) (T := T) tν) :=
  velL1_cont.prodMk (continuous_pi fun ν => continuous_eval_const (clampT T (tν ν)))

theorem velRecord_ae (tν : Fin m → ℝ) (v : C(I,Pos d)) :
    ((velRecord tν v).1 : ℝ → Pos d) =ᵐ[μ] fun t => v (clampT T t) := velL1_ae v

theorem starDist_record (tν : Fin m → ℝ) (v : C(I,Pos d)) (W : VelSpace d T m) :
    starDist tν (fun t => v (clampT T t)) W =
      ‖(velRecord tν v - W).1‖ₑ + ∑ ν, ‖(velRecord tν v - W).2 ν‖ₑ := by
  unfold starDist
  congr 1
  change _ = ‖velL1 v - W.1‖ₑ
  rw [Lp.enorm_def,eLpNorm_one_eq_lintegral_enorm (Lp.aestronglyMeasurable _)]
  refine lintegral_congr_ae ?_
  filter_upwards [Lp.coeFn_sub (velL1 v) W.1, velL1_ae v] with t ht hv
  rw [ht,Pi.sub_apply,hv]

#print axioms velL1_cont
#print axioms velRecord_cont
#print axioms starDist_record
end KineticRiesz.Pro.Tagged
