module
public import KineticRiesz.Ext.KRTag.Identities
set_option autoImplicit false
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal Interval
namespace KineticRiesz.Pro.Tagged
open KineticRiesz.Fluct KineticRiesz.Impl.Holtsmark
variable {d m : ℕ} {T : ℝ≥0} {L : ℝ}
local notation "I" => Icc (0:ℝ) T
local notation "V" => VelSpace d T m
local notation "P" => TagSpace d T m

def pairPath (x w : C(I,Pos d)) : C(I,Phase d) := ⟨fun t => (x t,w t),
  x.continuous.prodMk w.continuous⟩

theorem pair_bound {B E : ℝ} (hB : 0 ≤ B) (hE : 0 ≤ E)
    (x w : C(I,Pos d)) (Q : ℝ → Pos d)
    (hx : ∀ t : I, ‖x t‖ ≤ B + ‖∫ u in (0:ℝ)..t, w (clampT T u)‖)
    (hw : ∀ t : I, w t = ∫ u in (0:ℝ)..t, Q u)
    (hQ : ∀ u, ‖Q u‖ ≤ L * ‖x (clampT T u)‖ + E) :
    ‖pairPath x w‖ ≤ (B + T * E) * Real.exp (max 1 L * T) := by
  let g (u : ℝ) := ‖pairPath x w (clampT T u)‖
  have hc : Continuous g :=
    ((pairPath x w).continuous.comp (show Continuous (clampT T) from continuous_projIcc (h := T.2))).norm
  have hL : 0 ≤ max 1 L := le_trans zero_le_one (le_max_left _ _)
  have hg : ∀ r ∈ I, g r ≤ B + T * E + max 1 L * ∫ u in (0:ℝ)..r, g u := by
    intro r hr
    have hi := (hc.intervalIntegrable (μ := volume) 0 r).const_mul (max 1 L)
    have h1 (s : ℝ) : ‖w (clampT T s)‖ ≤ max 1 L * g s :=
      (show ‖w (clampT T s)‖ ≤ g s from le_max_right _ _).trans (le_mul_of_one_le_left (norm_nonneg (pairPath x w (clampT T s))) (le_max_left _ _))
    have h2 (s : ℝ) : ‖Q s‖ ≤ max 1 L * g s + E :=
      (hQ s).trans (add_le_add (mul_le_mul (le_max_right _ _) (le_max_left _ _)
        (norm_nonneg _) hL) le_rfl)
    have hx' := intervalIntegral.norm_integral_le_of_norm_le
      (f := fun u => w (clampT T u)) hr.1 (Eventually.of_forall fun s _ => h1 s) hi
    have he : IntervalIntegrable (fun _ => E) volume 0 r := intervalIntegrable_const
    have hw' := intervalIntegral.norm_integral_le_of_norm_le
      (f := Q) hr.1 (Eventually.of_forall fun s _ => h2 s) (hi.add he)
    rw [intervalIntegral.integral_const_mul] at hx'
    rw [intervalIntegral.integral_add hi he,intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const,sub_zero,smul_eq_mul] at hw'
    change ‖(x (clampT T r),w (clampT T r))‖ ≤ _
    rw [show clampT T r = ⟨r,hr⟩ from projIcc_of_mem T.2 hr,Prod.norm_def]
    refine max_le ((hx ⟨r,hr⟩).trans (add_le_add (le_add_of_nonneg_right (mul_nonneg T.2 hE)) hx')) ?_
    rw [hw ⟨r,hr⟩]
    exact hw'.trans (by linarith [mul_le_mul_of_nonneg_right hr.2 hE])
  refine ((pairPath x w).norm_le (by positivity)).mpr fun t => ?_
  have he := gronwall_integral hL hc.continuousOn hg t t.2
  have ht : g t = ‖pairPath x w t‖ := by
    unfold g
    rw [show clampT T t = t from projIcc_val T.2 t]
  rw [ht] at he
  exact he.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_left t.2.2 hL)) (by positivity))

#print axioms pair_bound
end KineticRiesz.Pro.Tagged
