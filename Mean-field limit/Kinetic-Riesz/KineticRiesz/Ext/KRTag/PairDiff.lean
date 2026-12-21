module
public import KineticRiesz.Ext.KRTag.PairBound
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

variable {A : ℝ → Pos d →L[ℝ] Pos d}
    (hm : Measurable A) (hb : ∀ s, ‖A s‖ ≤ L)

theorem pair_diff {E : ℝ} (hE : 0 ≤ E)
    (U x w : C(I,Pos d)) (Q : ℝ → Pos d) (hi : Continuous Q)
    (hx : ∀ t : I, x t = U t + ∫ u in (0:ℝ)..t, w (clampT T u))
    (hw : ∀ t : I, w t = ∫ u in (0:ℝ)..t, Q u)
    (hQ : ∀ u, ‖Q u - A u (x (clampT T u))‖ ≤ E) :
    ‖pairPath x w - rawPath hm hb U‖ ≤ T * E * Real.exp (max 1 L * T) := by
  let y := pathPos (rawPath hm hb U)
  let v := pathVel (rawPath hm hb U)
  let R (u : ℝ) := A u (y (clampT T u))
  have hc : Continuous (clampT T) := continuous_projIcc (h := T.2)
  have hR (t : I) : IntervalIntegrable R volume 0 t := by
    refine intervalIntegrable_of_meas_le (φ := fun u => L * ‖y (clampT T u)‖)
      (measurable_clm_apply_gen hm (y.continuous.comp hc).measurable)
      (continuous_const.mul (y.continuous.comp hc).norm) ?_ 0 t
    intro u
    exact ((A u).le_opNorm _).trans (mul_le_mul_of_nonneg_right (hb u) (norm_nonneg _))
  have hx' (t : I) : ‖(x-y) t‖ ≤ 0 + ‖∫ u in (0:ℝ)..t, (w-v) (clampT T u)‖ := by
    have hy : y t = U t + ∫ u in (0:ℝ)..t, v (clampT T u) := raw_fst hm hb U t
    simp only [ContinuousMap.sub_apply,hx t,hy,zero_add,add_sub_add_left_eq_sub]
    rw [intervalIntegral.integral_sub (f := fun u => w (clampT T u)) (g := fun u => v (clampT T u)) ((w.continuous.comp hc).intervalIntegrable _ _)
      ((v.continuous.comp hc).intervalIntegrable _ _)]
  have hw' (t : I) : (w-v) t = ∫ u in (0:ℝ)..t, (Q u - R u) := by
    have hv : v t = ∫ u in (0:ℝ)..t, R u := raw_snd hm hb U t
    rw [ContinuousMap.sub_apply,hw,hv,intervalIntegral.integral_sub
      (hi.intervalIntegrable _ _) (hR t)]
  have hq (u : ℝ) : ‖Q u - R u‖ ≤ L * ‖(x-y) (clampT T u)‖ + E := by
    calc
      _ = ‖A u ((x-y) (clampT T u)) + (Q u - A u (x (clampT T u)))‖ := by
        unfold R
        rw [ContinuousMap.sub_apply,map_sub]
        congr 1
        abel
      _ ≤ _ := (norm_add_le _ _).trans (add_le_add (((A u).le_opNorm _).trans
        (mul_le_mul_of_nonneg_right (hb u) (norm_nonneg _))) (hQ u))
  have h := pair_bound (le_refl 0) hE (x-y) (w-v) (fun u => Q u - R u) hx' hw' hq
  rw [zero_add] at h
  exact h

#print axioms pair_diff
end KineticRiesz.Pro.Tagged
