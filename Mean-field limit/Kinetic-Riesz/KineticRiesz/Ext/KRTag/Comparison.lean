module
public import KineticRiesz.Ext.KRTag.PairDiff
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

theorem primitive_record (tν : Fin m → ℝ) (v : C(I,Pos d)) (t : I) :
    impulsePrim (velRecord tν v) t = ∫ u in (0:ℝ)..t, v (clampT T u) :=
  intervalIntegral.integral_congr_ae_restrict
    ((velRecord_ae tν v).filter_mono (ae_mono (short_mono t)))

theorem comparison {c : ℝ} (hc : 0 ≤ c) (tν : Fin m → ℝ) (j x v : C(I,Pos d))
    (Q : ℝ → Pos d) (hQc : Continuous Q)
    (hx : ∀ t : I, x t = impulsePrim (velRecord tν v) t)
    (hw : ∀ t : I, (v-j) t = ∫ u in (0:ℝ)..t, Q u)
    (hQ : ∀ u, ‖Q u‖ ≤ L * ‖x (clampT T u)‖)
    (hR : ∀ u, ‖Q u - A u (x (clampT T u))‖ ≤ c * ‖x (clampT T u)‖ ^ 2) :
    ‖((x,velRecord tν v) : P) - response tν hm hb (velRecord tν j)‖ ≤
      max 1 (T:ℝ) * ((T:ℝ) * (c * (‖velRecord tν j‖ * Real.exp (max 1 L * T)) ^ 2) *
        Real.exp (max 1 L * T)) := by
  let w := v-j
  let U := impulsePrim (velRecord tν j)
  have hcl : Continuous (clampT T) := continuous_projIcc (h := T.2)
  have h1 (t : I) : x t = U t + ∫ u in (0:ℝ)..t, w (clampT T u) := by
    unfold U w
    rw [hx,primitive_record,primitive_record]
    simp only [ContinuousMap.sub_apply]
    rw [intervalIntegral.integral_sub (f := fun u => v (clampT T u)) (g := fun u => j (clampT T u)) ((v.continuous.comp hcl).intervalIntegrable _ _)
      ((j.continuous.comp hcl).intervalIntegrable _ _)]; abel
  have h2 : ‖pairPath x w‖ ≤ ‖velRecord tν j‖ * Real.exp (max 1 L * T) := by
    have h := pair_bound (L := L) (norm_nonneg (velRecord tν j)) (le_refl 0) x w Q (by
      intro t
      rw [h1]
      exact (norm_add_le _ _).trans (add_le_add (impulsePrim_le _ t) le_rfl)) hw
      (fun u => by simpa only [add_zero] using hQ u)
    simpa only [mul_zero,add_zero] using h
  have h3 (u : ℝ) : ‖x (clampT T u)‖ ≤ ‖velRecord tν j‖ * Real.exp (max 1 L * T) :=
    (show ‖x (clampT T u)‖ ≤ ‖pairPath x w (clampT T u)‖ from le_max_left _ _).trans
      (((pairPath x w).norm_coe_le_norm _).trans h2)
  have h4 := pair_diff hm hb (mul_nonneg hc (sq_nonneg (‖velRecord tν j‖ * Real.exp (max 1 L * T))))
    U x w Q hQc h1 hw (fun u => (hR u).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (h3 u) 2) hc))
  have he : ((x,velRecord tν v) : P) =
      ((0,velRecord tν j) : P) + observeL d T tν (pairPath x w) := by
    refine Prod.ext (zero_add x).symm ?_
    change velRecord tν v = velRecord tν j + velRecord tν (v-j)
    rw [← velRecord_add]
    congr 1
    abel
  have hr : response tν hm hb (velRecord tν j) =
      ((0,velRecord tν j) : P) + observeL d T tν (rawPath hm hb U) := response_eq _ _ _ _
  rw [he,hr,add_sub_add_left_eq_sub,← map_sub]
  exact (observe_bound tν _).trans (mul_le_mul_of_nonneg_left h4 (by positivity))

#print axioms comparison
end KineticRiesz.Pro.Tagged
