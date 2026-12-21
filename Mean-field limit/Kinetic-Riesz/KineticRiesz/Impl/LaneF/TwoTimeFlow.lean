module

public import Mathlib.Analysis.ODE.Gronwall
public import Mathlib.Analysis.Calculus.MeanValue

/-!
# lem:est, LE-14 (part 2): trajectory separation for eq:gridtwo (l.4141-4155)

For a second-order system `x' = v`, `v' = F(s, x)` whose acceleration field is `K`-Lipschitz in the
position (uniformly in time):

* `phase_dist_le`: Gronwall for two phase trajectories, with constant `max 1 K`.
* `sep_of_same_pos`: two trajectories from the same position separate at rate at least `r/2`,
  `(r/2)|v - w| ≤ |X(r;x,v) - X(r;x,w)|`, once `K r e^{max 1 K · r} ≤ 1/2`.
* `pos_displacement_le`: `|X(r;x,v) - x| ≤ r (|v| + M r)` when `|F| ≤ M` along the trajectory.

Route of PRD-15: the source proves the separation from `∇_v X = rI + O(r³)`; here it is obtained
from the difference of two trajectories (Gronwall plus two mean-value inequalities), with an `O(r²)`
error, which is still enough for the factor `1/2` at small `r`. No differentiability in `v` is needed.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

public section

open Set Real

namespace KineticRiesz.Impl.LaneF

section TwoTimeFlow

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The phase field `(x, v) ↦ (v, F x)` is `max 1 K`-Lipschitz for the sup norm. -/
theorem lipschitzWith_phaseField {K : NNReal} {F : E → E} (hF : LipschitzWith K F) :
    LipschitzWith (max 1 K) (fun p : E × E => (p.2, F p.1)) := by
  refine LipschitzWith.of_dist_le_mul fun p p' => ?_
  rw [Prod.dist_eq]
  have h1 : dist p.2 p'.2 ≤ dist p p' := by rw [Prod.dist_eq]; exact le_max_right _ _
  have h2 : dist p.1 p'.1 ≤ dist p p' := by rw [Prod.dist_eq]; exact le_max_left _ _
  have hK : (K : ℝ) ≤ ((max 1 K : NNReal) : ℝ) := by exact_mod_cast le_max_right 1 K
  have h1' : (1 : ℝ) ≤ ((max 1 K : NNReal) : ℝ) := by exact_mod_cast le_max_left 1 K
  have hd := dist_nonneg (x := p) (y := p')
  refine max_le ?_ ?_
  · nlinarith
  · calc dist (F p.1) (F p'.1) ≤ K * dist p.1 p'.1 := hF.dist_le_mul _ _
      _ ≤ ((max 1 K : NNReal) : ℝ) * dist p p' := by
        apply mul_le_mul hK h2 dist_nonneg (by positivity)

theorem hasDerivWithinAt_Ici_of_Icc {f : ℝ → E} {f' : E} {a b t : ℝ} (ht : t ∈ Ico a b)
    (h : HasDerivWithinAt f f' (Icc a b) t) : HasDerivWithinAt f f' (Ici t) t :=
  h.mono_of_mem_nhdsWithin (Filter.mem_of_superset (Icc_mem_nhdsGE ht.2) (Icc_subset_Icc_left ht.1))

/-- Gronwall for two phase trajectories of `x' = v`, `v' = F(s,x)`. -/
theorem phase_dist_le {K : NNReal} {F : ℝ → E → E} (hF : ∀ s, LipschitzWith K (F s)) {a b : ℝ}
    {z z' : ℝ → E × E}
    (hz : ∀ s ∈ Icc a b, HasDerivWithinAt z ((z s).2, F s (z s).1) (Icc a b) s)
    (hz' : ∀ s ∈ Icc a b, HasDerivWithinAt z' ((z' s).2, F s (z' s).1) (Icc a b) s) :
    ∀ s ∈ Icc a b, ‖z s - z' s‖ ≤ ‖z a - z' a‖ * exp ((max 1 K : NNReal) * (s - a)) := by
  intro s hs
  rw [← dist_eq_norm, ← dist_eq_norm]
  refine dist_le_of_trajectories_ODE (v := fun s p => (p.2, F s p.1))
    (fun s => lipschitzWith_phaseField (hF s))
    (fun s hs => (hz s hs).continuousWithinAt)
    (fun s hs => hasDerivWithinAt_Ici_of_Icc hs (hz s (Ico_subset_Icc_self hs)))
    (fun s hs => (hz' s hs).continuousWithinAt)
    (fun s hs => hasDerivWithinAt_Ici_of_Icc hs (hz' s (Ico_subset_Icc_self hs))) le_rfl s hs

theorem hasDerivWithinAt_fst' {z : ℝ → E × E} {p : E × E} {S : Set ℝ} {s : ℝ}
    (h : HasDerivWithinAt z p S s) : HasDerivWithinAt (fun σ => (z σ).1) p.1 S s :=
  (ContinuousLinearMap.fst ℝ E E).hasFDerivAt.comp_hasDerivWithinAt s h

theorem hasDerivWithinAt_snd' {z : ℝ → E × E} {p : E × E} {S : Set ℝ} {s : ℝ}
    (h : HasDerivWithinAt z p S s) : HasDerivWithinAt (fun σ => (z σ).2) p.2 S s :=
  (ContinuousLinearMap.snd ℝ E E).hasFDerivAt.comp_hasDerivWithinAt s h

/-- **Trajectory separation** (l.4141-4155, route of PRD-15). Two trajectories issued from the same
position at time `a` with velocities `v, w` satisfy `(r/2)|v - w| ≤ |X(a+r) - X'(a+r)|`, provided
`K r e^{max 1 K · r} ≤ 1/2`. -/
theorem sep_of_same_pos {K : NNReal} {F : ℝ → E → E} (hF : ∀ s, LipschitzWith K (F s)) {a b : ℝ}
    {z z' : ℝ → E × E}
    (hz : ∀ s ∈ Icc a b, HasDerivWithinAt z ((z s).2, F s (z s).1) (Icc a b) s)
    (hz' : ∀ s ∈ Icc a b, HasDerivWithinAt z' ((z' s).2, F s (z' s).1) (Icc a b) s)
    (hpos : (z a).1 = (z' a).1) {s : ℝ} (hs : s ∈ Icc a b)
    (hsmall : (K : ℝ) * (s - a) * exp ((max 1 K : NNReal) * (s - a)) ≤ 1 / 2) :
    (s - a) / 2 * ‖(z a).2 - (z' a).2‖ ≤ ‖(z s).1 - (z' s).1‖ := by
  set r := s - a with hr
  set c := ‖(z a).2 - (z' a).2‖ with hc
  set Kp : ℝ := ((max 1 K : NNReal) : ℝ) with hKp
  have hr0 : 0 ≤ r := by rw [hr]; linarith [hs.1]
  have hc0 : 0 ≤ c := norm_nonneg _
  have hK0 : (0 : ℝ) ≤ K := K.2
  have hKp0 : 0 ≤ Kp := NNReal.coe_nonneg _
  have hsub : Icc a s ⊆ Icc a b := Icc_subset_Icc_right hs.2
  -- phase distance along `[a,s]`
  have hza : ‖z a - z' a‖ = c := by
    rw [Prod.norm_def, Prod.fst_sub, Prod.snd_sub, hpos, sub_self, norm_zero]
    exact max_eq_right hc0
  have hph : ∀ σ ∈ Icc a s, ‖(z σ).1 - (z' σ).1‖ ≤ c * exp (Kp * r) := by
    intro σ hσ
    have h := phase_dist_le hF hz hz' σ (hsub hσ)
    rw [hza] at h
    have h1 : ‖(z σ).1 - (z' σ).1‖ ≤ ‖z σ - z' σ‖ := by
      rw [← Prod.fst_sub]; exact norm_fst_le _
    refine h1.trans (h.trans ?_)
    gcongr
    linarith [hσ.2]
  set m := (K : ℝ) * (c * exp (Kp * r)) with hm
  have hm0 : 0 ≤ m := by positivity
  -- step 1: the velocity difference moves by at most `m (σ - a)`
  have hvel : ∀ σ ∈ Icc a s,
      ‖((z σ).2 - (z' σ).2) - ((z a).2 - (z' a).2)‖ ≤ m * (σ - a) := by
    refine norm_image_sub_le_of_norm_deriv_le_segment'
      (f := fun σ => (z σ).2 - (z' σ).2)
      (f' := fun σ => F σ (z σ).1 - F σ (z' σ).1) (fun σ hσ => ?_) (fun σ hσ => ?_)
    · exact (hasDerivWithinAt_snd' ((hz σ (hsub hσ)).mono hsub)).sub
        (hasDerivWithinAt_snd' ((hz' σ (hsub hσ)).mono hsub))
    · rw [← dist_eq_norm]
      exact ((hF σ).dist_le_mul _ _).trans (by
        rw [dist_eq_norm]; exact mul_le_mul_of_nonneg_left (hph σ (Ico_subset_Icc_self hσ)) hK0)
  -- step 2: the position difference stays within `m r²` of `(σ - a)(v - w)`
  have hposn : ‖(fun σ => ((z σ).1 - (z' σ).1) - (σ - a) • ((z a).2 - (z' a).2)) s -
      (fun σ => ((z σ).1 - (z' σ).1) - (σ - a) • ((z a).2 - (z' a).2)) a‖ ≤ (m * r) * (s - a) := by
    refine norm_image_sub_le_of_norm_deriv_le_segment'
      (f := fun σ => ((z σ).1 - (z' σ).1) - (σ - a) • ((z a).2 - (z' a).2)) (C := m * r)
      (f' := fun σ => ((z σ).2 - (z' σ).2) - ((z a).2 - (z' a).2)) (fun σ hσ => ?_)
      (fun σ hσ => ?_) s (right_mem_Icc.2 hs.1)
    · have hl : HasDerivWithinAt (fun σ : ℝ => (σ - a) • ((z a).2 - (z' a).2))
          ((1 : ℝ) • ((z a).2 - (z' a).2)) (Icc a s) σ :=
        ((hasDerivWithinAt_id σ _).sub_const a).smul_const _
      rw [one_smul] at hl
      exact ((hasDerivWithinAt_fst' ((hz σ (hsub hσ)).mono hsub)).sub
        (hasDerivWithinAt_fst' ((hz' σ (hsub hσ)).mono hsub))).sub hl
    · refine (hvel σ (Ico_subset_Icc_self hσ)).trans ?_
      exact mul_le_mul_of_nonneg_left (by rw [hr]; linarith [hσ.2]) hm0
  simp only [sub_self, zero_smul, sub_zero, hpos] at hposn
  rw [← hr] at hposn
  -- conclusion
  have hmr : m * r * r ≤ r / 2 * c := by
    have : m * r * r = r * c * (K * r * exp (Kp * r)) := by rw [hm]; ring
    rw [this]
    calc r * c * (K * r * exp (Kp * r)) ≤ r * c * (1 / 2) :=
          mul_le_mul_of_nonneg_left hsmall (by positivity)
      _ = r / 2 * c := by ring
  have htri : ‖r • ((z a).2 - (z' a).2)‖ ≤
      ‖(z s).1 - (z' s).1 - r • ((z a).2 - (z' a).2)‖ + ‖(z s).1 - (z' s).1‖ := by
    have := norm_sub_le ((z s).1 - (z' s).1) ((z s).1 - (z' s).1 - r • ((z a).2 - (z' a).2))
    rw [sub_sub_cancel] at this
    linarith
  rw [norm_smul, Real.norm_of_nonneg hr0] at htri
  rw [← hc] at htri
  nlinarith

/-- **Displacement** (l.4157): `|X(a+r) - X(a)| ≤ r (|V(a)| + M r)` when `|F| ≤ M` along the
trajectory. -/
theorem pos_displacement_le {F : ℝ → E → E} {a b : ℝ} {z : ℝ → E × E}
    (hz : ∀ s ∈ Icc a b, HasDerivWithinAt z ((z s).2, F s (z s).1) (Icc a b) s) {M : ℝ}
    (hM : ∀ s ∈ Icc a b, ‖F s (z s).1‖ ≤ M) {s : ℝ} (hs : s ∈ Icc a b) :
    ‖(z s).1 - (z a).1‖ ≤ (s - a) * (‖(z a).2‖ + M * (s - a)) := by
  have hsub : Icc a s ⊆ Icc a b := Icc_subset_Icc_right hs.2
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM a (left_mem_Icc.2 (hs.1.trans hs.2)))
  have hvel : ∀ σ ∈ Icc a s, ‖(z σ).2 - (z a).2‖ ≤ M * (σ - a) :=
    norm_image_sub_le_of_norm_deriv_le_segment' (f := fun σ => (z σ).2)
      (fun σ hσ => hasDerivWithinAt_snd' ((hz σ (hsub hσ)).mono hsub))
      (fun σ hσ => hM σ (hsub (Ico_subset_Icc_self hσ)))
  have h := norm_image_sub_le_of_norm_deriv_le_segment' (f := fun σ => (z σ).1)
    (f' := fun σ => (z σ).2) (C := ‖(z a).2‖ + M * (s - a))
    (fun σ hσ => hasDerivWithinAt_fst' ((hz σ (hsub hσ)).mono hsub))
    (fun σ hσ => by
      have h1 := hvel σ (Ico_subset_Icc_self hσ)
      have h2 : ‖(z σ).2‖ ≤ ‖(z σ).2 - (z a).2‖ + ‖(z a).2‖ := norm_le_norm_sub_add _ _
      have h3 : M * (σ - a) ≤ M * (s - a) := mul_le_mul_of_nonneg_left (by linarith [hσ.2]) hM0
      linarith) s (right_mem_Icc.2 hs.1)
  simpa [mul_comm] using h

end TwoTimeFlow

end KineticRiesz.Impl.LaneF
