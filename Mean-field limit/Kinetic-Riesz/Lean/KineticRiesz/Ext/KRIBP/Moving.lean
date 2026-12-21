module
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.Calculus.FDeriv.Measurable

/-! Along the perturbed path, the characteristic through a moving point agrees to
first order with the forcing displacement. Continuity of the field in time is
unnecessary. We use a mean-value estimate on the interval between the two times. -/

set_option autoImplicit false
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Metric Topology
open scoped Interval NNReal
namespace KineticRiesz.Pro.Fluct

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {t a : ℝ}
local notation "I" => Icc (0 : ℝ) t

lemma short_interval_small {F : ℝ × ℝ → ℝ} (ha : a ∈ I)
    (hc : ContinuousOn F (I ×ˢ I)) (hz : F (a,a) = 0)
    {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ b in 𝓝[I] a, ∀ r ∈ [[a,b]], F (r,b) ≤ ε := by
  obtain ⟨δ,hδ,h⟩ := Metric.continuousWithinAt_iff.mp (hc (a,a) ⟨ha,ha⟩) ε he
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (ball_mem_nhds a hδ)]
    with b hb hbδ
  intro r hr
  have hsub : [[a,b]] ⊆ ball a δ := by
    rw [← segment_eq_uIcc]
    exact (convex_ball a δ).segment_subset (mem_ball_self hδ) hbδ
  have hx : dist (r,b) (a,a) < δ := by
    rw [Prod.dist_eq]
    exact max_lt (hsub hr) hbδ
  have hh := h (x := (r,b)) ⟨uIcc_subset_Icc ha hb hr,hb⟩ hx
  rw [hz,dist_zero_right,Real.norm_eq_abs] at hh
  exact (le_abs_self _).trans hh.le

theorem moving_derivative (ha : a ∈ I)
    {x e : ℝ → E} {Y V : ℝ → ℝ → E}
    (hy : ContinuousOn (Function.uncurry Y) (I ×ˢ I))
    (hx : ContinuousOn x I) (he : ContinuousOn e I)
    (hdiag : ∀ b ∈ I, Y b b = x b)
    (hder : ∀ b ∈ I, ∀ r ∈ I,
      HasDerivWithinAt (fun u => Y u b - x u) (V r b - e r) I r)
    {L : ℝ} (hV : ∀ b ∈ I, ∀ r ∈ I, ‖V r b‖ ≤ L * ‖Y r b - x r‖) :
    HasDerivWithinAt (fun b => Y a b) (e a) I a := by
  have hp : ContinuousOn (fun p : ℝ × ℝ => p.1) (I ×ˢ I) := continuous_fst.continuousOn
  have hx' := hx.comp hp (fun _ h => h.1)
  have he' := he.comp hp (fun _ h => h.1)
  let F (p : ℝ × ℝ) := L * ‖Y p.1 p.2 - x p.1‖ + ‖e a - e p.1‖
  have hF : ContinuousOn F (I ×ˢ I) :=
    (continuousOn_const.mul (hy.sub hx').norm).add (continuousOn_const.sub he').norm
  rw [hasDerivWithinAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro ε hε
  filter_upwards [short_interval_small ha hF (by simp [F,hdiag a ha]) hε,
    self_mem_nhdsWithin] with b hb hbI
  let R (r : ℝ) := Y r b - x r + r • e a
  let D (r : ℝ) := V r b - e r + e a
  have hsub := uIcc_subset_Icc ha hbI
  have hD (r : ℝ) (hr : r ∈ [[a,b]]) : HasDerivWithinAt R (D r) [[a,b]] r := by
    have hi : HasDerivWithinAt (fun u : ℝ => u • e a) (e a) I r := by
      simpa using (hasDerivWithinAt_id r I).smul_const (e a)
    exact ((hder b hbI r (hsub hr)).add hi).mono hsub
  have hB (r : ℝ) (hr : r ∈ [[a,b]]) : ‖D r‖ ≤ ε := by
    rw [show D r = V r b + (e a - e r) by unfold D; abel]
    exact (norm_add_le _ _).trans ((add_le_add_left (hV b hbI r (hsub hr)) _).trans (hb r hr))
  have h := (convex_uIcc a b).norm_image_sub_le_of_norm_hasDerivWithin_le
    hD hB right_mem_uIcc left_mem_uIcc
  rw [norm_sub_rev a b] at h
  rw [hdiag a ha]
  refine le_trans (le_of_eq ?_) h
  congr 1
  simp only [R,hdiag b hbI,sub_smul]
  abel

end KineticRiesz.Pro.Fluct
