module
public import KineticRiesz.Pro.MainPFamily

/-! Uniform local Lipschitz estimates in the state, with continuous parameters. -/
set_option autoImplicit false
@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal
namespace KineticRiesz.Pro.MainC
open KineticRiesz.LaneC.Sec2 KineticRiesz.Impl.LaneC.LemPairAux
open KineticRiesz.Impl.LaneB.Vacuum KineticRiesz.Impl.LaneC.LemFieldderAux
open KineticRiesz.Exponents
variable {d N : ℕ} {K : Pos d → Pos d} {w f₀ : Phase d → ℝ}
    {f : ℝ → Phase d → ℝ} {Φ : ℝ → Phase d → Phase d}
    {χ : Pos d → ℝ} {a₀ : Phase d → ℝ} {ψ : ℝ → ℝ}
    {r₀ M δ α r b h t u : ℝ} {T : ℝ≥0}
    {Zf : Icc (0 : ℝ) T → Icc (0 : ℝ) T → Phase d → Phase d}

namespace Fine

variable {A B : Type*} [TopologicalSpace A] [TopologicalSpace B]
    {X Y V : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup V] [NormedSpace ℝ V]

namespace Family

variable {g : A × ℝ → X → Y} [CompleteSpace Y]

theorem fromZero (hg : Family g) {u : A → X → ℝ} (hu : Family u) :
    Family fun a x => ∫ w in 0..u a x, g (a,w) x := by
  have hc (a : A) (x : X) : Continuous fun w => g (a,w) x :=
    hg.cont.comp ((continuous_const.prodMk continuous_id).prodMk continuous_const)
  refine ⟨intervalIntegral.continuous_parametric_intervalIntegral_of_continuous (μ := volume)
    (f := fun (p : A × X) w => g (p.1,w) p.2) (a₀ := 0) (hg.cont.comp (((continuous_fst.comp continuous_fst).prodMk continuous_snd).prodMk
      (continuous_snd.comp continuous_fst))) hu.cont, fun U hU S hS => ?_⟩
  obtain ⟨D,hD⟩ := hu.lip _ hU _ hS
  obtain ⟨B,hB⟩ := (hU.prod hS).exists_bound_of_continuousOn hu.cont.continuousOn
  have hm (a) (ha : a ∈ U) (x) (hx : x ∈ S) : u a x ∈ Icc (-|B|) |B| :=
    abs_le.mp ((hB (a,x) ⟨ha,hx⟩).trans (le_abs_self B))
  have hI : IsCompact (U ×ˢ Icc (-|B|) |B|) := hU.prod isCompact_Icc
  obtain ⟨M,hM⟩ := (hI.prod hS).exists_bound_of_continuousOn hg.cont.continuousOn
  obtain ⟨L,hL⟩ := hg.lip _ hI _ hS
  refine ⟨⟨|M| * D + L * |B|,by positivity⟩,fun a ha =>
    LipschitzOnWith.of_dist_le_mul fun x hx y hy => ?_⟩
  have h0 : 0 ∈ Icc (-|B|) |B| := ⟨neg_nonpos.mpr (abs_nonneg _),abs_nonneg _⟩
  have hs {b c} (hb : b ∈ Icc (-|B|) |B|) (hc : c ∈ Icc (-|B|) |B|) :
      uIcc b c ⊆ Icc (-|B|) |B| := uIcc_subset_Icc hb hc
  have h1 : ‖(∫ w in 0..u a x, g (a,w) x) - ∫ w in 0..u a y, g (a,w) x‖ ≤
      |M| * D * dist x y := by
    rw [intervalIntegral.integral_interval_sub_left ((hc a x).intervalIntegrable _ _)
      ((hc a x).intervalIntegrable _ _)]
    have hh (w : ℝ) (hw : w ∈ uIoc (u a y) (u a x)) : ‖g (a,w) x‖ ≤ |M| :=
      (hM ((a,w),x) ⟨⟨ha, hs (hm a ha y hy) (hm a ha x hx) (uIoc_subset_uIcc hw)⟩,hx⟩).trans
        (le_abs_self _)
    refine (intervalIntegral.norm_integral_le_of_norm_le_const hh).trans ?_
    rw [← Real.dist_eq,mul_assoc]
    exact mul_le_mul_of_nonneg_left ((hD _ ha).dist_le_mul _ hx _ hy) (abs_nonneg _)
  have h2 : ‖(∫ w in 0..u a y, g (a,w) x) - ∫ w in 0..u a y, g (a,w) y‖ ≤
      L * |B| * dist x y := by
    rw [← intervalIntegral.integral_sub ((hc a x).intervalIntegrable _ _)
      ((hc a y).intervalIntegrable _ _)]
    have hh (w : ℝ) (hw : w ∈ uIoc 0 (u a y)) :
        ‖g (a,w) x - g (a,w) y‖ ≤ L * dist x y := by
      rw [← dist_eq_norm]
      exact (hL (a,w) ⟨ha,hs h0 (hm a ha y hy) (uIoc_subset_uIcc hw)⟩).dist_le_mul _ hx _ hy
    refine (intervalIntegral.norm_integral_le_of_norm_le_const hh).trans ?_
    rw [sub_zero,mul_right_comm (L:ℝ)]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (abs_le.mpr (hm a ha y hy)) L.2) dist_nonneg
  rw [dist_eq_norm]
  change _ ≤ (|M| * (D:ℝ) + L * |B|) * dist x y
  rw [add_mul]
  exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add h1 h2)

theorem integral (hg : Family g) {u v : A → X → ℝ} (hu : Family u) (hv : Family v) :
    Family fun a x => ∫ w in u a x..v a x, g (a,w) x := by
  have he : (fun a x => ∫ w in u a x..v a x, g (a,w) x) =
      fun a x => (∫ w in 0..v a x, g (a,w) x) - ∫ w in 0..u a x, g (a,w) x := by
    funext a x
    have hc : Continuous fun w => g (a,w) x :=
      hg.cont.comp ((continuous_const.prodMk continuous_id).prodMk continuous_const)
    exact (intervalIntegral.integral_interval_sub_left (hc.intervalIntegrable _ _)
      (hc.intervalIntegrable _ _)).symm
  rw [he]
  exact (hg.fromZero hv).sub (hg.fromZero hu)

#print axioms integral
end Family
end Fine
end KineticRiesz.Pro.MainC
