module
public import KineticRiesz.Frozen.LaneC.EasyHyp
public import KineticRiesz.Frozen.Shared.IsAdmissibleWeight
public import KineticRiesz.Frozen.Shared.IsProbDensity
public import Mathlib.Analysis.Calculus.ContDiff.RCLike
public import Mathlib.Topology.MetricSpace.Holder
public import Mathlib.Tactic
set_option autoImplicit false
@[expose] public section
noncomputable section
namespace KineticRiesz.Impl.LaneH.SlowUltra
open KineticRiesz
open scoped ContDiff NNReal ENNReal
variable {d : ℕ}

theorem compact_smooth_isCb2Half {g : Phase d → ℝ} (hg : ContDiff ℝ ∞ g) (hc : HasCompactSupport g) :
    IsCb2Half d g := by
  have hg₁ := hg.continuous_fderiv (by simp)
  have hg₂ := hg.continuous_iteratedFDeriv (m := 2) (by simp)
  have hg₃ := hg.continuous_iteratedFDeriv (m := 3) (by simp)
  obtain ⟨B₀,hB₀⟩ := hg.continuous.bounded_above_of_compact_support hc
  obtain ⟨B₁,hB₁⟩ := hg₁.bounded_above_of_compact_support (hc.fderiv (𝕜 := ℝ))
  obtain ⟨B₂,hB₂⟩ := hg₂.bounded_above_of_compact_support (hc.iteratedFDeriv (𝕜 := ℝ) 2)
  obtain ⟨B₃,hB₃⟩ := hg₃.bounded_above_of_compact_support (hc.iteratedFDeriv (𝕜 := ℝ) 3)
  let B := max B₀ (max B₁ B₂)
  have hB2 : 0 ≤ B₂ := (norm_nonneg _).trans (hB₂ 0)
  have hB3 : 0 ≤ B₃ := (norm_nonneg _).trans (hB₃ 0)
  refine ⟨hg.of_le (by simp),⟨B,fun z => ?_⟩,?_⟩
  · exact ⟨(Real.norm_eq_abs _ ▸ hB₀ z).trans (le_max_left _ _),
      (hB₁ z).trans ((le_max_left _ _).trans (le_max_right _ _)),
      (hB₂ z).trans ((le_max_right _ _).trans (le_max_right _ _))⟩
  · let K : ℝ≥0 := ⟨B₃,hB3⟩
    let M : ℝ≥0 := ⟨2*B₂,by positivity⟩
    have hL : LipschitzWith K (iteratedFDeriv ℝ 2 g) := by
      refine lipschitzWith_of_nnnorm_fderiv_le
        (hg.differentiable_iteratedFDeriv (m := 2) (WithTop.coe_lt_coe.mpr (ENat.natCast_lt_top 2))) fun x => ?_
      change ‖fderiv ℝ (iteratedFDeriv ℝ 2 g) x‖ ≤ B₃
      rw [norm_fderiv_iteratedFDeriv]
      exact hB₃ x
    have hB : HolderWith M 0 (iteratedFDeriv ℝ 2 g) := by
      intro x y
      simp only [NNReal.coe_zero,ENNReal.rpow_zero,mul_one]
      rw [edist_dist,← ENNReal.ofReal_coe_nnreal,ENNReal.ofReal_le_ofReal_iff (by positivity),dist_eq_norm]
      change ‖iteratedFDeriv ℝ 2 g x-iteratedFDeriv ℝ 2 g y‖ ≤ 2*B₂
      exact (norm_sub_le _ _).trans (by linarith [hB₂ x,hB₂ y])
    exact ⟨max M K,HolderWith.of_le_of_le hB hL.holderWith (by norm_num) (by norm_num)⟩

/-- The original smooth compact initial law has the normalized C^(2,1/2)
factor required by the already proved easy-to-length criterion. Thus no
need to reopen the packet-specific vacuum construction. -/
theorem easyHyp_compact_smooth {w f : Phase d → ℝ} (hw : ∀ z, 0 < w z)
    (hws : ContDiff ℝ ∞ w) (hf : IsProbDensity f) (hfs : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) :
    EasyHyp d w f := by
  let g := fun z => f z / w z
  have hg : ContDiff ℝ ∞ g := hfs.div hws (fun z => (hw z).ne')
  have hk : HasCompactSupport g := by
    rw [hasCompactSupport_iff_eventuallyEq] at hc ⊢
    exact hc.mono fun z hz => by simp only [g,hz,Pi.zero_apply,zero_div]
  refine ⟨g,(fun z => div_nonneg (hf.1 z) (hw z).le),compact_smooth_isCb2Half hg hk,fun z => ?_,hf.2.2⟩
  dsimp [g]
  field_simp [(hw z).ne']

end KineticRiesz.Impl.LaneH.SlowUltra
