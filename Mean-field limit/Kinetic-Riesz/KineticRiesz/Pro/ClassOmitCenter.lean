module
public import KineticRiesz.Pro.ClassOmitDyad
public import KineticRiesz.Pro.ClassDiff
public import KineticRiesz.Pro.ClassForceSingle
set_option autoImplicit false
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
namespace KineticRiesz.Pro.Class
open KineticRiesz KineticRiesz.LaneF KineticRiesz.Impl.LaneF
open KineticRiesz.Impl.LaneE.Criterion KineticRiesz.Impl.LaneA.ThClassStab
variable {d n q N : ℕ} {hq : 2*q ≤ d} {side : Fin n → Fin q → ℕ}

open KineticRiesz.Impl.LaneA.LemEstPicClass KineticRiesz.Impl.LaneA.ThClass
variable {T Tst s c₀ b r L : ℝ} {h f₀ : Phase d → ℝ} {ζ : Pos d → ℝ}
  {Ψ : Fin n → ℝ → ℝ → Phase d → Phase d} {Q : ℝ → Config d n → ℝ}

open KineticRiesz.Impl.LaneP.LemEst KineticRiesz.Impl.LaneA
variable {φ φf χ : ℝ → ℝ} {bst t H : ℝ}

theorem omit_center_bound {μ : Measure (Phase d)} [IsProbabilityMeasure μ]
    {w W C : ℝ} (hw : 0 ≤ w) (hw' : w ≤ W) (hC : 0 ≤ C)
    (S : Finset ℕ) (J Jf : Phase d → Pos d) (F : ℕ → Phase d → Pos d)
    (hJ : Integrable J μ) (hj : Integrable Jf μ) (hF : ∀ k ∈ S, Integrable (F k) μ)
    (hr : ∫⁻ y, ENNReal.ofReal ‖J y - Jf y - ∑ k ∈ S, F k y‖ ∂μ ≤ ENNReal.ofReal C) :
    ∫⁻ y, ENNReal.ofReal ‖w • (J y - ∫ z, J z ∂μ) - w • (Jf y - ∫ z, Jf z ∂μ) -
      ∑ k ∈ S, w • (F k y - ∫ z, F k z ∂μ)‖ ∂μ ≤ ENNReal.ofReal (W * (C+C)) := by
  let R := fun y => J y - Jf y - ∑ k ∈ S, F k y
  have hi : Integrable R μ := (hJ.sub hj).sub (integrable_finsetSum S hF)
  have he (y) : w • (J y - ∫ z, J z ∂μ) - w • (Jf y - ∫ z, Jf z ∂μ) -
      ∑ k ∈ S, w • (F k y - ∫ z, F k z ∂μ) = w • (R y - ∫ z, R z ∂μ) := by
    unfold R
    rw [integral_sub (hJ.sub' hj) (integrable_finsetSum S hF),integral_sub hJ hj,
      integral_finsetSum S hF,← Finset.smul_sum,Finset.sum_sub_distrib,← smul_sub,← smul_sub]
    congr 1
    abel
  have hc : ‖∫ z, R z ∂μ‖ ≤ C :=
    (norm_integral_le_lintegral_norm _).trans (ENNReal.toReal_le_of_le_ofReal hC hr)
  simp_rw [he,norm_smul,Real.norm_of_nonneg hw]
  have hW := hw.trans hw'
  refine le_trans (lintegral_mono (g := fun y => ENNReal.ofReal (W * (‖R y‖ + C))) ?_) ?_
  · intro y
    exact ENNReal.ofReal_le_ofReal (mul_le_mul hw'
      ((norm_sub_le _ _).trans (add_le_add le_rfl hc)) (norm_nonneg _) hW)
  simp_rw [ENNReal.ofReal_mul hW,ENNReal.ofReal_add (norm_nonneg _) hC]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,lintegral_add_right _ measurable_const,
    lintegral_const,measure_univ,mul_one,ENNReal.ofReal_add hC hC]
  exact mul_le_mul' le_rfl (add_le_add hr le_rfl)

theorem omit_far_raw (hq : 2*q ≤ d) (hs : 0 ≤ s)
    {K : Set (Pos d)} (hK : IsCompact K) {ψ : ℝ → ℝ}
    (hc : Continuous ψ) (hψ : ∃ δ, 0 < δ ∧ ∀ t < δ, ψ t = 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ K, ∀ y ∈ K, ‖dyadicPiece s q hq ψ 1 x y‖ ≤ C := by
  obtain ⟨δ,hδ,hzero⟩ := hψ
  obtain ⟨B,hB⟩ := (hK.prod hK).exists_bound_of_continuousOn
    (hc.comp (continuous_gridDist q hq)).continuousOn
  refine ⟨|B| * (max 1 (angleMass q) * δ ^ (-(s+1))),by positivity,?_⟩
  intro x hx y hy
  unfold dyadicPiece
  rw [div_one]
  rcases lt_or_ge (gridDist q hq x y) δ with h|h
  · rw [hzero _ h,zero_smul,norm_zero]; positivity
  rw [norm_smul]
  exact mul_le_mul ((hB (x,y) ⟨hx,hy⟩).trans (le_abs_self _))
    (jr_norm hs hδ h (fun _ => 1)).2 (norm_nonneg _) (abs_nonneg _)

#print axioms omit_center_bound
#print axioms omit_far_raw
end KineticRiesz.Pro.Class
