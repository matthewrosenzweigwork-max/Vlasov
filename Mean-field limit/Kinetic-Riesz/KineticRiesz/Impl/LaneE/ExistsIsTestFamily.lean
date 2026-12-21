module

public import KineticRiesz.Frozen.LaneE.PhaseE
public import KineticRiesz.Frozen.LaneE.IsPhaseCutoff
public import KineticRiesz.Frozen.LaneE.IsSmoothTruncation
public import KineticRiesz.Frozen.LaneE.IsTestFamily

/-!
# Provider for `KineticRiesz.exists_isTestFamily` (Lane E)

Exports `KineticRiesz.Impl.LaneE.exists_isTestFamily`. Imported only by the frozen anchor.
-/

set_option autoImplicit false

@[expose] public section

noncomputable section

open MeasureTheory Set Filter Topology Metric SchwartzMap
open scoped ENNReal NNReal ContDiff

namespace KineticRiesz.Impl.LaneE

open KineticRiesz.Fluct

theorem exists_isTestFamily {d : ℕ} {ψ : Phase d → ℝ} (hψ : IsPhaseCutoff ψ)
    {Kl : ℕ → Pos d → Pos d} {χ : Pos d → ℝ} {K : Pos d → Pos d}
    (hKl : IsSmoothTruncation K χ Kl) :
    ∃ φ : ℕ → ℝ → Pos d → Fin d → 𝓢(PhaseE d, ℂ), IsTestFamily ψ Kl φ := by
  have hψc : HasCompactSupport ψ := by
    refine (isCompact_closedBall (0 : Phase d) 2).of_isClosed_subset (isClosed_tsupport ψ)
      (fun z hz => ?_)
    have h := hψ.2.2.2 hz
    simp only [mem_ofPred_eq] at h
    rw [mem_closedBall_zero_iff, norm_prod_le_iff]
    constructor
    · refine le_trans ?_ h
      rw [Real.le_sqrt (norm_nonneg _) (by positivity)]
      nlinarith [sq_nonneg ‖z.2‖]
    · refine le_trans ?_ h
      rw [Real.le_sqrt (norm_nonneg _) (by positivity)]
      nlinarith [sq_nonneg ‖z.1‖]
  set F0 : ℕ → ℝ → Pos d → Fin d → Phase d → ℝ := fun n R y c z =>
    ψ (R⁻¹ • z) * (Kl n (y - z.1)).ofLp c with hF0
  have hF0s : ∀ n R y c, ContDiff ℝ ∞ (F0 n R y c) := fun n R y c =>
    (hψ.1.comp (contDiff_const_smul _)).mul
      ((EuclideanSpace.proj c : Pos d →L[ℝ] ℝ).contDiff.comp
        ((hKl n).1.comp (contDiff_const.sub contDiff_fst)))
  have hF0c : ∀ n (R : ℝ), 0 < R → ∀ y c, HasCompactSupport (F0 n R y c) := by
    intro n R hR y c
    have h1 : HasCompactSupport (ψ ∘ Homeomorph.smulOfNeZero R⁻¹ (inv_ne_zero hR.ne')) :=
      hψc.comp_homeomorph _
    exact h1.mul_right
  set G : ℕ → ℝ → Pos d → Fin d → PhaseE d → ℂ := fun n R y c e =>
    ((F0 n R y c ((toE d).symm e) : ℝ) : ℂ) with hG
  have hGs : ∀ n R y c, ContDiff ℝ ∞ (G n R y c) := fun n R y c =>
    Complex.ofRealCLM.contDiff.comp ((hF0s n R y c).comp (toE d).symm.contDiff)
  have hGc : ∀ n (R : ℝ), 0 < R → ∀ y c, HasCompactSupport (G n R y c) := by
    intro n R hR y c
    have h1 : HasCompactSupport (F0 n R y c ∘ (toE d).symm.toHomeomorph) :=
      (hF0c n R hR y c).comp_homeomorph _
    exact h1.comp_left (g := fun r : ℝ => (r : ℂ)) Complex.ofReal_zero
  refine ⟨fun n R y c => if h : 0 < R then (hGc n R h y c).toSchwartzMap (hGs n R y c) else 0,
    fun n R hR y c z => ?_⟩
  simp only [dite_eq_left hR]
  show G n R y c (toE d z) = _
  simp [hG, hF0]

end KineticRiesz.Impl.LaneE
