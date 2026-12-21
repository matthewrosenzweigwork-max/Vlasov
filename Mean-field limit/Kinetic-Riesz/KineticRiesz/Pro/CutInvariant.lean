module
public import KineticRiesz.Pro.CutSlice

/-! Rotation invariance and transverse separation of a normalized cut (lines 5354–5382). -/

set_option autoImplicit false
@[expose] public section
namespace KineticRiesz.Impl.LaneE.C4
open MeasureTheory Set
open LaneA.LemEst
open scoped NNReal ENNReal RealInnerProductSpace
variable {d q : ℕ}

theorem norm_pvec_squared (hq : 2 * q ≤ d) (k : Fin q) (y : Pos d) :
    ‖pvec hq k y‖ ^ 2 = y.ofLp (ixA hq k) ^ 2 + y.ofLp (ixB hq k) ^ 2 := by
  have hx (x : Pos d) : ⟪x, pvec hq k y⟫ =
      y.ofLp (ixA hq k) * x.ofLp (ixA hq k) + y.ofLp (ixB hq k) * x.ofLp (ixB hq k) := by
    simp only [pvec, inner_add_right, real_inner_smul_right, EuclideanSpace.inner_single_right,
      one_mul, RCLike.conj_to_real]
  rw [← real_inner_self_eq_norm_sq, hx, pvec_ofLp_ixA, pvec_ofLp_ixB, sq, sq]

theorem pvec_rot_squared (hq : 2 * q ≤ d) (k : Fin q) (α : Fin q → ℝ) (y : Pos d) :
    ‖pvec hq k (planeRotation q hq α y)‖ ^ 2 = ‖pvec hq k y‖ ^ 2 := by
  rw [norm_pvec_squared, norm_pvec_squared]
  unfold ixA ixB
  rw [planeRotation_even', planeRotation_odd']
  linear_combination (y.ofLp ⟨2 * k.val, by omega⟩ ^ 2 + y.ofLp ⟨2 * k.val + 1, by omega⟩ ^ 2) *
    Real.sin_sq_add_cos_sq (α k)

theorem transCut_rot (hq : 2 * q ≤ d) (δ : ℝ) (α : Fin q → ℝ) (z : Phase d) :
    transCut q hq δ (phaseRotation q hq α z) = transCut q hq δ z := by
  simp only [transCut, tFac, planeSq, phaseRotation, pvec_rot_squared]

theorem transverse_gap (hq : 2 * q ≤ d) {δ : ℝ} (hδ : 0 < δ) {z : Phase d}
    (hz : transCut q hq δ z ≠ 0) (k : Fin q) :
    δ ^ 2 ≤ ‖pvec hq k z.1‖ ^ 2 + ‖pvec hq k z.2‖ ^ 2 := by
  have hc : tFac hq δ k z ≠ 0 := fun h => hz (Finset.prod_eq_zero (Finset.mem_univ k) h)
  have h := psi_pos_iff.mp (lt_of_le_of_ne (psi_nonneg _) hc.symm)
  exact ((one_lt_div (by positivity : 0 < δ ^ 2)).mp h).le

theorem normalized_cut {B F : Phase d → ℝ}
    (hF : IsProbDensity F) (hFs : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) F) (hFc : HasCompactSupport F)
    (hB : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) B) (hB0 : ∀ z, 0 ≤ B z)
    {m : ℝ} (hm : 0 < m) (heq : m = ∫ z, B z * F z) :
    let G := fun z => B z * F z / m
    IsProbDensity G ∧ ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) G ∧ HasCompactSupport G := by
  have hBc : HasCompactSupport (fun z => B z * F z) := hFc.mul_left
  have hFi : Integrable (fun z => B z * F z) := (hB.continuous.mul hFs.continuous).integrable_of_hasCompactSupport hBc
  refine ⟨⟨fun z => div_nonneg (mul_nonneg (hB0 z) (hF.1 z)) hm.le,
    hFi.div_const m, ?_⟩, (hB.mul hFs).div_const m, ?_⟩
  · rw [integral_div, ← heq, div_self hm.ne']
  · exact hBc.comp_left (g := fun t => t / m) (zero_div m)

end KineticRiesz.Impl.LaneE.C4
