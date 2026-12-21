module

public import KineticRiesz.Impl.LaneE.X5aInf
public import Mathlib.Analysis.Calculus.ContDiff.Convolution
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.Haar.Unique

/-!
# th:main approximation chain, X5a.3 (source l.9181-9182, 9189-9190)

"Convolve with a smooth radial probability kernel supported in the ball of radius `j⁻²` and subtract
`1/j`. The result is at most `h_j`." The kernel is the product of two Euclidean-radial bumps in `x` and
`v`, so it is invariant under the plane rotations, which act as linear isometries on both factors.
Its support lies in the ball of radius `r` of `Phase d`. For an `L`-Lipschitz `h` the mollification
differs from `h` by at most `L r`.
-/

set_option autoImplicit false

@[expose] public section

namespace KineticRiesz.Impl.LaneE.X5a

open Set MeasureTheory Filter Topology Metric
open scoped ENNReal NNReal Convolution

variable {d : ℕ}

/-! ### Rotations as measure-preserving maps -/

/-- `O_α` as a linear isometry equivalence of `Pos d`. -/
noncomputable def rotLIE (q : ℕ) (hq : 2 * q ≤ d) (α : Fin q → ℝ) : Pos d ≃ₗᵢ[ℝ] Pos d where
  toFun := planeRotation q hq α
  invFun := planeRotation q hq (-α)
  map_add' x y := (LaneF.rotCLM q hq α).map_add x y
  map_smul' c x := (LaneF.rotCLM q hq α).map_smul c x
  left_inv := planeRotation_neg_apply q hq α
  right_inv x := by simpa using planeRotation_neg_apply q hq (-α) x
  norm_map' := LaneF.norm_planeRotation q hq α

/-- The phase rotation as a measurable equivalence. -/
noncomputable def rotME (q : ℕ) (hq : 2 * q ≤ d) (α : Fin q → ℝ) : Phase d ≃ᵐ Phase d :=
  MeasurableEquiv.prodCongr (rotLIE q hq α).toHomeomorph.toMeasurableEquiv
    (rotLIE q hq α).toHomeomorph.toMeasurableEquiv

theorem rotME_apply (q : ℕ) (hq : 2 * q ≤ d) (α : Fin q → ℝ) (z : Phase d) :
    rotME q hq α z = phaseRotation q hq α z := rfl

theorem measurePreserving_rotME (q : ℕ) (hq : 2 * q ≤ d) (α : Fin q → ℝ) :
    MeasurePreserving (rotME q hq α) volume volume :=
  (rotLIE q hq α).measurePreserving.prod (rotLIE q hq α).measurePreserving

theorem phaseRotation_sub (q : ℕ) (hq : 2 * q ≤ d) (α : Fin q → ℝ) (z w : Phase d) :
    phaseRotation q hq α (z - w) = phaseRotation q hq α z - phaseRotation q hq α w := by
  simp only [phaseRotation, Prod.fst_sub, Prod.snd_sub]
  exact Prod.ext ((rotLIE q hq α).map_sub z.1 w.1) ((rotLIE q hq α).map_sub z.2 w.2)

/-! ### The kernel -/

/-- Radial factor `x ↦ smoothTransition (1 - |x|²/r²)`, positive exactly on `|x| < r`. -/
noncomputable def radK (r : ℝ) (x : Pos d) : ℝ := Real.smoothTransition (1 - ‖x‖ ^ 2 / r ^ 2)

/-- Unnormalized kernel on `Phase d`. -/
noncomputable def kerRaw (r : ℝ) (z : Phase d) : ℝ := radK r z.1 * radK r z.2

/-- The probability kernel of radius `r`. -/
noncomputable def ker (r : ℝ) (z : Phase d) : ℝ := kerRaw r z / ∫ w : Phase d, kerRaw r w

theorem radK_nonneg (r : ℝ) (x : Pos d) : 0 ≤ radK r x := Real.smoothTransition.nonneg _

theorem radK_eq_zero {r : ℝ} (hr : 0 < r) {x : Pos d} (hx : r ≤ ‖x‖) : radK r x = 0 := by
  refine Real.smoothTransition.zero_of_nonpos ?_
  have hr2 : 0 < r ^ 2 := by positivity
  have : r ^ 2 ≤ ‖x‖ ^ 2 := by gcongr
  rw [sub_nonpos, le_div_iff₀ hr2]; linarith

theorem contDiff_radK (r : ℝ) : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (radK (d := d) r) :=
  Real.smoothTransition.contDiff.comp (contDiff_const.sub ((contDiff_norm_sq ℝ).div_const _))

theorem radK_planeRotation (r : ℝ) (q : ℕ) (hq : 2 * q ≤ d) (α : Fin q → ℝ) (x : Pos d) :
    radK r (planeRotation q hq α x) = radK r x := by
  simp only [radK, LaneF.norm_planeRotation]

theorem kerRaw_nonneg (r : ℝ) (z : Phase d) : 0 ≤ kerRaw r z :=
  mul_nonneg (radK_nonneg r _) (radK_nonneg r _)

theorem kerRaw_eq_zero {r : ℝ} (hr : 0 < r) {z : Phase d} (hz : r ≤ ‖z‖) : kerRaw r z = 0 := by
  rw [Prod.norm_def] at hz
  rcases le_max_iff.1 hz with h | h
  · simp [kerRaw, radK_eq_zero hr h]
  · simp [kerRaw, radK_eq_zero hr h]

theorem contDiff_kerRaw (r : ℝ) : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (kerRaw (d := d) r) :=
  ((contDiff_radK r).comp contDiff_fst).mul ((contDiff_radK r).comp contDiff_snd)

theorem hasCompactSupport_kerRaw {r : ℝ} (hr : 0 < r) : HasCompactSupport (kerRaw (d := d) r) :=
  HasCompactSupport.intro (isCompact_closedBall (0 : Phase d) r) fun z hz => by
    rw [mem_closedBall_zero_iff, not_le] at hz
    exact kerRaw_eq_zero hr hz.le

theorem integral_kerRaw_pos {r : ℝ} (hr : 0 < r) : 0 < ∫ w, kerRaw (d := d) r w := by
  refine (contDiff_kerRaw r).continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero
    (hasCompactSupport_kerRaw hr) (kerRaw_nonneg r) (x := 0) ?_
  have h1 : radK (d := d) r 0 = 1 := Real.smoothTransition.one_of_one_le (by simp)
  simp [kerRaw, h1]

theorem ker_nonneg (r : ℝ) (z : Phase d) : 0 ≤ ker r z :=
  div_nonneg (kerRaw_nonneg r z) (integral_nonneg (kerRaw_nonneg r))

theorem integral_ker {r : ℝ} (hr : 0 < r) : ∫ w, ker (d := d) r w = 1 := by
  simp only [ker]
  rw [integral_div, div_self (integral_kerRaw_pos hr).ne']

theorem support_ker_subset {r : ℝ} (hr : 0 < r) : Function.support (ker (d := d) r) ⊆ ball 0 r := by
  intro z hz
  rw [mem_ball_zero_iff]
  by_contra h
  exact hz (by simp [ker, kerRaw_eq_zero hr (not_lt.1 h)])

theorem contDiff_ker (r : ℝ) : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (ker (d := d) r) :=
  by unfold ker; exact (contDiff_kerRaw r).div_const _

theorem hasCompactSupport_ker {r : ℝ} (hr : 0 < r) : HasCompactSupport (ker (d := d) r) :=
  HasCompactSupport.intro (isCompact_closedBall (0 : Phase d) r) fun z hz => by
    rw [mem_closedBall_zero_iff, not_le] at hz
    simp [ker, kerRaw_eq_zero hr hz.le]

theorem ker_phaseRotation (r : ℝ) (q : ℕ) (hq : 2 * q ≤ d) (α : Fin q → ℝ) (z : Phase d) :
    ker r (phaseRotation q hq α z) = ker r z := by
  simp only [ker, kerRaw, phaseRotation, radK_planeRotation]

/-! ### Mollification -/

instance instIsAddLeftInvariantPhase : (volume : Measure (Phase d)).IsAddLeftInvariant := by
  rw [Measure.volume_eq_prod]; infer_instance

instance instIsNegInvariantPhase : (volume : Measure (Phase d)).IsNegInvariant := by
  constructor
  rw [Measure.volume_eq_prod]
  change Measure.map (Prod.map (Neg.neg : Pos d → Pos d) Neg.neg) (volume.prod volume) = _
  rw [← Measure.map_prod_map _ _ measurable_neg measurable_neg, Measure.map_neg_eq_self]

/-- `ψ_r ⋆ h`. -/
noncomputable def moll (r : ℝ) (h : Phase d → ℝ) : Phase d → ℝ :=
  ker r ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] h

theorem contDiff_moll {r : ℝ} (hr : 0 < r) {h : Phase d → ℝ} (hh : Continuous h) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (moll r h) :=
  (hasCompactSupport_ker hr).contDiff_convolution_left _ (contDiff_ker r)
    (hh.locallyIntegrable (μ := volume))

theorem dist_moll_le {r : ℝ} (hr : 0 < r) {h : Phase d → ℝ} {L : ℝ≥0} (hL : LipschitzWith L h)
    (z : Phase d) : dist (moll r h z) (h z) ≤ L * r := by
  refine dist_convolution_le (by positivity) (support_ker_subset hr) (ker_nonneg r)
    (integral_ker hr) hL.continuous.aestronglyMeasurable fun x hx => ?_
  refine (hL.dist_le_mul x z).trans ?_
  exact mul_le_mul_of_nonneg_left (mem_ball.1 hx).le L.2

theorem moll_phaseRotation (r : ℝ) {q : ℕ} {hq : 2 * q ≤ d} {h : Phase d → ℝ}
    (hinv : ∀ α z, h (phaseRotation q hq α z) = h z) (α : Fin q → ℝ) (z : Phase d) :
    moll r h (phaseRotation q hq α z) = moll r h z := by
  simp only [moll, convolution_def, ContinuousLinearMap.lsmul_apply, smul_eq_mul]
  have key := (measurePreserving_rotME q hq α).integral_comp'
    (fun t => ker r t * h (phaseRotation q hq α z - t))
  beta_reduce at key
  rw [← key]
  refine integral_congr_ae (Eventually.of_forall fun t => ?_)
  simp only [rotME_apply, ker_phaseRotation, ← phaseRotation_sub, hinv]

/-! ### X5a.3: `m_j = ψ_{j⁻²} ⋆ h_j - 1/j` -/

/-- The smoothed, shifted inf-convolution of l.9181-9182. -/
noncomputable def mSm (g : Phase d → ℝ) (j : ℝ) (z : Phase d) : ℝ :=
  moll (1 / j ^ 2) (infConv g j) z - 1 / j

section mSm

variable {g : Phase d → ℝ} {j : ℝ}

theorem dist_moll_infConv_le (hg : ∀ z, 0 ≤ g z) (hj : 0 < j) (z : Phase d) :
    dist (moll (1 / j ^ 2) (infConv g j) z) (infConv g j z) ≤ 1 / j := by
  have h := dist_moll_le (r := 1 / j ^ 2) (by positivity) (lipschitzWith_infConv hg hj.le) z
  rw [Real.coe_toNNReal _ hj.le] at h
  refine h.trans_eq ?_
  field_simp

theorem contDiff_mSm (hg : ∀ z, 0 ≤ g z) (hj : 0 < j) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (mSm g j) :=
  (contDiff_moll (by positivity) (lipschitzWith_infConv hg hj.le).continuous).sub contDiff_const

theorem mSm_le (hg : ∀ z, 0 ≤ g z) (hj : 0 < j) (z : Phase d) : mSm g j z ≤ infConv g j z := by
  have h := dist_moll_infConv_le hg hj z
  rw [Real.dist_eq, abs_le] at h
  simp only [mSm]; linarith [h.2]

theorem le_mSm (hg : ∀ z, 0 ≤ g z) (hj : 0 < j) (z : Phase d) :
    infConv g j z - 2 / j ≤ mSm g j z := by
  have h := dist_moll_infConv_le hg hj z
  rw [Real.dist_eq, abs_le] at h
  simp only [mSm]
  have : 2 / j = 1 / j + 1 / j := by ring
  linarith [h.1]

theorem mSm_phaseRotation {q : ℕ} {hq : 2 * q ≤ d} (hg : ∀ z, 0 ≤ g z) (hj : 0 < j)
    (hinv : ∀ α z, g (phaseRotation q hq α z) = g z) (α : Fin q → ℝ) (z : Phase d) :
    mSm g j (phaseRotation q hq α z) = mSm g j z := by
  simp only [mSm, moll_phaseRotation _ (infConv_phaseRotation hg hj.le hinv)]

end mSm

end KineticRiesz.Impl.LaneE.X5a
