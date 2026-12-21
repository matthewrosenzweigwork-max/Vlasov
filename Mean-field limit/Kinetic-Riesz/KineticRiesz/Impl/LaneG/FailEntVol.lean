module

public import KineticRiesz.Impl.LaneG.FailEntInternal

/-!
# th:failure (iv), node Fiv2 (part d4-4): volume of the one-pair support `T₁` (lane F)

Source: sec:jointentropy, l.6434-6437 and l.6453-6455: "each group has `m-1` relative positions at
scale `N^{-1/s}` ... the total volume of the central support is at most `C^N M_N N^{-d(m-1)n/s}`."

For pairs the per-group carrier of `internalGrp_le` is
`castCfg⁻¹ finTwoArrow⁻¹ pmInv⁻¹ (U ×ˢ smulFst L⁻¹ K)` (centre/boost in `U`, scaled relative phase
in `K`, `L = N^{1/s}`); its volume is `2^{2d} vol(U) L^{-d} vol(K)`.

UNCONDITIONAL. Proof-internal helpers for th:failure; no frozen statement.
-/

set_option autoImplicit false

public section
noncomputable section

namespace KineticRiesz.Impl.LaneG.FailEnt

open MeasureTheory Set KineticRiesz KineticRiesz.LaneG KineticRiesz.Impl.LaneG.Failure
open scoped ENNReal

variable {d : ℕ}

theorem volume_castCfg_preimage {a b : ℕ} (h : a = b) (B : Set (Config d b)) :
    volume (castCfg h ⁻¹' B) = volume B := by
  subst h
  have : castCfg (d := d) (rfl : a = a) = id := funext castCfg_rfl
  rw [this, preimage_id]

theorem volume_pmInv_preimage {X : Set (Phase d × Phase d)} (hX : MeasurableSet X) :
    volume (pmInv ⁻¹' X) = ENNReal.ofReal ((2 : ℝ) ^ (2 * d)) * volume X := by
  have h := congrArg (fun μ : Measure (Phase d × Phase d) => μ (pmInv ⁻¹' X)) (map_volume_pm (d := d))
  rw [Measure.map_apply measurable_pmMap (measurable_pmInv hX), Measure.smul_apply, smul_eq_mul,
    ← preimage_comp] at h
  have hid : pmInv ∘ pmMap (d := d) = id := funext pmInv_pmMap
  rw [hid, preimage_id] at h
  rw [h, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity), mul_inv_cancel₀ (by positivity),
    ENNReal.ofReal_one, one_mul]

theorem volume_smulFst_preimage {L : ℝ} (hL : 0 < L) {K : Set (Phase d)} (hK : MeasurableSet K) :
    volume (smulFst L ⁻¹' K) = ENNReal.ofReal (L ^ d)⁻¹ * volume K := by
  have h := congrArg (fun μ : Measure (Phase d) => μ K) (map_volume_smulFst (d := d) hL)
  rw [Measure.map_apply (measurable_smulFst L) hK, Measure.smul_apply, smul_eq_mul] at h
  exact h

/-- Volume of the one-pair carrier. -/
theorem volume_pairCarrier (hd : 2 ≤ d) {U K : Set (Phase d)} (hU : MeasurableSet U)
    (hK : MeasurableSet K) {L : ℝ} (hL : 0 < L) :
    volume (castCfg (grpSize_two hd) ⁻¹' (MeasurableEquiv.finTwoArrow ⁻¹'
      (pmInv ⁻¹' (U ×ˢ (smulFst L ⁻¹' K))))) =
      ENNReal.ofReal ((2 : ℝ) ^ (2 * d)) * (volume U * (ENNReal.ofReal (L ^ d)⁻¹ * volume K)) := by
  have hUK : MeasurableSet (U ×ˢ (smulFst L ⁻¹' K)) := hU.prod (measurable_smulFst L hK)
  have hP : MeasurableSet (pmInv ⁻¹' (U ×ˢ (smulFst L ⁻¹' K))) := measurable_pmInv hUK
  rw [volume_castCfg_preimage,
    (volume_preserving_finTwoArrow (Phase d)).measure_preimage hP.nullMeasurableSet,
    volume_pmInv_preimage hUK, Measure.volume_eq_prod, Measure.prod_prod,
    volume_smulFst_preimage hL hK]

end KineticRiesz.Impl.LaneG.FailEnt
