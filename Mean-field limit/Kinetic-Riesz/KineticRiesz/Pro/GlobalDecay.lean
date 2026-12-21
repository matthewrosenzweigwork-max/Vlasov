module

public import KineticRiesz.Impl.LaneH.Packet.Field
public import KineticRiesz.Impl.LaneH.Packet.Scale
public import KineticRiesz.Impl.LaneN.Packet.Section0
public import KineticRiesz.Impl.LaneH.RemStab.PhaseField

/-! # Pointwise recovery of the physical field and density

Apply P7 on the fixed spatial support of the conformal density. Apply P6
with spatial dilation A ≥ 1. The inverse spatial dilation in the argument
of the field has operator norm at most one, independently of derivative
order. Only the first derivative of the rescaled density needs a uniform
bound to recover the sharp rate of decay of the unmultiplied field.
-/

set_option autoImplicit false
public section

namespace KineticRiesz.Impl.LaneH.Packet

open Set Metric KineticRiesz
open KineticRiesz.Impl.LaneN.Packet (CkB)
open scoped ContDiff

variable {d : ℕ}

theorem field_bound_after_dilation {s R : ℝ}
    (hs : (0 < s ∧ s < d) ∨ (s = 0 ∧ 2 ≤ d)) (hR : 0 ≤ R) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ q : Phase d → ℝ, ContDiff ℝ ∞ q →
      (∀ k L : ℕ, ∃ C : ℝ, ∀ z, ‖z‖ ^ L * ‖iteratedFDeriv ℝ k q z‖ ≤ C) →
      tsupport (spatialDensity q) ⊆ closedBall 0 R →
      ∀ (A : ℝ), 1 ≤ A → ∀ j : ℕ, ∀ M : ℝ,
        (∀ y, ‖iteratedFDeriv ℝ (j + 1) (spatialDensity q) y‖ ≤ M) →
        ∀ x, ‖iteratedFDeriv ℝ j (rieszFieldSmooth s (scaleDatum A q)) x‖ ≤
          D * M * A ^ (-(1 + s)) := by
  obtain ⟨K, hK0, hK⟩ := field_bound_of_support (d := d) hs
  refine ⟨K * (1 + R) ^ ((d : ℝ) + 2), by positivity, ?_⟩
  intro q hq hdec hsupp A hA j M hM x
  have hE := hK q hq hdec R hR (fun y hy =>
    image_eq_zero_of_notMem_tsupport (fun hm => hy.not_ge
      (by simpa only [mem_closedBall, dist_zero_right] using hsupp hm))) j M hM
  have hFc : ContDiff ℝ ∞ (rieszFieldSmooth s q) := by
    refine KineticRiesz.Impl.LaneD.FieldPackage.contDiff_rieszFieldSmooth (φ := fun _ : Unit => q)
      hs (fun _ => hq) ?_ ()
    intro k L
    obtain ⟨C, hC⟩ := hdec k L
    exact ⟨C, fun _ => hC⟩
  have hA0 : 0 < A := lt_of_lt_of_le zero_lt_one hA
  let L : Pos d →L[ℝ] Pos d := A⁻¹ • ContinuousLinearMap.id ℝ (Pos d)
  have hL : ‖L‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound L zero_le_one fun z => ?_
    change ‖A⁻¹ • z‖ ≤ _
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hA0)]
    exact mul_le_mul_of_nonneg_right (inv_le_one_of_one_le₀ hA) (norm_nonneg _)
  have hF : rieszFieldSmooth s (scaleDatum A q) =
      (A ^ (-(1 + s))) • (rieszFieldSmooth s q ∘ L) := by
    funext y
    rw [rieszFieldSmooth_scaleDatum hs hA0 hq hdec, Real.rpow_neg hA0.le, add_comm s 1]
    rfl
  have hj : (j : WithTop ℕ∞) ≤ ∞ := by exact_mod_cast le_top
  have hpow : 0 ≤ A ^ (-(1 + s)) := by positivity
  rw [hF, iteratedFDeriv_const_smul_apply
    ((hFc.comp L.contDiff).contDiffAt.of_le hj), norm_smul, Real.norm_eq_abs, abs_of_nonneg hpow]
  have hc : ‖iteratedFDeriv ℝ j (rieszFieldSmooth s q ∘ L) x‖ ≤
      ‖iteratedFDeriv ℝ j (rieszFieldSmooth s q) (L x)‖ * ‖L‖ ^ j := by
    rw [L.iteratedFDeriv_comp_right hFc x hj]
    refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [mul_comm (A ^ (-(1 + s))), mul_assoc K]
  refine mul_le_mul_of_nonneg_right (hc.trans ?_) hpow
  exact (mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hL)).trans (hE _)

#print axioms field_bound_after_dilation

end KineticRiesz.Impl.LaneH.Packet
