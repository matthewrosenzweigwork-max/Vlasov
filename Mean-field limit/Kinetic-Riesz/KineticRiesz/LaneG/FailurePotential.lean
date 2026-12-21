module

public import KineticRiesz.Impl.LaneF.RestorePotential
public import Mathlib.Analysis.SpecialFunctions.Pow.Integral

/-!
# th:failure, potential integrability on the whole range `0 < s < d` (`s = 0`, `d ≥ 2`)

Consumers: F15 (the `hW1` hypothesis of lane F's `restore_energy_small`, for every `d ≥ 1`, PRD-30)
and F18b (integrability of the pair potential under `f ⊗ f`). Lane F's staged ball lemma is stated
for `2 ≤ d`, `s < d - 1`; the bound `|g_s(u)| ≤ C |u|^{-α}` with `α < d` only needs `1 ≤ d`.
-/

set_option autoImplicit false

public section
noncomputable section

namespace KineticRiesz.Impl.LaneG.Failure

open MeasureTheory Set Metric Filter KineticRiesz KineticRiesz.Impl.LaneF
open scoped ENNReal

theorem one_le_d_of_range {d : ℕ} {s : ℝ} (hs : (0 < s ∧ s < d) ∨ (s = 0 ∧ 2 ≤ d)) : 1 ≤ d := by
  rcases hs with ⟨h0, h1⟩ | ⟨_, h2⟩
  · have : (0 : ℝ) < d := h0.trans h1
    exact_mod_cast this
  · omega

theorem abs_log_le_add_inv {t : ℝ} (ht : 0 < t) : |Real.log t| ≤ t + t⁻¹ := by
  rw [abs_le]
  constructor
  · have := Real.log_le_sub_one_of_pos (inv_pos.2 ht)
    rw [Real.log_inv] at this
    have : 0 < t := ht
    linarith
  · have := Real.log_le_sub_one_of_pos ht
    have : 0 < t⁻¹ := inv_pos.2 ht
    linarith

/-- The power bound `|g_s(u)| ≤ C |u|^{-α}` on `B(0,r)` with `α < d`. -/
theorem rieszPotential_power_bound {d : ℕ} {s : ℝ} (hs : (0 < s ∧ s < d) ∨ (s = 0 ∧ 2 ≤ d))
    (r : ℝ) : ∃ C α : ℝ, α < d ∧ ∀ u : Pos d, u ≠ 0 → ‖u‖ < r →
      |rieszPotential s u| ≤ C * ‖u‖ ^ (-α) := by
  rcases hs with ⟨h0, h1⟩ | ⟨h0, h2⟩
  · refine ⟨s⁻¹, s, h1, fun u hu _ => ?_⟩
    have hn : 0 < ‖u‖ := norm_pos_iff.2 hu
    simp only [rieszPotential, h0.ne', ite_false]
    rw [abs_of_nonneg (by positivity)]
    rw [div_eq_inv_mul]
  · refine ⟨r ^ 2 + 1, 1, by exact_mod_cast (by omega : 1 < d), fun u hu hur => ?_⟩
    have hn : 0 < ‖u‖ := norm_pos_iff.2 hu
    simp only [rieszPotential, h0, ite_true, abs_neg]
    refine (abs_log_le_add_inv hn).trans ?_
    rw [Real.rpow_neg_one]
    have hr : ‖u‖ ^ 2 ≤ r ^ 2 := by
      have := norm_nonneg u
      nlinarith
    rw [show ‖u‖ + ‖u‖⁻¹ = (‖u‖ ^ 2 + 1) * ‖u‖⁻¹ by field_simp]
    exact mul_le_mul_of_nonneg_right (by linarith) (inv_nonneg.2 hn.le)

theorem integrableOn_ball_rieszPotential {d : ℕ} {s : ℝ} (hs : (0 < s ∧ s < d) ∨ (s = 0 ∧ 2 ≤ d))
    (r : ℝ) : IntegrableOn (rieszPotential (d := d) s) (ball (0 : Pos d) r) volume := by
  have hd := one_le_d_of_range hs
  have hfin : Module.finrank ℝ (Pos d) = d := finrank_euclideanSpace_fin
  obtain ⟨C, α, hα, hb⟩ := rieszPotential_power_bound hs r
  have hne : ∀ᵐ y ∂(volume : Measure (Pos d)), y ≠ 0 := by
    have : Nontrivial (Pos d) := by
      have : Nonempty (Fin d) := ⟨⟨0, by omega⟩⟩
      infer_instance
    rw [ae_iff]; simp
  refine integrableOn_ball_of_norm_le_rpow (C := C) (α := α) (by rw [hfin]; exact hd)
    (by rw [hfin]; exact hα) ?_ (restore_measurable_rieszPotential s).aestronglyMeasurable
  filter_upwards [ae_restrict_of_ae hne, ae_restrict_mem measurableSet_ball] with u hu0 hu
  rw [Real.norm_eq_abs]
  exact hb u hu0 (by simpa using hu)

/-- The `hW1` hypothesis of `restore_energy_small`, on the whole range (`d ≥ 1`). -/
theorem rieszPotential_ball_ne_top {d : ℕ} {s : ℝ} (hs : (0 < s ∧ s < d) ∨ (s = 0 ∧ 2 ≤ d)) :
    ∫⁻ u in ball (0 : Pos d) 1, ENNReal.ofReal (rieszPotential s u) ≠ ⊤ := by
  refine ne_of_lt (lt_of_le_of_lt (lintegral_mono fun u => ?_)
    (integrableOn_ball_rieszPotential hs 1).2)
  rw [Real.enorm_eq_ofReal_abs]
  exact ENNReal.ofReal_le_ofReal (le_abs_self _)

end KineticRiesz.Impl.LaneG.Failure
