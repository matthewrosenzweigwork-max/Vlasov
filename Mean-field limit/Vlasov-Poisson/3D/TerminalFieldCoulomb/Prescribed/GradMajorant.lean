import Mathlib
import TerminalFieldCoulomb.Potential.PresKernelIntegrals

/-! # The doubling majorant `(|x - y| ∨ a)^{-3}` of `|∇ K_a|` and its weighted integral (the corresponding source passage, the corresponding source passage). -/

namespace TerminalFieldCoulomb.Prescribed

open Set Filter Topology Metric MeasureTheory Function
open TerminalFieldCoulomb.Potential

/-- The doubling majorant of `|∇ K_a^ℓ(x - ·)|`: `κ_a,x(y) = (|x - y| ∨ a)^{-3}`. -/
noncomputable def gradMajorant (a : ℝ) (x y : Space) : ℝ := ((max ‖x - y‖ a) ^ (1 + 2))⁻¹

theorem gradMajorant_nonneg {a : ℝ} (ha : 0 < a) (x y : Space) : 0 ≤ gradMajorant a x y := by
  have : 0 < max ‖x - y‖ a := lt_max_of_lt_right ha
  unfold gradMajorant; positivity

theorem continuous_gradMajorant {a : ℝ} (ha : 0 < a) (x : Space) :
    Continuous (gradMajorant a x) := by
  unfold gradMajorant
  refine Continuous.inv₀ (by fun_prop) fun y => ?_
  have : 0 < max ‖x - y‖ a := lt_max_of_lt_right ha
  positivity

theorem gradMajorant_le {a : ℝ} (ha : 0 < a) (x y : Space) : gradMajorant a x y ≤ (a ^ 3)⁻¹ := by
  unfold gradMajorant
  exact inv_anti₀ (pow_pos ha _) (pow_le_pow_left₀ ha.le (le_max_right _ _) _)

/-- Doubling: `κ(y') ≤ 8 κ(y)` for `|y' - y| ≤ a/2`. -/
theorem gradMajorant_doubling {a : ℝ} (ha : 0 < a) (x : Space) {y y' : Space}
    (h : ‖y' - y‖ ≤ a / 2) : gradMajorant a x y' ≤ 8 * gradMajorant a x y := by
  unfold gradMajorant
  have h1 : ‖x - y‖ ≤ ‖x - y'‖ + a / 2 := by
    calc ‖x - y‖ = ‖(x - y') + (y' - y)‖ := by congr 1; abel
      _ ≤ ‖x - y'‖ + ‖y' - y‖ := norm_add_le _ _
      _ ≤ ‖x - y'‖ + a / 2 := by linarith
  have hm : max ‖x - y‖ a ≤ 2 * max ‖x - y'‖ a := by
    rw [max_le_iff]
    constructor
    · nlinarith [le_max_left ‖x - y'‖ a, le_max_right ‖x - y'‖ a]
    · nlinarith [le_max_left ‖x - y'‖ a, le_max_right ‖x - y'‖ a, norm_nonneg (x - y')]
  have p1 : 0 < max ‖x - y‖ a := lt_max_of_lt_right ha
  have p2 : 0 < max ‖x - y'‖ a := lt_max_of_lt_right ha
  rw [show (1 + 2 : ℕ) = 3 from rfl]
  have h3 : (max ‖x - y‖ a) ^ 3 ≤ 8 * (max ‖x - y'‖ a) ^ 3 := by
    calc (max ‖x - y‖ a) ^ 3 ≤ (2 * max ‖x - y'‖ a) ^ 3 := pow_le_pow_left₀ p1.le hm 3
      _ = 8 * (max ‖x - y'‖ a) ^ 3 := by ring
  have h4 : (max ‖x - y‖ a) ^ 3 / 8 ≤ (max ‖x - y'‖ a) ^ 3 := by linarith
  have h5 := inv_anti₀ (by positivity) h4
  rw [inv_div] at h5
  calc ((max ‖x - y'‖ a) ^ 3)⁻¹ ≤ 8 / (max ‖x - y‖ a) ^ 3 := h5
    _ = 8 * ((max ‖x - y‖ a) ^ 3)⁻¹ := by rw [div_eq_mul_inv]

/-- `‖∇ K_a^ℓ(x - ·)‖ ≤ C κ`. -/
theorem exists_fderiv_le_gradMajorant {χ : Space → ℝ} (hχ : IsRadialMollifier χ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ a : ℝ, 0 < a → ∀ (x : Space) (ℓ : Fin 3) (y : Space),
      ‖fderiv ℝ (kernelComponent χ a x ℓ) y‖ ≤ C * gradMajorant a x y := by
  obtain ⟨C, hC, h⟩ := hχ.exists_bound_fderiv_kernelSmooth
  exact ⟨C, hC, fun a ha x ℓ y => (hχ.norm_fderiv_kernelComponent_le ha x ℓ y).trans (h a ha _)⟩

/-- `∫ κ η ≤ C log(2/a)` for a nonnegative density of bounded mass and supremum. -/
theorem integral_gradMajorant_le (M₁ Minf : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ a : ℝ, 0 < a → a < 1 → ∀ (x : Space) (η : Space → ℝ),
      Integrable η → (∀ y, 0 ≤ η y) → ∫ y, η y ≤ M₁ → (∀ᵐ y, η y ≤ Minf) →
      Integrable (fun y => gradMajorant a x y * η y) ∧
        ∫ y, gradMajorant a x y * η y ≤ C * Real.log (2 / a) := by
  set m₁ : ℝ := max M₁ 0 with hm₁
  set mi : ℝ := max Minf 0 with hmi
  have hm₁0 : 0 ≤ m₁ := le_max_right _ _
  have hmi0 : 0 ≤ mi := le_max_right _ _
  refine ⟨2 * m₁ + 8 * Real.pi * mi, by positivity, fun a ha ha1 x η hη hη0 h1 hinf => ?_⟩
  obtain ⟨I3, I3b⟩ := weighted_maxInv_bound ha 1 x hη hη0 h1 hinf
  have hJ1 := integral_maxInv_one ha ha1.le
  rw [hJ1] at I3b
  have hM : 0 ≤ Minf := by
    have : (MeasureTheory.ae (volume : Measure Space)).NeBot :=
      MeasureTheory.ae_neBot.2 (NeZero.ne _)
    obtain ⟨y, hy⟩ := hinf.exists
    exact (hη0 y).trans hy
  have hMi : Minf = mi := (max_eq_left hM).symm
  have hM1 : M₁ ≤ m₁ := le_max_left _ _
  have hlog : (1 : ℝ) / 2 ≤ Real.log (2 / a) := by
    have h2 : Real.log 2 ≤ Real.log (2 / a) :=
      Real.log_le_log (by norm_num) (by rw [le_div_iff₀ ha]; linarith)
    have := Real.log_two_gt_d9
    linarith
  have hlog2 : Real.log (2 / a) = Real.log 2 - Real.log a := Real.log_div (by norm_num) ha.ne'
  have hl2 := Real.log_two_gt_d9
  refine ⟨I3, ?_⟩
  unfold gradMajorant
  refine I3b.trans ?_
  have e1 : M₁ ≤ 2 * m₁ * Real.log (2 / a) := by
    have : m₁ ≤ 2 * m₁ * Real.log (2 / a) := by nlinarith
    linarith
  have e2 : mi * (4 * Real.pi * (1 - Real.log a)) ≤ 8 * Real.pi * mi * Real.log (2 / a) := by
    have : 1 - Real.log a ≤ 2 * Real.log (2 / a) := by rw [hlog2]; linarith
    have h4 : 0 ≤ mi * (4 * Real.pi) := by positivity
    calc mi * (4 * Real.pi * (1 - Real.log a)) = (mi * (4 * Real.pi)) * (1 - Real.log a) := by ring
      _ ≤ (mi * (4 * Real.pi)) * (2 * Real.log (2 / a)) := mul_le_mul_of_nonneg_left this h4
      _ = 8 * Real.pi * mi * Real.log (2 / a) := by ring
  rw [hMi]
  nlinarith

end TerminalFieldCoulomb.Prescribed
