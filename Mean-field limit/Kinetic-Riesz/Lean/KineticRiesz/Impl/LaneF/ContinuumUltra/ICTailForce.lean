module
public import KineticRiesz.Ext.ICLocal.Consumers
public import KineticRiesz.Impl.LaneI.X7gIC7a

set_option autoImplicit false
public section
namespace KineticRiesz.Impl.LaneF.ContinuumUltra

open MeasureTheory KineticRiesz
open scoped ENNReal

/-- Exact IC.7. Constants precede the datum and the smooth solution. -/
theorem tail_force_le : ∀ {d : ℕ} (_hd : 4 ≤ d) {s : ℝ} (_hs0 : 0 < s) (_hs2 : s ≤ 2) (B E Tbar : ℝ),
    ∃ C : ℝ, ∀ {f₀ : Phase d → ℝ} (_hp : IsProbDensity f₀) (_hc₀ : HasCompactSupport f₀)
      (_hB : ∀ z, f₀ z ≤ B)
      (_hE : (∫ z, ‖z.2‖ ^ 2 * f₀ z) + ∫ q : Phase d × Phase d,
        rieszPotential s (q.1.1 - q.2.1) * (f₀ q.1 * f₀ q.2) ≤ E)
      {b : ℝ} (_hb : 0 < b) (_hbT : b ≤ Tbar) {f : ℝ → Phase d → ℝ} (_hf : IsSmoothRieszSol s 1 f₀ 0 b f),
      ∫⁻ p in Set.Ioo (0 : ℝ) b ×ˢ (Set.univ : Set (Pos d)),
        ENNReal.ofReal (spatialDensity (f p.1) p.2 * ‖rieszFieldSmooth s (f p.1) p.2‖) ≤
      ENNReal.ofReal C := by
  intro d hd s hs0 hs2 B E Tbar
  have hd' : (4 : ℝ) ≤ d := by exact_mod_cast hd
  have hsd : s + 1 < (d : ℝ) := by linarith
  obtain ⟨C₄, h₄⟩ := KineticRiesz.Pro.IC.Checked.serre_spacetime_bound hs0 hsd B E
  obtain ⟨C₇, h₇₀, h₇⟩ := KineticRiesz.Impl.LaneI.X7gIC7a.tail_force_bound hd hs0 hs2
  let D := max 0 C₄
  have hD : 0 ≤ D := le_max_left _ _
  refine ⟨max 0 Tbar + C₇ * D, ?_⟩
  intro f₀ hp hc₀ hB hE b hb hbT f hf
  have hI := (h₄ hp hc₀ hB hE hb hf).trans (ENNReal.ofReal_le_ofReal (le_max_right 0 C₄))
  apply (h₇ hp hc₀ hb hf).trans
  calc
    _ ≤ ENNReal.ofReal (max 0 Tbar) + ENNReal.ofReal C₇ * ENNReal.ofReal D :=
      add_le_add (ENNReal.ofReal_le_ofReal (hbT.trans (le_max_right 0 Tbar)))
        (mul_le_mul_of_nonneg_left hI zero_le)
    _ = _ := by rw [ENNReal.ofReal_add (le_max_left _ _) (mul_nonneg h₇₀ hD),
      ENNReal.ofReal_mul h₇₀]

end KineticRiesz.Impl.LaneF.ContinuumUltra
