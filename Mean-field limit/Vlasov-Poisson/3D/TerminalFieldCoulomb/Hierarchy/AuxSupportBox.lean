import Mathlib
import TerminalFieldCoulomb.Hierarchy.AuxMarginalDensity
import TerminalFieldCoulomb.Hierarchy.AuxFlowVolume

/-!
# Support boxes of the transported density, uniform in the noise (`hier_smooth_regularity`)

Source (the corresponding source passage): the transported initial density is "supported in the boxes
`|v_i − √(2ν) W_i(s)| ≤ C`, `|x_i − √(2ν) ∫_0^s W_i(u) du| ≤ C`, by integration of the bounded
regularized acceleration. Constants here may depend on `N, ζ, j`."

Here: for a noise path `w`, the inverse `Ψ` of the time-`t` path map, an initial density `G₀`
vanishing outside the ball of radius `R`, and a force bound `C_F` on `[0, t]`, every `z` with
`G₀(Ψ z) ≠ 0` satisfies `‖z_v − noise_v(t)‖ ≤ R + C_F t` and
`‖z_x − ∫_0^t noise_v‖ ≤ R + t R + C_F t²`; the constants do not depend on the noise path.
(`noiseVel ν w t` is the velocity part `√(2ν) w(t)` of the additive noise.)
-/

namespace TerminalFieldCoulomb.Hierarchy

open Set Function Filter Topology MeasureTheory
open scoped NNReal
open TerminalFieldCoulomb.Potential TerminalFieldCoulomb.Existence TerminalFieldCoulomb.Glassey

variable {N : ℕ} {ψ : Space → ℝ} {ξ : ℝ → ℝ}

/-- **Support box uniform in the noise** (the corresponding source passage). -/
theorem zetaAux_transported_support_box (hψ : IsRadialMollifier ψ) (hξ : IsClipProfile ξ)
    {ζ a : ℝ} (hζ : 0 < ζ) (ha : 0 < a) {b : ℝ → ℝ} (hb : Continuous b) (hbpos : ∀ s, 0 < b s)
    {E : ℝ → Space → Space} (hE : IsLipSpaceField E) {ν : ℝ}
    {w : ℝ≥0 → Fin N × Fin 3 → ℝ} (hw : Continuous w) (hw0 : w 0 = 0) {t CF R : ℝ}
    (ht : 0 ≤ t)
    (hF : ∀ s ∈ Icc 0 t, ∀ x : Cfg N, ‖(fun i => zetaAuxForce ψ ξ ζ a b E N s x i)‖ ≤ CF)
    (Ψ : PS N ≃ₜ PS N)
    (hΨ : ∀ y, Ψ (HRS.picardLim (zetaAuxDrift ψ ξ ζ a b E N) (noiseVec N ν) w y t) = y)
    {G₀ : PS N → ℝ} (hsupp : ∀ y, G₀ y ≠ 0 → ‖y‖ ≤ R) {z : PS N} (hz : G₀ (Ψ z) ≠ 0) :
    ‖z.2 - noiseVel ν w t‖ ≤ R + CF * t ∧
      ‖z.1 - ∫ s in Icc 0 t, noiseVel ν w s‖ ≤ R + t * R + CF * t * t := by
  have hbL := isLipschitzDrift_zetaAuxDrift hψ hξ hζ ha hb hbpos hE N
  set y₀ := Ψ z
  have hy := HRS.isPathSolution_picardLim _ hbL (noiseVec N ν) hw hw0 y₀
  have hz' : HRS.picardLim (zetaAuxDrift ψ ξ ζ a b E N) (noiseVec N ν) w y₀ t = z :=
    Ψ.injective (by rw [hΨ])
  have hR : ‖y₀‖ ≤ R := hsupp _ hz
  have h1 : ‖y₀.1‖ ≤ R := (norm_fst_le y₀).trans hR
  have h2 : ‖y₀.2‖ ≤ R := (norm_snd_le y₀).trans hR
  have hv := norm_vel_sub_noise_le (F := fun s x i => zetaAuxForce ψ ξ ζ a b E N s x i) hy ht
    (WithTop.coe_lt_top t) hF
  have hx := norm_pos_sub_noise_le (F := fun s x i => zetaAuxForce ψ ξ ζ a b E N s x i) hw hy ht
    (WithTop.coe_lt_top t) hF
  rw [hz'] at hv hx
  constructor
  · calc ‖z.2 - noiseVel ν w t‖ = ‖(z.2 - y₀.2 - noiseVel ν w t) + y₀.2‖ := by
          congr 1; abel
      _ ≤ CF * t + R := (norm_add_le _ _).trans (add_le_add hv h2)
      _ = R + CF * t := by ring
  · calc ‖z.1 - ∫ s in Icc 0 t, noiseVel ν w s‖ =
          ‖(z.1 - y₀.1 - t • y₀.2 - ∫ s in Icc 0 t, noiseVel ν w s) + y₀.1 + t • y₀.2‖ := by
          congr 1; abel
      _ ≤ CF * t * t + R + t * R := by
          refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans
            (add_le_add hx h1)) ?_)
          rw [norm_smul, Real.norm_of_nonneg ht]
          exact mul_le_mul_of_nonneg_left h2 ht
      _ = R + t * R + CF * t * t := by ring

end TerminalFieldCoulomb.Hierarchy
