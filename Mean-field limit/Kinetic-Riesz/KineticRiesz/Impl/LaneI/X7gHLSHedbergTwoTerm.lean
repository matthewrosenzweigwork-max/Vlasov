module

public import KineticRiesz.Frozen.Shared.Pos
public import KineticRiesz.Impl.LaneI.X7gHLSLocalShell
public import KineticRiesz.Impl.LaneI.X7gHLSFarHolder
public import KineticRiesz.Impl.LaneI.RU1b.MaximalFunction

set_option autoImplicit false

/-!
# X7g IC.6.2b (step 1): two-term local/far bound for the Hedberg argument

For `4 ≤ d`, `1 < r`, `d < 3 r'` (`r' = r/(r-1)`), `0 < ρ`, measurable `G ≥ 0` in `ℝ≥0∞`, and `x`:

  `∫ |x-y|^{-3} G(y) dy ≤ vol(B_1) (d/(d-3)) ρ^{d-3} · Mg(x) + K ρ^{-γ} ‖G‖_r`,

with `Mg = RU1b.maxFn volume G` (centred closed balls) and `γ = 3 - d + d/r`, `K` as in IC.6.4b.
Proof: split the whole space at `ball x ρ`; the inner part is IC.6.3b with `m = Mg(x)` (the average
bound is `le_iSup₂` from the definition of `maxFn`), the outer part is IC.6.4b after `lintegral_mono_set`.
-/

@[expose] public section

namespace KineticRiesz.Impl.LaneI.X7gHLS

open MeasureTheory Set Metric
open scoped ENNReal

/-- IC.6.2b step 1: two-term local/far bound with the maximal function. -/
theorem hedberg_twoterm {d : ℕ} (hd : 4 ≤ d) {r : ℝ} (hr : 1 < r)
    (hdr : (d : ℝ) < 3 * (r / (r - 1))) (x : KineticRiesz.Pos d)
    {G : KineticRiesz.Pos d → ℝ≥0∞} (hG : Measurable G) {ρ : ℝ} (hρ : 0 < ρ) :
    ∫⁻ y, ENNReal.ofReal (‖x - y‖ ^ (-3 : ℝ)) * G y
      ≤ volume (ball (0 : KineticRiesz.Pos d) 1)
          * ENNReal.ofReal ((d : ℝ) / ((d : ℝ) - 3) * ρ ^ ((d : ℝ) - 3))
          * KineticRiesz.Impl.LaneI.RU1b.maxFn volume G x
        + ENNReal.ofReal ((volume.real (ball (0 : KineticRiesz.Pos d) 1) * (d : ℝ)
            / (3 * (r / (r - 1)) - (d : ℝ))) ^ (1 / (r / (r - 1)))
          * ρ ^ (-((3 : ℝ) - (d : ℝ) + (d : ℝ) / r)))
        * (∫⁻ y, G y ^ r) ^ (1 / r) := by
  have hm : ∀ R : ℝ, 0 < R →
      (volume (closedBall x R))⁻¹ * ∫⁻ y in closedBall x R, G y
        ≤ KineticRiesz.Impl.LaneI.RU1b.maxFn volume G x := fun R hR =>
    le_iSup₂ (f := fun s (_ : s ∈ Ioi (0 : ℝ)) =>
      (volume (closedBall x s))⁻¹ * ∫⁻ y in closedBall x s, G y) R hR
  have hloc := local_shell_le hd hρ x hG hm
  have hsplit : ∫⁻ y, ENNReal.ofReal (‖x - y‖ ^ (-3 : ℝ)) * G y
      = (∫⁻ y in ball x ρ, ENNReal.ofReal (‖x - y‖ ^ (-3 : ℝ)) * G y)
        + (∫⁻ y in (ball x ρ)ᶜ, ENNReal.ofReal (‖x - y‖ ^ (-3 : ℝ)) * G y) :=
    (lintegral_add_compl (μ := volume) (fun y : KineticRiesz.Pos d => ENNReal.ofReal (‖x - y‖ ^ (-3 : ℝ)) * G y)
      (measurableSet_ball : MeasurableSet (ball x ρ))).symm
  have hsub : (ball x ρ)ᶜ ⊆ {y : KineticRiesz.Pos d | ρ ≤ ‖x - y‖} := by
    intro y hy
    have h' : ρ ≤ dist y x := not_lt.1 (fun h => hy (mem_ball.2 h))
    show ρ ≤ ‖x - y‖
    rw [norm_sub_rev, ← dist_eq_norm]
    exact h'
  have hfar := (lintegral_mono_set hsub).trans (far_holder hd hρ hr hdr x hG)
  rw [hsplit]
  exact add_le_add hloc hfar

end KineticRiesz.Impl.LaneI.X7gHLS
