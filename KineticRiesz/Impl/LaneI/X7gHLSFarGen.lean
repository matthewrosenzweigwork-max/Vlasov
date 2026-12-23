module

public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import KineticRiesz.Frozen.Shared.Pos

set_option autoImplicit false

/-!
# X7g IC.6.4a-g: far-shell integral with general exponent (A-1 far Hoelder factor)

For `1 ≤ d`, `0 < r` and `d < β`:

  `∫_{|z| ≥ r} |z|^{-β} dz = d * vol(B_1) * r^(d-β) / (β - d)`   on `Pos d = EuclideanSpace ℝ (Fin d)`.

With `β = 2d` this is `X7gHLSFarShell.lean` (`far_shell_integral`). The general-β form is the far factor of IC.6.4b:
for `β = 3 r'` with `r' = r/(r-1)`, `r^{-1}` Hoelder exponent of the far part, and `β > d` iff `(d-3) r < d`.
Proof route as in `far_shell_integral`: polar formula `integral_fun_norm_addHaar`, then `integral_Ioi_rpow_of_lt`.
-/

@[expose] public section

namespace KineticRiesz.Impl.LaneI.X7gHLS

open MeasureTheory Set Metric

/-- IC.6.4a-g far-shell integral, general exponent `β > d`. -/
theorem far_shell_integral_gen {d : ℕ} (hd : 1 ≤ d) {r β : ℝ} (hr : 0 < r) (hβ : (d : ℝ) < β) :
    ∫ z : KineticRiesz.Pos d, Set.indicator {z : KineticRiesz.Pos d | r ≤ ‖z‖}
        (fun z => ‖z‖ ^ (-β)) z
      = volume.real (ball (0 : KineticRiesz.Pos d) 1) * (d : ℝ) * (r ^ ((d : ℝ) - β) / (β - (d : ℝ))) := by
  have hd0 : (0 : ℝ) < (d : ℝ) := by
    have : (0 : ℕ) < d := by omega
    exact_mod_cast this
  have hpt : ∀ z : KineticRiesz.Pos d,
      Set.indicator {z : KineticRiesz.Pos d | r ≤ ‖z‖} (fun z => ‖z‖ ^ (-β)) z
        = Set.indicator (Set.Ici r) (fun y : ℝ => y ^ (-β)) ‖z‖ := by
    intro z
    by_cases hz : r ≤ ‖z‖
    · rw [Set.indicator_of_mem (show z ∈ {z : KineticRiesz.Pos d | r ≤ ‖z‖} from hz),
        Set.indicator_of_mem (show ‖z‖ ∈ Set.Ici r from hz)]
    · rw [Set.indicator_of_notMem (show z ∉ {z : KineticRiesz.Pos d | r ≤ ‖z‖} from hz),
        Set.indicator_of_notMem (show ‖z‖ ∉ Set.Ici r from hz)]
  have hstep : ∀ y ∈ Set.Ioi (0 : ℝ),
      y ^ (d - 1) • Set.indicator (Set.Ici r) (fun y : ℝ => y ^ (-β)) y
        = Set.indicator (Set.Ici r) (fun y : ℝ => y ^ ((d : ℝ) - 1 - β)) y := by
    intro y hy
    have hy0 : 0 < y := hy
    by_cases hyr : r ≤ y
    · have hyI : y ∈ Set.Ici r := hyr
      rw [Set.indicator_of_mem hyI, Set.indicator_of_mem hyI, smul_eq_mul,
        ← Real.rpow_natCast, Nat.cast_sub hd, Nat.cast_one, ← Real.rpow_add hy0]
      congr 1
    · have hyI : y ∉ Set.Ici r := hyr
      rw [Set.indicator_of_notMem hyI, Set.indicator_of_notMem hyI, smul_zero]
  have hsub : Set.Ici r ∩ Set.Ioi (0 : ℝ) = Set.Ici r :=
    Set.inter_eq_left.mpr (Set.Ici_subset_Ioi.mpr hr)
  have hint : ∫ y in Set.Ioi (0 : ℝ),
      y ^ (d - 1) • Set.indicator (Set.Ici r) (fun y : ℝ => y ^ (-β)) y
        = r ^ ((d : ℝ) - β) / (β - (d : ℝ)) := by
    rw [MeasureTheory.setIntegral_congr_fun measurableSet_Ioi hstep,
      MeasureTheory.integral_indicator measurableSet_Ici,
      Measure.restrict_restrict measurableSet_Ici, hsub,
      MeasureTheory.integral_Ici_eq_integral_Ioi,
      integral_Ioi_rpow_of_lt (by linarith : (d : ℝ) - 1 - β < -1) hr]
    have hexp : (d : ℝ) - 1 - β + 1 = (d : ℝ) - β := by ring
    rw [hexp, neg_div, ← div_neg, neg_sub]
  have : Nontrivial (KineticRiesz.Pos d) :=
    Module.nontrivial_of_finrank_pos (by rw [finrank_euclideanSpace_fin]; omega)
  simp_rw [hpt]
  rw [integral_fun_norm_addHaar volume
      (Set.indicator (Set.Ici r) (fun y : ℝ => y ^ (-β))),
    finrank_euclideanSpace_fin, hint, nsmul_eq_mul, smul_eq_mul]
  ring

end KineticRiesz.Impl.LaneI.X7gHLS
