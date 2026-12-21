module

public import KineticRiesz.Frozen.Shared.Pos
public import KineticRiesz.Impl.LaneI.X7gHLSFarGen
public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Group.LIntegral
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
public import Mathlib.MeasureTheory.Integral.MeanInequalities
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

set_option autoImplicit false

/-!
# X7g IC.6.4b: far Hölder bound

For `4 ≤ d`, `0 < ρ`, `1 < r`, and `d < 3 r'` with `r' = r/(r-1)`, a measurable `G : Pos d → ℝ≥0∞`
and `x : Pos d`:

  `∫_{|x-y| ≥ ρ} |x-y|^{-3} G(y) dy ≤ K · ρ^{-γ} · ‖G‖_{L^r}`,

with `K = (vol(B_1) d / (3r' - d))^{1/r'}`, `γ = 3 - d + d/r`, and `‖G‖_{L^r} = (∫ G^r)^{1/r}`.

Route: ENNReal Hölder with exponents `(r', r)` on the product `1{|x-y| ≥ ρ} |x-y|^{-3} · G(y)`;
the `r'`-th power of the kernel is `|z|^{-3r'}` on the far shell, integrated by translation
invariance (`lintegral_sub_left_eq_self`) and the far-shell formula `far_shell_integral_gen` (IC.6.4a-g),
with `β = 3r' > d`; the exponent identity `(d - 3r') / r' = -γ`.
-/

@[expose] public section

namespace KineticRiesz.Impl.LaneI.X7gHLS

open MeasureTheory Set Metric
open scoped ENNReal

/-- IC.6.4b: far Hölder bound, ENNReal form. -/
theorem far_holder {d : ℕ} (hd : 4 ≤ d) {ρ r : ℝ} (hρ : 0 < ρ) (hr : 1 < r)
    (hdr : (d : ℝ) < 3 * (r / (r - 1))) (x : KineticRiesz.Pos d)
    {G : KineticRiesz.Pos d → ℝ≥0∞} (hG : Measurable G) :
    ∫⁻ y in {y : KineticRiesz.Pos d | ρ ≤ ‖x - y‖}, ENNReal.ofReal (‖x - y‖ ^ (-3 : ℝ)) * G y
      ≤ ENNReal.ofReal ((volume.real (ball (0 : KineticRiesz.Pos d) 1) * (d : ℝ)
            / (3 * (r / (r - 1)) - (d : ℝ))) ^ (1 / (r / (r - 1)))
          * ρ ^ (-((3 : ℝ) - (d : ℝ) + (d : ℝ) / r)))
        * (∫⁻ y, G y ^ r) ^ (1 / r) := by
  have hr0 : 0 < r := by linarith
  have hr1 : 0 < r - 1 := by linarith
  have hr0' : r ≠ 0 := hr0.ne'
  have hr1' : r - 1 ≠ 0 := hr1.ne'
  have hr'pos : 0 < r / (r - 1) := div_pos hr0 hr1
  have hβpos : 0 < 3 * (r / (r - 1)) - (d : ℝ) := by linarith
  have hdpos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (show 0 < d by omega)
  have hpq : (r / (r - 1)).HolderConjugate r := (Real.HolderConjugate.conjExponent hr).symm
  have hvb : 0 < volume.real (ball (0 : KineticRiesz.Pos d) 1) := by
    show 0 < (volume (ball (0 : KineticRiesz.Pos d) 1)).toReal
    exact ENNReal.toReal_pos (measure_ball_pos volume _ one_pos).ne' measure_ball_lt_top.ne
  -- the far-shell set and the Hölder factor F
  have hS : MeasurableSet {y : KineticRiesz.Pos d | ρ ≤ ‖x - y‖} :=
    measurableSet_le measurable_const (by fun_prop)
  have hn : Measurable (fun y : KineticRiesz.Pos d => ‖x - y‖ ^ (-3 : ℝ)) := by
    have : Measurable (fun y : KineticRiesz.Pos d => ‖x - y‖) := by fun_prop
    exact this.pow_const _
  obtain ⟨F, hF⟩ : ∃ F : KineticRiesz.Pos d → ℝ≥0∞,
      F = {y : KineticRiesz.Pos d | ρ ≤ ‖x - y‖}.indicator
        (fun y => ENNReal.ofReal (‖x - y‖ ^ (-3 : ℝ))) := ⟨_, rfl⟩
  have hFm : Measurable F := by
    rw [hF]
    exact (ENNReal.measurable_ofReal.comp hn).indicator hS
  have hL : ∫⁻ y in {y : KineticRiesz.Pos d | ρ ≤ ‖x - y‖},
        ENNReal.ofReal (‖x - y‖ ^ (-3 : ℝ)) * G y
      = ∫⁻ y, F y * G y := by
    rw [← lintegral_indicator hS]
    refine lintegral_congr fun y => ?_
    rw [hF]
    by_cases h : ρ ≤ ‖x - y‖
    · have hmem : y ∈ {y : KineticRiesz.Pos d | ρ ≤ ‖x - y‖} := h
      rw [Set.indicator_of_mem hmem, Set.indicator_of_mem hmem]
    · have hmem : y ∉ {y : KineticRiesz.Pos d | ρ ≤ ‖x - y‖} := h
      rw [Set.indicator_of_notMem hmem, Set.indicator_of_notMem hmem, zero_mul]
  -- ENNReal Hölder with exponents (r', r)
  have hH : ∫⁻ y, F y * G y
      ≤ (∫⁻ y, F y ^ (r / (r - 1))) ^ (1 / (r / (r - 1))) * (∫⁻ y, G y ^ r) ^ (1 / r) :=
    ENNReal.lintegral_mul_le_Lp_mul_Lq volume hpq hFm.aemeasurable hG.aemeasurable
  -- the r'-th power of F is the translated far-shell kernel |z|^{-3 r'}
  obtain ⟨f0, hf0⟩ : ∃ f0 : KineticRiesz.Pos d → ℝ,
      f0 = {z : KineticRiesz.Pos d | ρ ≤ ‖z‖}.indicator
        (fun z => ‖z‖ ^ (-(3 * (r / (r - 1))))) := ⟨_, rfl⟩
  have hf0nn : ∀ z, 0 ≤ f0 z := by
    intro z
    rw [hf0]
    exact Set.indicator_nonneg (fun z _ => Real.rpow_nonneg (norm_nonneg _) _) z
  have hFpow : ∀ y : KineticRiesz.Pos d, F y ^ (r / (r - 1)) = ENNReal.ofReal (f0 (x - y)) := by
    intro y
    rw [hf0, hF]
    by_cases h : ρ ≤ ‖x - y‖
    · have hmem : y ∈ {y : KineticRiesz.Pos d | ρ ≤ ‖x - y‖} := h
      have hmem' : x - y ∈ {z : KineticRiesz.Pos d | ρ ≤ ‖z‖} := h
      rw [Set.indicator_of_mem hmem, Set.indicator_of_mem hmem',
        ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _) hr'pos.le,
        ← Real.rpow_mul (norm_nonneg _)]
      congr 1
      congr 1
      ring
    · have hmem : y ∉ {y : KineticRiesz.Pos d | ρ ≤ ‖x - y‖} := h
      have hmem' : x - y ∉ {z : KineticRiesz.Pos d | ρ ≤ ‖z‖} := h
      rw [Set.indicator_of_notMem hmem, Set.indicator_of_notMem hmem',
        ENNReal.zero_rpow_of_pos hr'pos, ENNReal.ofReal_zero]
  have hint1 : ∫⁻ y, F y ^ (r / (r - 1)) = ∫⁻ y, ENNReal.ofReal (f0 y) := by
    calc ∫⁻ y, F y ^ (r / (r - 1)) = ∫⁻ y, ENNReal.ofReal (f0 (x - y)) :=
          lintegral_congr fun y => hFpow y
      _ = ∫⁻ y, ENNReal.ofReal (f0 y) :=
          lintegral_sub_left_eq_self (fun z => ENNReal.ofReal (f0 z)) x
  -- the far-shell integral (IC.6.4a-g) at β = 3 r'
  have hβ0 : ∫ z : KineticRiesz.Pos d, f0 z
      = volume.real (ball (0 : KineticRiesz.Pos d) 1) * (d : ℝ)
        * (ρ ^ ((d : ℝ) - 3 * (r / (r - 1))) / (3 * (r / (r - 1)) - (d : ℝ))) := by
    rw [hf0]
    exact far_shell_integral_gen (by omega) hρ hdr
  have hVfpos : 0 < volume.real (ball (0 : KineticRiesz.Pos d) 1) * (d : ℝ)
        * (ρ ^ ((d : ℝ) - 3 * (r / (r - 1))) / (3 * (r / (r - 1)) - (d : ℝ))) :=
    mul_pos (mul_pos hvb hdpos) (div_pos (Real.rpow_pos_of_pos hρ _) hβpos)
  have hf0int : Integrable f0 volume := by
    by_contra hnot
    have h0 : ∫ z : KineticRiesz.Pos d, f0 z = 0 := integral_undef hnot
    rw [hβ0] at h0
    exact absurd h0 hVfpos.ne'
  have hint2 : ∫⁻ y, ENNReal.ofReal (f0 y)
      = ENNReal.ofReal (volume.real (ball (0 : KineticRiesz.Pos d) 1) * (d : ℝ)
        * (ρ ^ ((d : ℝ) - 3 * (r / (r - 1))) / (3 * (r / (r - 1)) - (d : ℝ)))) := by
    rw [← hβ0, ofReal_integral_eq_lintegral_ofReal hf0int (Filter.Eventually.of_forall hf0nn)]
  have hFint : ∫⁻ y, F y ^ (r / (r - 1))
      = ENNReal.ofReal (volume.real (ball (0 : KineticRiesz.Pos d) 1) * (d : ℝ)
        * (ρ ^ ((d : ℝ) - 3 * (r / (r - 1))) / (3 * (r / (r - 1)) - (d : ℝ)))) :=
    hint1.trans hint2
  -- exponent identity: (d - 3 r') / r' = -(3 - d + d/r)
  have hexp : ((d : ℝ) - 3 * (r / (r - 1))) * (1 / (r / (r - 1)))
      = -((3 : ℝ) - (d : ℝ) + (d : ℝ) / r) := by
    field_simp
    ring
  have hpow : (ENNReal.ofReal (volume.real (ball (0 : KineticRiesz.Pos d) 1) * (d : ℝ)
        * (ρ ^ ((d : ℝ) - 3 * (r / (r - 1))) / (3 * (r / (r - 1)) - (d : ℝ))))) ^ (1 / (r / (r - 1)))
      = ENNReal.ofReal ((volume.real (ball (0 : KineticRiesz.Pos d) 1) * (d : ℝ)
            / (3 * (r / (r - 1)) - (d : ℝ))) ^ (1 / (r / (r - 1)))
          * ρ ^ (-((3 : ℝ) - (d : ℝ) + (d : ℝ) / r))) := by
    have hVf0 : 0 ≤ volume.real (ball (0 : KineticRiesz.Pos d) 1) * (d : ℝ)
        * (ρ ^ ((d : ℝ) - 3 * (r / (r - 1))) / (3 * (r / (r - 1)) - (d : ℝ))) := hVfpos.le
    rw [ENNReal.ofReal_rpow_of_nonneg hVf0 (one_div_pos.2 hr'pos).le]
    congr 1
    have hA : volume.real (ball (0 : KineticRiesz.Pos d) 1) * (d : ℝ)
        * (ρ ^ ((d : ℝ) - 3 * (r / (r - 1))) / (3 * (r / (r - 1)) - (d : ℝ)))
        = (volume.real (ball (0 : KineticRiesz.Pos d) 1) * (d : ℝ)
            / (3 * (r / (r - 1)) - (d : ℝ))) * ρ ^ ((d : ℝ) - 3 * (r / (r - 1))) := by
      ring
    rw [hA, Real.mul_rpow (div_nonneg (mul_nonneg hvb.le hdpos.le) hβpos.le)
      (Real.rpow_nonneg hρ.le _), ← Real.rpow_mul hρ.le, hexp]
  calc ∫⁻ y in {y : KineticRiesz.Pos d | ρ ≤ ‖x - y‖}, ENNReal.ofReal (‖x - y‖ ^ (-3 : ℝ)) * G y
      = ∫⁻ y, F y * G y := hL
    _ ≤ (∫⁻ y, F y ^ (r / (r - 1))) ^ (1 / (r / (r - 1))) * (∫⁻ y, G y ^ r) ^ (1 / r) := hH
    _ = ENNReal.ofReal ((volume.real (ball (0 : KineticRiesz.Pos d) 1) * (d : ℝ)
            / (3 * (r / (r - 1)) - (d : ℝ))) ^ (1 / (r / (r - 1)))
          * ρ ^ (-((3 : ℝ) - (d : ℝ) + (d : ℝ) / r)))
        * (∫⁻ y, G y ^ r) ^ (1 / r) := by
        rw [hFint, hpow]

end KineticRiesz.Impl.LaneI.X7gHLS
