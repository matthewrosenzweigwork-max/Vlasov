module
public import KineticRiesz.Impl.LaneF.ContinuumUltra.Horizons
public import KineticRiesz.Frozen.Shared.IsProbDensity
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

set_option autoImplicit false
public section
namespace KineticRiesz.Impl.LaneF.ContinuumUltra

open MeasureTheory Filter Topology
open scoped ENNReal NNReal

variable {d : ℕ}

theorem l1_le_of_minorant {f u : Phase d → ℝ} (hf : IsProbDensity f) (hu : IsProbDensity u)
    {a : ℝ} (ha : a ≤ 1) (hdom : ∀ᵐ z, a * u z ≤ f z) :
    ∫ z, |f z - u z| ≤ 2 * (1 - a) := by
  have hA : Integrable (fun z => f z - a * u z) := hf.2.1.sub (hu.2.1.const_mul _)
  have hB : Integrable (fun z => (1 - a) * u z) := hu.2.1.const_mul _
  calc
    ∫ z, |f z - u z| ≤ ∫ z, ((f z - a * u z) + (1 - a) * u z) := by
      apply integral_mono_ae (hf.2.1.sub hu.2.1).abs (hA.add hB)
      filter_upwards [hdom] with z hz
      change |f z - u z| ≤ (f z - a * u z) + (1 - a) * u z
      rw [abs_le]
      exact ⟨by nlinarith, by nlinarith [mul_nonneg (sub_nonneg.mpr ha) (hu.1 z)]⟩
    _ = 2 * (1 - a) := by
      rw [integral_add hA hB, integral_sub hf.2.1 (hu.2.1.const_mul a)]
      simp only [integral_const_mul, hf.2.2, hu.2.2]
      ring

theorem mass_tendsto_of_bounds {a : ℕ → ℝ}
    (hlo : ∀ j, 1 - loss j ≤ a j) (hhi : ∀ j, a j ≤ 1) :
    Tendsto a atTop (𝓝 1) := by
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le
    (g := fun j => 1 - loss j) (h := fun _ => 1)
  · simpa only [sub_zero] using
      (tendsto_const_nhds.sub loss_tendsto_zero :
        Tendsto (fun j => 1 - loss j) atTop (𝓝 (1 - 0 : ℝ)))
  · exact tendsto_const_nhds
  · exact hlo
  · exact hhi

theorem l1_tendsto_of_minorants {f : Phase d → ℝ} (hf : IsProbDensity f)
    {u : ℕ → Phase d → ℝ} {a : ℕ → ℝ} (hu : ∀ j, IsProbDensity (u j))
    (ha : ∀ j, a j ≤ 1) (ha1 : Tendsto a atTop (𝓝 1))
    (hdom : ∀ j, ∀ᵐ z, a j * u j z ≤ f z) :
    Tendsto (fun j => ∫ z, |f z - u j z|) atTop (𝓝 0) := by
  apply squeeze_zero (fun _ => integral_nonneg fun _ => abs_nonneg _)
    (fun j => l1_le_of_minorant hf (hu j) (ha j) (hdom j))
  have hh : Tendsto (fun j => (1 : ℝ) - a j) atTop (𝓝 (1 - 1)) := tendsto_const_nhds.sub ha1
  simpa only [sub_self, mul_zero] using hh.const_mul (2 : ℝ)

end KineticRiesz.Impl.LaneF.ContinuumUltra
