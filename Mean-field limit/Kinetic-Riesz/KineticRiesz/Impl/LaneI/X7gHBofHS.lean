module

public import KineticRiesz.Frozen.Shared.IsProbDensity
public import KineticRiesz.Frozen.Shared.velocitySlab
public import KineticRiesz.Frozen.Shared.Phase
public import KineticRiesz.Frozen.Shared.Pos
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# X7g helper `hB_of_hS` (QB proof node of IC.8, `Workers/QB/REVIEW_I_IC8_IC9_IC10_X70_STATEMENTS.md`)

For a probability density `f₀`, the first sum of `eq:slabs` (with the frozen `velocitySlab`) bounds `sup f₀`: every point lies in some
velocity slab (`ν i = ⌊z.2 i⌋`), so `f₀ z ≤ S`; and `S ≥ 0` is forced since a probability density is not `≤ 0` everywhere.
Hence the hypothesis `hB : ∀ z, f₀ z ≤ B` of IC.4 / IC.7 follows from `hS` with `B := S`; IC.8 and IC.9 omit `hB`.
No IC.1 dependence.
-/

set_option autoImplicit false

@[expose] public section

namespace KineticRiesz.Impl.LaneI.X7gHBofHS

open MeasureTheory KineticRiesz
open scoped ENNReal

theorem hB_of_hS {d : ℕ} {f₀ : Phase d → ℝ} (hp : IsProbDensity f₀) {S : ℝ}
    (hS : (∑' ν : Fin d → ℤ, ⨆ z ∈ velocitySlab ν, ENNReal.ofReal (f₀ z)) ≤ ENNReal.ofReal S) :
    ∀ z, f₀ z ≤ S := by
  have key : ∀ z, ENNReal.ofReal (f₀ z) ≤ ENNReal.ofReal S := fun z => by
    obtain ⟨ν, hν⟩ : ∃ ν : Fin d → ℤ, ∀ i, ν i = ⌊z.2.ofLp i⌋ := ⟨fun i => ⌊z.2.ofLp i⌋, fun _ => rfl⟩
    have hz : z ∈ velocitySlab ν := by
      intro i
      have h1 := Int.floor_le (z.2.ofLp i)
      have h2 := Int.lt_floor_add_one (z.2.ofLp i)
      rw [hν i, abs_le]
      constructor <;> linarith
    calc ENNReal.ofReal (f₀ z)
        ≤ ⨆ z' ∈ velocitySlab ν, ENNReal.ofReal (f₀ z') :=
          le_iSup₂ (f := fun z' (_ : z' ∈ velocitySlab ν) => ENNReal.ofReal (f₀ z')) z hz
      _ ≤ ∑' ν' : Fin d → ℤ, ⨆ z' ∈ velocitySlab ν', ENNReal.ofReal (f₀ z') :=
          ENNReal.le_tsum (f := fun ν' : Fin d → ℤ => ⨆ z' ∈ velocitySlab ν', ENNReal.ofReal (f₀ z')) ν
      _ ≤ ENNReal.ofReal S := hS
  intro z
  by_cases hS0 : 0 ≤ S
  · exact (ENNReal.ofReal_le_ofReal_iff hS0).1 (key z)
  · exfalso
    have h0 : ∀ z, f₀ z = 0 := fun z => by
      have h := key z
      rw [ENNReal.ofReal_of_nonpos (not_le.1 hS0).le, nonpos_iff_eq_zero,
        ENNReal.ofReal_eq_zero] at h
      exact le_antisymm h (hp.1 z)
    have h1 : ∫ z, f₀ z = 0 := by simp [h0]
    rw [hp.2.2] at h1
    exact one_ne_zero h1

end KineticRiesz.Impl.LaneI.X7gHBofHS
