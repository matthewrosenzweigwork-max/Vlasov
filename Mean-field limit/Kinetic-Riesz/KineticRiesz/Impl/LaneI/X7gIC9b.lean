module

public import KineticRiesz.Frozen.Shared.IsSmoothRieszSol
public import KineticRiesz.Impl.LaneD.FieldPackage
public import KineticRiesz.Impl.LaneI.X7gIC5Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# X7g helper IC.9b: the acceleration of an individual smooth solution is bounded (QB proof node of IC.9/IC.10)

Source: eq:ic9 (l.9035-9040) and the remark "finite for each of the individual smooth solutions".  For a smooth rapidly decaying solution
on `[0,b]` the force field `E_t = rieszFieldSmooth s (f t)` is bounded uniformly in `(t, x)` (staged
`LaneD.FieldPackage.bdd_iteratedFDeriv_rieszFieldSmooth`, `k = 0`), hence `a(z) = ∫_0^b |E_t(Φ_t z)| dt ≤ B b` for every map `Φ`
(no property of the characteristic flow is used, so the bound holds a fortiori for `IsSmoothCharFlow s 1 f 0 b Φ`).  Also `a ≥ 0`.
No dependence on IC.1.
-/

set_option autoImplicit false

@[expose] public section

namespace KineticRiesz.Impl.LaneI.X7gIC9b

open Set MeasureTheory KineticRiesz KineticRiesz.Impl.LaneI.X7gIC5

/-- The acceleration `a(z) = ∫_0^b |E_t(X_t(z))| dt` is nonnegative. -/
theorem accel_nonneg {d : ℕ} {s : ℝ} {b : ℝ} (hb : 0 ≤ b) (f : ℝ → Phase d → ℝ)
    (Φ : ℝ → Phase d → Phase d) (z : Phase d) : 0 ≤ accel s f Φ b z :=
  intervalIntegral.integral_nonneg hb fun _ _ => norm_nonneg _

/-- **IC.9b.** For a smooth rapidly decreasing solution on `[0,b]` the acceleration `a(z)` is bounded above uniformly in `z`:
`∃ Λ, ∀ z, 1 + a(z) ≤ Λ`. -/
theorem accel_bdd {d : ℕ} {s : ℝ} (hs : (0 < s ∧ s < d) ∨ (s = 0 ∧ 2 ≤ d)) {f₀ : Phase d → ℝ} {b : ℝ}
    (hb : 0 ≤ b) {f : ℝ → Phase d → ℝ} (hf : IsSmoothRieszSol s 1 f₀ 0 b f)
    (Φ : ℝ → Phase d → Phase d) : ∃ Λ : ℝ, ∀ z, 1 + accel s f Φ b z ≤ Λ := by
  have hf' : IsSmoothRieszSolExt s 1 (fun _ _ => 0) f₀ 0 b f := hf
  have hsl : ∀ i : Icc (0 : ℝ) b, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (f i) := fun i => by
    have := hf'.smooth.comp (contDiff_const.prodMk contDiff_id).contDiffOn (s := univ)
      (fun z _ => (show ((i : ℝ), z) ∈ Icc 0 b ×ˢ (univ : Set (Phase d)) from ⟨i.2, mem_univ z⟩))
    exact contDiffOn_univ.1 this
  have hdec : ∀ k L : ℕ, ∃ C : ℝ, ∀ (i : Icc (0 : ℝ) b) z,
      ‖z‖ ^ L * ‖iteratedFDeriv ℝ k (f i) z‖ ≤ C := fun k L => by
    obtain ⟨C, hC⟩ := hf'.decay k L
    exact ⟨C, fun i z => hC i i.2 z k le_rfl⟩
  obtain ⟨B, hB⟩ := KineticRiesz.Impl.LaneD.FieldPackage.bdd_iteratedFDeriv_rieszFieldSmooth hs hsl hdec 0
  refine ⟨1 + B * b, fun z => ?_⟩
  have hbd : ∀ t ∈ Set.uIoc (0 : ℝ) b, ‖‖rieszFieldSmooth s (f t) (Φ t z).1‖‖ ≤ B := fun t ht => by
    rw [Set.uIoc_of_le hb] at ht
    have h := hB ⟨t, ht.1.le, ht.2⟩ (Φ t z).1
    rw [norm_iteratedFDeriv_zero] at h
    rwa [norm_norm]
  have h1 := intervalIntegral.norm_integral_le_of_norm_le_const hbd
  rw [sub_zero, abs_of_nonneg hb] at h1
  have h2 : accel s f Φ b z ≤ B * b := (Real.le_norm_self _).trans h1
  linarith

end KineticRiesz.Impl.LaneI.X7gIC9b
