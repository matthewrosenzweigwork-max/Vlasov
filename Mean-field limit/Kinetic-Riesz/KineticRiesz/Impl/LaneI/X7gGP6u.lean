module

public import KineticRiesz.Impl.LaneI.X7gGP5
public import KineticRiesz.Impl.LaneI.X7gHBofHS
public import KineticRiesz.Frozen.Shared.velocitySlab

/-!
# X7g node GP.6u (eq:globalP, uniform smooth `κ = 1` form), source l.8755, l.8767-8769, l.8869, l.9396-9413

Statement: `Workers/I/shared/X7gGP6u_IC10u_stmt_v1.txt` (the exact approved text, once approved).
Route: the accepted GP.6 proof (`X7gGP6.X7gGP6_globalP`) with the three GP.5 constants taken from the hypotheses instead of from `f₀`:
`M₀ := S` (`hB_of_hS`), `E₀ := E`, `N₀ := S`, then GP.5 iterated `⌈T / L₀⌉` times.  IC.1-free.
-/

set_option autoImplicit false

@[expose] public section

namespace KineticRiesz.Impl.LaneI.X7gGP6u

open Set MeasureTheory
open scoped ENNReal

/-- **GP.6u (eq:globalP, uniform smooth `κ = 1` form).** -/
theorem X7gGP6u_globalP :
    ∀ (d : ℕ) (s : ℝ), 3 ≤ d → 0 < s → s ≤ 3 * ((d : ℝ) - 1) / ((d : ℝ) + 2) →
    ∀ (S E T : ℝ), ∃ (P : ℝ), ∀ (f₀ : Phase d → ℝ), IsProbDensity f₀ →
      ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f₀ → HasCompactSupport f₀ →
      (∑' ν : Fin d → ℤ, ⨆ z ∈ velocitySlab ν, ENNReal.ofReal (f₀ z)) ≤ ENNReal.ofReal S →
      (∫ z, ‖z.2‖ ^ 2 * f₀ z) + (∫ q : Phase d × Phase d,
        rieszPotential s (q.1.1 - q.2.1) * (f₀ q.1 * f₀ q.2)) ≤ E →
    ∀ (b : ℝ), 0 < b → b ≤ T → ∀ (f : ℝ → Phase d → ℝ),
      IsSmoothRieszSol s 1 f₀ 0 b f → ∀ (Φ : ℝ → Phase d → Phase d),
      IsSmoothCharFlow s 1 f 0 b Φ → ∀ t ∈ Set.Icc (0 : ℝ) b, ∀ z, ‖(Φ t z).2 - z.2‖ ≤ P := by
  intro d s hd hs0 hsr S E T
  obtain ⟨L₀, K, hL0, hL1, hG⟩ := KineticRiesz.Impl.LaneI.X7gGP5.X7gGP5_step d s hd hs0 hsr S E S
  set n : ℕ := ⌈T / L₀⌉₊ with hn
  refine ⟨K ^ n - 1, ?_⟩
  intro f₀ hprob _hsm hc hS hE b hb hbT f hf Φ hΦ t ht z
  have hMle : ∀ z, f₀ z ≤ S := KineticRiesz.Impl.LaneI.X7gHBofHS.hB_of_hS hprob hS
  have hG' := hG f₀ hprob hc hMle hE hS
  have key : ∀ m : ℕ, ∀ z, ∀ u ∈ Icc (0 : ℝ) (min ((m : ℝ) * L₀) b), ‖(Φ u z).2 - z.2‖ ≤ K ^ m - 1 := by
    intro m
    induction m with
    | zero =>
      intro z u hu
      have hu0 : u = 0 := by
        have h1 : min (((0 : ℕ) : ℝ) * L₀) b ≤ 0 := by simp
        exact le_antisymm (hu.2.trans h1) hu.1
      rw [hu0, hΦ.1 z]
      simp
    | succ m ih =>
      intro z u hu
      have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
      have ha : 0 ≤ min ((m : ℝ) * L₀) b := le_min (mul_nonneg hm0 hL0.le) hb.le
      have hab : min ((m : ℝ) * L₀) b ≤ min (((m + 1 : ℕ) : ℝ) * L₀) b :=
        min_le_min (by push_cast; nlinarith) le_rfl
      have hbb : min (((m + 1 : ℕ) : ℝ) * L₀) b ≤ b := min_le_right _ _
      have hL : min (((m + 1 : ℕ) : ℝ) * L₀) b - min ((m : ℝ) * L₀) b ≤ L₀ := by
        have : min (((m + 1 : ℕ) : ℝ) * L₀) b ≤ min ((m : ℝ) * L₀) b + L₀ := by
          rcases le_total ((m : ℝ) * L₀) b with h | h
          · rw [min_eq_left h]
            exact (min_le_left _ _).trans (by push_cast; linarith)
          · rw [min_eq_right h]
            exact (min_le_right _ _).trans (by linarith)
        linarith
      have h := hG' b hb f hf Φ hΦ _ _ ha hab hbb hL (K ^ m - 1) ih z u hu
      calc ‖(Φ u z).2 - z.2‖ ≤ K * (1 + (K ^ m - 1)) - 1 := h
        _ = K ^ (m + 1) - 1 := by ring
  have hnL : T ≤ (n : ℝ) * L₀ := by
    have := Nat.le_ceil (T / L₀)
    rwa [div_le_iff₀ hL0] at this
  have hmin : min ((n : ℝ) * L₀) b = b := min_eq_right (hbT.trans hnL)
  exact key n z t (by rw [hmin]; exact ht)

end KineticRiesz.Impl.LaneI.X7gGP6u
