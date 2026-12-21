module

public import KineticRiesz.Impl.LaneI.X7gGP5
public import KineticRiesz.Frozen.Shared.velocitySlab

/-!
# X7g node GP.6 (eq:globalP, smooth `κ = 1` form), source l.8767-8769, l.8869

Statement: K's approved text `Workers/K/shared/X7gGP5_GP6_stmt_v1.txt` (sha e2141eb9), `X7gGP6_globalP`; it is exactly the
`hP` premise of `LaneD.X7gCont.smoothLifespanFwd_eq_top_of_velBound` (X7g.1).
Route: `M₀` from compact support and continuity, `E₀` the actual energy, `N₀` the (finite) slab sum, GP.5 iterated
`⌈T / L₀⌉` times, with the bound `K^n - 1` on `[0, min (n L₀, b)]`.
-/

set_option autoImplicit false

@[expose] public section

namespace KineticRiesz.Impl.LaneI.X7gGP6

open Set MeasureTheory
open scoped ENNReal

variable {d : ℕ}

/-- The first slab sum of `eq:slabs` is finite for a bounded compactly supported function. -/
theorem slab_sum_lt_top {f₀ : Phase d → ℝ} (hc : HasCompactSupport f₀) {M : ℝ} (hM : ∀ z, f₀ z ≤ M) :
    (∑' ν : Fin d → ℤ, ⨆ z ∈ velocitySlab ν, ENNReal.ofReal (f₀ z)) < ⊤ := by
  obtain ⟨R, hR⟩ := hc.isCompact.isBounded.exists_norm_le
  have hRz : ∀ z, f₀ z ≠ 0 → ‖z‖ ≤ R := fun z hz => hR z (subset_tsupport _ hz)
  set m : ℕ := ⌈R⌉₊ + 2 with hm
  have hmR : R + 1 < (m : ℝ) - 1 + 1 := by
    have := Nat.le_ceil R
    push_cast [hm]
    linarith
  classical
  set F : Finset (Fin d → ℤ) := Fintype.piFinset (fun _ => Finset.Icc (-(m : ℤ)) (m : ℤ)) with hF
  have hzero : ∀ ν ∉ F, (⨆ z ∈ velocitySlab ν, ENNReal.ofReal (f₀ z)) = 0 := by
    intro ν hν
    rw [hF, Fintype.mem_piFinset] at hν
    simp only [not_forall, Finset.mem_Icc, not_and_or, not_le] at hν
    obtain ⟨i, hi⟩ := hν
    refine le_antisymm (iSup₂_le fun z hz => ?_) bot_le
    by_contra hne
    have hf0 : f₀ z ≠ 0 := by
      intro h0
      apply hne
      simp [h0]
    have hzR := hRz z hf0
    have hzi : |z.2.ofLp i| ≤ R := by
      have h1 : ‖z.2.ofLp i‖ ≤ ‖z.2‖ := PiLp.norm_apply_le z.2 i
      have h2 : ‖z.2‖ ≤ ‖z‖ := norm_snd_le z
      rw [Real.norm_eq_abs] at h1
      linarith
    have hslab := hz i
    rcases hi with hi | hi
    · have hi' : ((ν i : ℤ) : ℝ) < -(m : ℝ) := by exact_mod_cast hi
      have := (abs_le.1 hslab).2
      have := (abs_le.1 hzi).1
      linarith
    · have hi' : (m : ℝ) < ((ν i : ℤ) : ℝ) := by exact_mod_cast hi
      have := (abs_le.1 hslab).1
      have := (abs_le.1 hzi).2
      linarith
  rw [tsum_eq_sum hzero]
  refine ENNReal.sum_lt_top.2 fun ν _ => ?_
  exact lt_of_le_of_lt (iSup₂_le fun z _ => ENNReal.ofReal_le_ofReal (hM z)) ENNReal.ofReal_lt_top

/-- **GP.6 (eq:globalP, smooth `κ = 1` form).** -/
theorem X7gGP6_globalP :
    ∀ (d : ℕ) (s : ℝ), 3 ≤ d → 0 < s → s ≤ 3 * ((d : ℝ) - 1) / ((d : ℝ) + 2) →
    ∀ (f₀ : Phase d → ℝ), IsProbDensity f₀ → ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f₀ →
      HasCompactSupport f₀ →
    ∀ (T : ℝ), ∃ (P : ℝ), ∀ (b : ℝ), 0 < b → b ≤ T → ∀ (f : ℝ → Phase d → ℝ),
      IsSmoothRieszSol s 1 f₀ 0 b f → ∀ (Φ : ℝ → Phase d → Phase d),
      IsSmoothCharFlow s 1 f 0 b Φ → ∀ t ∈ Icc (0 : ℝ) b, ∀ z, ‖(Φ t z).2 - z.2‖ ≤ P := by
  intro d s hd hs0 hsr f₀ hprob hsm hc T
  obtain ⟨M₀, hM₀⟩ := (hsm.continuous).bounded_above_of_compact_support hc
  have hMle : ∀ z, f₀ z ≤ M₀ := fun z =>
    (le_abs_self (f₀ z)).trans (by rw [← Real.norm_eq_abs]; exact hM₀ z)
  set E₀ : ℝ := (∫ z, ‖z.2‖ ^ 2 * f₀ z) +
    (∫ q : Phase d × Phase d, rieszPotential s (q.1.1 - q.2.1) * (f₀ q.1 * f₀ q.2)) with hE₀
  set N₀ : ℝ := (∑' ν : Fin d → ℤ, ⨆ z ∈ velocitySlab ν, ENNReal.ofReal (f₀ z)).toReal with hN₀
  have hN : (∑' ν : Fin d → ℤ, ⨆ z ∈ velocitySlab ν, ENNReal.ofReal (f₀ z)) ≤ ENNReal.ofReal N₀ :=
    (ENNReal.ofReal_toReal (slab_sum_lt_top hc hMle).ne).ge
  obtain ⟨L₀, K, hL0, hL1, hG⟩ := X7gGP5.X7gGP5_step d s hd hs0 hsr M₀ E₀ N₀
  have hG' := hG f₀ hprob hc hMle le_rfl hN
  set n : ℕ := ⌈T / L₀⌉₊ with hn
  refine ⟨K ^ n - 1, ?_⟩
  intro b hb hbT f hf Φ hΦ t ht z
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

end KineticRiesz.Impl.LaneI.X7gGP6
