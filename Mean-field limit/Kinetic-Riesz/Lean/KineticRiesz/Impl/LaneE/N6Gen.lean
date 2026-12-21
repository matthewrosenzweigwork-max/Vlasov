module

public import KineticRiesz.Impl.LaneE.N6Top

/-!
# X5s.1a: the N6-top bounds from uniform facts along smooth solutions (generic data)

`N6Top.n6_top` uses its bump hypothesis only through `sol_facts` (a support radius `R`, a density bound
`Bρ` and, above Coulomb, the rough field's Lipschitz bound, all uniform in `b` and `f`). Here those
facts are a hypothesis `hfacts` for any smooth, compactly supported datum `f₀`. The proof is the
`n6_zero` / `n6_one` / `n6_upto` route verbatim, with `hfacts` for `sol_facts`. Consumed by X5s.1b
for the approximants `μ_j` (constants may depend on `j`, never on `b` or `f`).
-/

set_option autoImplicit false

@[expose] public section

namespace KineticRiesz.Impl.LaneE.N6Top

open Set MeasureTheory Metric
open scoped ContDiff NNReal ENNReal

variable {d : ℕ}

section gen

variable {f₀ : Phase d → ℝ} {s : ℝ} {T R Bρ L : ℝ}

/-- Order 0 from the facts. -/
theorem n6g_zero (hs0 : 0 ≤ s) (hsd1 : s + 1 < d)
    (hf₀ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f₀) (hf₀c : HasCompactSupport f₀)
    (hfacts : ∀ b : ℝ, 0 < b → b ≤ T → ∀ f : ℝ → Phase d → ℝ,
      IsSmoothRieszSol s 1 f₀ 0 b f → ∀ t ∈ Icc (0 : ℝ) b,
        (∀ z, f t z ≠ 0 → ‖z‖ ≤ R) ∧ (∀ y, |spatialDensity (f t) y| ≤ Bρ) ∧
        ((d : ℝ) - 2 < s → ∀ x, ‖fderiv ℝ (rieszFieldSmooth s (f t)) x‖ ≤ L)) :
    ∃ L0 : ℝ, ∀ b : ℝ, 0 < b → b ≤ T → ∀ f : ℝ → Phase d → ℝ,
      IsSmoothRieszSol s 1 f₀ 0 b f → ∀ t ∈ Icc (0 : ℝ) b, ∀ x,
        ‖iteratedFDeriv ℝ 0 (rieszFieldSmooth s (f t)) x‖ ≤ L0 := by
  have hs := X5b.lemRange_of hs0 hsd1
  obtain ⟨C0, -, hC0⟩ := exists_bound_upto hf₀ hf₀c 0
  refine ⟨fieldC d s R * C0, fun b hb hbT f hf t ht x => ?_⟩
  have hf' : IsSmoothRieszSolExt s 1 (fun _ _ => 0) f₀ 0 b f := hf
  have hsl := LaneD.SpatialDecay.contDiff_slice ht hf'.smooth
  have hRt := (hfacts b hb hbT f hf t ht).1
  obtain ⟨Z, -, -, -, hft⟩ := n6_setup hs hb hf
  refine norm_iteratedFDeriv_rieszFieldSmooth_le hs0 hsd1 0 hsl (hasCompactSupport_of_le hRt) hRt
    (fun z => ?_) x
  rw [norm_iteratedFDeriv_zero, hft t ht z]
  have := hC0 0 le_rfl (Z t 0 z)
  rwa [norm_iteratedFDeriv_zero] at this

/-- Order 1 from the facts, in the three cases of `n6_one`. -/
theorem n6g_one (hs0 : 0 ≤ s) (hR0 : 0 ≤ R) (hB0 : 0 ≤ Bρ)
    (hf₀ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f₀) (hf₀c : HasCompactSupport f₀)
    (hfacts : ∀ b : ℝ, 0 < b → b ≤ T → ∀ f : ℝ → Phase d → ℝ,
      IsSmoothRieszSol s 1 f₀ 0 b f → ∀ t ∈ Icc (0 : ℝ) b,
        (∀ z, f t z ≠ 0 → ‖z‖ ≤ R) ∧ (∀ y, |spatialDensity (f t) y| ≤ Bρ) ∧
        ((d : ℝ) - 2 < s → ∀ x, ‖fderiv ℝ (rieszFieldSmooth s (f t)) x‖ ≤ L)) :
    ∃ L1 : ℝ, ∀ b : ℝ, 0 < b → b ≤ T → ∀ f : ℝ → Phase d → ℝ,
      IsSmoothRieszSol s 1 f₀ 0 b f → ∀ t ∈ Icc (0 : ℝ) b, ∀ x,
        ‖iteratedFDeriv ℝ 1 (rieszFieldSmooth s (f t)) x‖ ≤ L1 := by
  set V : ℝ := (volume : Measure (Pos d)).real (closedBall 0 R) with hVdef
  have hρ : ∀ b : ℝ, 0 < b → b ≤ T → ∀ f : ℝ → Phase d → ℝ, IsSmoothRieszSol s 1 f₀ 0 b f →
      ∀ t ∈ Icc (0 : ℝ) b, ContDiff ℝ 1 (spatialDensity (f t)) ∧
        HasCompactSupport (spatialDensity (f t)) ∧ ∫ y, |spatialDensity (f t) y| ≤ V * Bρ := by
    intro b hb hbT f hf t ht
    have hf' : IsSmoothRieszSolExt s 1 (fun _ _ => 0) f₀ 0 b f := hf
    have hsl := LaneD.SpatialDecay.contDiff_slice ht hf'.smooth
    obtain ⟨hRt, hBt, -⟩ := hfacts b hb hbT f hf t ht
    obtain ⟨hC, hc, hvan, -⟩ := rho_deriv_le 0 hsl hRt (le_supD 0 hsl hR0 hRt)
    refine ⟨by simpa using hC, hc, ?_⟩
    have := integral_norm_le_of_support (g := spatialDensity (f t)) hvan
      (fun w => by rw [Real.norm_eq_abs]; exact hBt w)
    simpa [Real.norm_eq_abs] using this
  rcases lt_trichotomy s ((d : ℝ) - 2) with hlt | heq | hgt
  · obtain ⟨C, hC, hK⟩ := SingIBP.exists_norm_fderiv_rieszFieldSmooth_le hs0 (by linarith)
    refine ⟨C * (Bρ + V * Bρ), fun b hb hbT f hf t ht x => ?_⟩
    obtain ⟨h1, h2, h3⟩ := hρ b hb hbT f hf t ht
    rw [norm_iteratedFDeriv_one]
    exact (hK (f t) h1 h2 Bρ (hfacts b hb hbT f hf t ht).2.1 x).trans
      (mul_le_mul_of_nonneg_left (by linarith) hC)
  · obtain ⟨C1, -, hC1⟩ := exists_bound_upto hf₀ hf₀c 1
    have hC1' : ∀ z, ‖fderiv ℝ f₀ z‖ ≤ C1 := fun z => by
      rw [← norm_iteratedFDeriv_one]; exact hC1 1 le_rfl z
    obtain ⟨L1, hL1⟩ := n6_one_log (T := T) hs0 heq ((norm_nonneg _).trans (hC1' 0)) hR0 hB0
      hf₀ hC1'
    refine ⟨L1, fun b hb hbT f hf t ht x => ?_⟩
    rw [norm_iteratedFDeriv_one]
    exact hL1 b hb hbT f hf (fun u hu => (hfacts b hb hbT f hf u hu).1)
      (fun u hu => (hfacts b hb hbT f hf u hu).2.1) t ht x
  · refine ⟨L, fun b hb hbT f hf t ht x => ?_⟩
    rw [norm_iteratedFDeriv_one]
    exact (hfacts b hb hbT f hf t ht).2.2 hgt x

/-- X5s.1a: all orders `≤ n` from the facts. -/
theorem n6g_upto (hs0 : 0 ≤ s) (hsd : s < (d : ℝ) - 1) (hR0 : 0 ≤ R) (hB0 : 0 ≤ Bρ)
    (hf₀ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f₀) (hf₀c : HasCompactSupport f₀)
    (hfacts : ∀ b : ℝ, 0 < b → b ≤ T → ∀ f : ℝ → Phase d → ℝ,
      IsSmoothRieszSol s 1 f₀ 0 b f → ∀ t ∈ Icc (0 : ℝ) b,
        (∀ z, f t z ≠ 0 → ‖z‖ ≤ R) ∧ (∀ y, |spatialDensity (f t) y| ≤ Bρ) ∧
        ((d : ℝ) - 2 < s → ∀ x, ‖fderiv ℝ (rieszFieldSmooth s (f t)) x‖ ≤ L)) (n : ℕ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ b : ℝ, 0 < b → b ≤ T → ∀ f : ℝ → Phase d → ℝ,
      IsSmoothRieszSol s 1 f₀ 0 b f → ∀ t ∈ Icc (0 : ℝ) b, ∀ j ≤ n, ∀ x,
        ‖iteratedFDeriv ℝ j (rieszFieldSmooth s (f t)) x‖ ≤ K := by
  have hsd1 : s + 1 < d := by linarith
  induction n with
  | zero =>
    obtain ⟨K, hK⟩ := n6g_zero hs0 hsd1 hf₀ hf₀c hfacts
    refine ⟨max K 0, le_max_right _ _, fun b hb hbT f hf t ht j hj x => ?_⟩
    obtain rfl : j = 0 := by omega
    exact (hK b hb hbT f hf t ht x).trans (le_max_left _ _)
  | succ n ih =>
    obtain ⟨K, hK0, hK⟩ := ih
    obtain ⟨M, hM⟩ : ∃ M : ℝ, ∀ b : ℝ, 0 < b → b ≤ T → ∀ f : ℝ → Phase d → ℝ,
        IsSmoothRieszSol s 1 f₀ 0 b f → ∀ t ∈ Icc (0 : ℝ) b, ∀ x,
          ‖iteratedFDeriv ℝ (n + 1) (rieszFieldSmooth s (f t)) x‖ ≤ M := by
      rcases Nat.eq_zero_or_pos n with hn | hn
      · subst hn
        exact n6g_one hs0 hR0 hB0 hf₀ hf₀c hfacts
      · obtain ⟨C0, hC00, hC0⟩ := exists_bound_upto hf₀ hf₀c (n + 1)
        obtain ⟨M, hM⟩ := n6_flow_top hs0 hsd1 (n + 1) (by omega) (le_max_right T 0) hK0 hC00
          hR0 hf₀ hC0
        exact ⟨M, fun b hb hbT f hf t ht x => hM b hb (hbT.trans (le_max_left _ _)) f hf
          (fun u hu => (hfacts b hb hbT f hf u hu).1)
          (fun u hu j _ hj y => hK b hb hbT f hf u hu j (by omega) y) t ht x⟩
    refine ⟨max K M, hK0.trans (le_max_left _ _), fun b hb hbT f hf t ht j hj x => ?_⟩
    rcases Nat.lt_or_ge j (n + 1) with hlt | hge
    · exact (hK b hb hbT f hf t ht j (by omega) x).trans (le_max_left _ _)
    · obtain rfl : j = n + 1 := by omega
      exact (hM b hb hbT f hf t ht x).trans (le_max_right _ _)

/-- X5s.1a: the clause-(5) bounds (support radius and orders `≤ 6`) from the facts. -/
theorem n6_top_of_facts (hs0 : 0 ≤ s) (hsd : s < (d : ℝ) - 1) (hR0 : 0 ≤ R) (hB0 : 0 ≤ Bρ)
    (hf₀ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f₀) (hf₀c : HasCompactSupport f₀)
    (hfacts : ∀ b : ℝ, 0 < b → b ≤ T → ∀ f : ℝ → Phase d → ℝ,
      IsSmoothRieszSol s 1 f₀ 0 b f → ∀ t ∈ Icc (0 : ℝ) b,
        (∀ z, f t z ≠ 0 → ‖z‖ ≤ R) ∧ (∀ y, |spatialDensity (f t) y| ≤ Bρ) ∧
        ((d : ℝ) - 2 < s → ∀ x, ‖fderiv ℝ (rieszFieldSmooth s (f t)) x‖ ≤ L)) :
    ∃ B : ℝ, ∀ b : ℝ, 0 < b → b ≤ T → ∀ f : ℝ → Phase d → ℝ,
      IsSmoothRieszSol s 1 f₀ 0 b f → ∀ t ∈ Icc (0 : ℝ) b,
        tsupport (f t) ⊆ closedBall 0 R ∧
        ∀ j ≤ 6, ∀ x, ‖iteratedFDeriv ℝ j (rieszFieldSmooth s (f t)) x‖ ≤ B := by
  obtain ⟨B, -, hB⟩ := n6g_upto hs0 hsd hR0 hB0 hf₀ hf₀c hfacts 6
  refine ⟨B, fun b hb hbT f hf t ht => ⟨?_, hB b hb hbT f hf t ht⟩⟩
  exact closure_minimal (fun z hz => mem_closedBall_zero_iff.2
    ((hfacts b hb hbT f hf t ht).1 z hz)) isClosed_closedBall

end gen

end KineticRiesz.Impl.LaneE.N6Top
