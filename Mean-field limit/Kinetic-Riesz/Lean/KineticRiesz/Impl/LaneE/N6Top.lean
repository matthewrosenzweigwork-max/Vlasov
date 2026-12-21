module

public import KineticRiesz.Impl.LaneE.N6TopOne
public import KineticRiesz.Impl.LaneE.N6Shared
public import KineticRiesz.Impl.LaneA.BumpIdent

/-!
# B2 / N6-top, assembly (route L, PRD-37)

For bump data `f₀` (`BumpWith`), `0 ≤ s < d - 1`, `2 ≤ d`, and a rough solution
`hΦ : IsRieszCharSol s f₀ Tst Φ`, every smooth solution (κ = 1) on `[0,b]`, `0 < b ≤ Tst`, satisfies
the bounds of clause (5) of lem:local with constants `R`, `B` that do not depend on `b` or `f`:
`tsupport (f t) ⊆ closedBall 0 R` and `‖D^j rieszFieldSmooth s (f t)‖ ≤ B` for `j ≤ 6`.

* `sol_facts`: `Φ' = Φ` on `[0,b]` (X5b + A's bump uniqueness), hence a uniform support radius (N6-R),
  a uniform density bound (N6-ρ) and the field identification with `Φ`'s marginal;
* order 0: `N6TopField` with `j = 0`;
* order 1 (N6-F): (i) `d - 2 < s`: `hΦ.lip_force`; (ii) `s < d - 2`: `SingIBP`; (iii) `s = d - 2`:
  `N6TopOne.n6_one_log`;
* orders `2 … n`: `N6TopFlow.n6_flow_top`, by induction (`n6_upto`).

No frozen statement; `n6_top` is the N6-top node of the rieszTMax plan.
-/

set_option autoImplicit false

@[expose] public section

namespace KineticRiesz.Impl.LaneE.N6Top

open Set MeasureTheory Metric
open scoped ContDiff NNReal ENNReal

variable {d : ℕ}

/-- Bounds for all derivatives of order `≤ n` of a smooth compactly supported function. -/
theorem exists_bound_upto {g : Phase d → ℝ} (hg : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) g)
    (hgc : HasCompactSupport g) (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ j ≤ n, ∀ z, ‖iteratedFDeriv ℝ j g z‖ ≤ C := by
  have hone : ∀ i : ℕ, ∃ M : ℝ, ∀ z, ‖iteratedFDeriv ℝ i g z‖ ≤ M := fun i => by
    obtain ⟨M, hM⟩ := ((hg.continuous_iteratedFDeriv (by exact_mod_cast le_top)).norm
      ).bddAbove_range_of_hasCompactSupport (hgc.iteratedFDeriv (𝕜 := ℝ) i).norm
    exact ⟨M, fun z => hM ⟨z, rfl⟩⟩
  induction n with
  | zero =>
    obtain ⟨M, hM⟩ := hone 0
    exact ⟨max M 0, le_max_right _ _, fun j hj z => by
      obtain rfl : j = 0 := by omega
      exact (hM z).trans (le_max_left _ _)⟩
  | succ n ih =>
    obtain ⟨C, hC0, hC⟩ := ih
    obtain ⟨M, hM⟩ := hone (n + 1)
    refine ⟨max C M, hC0.trans (le_max_left _ _), fun j hj z => ?_⟩
    rcases Nat.lt_or_ge j (n + 1) with h | h
    · exact (hC j (by omega) z).trans (le_max_left _ _)
    · obtain rfl : j = n + 1 := by omega
      exact (hM z).trans (le_max_right _ _)

section bump

variable {q : ℕ} {hq : 2 * q ≤ d} {c : ℝ} {h f₀ : Phase d → ℝ}

/-- Uniform facts along every smooth solution on `[0,b] ⊆ [0,Tst]`, from the rough solution `Φ`. -/
theorem sol_facts (hd : 2 ≤ d) {s : ℝ} (hs0 : 0 ≤ s) (hsd : s < (d : ℝ) - 1)
    (hbump : LaneF.BumpWith q hq c h f₀) {Tst : ℝ} {Φ : ℝ → Phase d → Phase d}
    (hΦ : IsRieszCharSol s f₀ Tst Φ) :
    ∃ R Bρ : ℝ, 0 ≤ R ∧ 0 ≤ Bρ ∧ ∀ b : ℝ, 0 < b → b ≤ Tst → ∀ f : ℝ → Phase d → ℝ,
      IsSmoothRieszSol s 1 f₀ 0 b f → ∀ t ∈ Icc (0 : ℝ) b,
        (∀ z, f t z ≠ 0 → ‖z‖ ≤ R) ∧ (∀ y, |spatialDensity (f t) y| ≤ Bρ) ∧
        rieszFieldSmooth s (f t) = rieszField s ((pushDensity f₀ Φ t).map Prod.fst) := by
  have hsd1 : s + 1 < d := by linarith
  have hs := X5b.lemRange_of hs0 hsd1
  obtain ⟨R0, hR0⟩ := LaneA.bumpWith_support hbump
  obtain ⟨R, hR⟩ := N6.charSol_bound hΦ R0
  obtain ⟨Rρ, hRρ⟩ := hΦ.density_bound
  refine ⟨max R 0, Rρ, le_max_right _ _, Rρ.2, fun b hb hbT f hf t ht => ?_⟩
  have htT : t ∈ Icc (0 : ℝ) Tst := ⟨ht.1, ht.2.trans hbT⟩
  obtain ⟨Φ', hΦ'⟩ := X5b.exists_charFlow hs hb hf
  have hΦ'b := X5b.isRieszCharSol_of_smooth hs0 hsd1 (LaneA.bumpWith_nonneg hbump)
    (LaneA.bumpWith_hasCompactSupport hbump) hb hf hΦ'
  have heq := LaneA.rieszCharSol_eqOn_of_bump hd hs0 hsd hbump (LaneA.rieszCharSol_mono hΦ hbT)
    hΦ'b
  have hpush : pushDensity f₀ Φ t = pushDensity f₀ Φ' t := by
    simp only [pushDensity, heq t ht]
  obtain ⟨Rf, hRf⟩ := X5b.sol_nonneg_and_support hs (LaneA.bumpWith_nonneg hbump)
    (LaneA.bumpWith_hasCompactSupport hbump) hb hf hΦ'
  obtain ⟨Y, Yi, -, -, hinv, hconst, hΦY⟩ := LaneH.charFlow_eq_flow hs hb le_rfl hb.le hf hΦ'
  refine ⟨fun z hne => ?_, fun y => ?_, ?_⟩
  · have hz : Y t (Yi t z) = z := (hinv t).2 z
    rw [← hz] at hne ⊢
    rw [hconst t ht] at hne
    have h1 := hR t htT (Yi t z) (hR0 _ hne)
    rw [← hΦY t ht, ← heq t ht]
    exact h1.trans (le_max_left _ _)
  · obtain ⟨hρ, -, hρ0⟩ := X5b.rho_facts hf hRf ht
    have hm := X5b.marginal_eq hs hb hf hΦ' (fun u hu => (hRf u hu).1) ht
    rw [← hpush] at hm
    have hle := hRρ t htT
    rw [hm] at hle
    rw [abs_of_nonneg (hρ0 y)]
    exact N6.le_of_withDensity_le hρ.continuous hle y
  · rw [hpush]
    exact (X5b.rieszField_marginal_eq hs0 hsd1 hb hf hΦ' hRf ht).symm

/-- Order 0. -/
theorem n6_zero (hd : 2 ≤ d) {s : ℝ} (hs0 : 0 ≤ s) (hsd : s < (d : ℝ) - 1)
    (hbump : LaneF.BumpWith q hq c h f₀) {Tst : ℝ} {Φ : ℝ → Phase d → Phase d}
    (hΦ : IsRieszCharSol s f₀ Tst Φ) :
    ∃ L : ℝ, ∀ b : ℝ, 0 < b → b ≤ Tst → ∀ f : ℝ → Phase d → ℝ,
      IsSmoothRieszSol s 1 f₀ 0 b f → ∀ t ∈ Icc (0 : ℝ) b, ∀ x,
        ‖iteratedFDeriv ℝ 0 (rieszFieldSmooth s (f t)) x‖ ≤ L := by
  have hsd1 : s + 1 < d := by linarith
  have hs := X5b.lemRange_of hs0 hsd1
  obtain ⟨R, Bρ, hR0, -, hfacts⟩ := sol_facts hd hs0 hsd hbump hΦ
  obtain ⟨C0, -, hC0⟩ := exists_bound_upto (LaneA.bumpWith_contDiff hbump)
    (LaneA.bumpWith_hasCompactSupport hbump) 0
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

/-- Order 1 (N6-F), in its three cases. -/
theorem n6_one (hd : 2 ≤ d) {s : ℝ} (hs0 : 0 ≤ s) (hsd : s < (d : ℝ) - 1)
    (hbump : LaneF.BumpWith q hq c h f₀) {Tst : ℝ} {Φ : ℝ → Phase d → Phase d}
    (hΦ : IsRieszCharSol s f₀ Tst Φ) :
    ∃ L : ℝ, ∀ b : ℝ, 0 < b → b ≤ Tst → ∀ f : ℝ → Phase d → ℝ,
      IsSmoothRieszSol s 1 f₀ 0 b f → ∀ t ∈ Icc (0 : ℝ) b, ∀ x,
        ‖iteratedFDeriv ℝ 1 (rieszFieldSmooth s (f t)) x‖ ≤ L := by
  have hsd1 : s + 1 < d := by linarith
  obtain ⟨R, Bρ, hR0, hB0, hfacts⟩ := sol_facts hd hs0 hsd hbump hΦ
  set V : ℝ := (volume : Measure (Pos d)).real (closedBall 0 R) with hVdef
  have hV : 0 ≤ V := measureReal_nonneg
  -- density facts along a solution
  have hρ : ∀ b : ℝ, 0 < b → b ≤ Tst → ∀ f : ℝ → Phase d → ℝ, IsSmoothRieszSol s 1 f₀ 0 b f →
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
  · -- (ii) s < d - 2
    obtain ⟨C, hC, hK⟩ := SingIBP.exists_norm_fderiv_rieszFieldSmooth_le hs0 (by linarith)
    refine ⟨C * (Bρ + V * Bρ), fun b hb hbT f hf t ht x => ?_⟩
    obtain ⟨h1, h2, h3⟩ := hρ b hb hbT f hf t ht
    rw [norm_iteratedFDeriv_one]
    exact (hK (f t) h1 h2 Bρ (hfacts b hb hbT f hf t ht).2.1 x).trans
      (mul_le_mul_of_nonneg_left (by linarith) hC)
  · -- (iii) s = d - 2
    obtain ⟨C1, -, hC1⟩ := exists_bound_upto (LaneA.bumpWith_contDiff hbump)
      (LaneA.bumpWith_hasCompactSupport hbump) 1
    have hC1' : ∀ z, ‖fderiv ℝ f₀ z‖ ≤ C1 := fun z => by
      rw [← norm_iteratedFDeriv_one]; exact hC1 1 le_rfl z
    obtain ⟨L, hL⟩ := n6_one_log (T := Tst) hs0 heq ((norm_nonneg _).trans (hC1' 0)) hR0 hB0
      (LaneA.bumpWith_contDiff hbump) hC1'
    refine ⟨L, fun b hb hbT f hf t ht x => ?_⟩
    rw [norm_iteratedFDeriv_one]
    exact hL b hb hbT f hf (fun u hu => (hfacts b hb hbT f hf u hu).1)
      (fun u hu => (hfacts b hb hbT f hf u hu).2.1) t ht x
  · -- (i) d - 2 < s
    obtain ⟨L, hL⟩ := hΦ.lip_force hgt
    refine ⟨L, fun b hb hbT f hf t ht x => ?_⟩
    rw [norm_iteratedFDeriv_one, (hfacts b hb hbT f hf t ht).2.2]
    exact norm_fderiv_le_of_lipschitz ℝ (hL t ⟨ht.1, ht.2.trans hbT⟩)

/-- All orders `≤ n`. -/
theorem n6_upto (hd : 2 ≤ d) {s : ℝ} (hs0 : 0 ≤ s) (hsd : s < (d : ℝ) - 1)
    (hbump : LaneF.BumpWith q hq c h f₀) {Tst : ℝ} {Φ : ℝ → Phase d → Phase d}
    (hΦ : IsRieszCharSol s f₀ Tst Φ) (n : ℕ) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ b : ℝ, 0 < b → b ≤ Tst → ∀ f : ℝ → Phase d → ℝ,
      IsSmoothRieszSol s 1 f₀ 0 b f → ∀ t ∈ Icc (0 : ℝ) b, ∀ j ≤ n, ∀ x,
        ‖iteratedFDeriv ℝ j (rieszFieldSmooth s (f t)) x‖ ≤ L := by
  have hsd1 : s + 1 < d := by linarith
  induction n with
  | zero =>
    obtain ⟨L, hL⟩ := n6_zero hd hs0 hsd hbump hΦ
    refine ⟨max L 0, le_max_right _ _, fun b hb hbT f hf t ht j hj x => ?_⟩
    obtain rfl : j = 0 := by omega
    exact (hL b hb hbT f hf t ht x).trans (le_max_left _ _)
  | succ n ih =>
    obtain ⟨K, hK0, hK⟩ := ih
    obtain ⟨M, hM⟩ : ∃ M : ℝ, ∀ b : ℝ, 0 < b → b ≤ Tst → ∀ f : ℝ → Phase d → ℝ,
        IsSmoothRieszSol s 1 f₀ 0 b f → ∀ t ∈ Icc (0 : ℝ) b, ∀ x,
          ‖iteratedFDeriv ℝ (n + 1) (rieszFieldSmooth s (f t)) x‖ ≤ M := by
      rcases Nat.eq_zero_or_pos n with hn | hn
      · subst hn
        exact n6_one hd hs0 hsd hbump hΦ
      · obtain ⟨R, _, hR0, _, hfacts⟩ := sol_facts hd hs0 hsd hbump hΦ
        obtain ⟨C0, hC00, hC0⟩ := exists_bound_upto (LaneA.bumpWith_contDiff hbump)
          (LaneA.bumpWith_hasCompactSupport hbump) (n + 1)
        obtain ⟨M, hM⟩ := n6_flow_top hs0 hsd1 (n + 1) (by omega) (le_max_right Tst 0) hK0 hC00
          hR0 (LaneA.bumpWith_contDiff hbump) hC0
        exact ⟨M, fun b hb hbT f hf t ht x => hM b hb (hbT.trans (le_max_left _ _)) f hf
          (fun u hu => (hfacts b hb hbT f hf u hu).1)
          (fun u hu j _ hj y => hK b hb hbT f hf u hu j (by omega) y) t ht x⟩
    refine ⟨max K M, hK0.trans (le_max_left _ _), fun b hb hbT f hf t ht j hj x => ?_⟩
    rcases Nat.lt_or_ge j (n + 1) with hlt | hge
    · exact (hK b hb hbT f hf t ht j (by omega) x).trans (le_max_left _ _)
    · obtain rfl : j = n + 1 := by omega
      exact (hM b hb hbT f hf t ht x).trans (le_max_right _ _)

/-- **N6-top.** The clause-(5) bounds, uniformly over all smooth solutions on `[0,b] ⊆ [0,Tst]`. -/
theorem n6_top (hd : 2 ≤ d) {s : ℝ} (hs0 : 0 ≤ s) (hsd : s < (d : ℝ) - 1)
    (hbump : LaneF.BumpWith q hq c h f₀) {Tst : ℝ} {Φ : ℝ → Phase d → Phase d}
    (hΦ : IsRieszCharSol s f₀ Tst Φ) :
    ∃ R B : ℝ, ∀ b : ℝ, 0 < b → b ≤ Tst → ∀ f : ℝ → Phase d → ℝ,
      IsSmoothRieszSol s 1 f₀ 0 b f → ∀ t ∈ Icc (0 : ℝ) b,
        tsupport (f t) ⊆ closedBall 0 R ∧
        ∀ j ≤ 6, ∀ x, ‖iteratedFDeriv ℝ j (rieszFieldSmooth s (f t)) x‖ ≤ B := by
  obtain ⟨R, _, _, _, hfacts⟩ := sol_facts hd hs0 hsd hbump hΦ
  obtain ⟨B, -, hB⟩ := n6_upto hd hs0 hsd hbump hΦ 6
  refine ⟨R, B, fun b hb hbT f hf t ht => ⟨?_, hB b hb hbT f hf t ht⟩⟩
  exact closure_minimal (fun z hz => mem_closedBall_zero_iff.2
    ((hfacts b hb hbT f hf t ht).1 z hz)) isClosed_closedBall

end bump

end KineticRiesz.Impl.LaneE.N6Top
