module

public import KineticRiesz.Impl.LaneE.VInt
public import KineticRiesz.Impl.LaneE.SingIBP

/-!
# B2 / N6-top, field side (route L, PRD-37)

For `0 ≤ s`, `s + 1 < d`, a smooth phase-space function `f` vanishing off `closedBall 0 R`, and a
bound `‖D^j f‖ ≤ A` at the single order `j`:
`‖D^j rieszFieldSmooth s f x‖ ≤ fieldC d s R * A`, with an explicit constant independent of `f`.

This is linear in the top order, which the Gronwall closure of N6-top needs. Lower orders of `f` enter
only qualitatively (to apply `vInt_contDiff_bound`), never in the constant.

Reuse (staged): own `VInt.vInt_contDiff_bound`, `SingIBP.rieszFieldSmooth_eq_conv`, A's
`norm_iteratedFDeriv_conv_rieszForce_le`.
-/

set_option autoImplicit false

@[expose] public section

namespace KineticRiesz.Impl.LaneE.N6Top

open Set MeasureTheory Metric
open scoped ENNReal NNReal ContDiff Convolution

variable {d : ℕ}

/-- The explicit constant of the field-side bound. -/
noncomputable def fieldC (d : ℕ) (s R : ℝ) : ℝ :=
  ‖(ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] Pos d →L[ℝ] Pos d).flip‖ * ((volume : Measure (Pos d)).real (closedBall 0 R) *
    (LaneA.nearConst d s + (volume : Measure (Pos d)).real (closedBall 0 R)))

theorem fieldC_nonneg {s : ℝ} (hsd : s + 1 < d) (R : ℝ) : 0 ≤ fieldC d s R := by
  unfold fieldC
  have := LaneA.nearConst_nonneg hsd
  positivity

/-- The `L¹` norm of a function vanishing off `closedBall 0 R` and bounded by `A`. -/
theorem integral_norm_le_of_support {E : Type} [NormedAddCommGroup E] {g : Pos d → E} {R A : ℝ}
    (hg : ∀ x, R < ‖x‖ → g x = 0) (hA : ∀ x, ‖g x‖ ≤ A) :
    ∫ x, ‖g x‖ ≤ (volume : Measure (Pos d)).real (closedBall 0 R) * A := by
  have hA0 : 0 ≤ A := (norm_nonneg _).trans (hA 0)
  have hle : ∀ x, ‖g x‖ ≤ (closedBall (0 : Pos d) R).indicator (fun _ => A) x := fun x => by
    by_cases hx : x ∈ closedBall (0 : Pos d) R
    · rw [indicator_of_mem hx]; exact hA x
    · rw [indicator_of_notMem hx]
      rw [mem_closedBall, dist_zero_right, not_le] at hx
      simp [hg x hx]
  have hint : Integrable ((closedBall (0 : Pos d) R).indicator (fun _ => A)) :=
    (integrable_indicator_iff measurableSet_closedBall).2
      (integrableOn_const (measure_closedBall_lt_top (x := (0 : Pos d)) (r := R)).ne)
  refine (integral_mono_of_nonneg (ae_of_all _ fun x => norm_nonneg _) hint
    (ae_of_all _ hle)).trans_eq ?_
  rw [integral_indicator_const _ measurableSet_closedBall, smul_eq_mul, mul_comm]

/-- N6-top field side: `‖D^j F[f]‖ ≤ fieldC · A` when `‖D^j f‖ ≤ A` and `f` vanishes off `B_R`. -/
theorem norm_iteratedFDeriv_rieszFieldSmooth_le {s : ℝ} (hs0 : 0 ≤ s) (hsd : s + 1 < d) (j : ℕ)
    {f : Phase d → ℝ} (hf : ContDiff ℝ ∞ f) (hfc : HasCompactSupport f) {R : ℝ}
    (hR : ∀ z, f z ≠ 0 → ‖z‖ ≤ R) {A : ℝ} (hA : ∀ z, ‖iteratedFDeriv ℝ j f z‖ ≤ A) (x : Pos d) :
    ‖iteratedFDeriv ℝ j (rieszFieldSmooth s f) x‖ ≤ fieldC d s R * A := by
  have hd : 1 ≤ d := SingIBP.one_le_d_of hs0 hsd
  -- qualitative bounds at every order
  have hbdd : ∀ i : ℕ, ∃ M : ℝ, ∀ p, ‖iteratedFDeriv ℝ i f p‖ ≤ M := fun i => by
    obtain ⟨M, hM⟩ := ((hf.continuous_iteratedFDeriv (by exact_mod_cast le_top)).norm
      ).bddAbove_range_of_hasCompactSupport (hfc.iteratedFDeriv (𝕜 := ℝ) i).norm
    exact ⟨M, fun p => hM ⟨p, rfl⟩⟩
  choose M hM using hbdd
  classical
  set M' : ℕ → ℝ := fun i => if i = j then A else M i with hM'
  have hvan : ∀ (y : Pos d) (v : Pos d), R < ‖v‖ → f (y, v) = 0 := fun y v hv => by
    by_contra hne
    have h1 := hR _ hne
    have h2 := norm_snd_le ((y, v) : Phase d)
    linarith
  have hfj : ContDiff ℝ (j + 1 : ℕ) f := hf.of_le (by exact_mod_cast le_top)
  obtain ⟨hρC, hρb⟩ := VInt.vInt_contDiff_bound (X := Pos d) (V := Pos d) volume (j + 1) f R M' hfj
    hvan (fun i _ p => by
      simp only [hM']
      split_ifs with h
      · subst h; exact hA p
      · exact hM i p)
  have hρ : spatialDensity f = VInt.vInt volume f := rfl
  have hρvan : ∀ y : Pos d, R < ‖y‖ → spatialDensity f y = 0 := fun y hy => by
    have h0 : ∀ v, f (y, v) = 0 := fun v => by
      by_contra hne
      have h1 := hR _ hne
      have h2 := norm_fst_le ((y, v) : Phase d)
      linarith
    simp only [spatialDensity, h0, integral_zero]
  have hρc : HasCompactSupport (spatialDensity f) :=
    HasCompactSupport.intro (isCompact_closedBall (0 : Pos d) R) fun y hy => by
      rw [mem_closedBall, dist_zero_right, not_le] at hy
      exact hρvan y hy
  rw [← hρ] at hρC hρb
  have hj : ∀ y, ‖iteratedFDeriv ℝ j (spatialDensity f) y‖ ≤
      (volume : Measure (Pos d)).real (closedBall 0 R) * A := fun y => by
    have := hρb j (Nat.le_succ j) y
    simpa [hM'] using this
  have hjvan : ∀ y : Pos d, R < ‖y‖ → iteratedFDeriv ℝ j (spatialDensity f) y = 0 := fun y hy => by
    refine Function.notMem_support.1 fun hmem => ?_
    have h1 := (support_iteratedFDeriv_subset (𝕜 := ℝ) j) hmem
    have h2 : tsupport (spatialDensity f) ⊆ closedBall 0 R :=
      closure_minimal (fun y' hy' => by
        rw [mem_closedBall, dist_zero_right]
        by_contra h; exact hy' (hρvan y' (not_le.1 h))) isClosed_closedBall
    have h3 := h2 h1
    rw [mem_closedBall, dist_zero_right] at h3
    linarith
  rw [SingIBP.rieszFieldSmooth_eq_conv hs0 hsd (hρC.of_le (by exact_mod_cast Nat.le_add_left 1 j))
    hρc]
  have key := LaneA.norm_iteratedFDeriv_conv_rieszForce_le hd hs0 hsd j
    ((ContinuousLinearMap.lsmul ℝ ℝ).flip) (hρC.of_le (by exact_mod_cast Nat.le_succ j)) hρc hj
    (integral_norm_le_of_support hjvan hj) x
  refine key.trans_eq ?_
  unfold fieldC
  ring

end KineticRiesz.Impl.LaneE.N6Top
