module

public import KineticRiesz.Impl.ManyBalls
public import KineticRiesz.LaneG.FailureSampling
public import KineticRiesz.Frozen.LaneG.IsAllowedCenters

/-!
# sec:many, `s = 0` (lane B): the frozen allowed set has probability `→ 1` (l.6162-6180)

`allowed_tendsto_one`: for `n` i.i.d. (center, boost) pairs with law `c ⊗ p` (bounded `c`, supports
in the `ρC`/`ρP` balls), `P(IsAllowedCenters d 0 3 … 2 n C P) → 1`. Route: the four-ball event at
`B = sepB 3 (2n)` has probability `→ 1` (`fourBallEvent_tendsto_one`, `tendsto_sq_mul_sepB`), the
support bounds hold almost surely, and together they imply the allowed set (`allowed_of_fourBall`).
Interface: Workers/B/shared/many_allowed.lean.txt. Consumer: lane G (th:failure, `s = 0`).
-/

set_option autoImplicit false

public section
noncomputable section

namespace KineticRiesz.Impl.ManyBalls

open MeasureTheory Filter Topology Set ProbabilityTheory

/-- Support bounds hold almost surely for the i.i.d. product law. -/
theorem pi_ae_supp {d : ℕ} (L : ℕ) {cη pη : Pos d → ℝ} {ρC ρP : ℝ}
    (hcη : ∀ x, ρC < ‖x‖ → cη x = 0) (hpη : ∀ x, ρP < ‖x‖ → pη x = 0) :
    ∀ᵐ ϖ ∂(Measure.pi (fun _ : Fin L => (LaneG.densLaw cη).prod (LaneG.densLaw pη))),
      ∀ i, ‖(ϖ i).1‖ ≤ ρC ∧ ‖(ϖ i).2‖ ≤ ρP := by
  have : SigmaFinite (LaneG.densLaw cη) := by unfold LaneG.densLaw; infer_instance
  have : SigmaFinite (LaneG.densLaw pη) := by unfold LaneG.densLaw; infer_instance
  refine ae_all_iff.2 fun i => ?_
  have h1 := densLaw_ae_norm_le hcη
  have h2 := densLaw_ae_norm_le hpη
  rw [ae_iff] at h1 h2 ⊢
  have hset : {ϖ : Fin L → Pos d × Pos d | ¬ (‖(ϖ i).1‖ ≤ ρC ∧ ‖(ϖ i).2‖ ≤ ρP)} ⊆
      Function.eval i ⁻¹' ({x : Pos d | ¬ ‖x‖ ≤ ρC} ×ˢ Set.univ) ∪
        Function.eval i ⁻¹' (Set.univ ×ˢ {x : Pos d | ¬ ‖x‖ ≤ ρP}) := by
    intro ϖ hϖ
    simp only [Set.mem_ofPred_eq, not_and_or] at hϖ
    rcases hϖ with h | h
    · exact Or.inl ⟨h, trivial⟩
    · exact Or.inr ⟨trivial, h⟩
  refine measure_mono_null hset (measure_union_null ?_ ?_)
  · refine Measure.pi_eval_preimage_null _ ?_
    rw [Measure.prod_prod, h1, zero_mul]
  · refine Measure.pi_eval_preimage_null _ ?_
    rw [Measure.prod_prod, h2, mul_zero]

theorem allowed_tendsto_one {d : ℕ} (hd : 1 ≤ d) (c p : Pos d → ℝ) (hc : LaneH.IsProbDens c)
    (hp : LaneH.IsProbDens p) {M : ℝ} (hM : ∀ x, c x ≤ M) {ρC ρP : ℝ}
    (hcs : ∀ x, ρC < ‖x‖ → c x = 0) (hps : ∀ x, ρP < ‖x‖ → p x = 0) (C₀ R₀ r ρ₄ c₄ : ℝ)
    (h4 : ∀ j : Fin d, (j.val = 0 ∨ j.val = d - 1) → ∀ σ : ℝ, (σ = 1 ∨ σ = -1) →
      c₄ < (LaneG.densLaw c
        (Metric.closedBall ((σ * r) • EuclideanSpace.single j (1 : ℝ)) ρ₄)).toReal) :
    Tendsto (fun n : ℕ => Measure.pi (fun _ : Fin n => (LaneG.densLaw c).prod (LaneG.densLaw p))
      {ϖ | LaneG.IsAllowedCenters d 0 3 ρC ρP C₀ R₀ r ρ₄ c₄ 2 n (fun i => (ϖ i).1) (fun i => (ϖ i).2)})
      atTop (𝓝 1) := by
  have := KineticRiesz.Impl.Deletion.isProbabilityMeasure_densLaw hc
  have := KineticRiesz.Impl.Deletion.isProbabilityMeasure_densLaw hp
  have hD : 2 / (d : ℝ) < 3 := by
    have hd0 : (1 : ℝ) ≤ d := by exact_mod_cast hd
    rw [div_lt_iff₀ (by linarith)]
    linarith
  have hfb := fourBallEvent_tendsto_one hd c p hc hp hM (fun n => LaneG.sepB 3 (2 * n))
    (fun n => Real.rpow_nonneg (Nat.cast_nonneg _) _)
    (tendsto_sq_mul_sepB (m := 2) hd (by norm_num) hD) r ρ₄ c₄ h4
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le hfb tendsto_const_nhds (fun n => ?_)
    (fun n => prob_le_one)
  have hsupp := pi_ae_supp n hcs hps
  refine measure_mono_ae ?_
  filter_upwards [hsupp] with ϖ hb hfour
  exact KineticRiesz.LaneG.FailureSampling.allowed_of_fourBall hfour hb

end KineticRiesz.Impl.ManyBalls
