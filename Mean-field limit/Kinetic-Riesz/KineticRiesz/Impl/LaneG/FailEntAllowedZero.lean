module

public import KineticRiesz.LaneG.FailureProb

/-!
# th:failure (iv), node Fiv3 (part 4): the allowed event at `s = 0` (lane F)

* `measurableSet_allowed_zero`: at `s = 0` the allowed-centre event is measurable on group
  parameters (closed balls, open pairwise separations, the vacuous `0 < 0` clause, and the
  four-ball counts written as finite sums of indicators; `σ ∈ {1, -1}` split into two cases).
* `allowed_zero_tendsto`: for admissible data with `2 ≤ d`, `P(allowed) → 1` under `cpLaw δ j^⊗n`
  (source l.6434-6447: the conditioning costs `o(1)` relative entropy per group). PROVENANCE: the
  proof is the `s = 0` branch of lane G's `FailureProb.eventually_allowed_ne_zero` (staged),
  restated as a limit; it uses `ManyBalls.allowed_tendsto_one`.

UNCONDITIONAL. Proof-internal helpers for th:failure; no frozen statement.
-/

set_option autoImplicit false

public section
noncomputable section

namespace KineticRiesz.Impl.LaneG.FailEnt

open MeasureTheory Set Filter Topology ProbabilityTheory KineticRiesz KineticRiesz.LaneG
  KineticRiesz.Impl.LaneG.Failure
open scoped ENNReal

variable {d : ℕ}

/-- The number of indices satisfying a measurable condition is measurable. -/
theorem measurable_card_filter {X : Type*} [MeasurableSpace X] {n : ℕ} (p : X → Fin n → Prop)
    (hp : ∀ i, MeasurableSet {x | p x i}) [∀ x i, Decidable (p x i)] :
    Measurable fun x => ((Finset.univ.filter fun i => p x i).card : ℝ) := by
  have : (fun x => ((Finset.univ.filter fun i => p x i).card : ℝ)) =
      fun x => ∑ i, (if p x i then (1 : ℝ) else 0) := by
    funext x
    rw [Finset.card_filter, Nat.cast_sum]
    simp only [Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
  rw [this]
  exact Finset.measurable_sum _ fun i _ => Measurable.ite (hp i) measurable_const measurable_const

/-- Fiv3 part 4a: the allowed event at `s = 0` is measurable on group parameters. -/
theorem measurableSet_allowed_zero (D ρC ρP C₀ R₀ r ρ₄ c : ℝ) (m n : ℕ) :
    MeasurableSet {x : Fin n → Phase d |
      IsAllowedCenters d 0 D ρC ρP C₀ R₀ r ρ₄ c m n (fun i => (x i).1) (fun i => (x i).2)} := by
  have hC : ∀ i, Measurable fun x : Fin n → Phase d => (x i).1 := fun i =>
    measurable_fst.comp (measurable_pi_apply i)
  have hP : ∀ i, Measurable fun x : Fin n → Phase d => (x i).2 := fun i =>
    measurable_snd.comp (measurable_pi_apply i)
  -- the four-ball clause, with `σ ∈ {1, -1}` split
  set F : (Fin n → Phase d) → Fin d → ℝ → Prop := fun x j σ =>
    c * n ≤ ((Finset.univ.filter fun i =>
      ‖(x i).1 - (σ * r) • EuclideanSpace.single j (1 : ℝ)‖ ≤ ρ₄).card : ℝ) with hF
  have hFm : ∀ j σ, MeasurableSet {x | F x j σ} := fun j σ =>
    measurableSet_le measurable_const (measurable_card_filter _ fun i =>
      measurableSet_le (((hC i).sub measurable_const).norm) measurable_const)
  have hset : {x : Fin n → Phase d |
      IsAllowedCenters d 0 D ρC ρP C₀ R₀ r ρ₄ c m n (fun i => (x i).1) (fun i => (x i).2)} =
      (⋂ i, ({x | ‖(x i).1‖ ≤ ρC} ∩ {x | ‖(x i).2‖ ≤ ρP})) ∩
      (⋂ i, ⋂ l, ⋂ (_ : i ≠ l), {x | 8 * sepB D (m * n) < ‖(x i).1 - (x l).1‖}) ∩
      (⋂ j : Fin d, ⋂ (_ : j.val = 0 ∨ j.val = d - 1), ({x | F x j 1} ∩ {x | F x j (-1)})) := by
    ext x
    simp only [IsAllowedCenters, mem_ofPred_eq, mem_inter_iff, mem_iInter, lt_irrefl,
      IsEmpty.forall_iff, true_and, forall_const, hF]
    constructor
    · rintro ⟨h1, h2, h4⟩
      exact ⟨⟨h1, h2⟩, fun j hj => ⟨h4 j hj 1 (Or.inl rfl), h4 j hj (-1) (Or.inr rfl)⟩⟩
    · rintro ⟨⟨h1, h2⟩, h4⟩
      refine ⟨h1, h2, fun j hj σ hσ => ?_⟩
      rcases hσ with rfl | rfl
      · exact (h4 j hj).1
      · exact (h4 j hj).2
  rw [hset]
  refine ((MeasurableSet.iInter fun i => (measurableSet_le (hC i).norm measurable_const).inter
    (measurableSet_le (hP i).norm measurable_const)).inter
    (MeasurableSet.iInter fun i => MeasurableSet.iInter fun l => MeasurableSet.iInter fun _ =>
      measurableSet_lt measurable_const ((hC i).sub (hC l)).norm)).inter
    (MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ => (hFm j 1).inter (hFm j (-1)))

/-- Fiv3 part 4b: `P(allowed) → 1` at `s = 0` (copied from lane G's
`FailureProb.eventually_allowed_ne_zero`, `s = 0` branch; provenance: lane G, staged). -/
theorem allowed_zero_tendsto (hd : 2 ≤ d) {δ : FailData d} (hδ : IsFailData d 0 δ) (j : ℕ) :
    Tendsto (fun n : ℕ => Measure.pi (fun _ : Fin n => cpLaw δ j)
      {x | IsAllowedCenters d 0 δ.D δ.ρC δ.ρP δ.C₀ δ.R₀ δ.r δ.ρ₄ δ.c₄ (grpSize d) n
        (fun i => (x i).1) (fun i => (x i).2)}) atTop (𝓝 1) := by
  have hδ' := hδ
  obtain ⟨hρC, hρP, hCs, hPs, hCpos, hC0, hPpos, hP0, hC1, -, -, -, -, -, -, -, h0, -, hDH⟩ := hδ'
  obtain ⟨hρ₄, hr, hrρ, hc₄, h4⟩ := h0 rfl
  obtain ⟨hD3, -⟩ := hDH rfl
  obtain ⟨hj1, hj2⟩ := restr_factor j
  have hnn : ∀ (f : ℝ → ℝ) (ρ : ℝ), (∀ x : Pos d, ‖x‖ < ρ → 0 < f ‖x‖) →
      (∀ x : Pos d, ρ ≤ ‖x‖ → f ‖x‖ = 0) → ∀ x : Pos d, 0 ≤ f ‖x‖ := fun f ρ hp h0 x => by
    rcases lt_or_ge ‖x‖ ρ with h | h
    · exact (hp x h).le
    · exact (h0 x h).ge
  set rC := (1 - 1 / ((j : ℝ) + 2)) * δ.ρC
  set rP := (1 - 1 / ((j : ℝ) + 2)) * δ.ρP
  have hZC := integral_ball_pos (d := d) δ.rC (r := rC) (mul_pos (by linarith) hρC)
    (by nlinarith) hCs.continuous (hnn _ _ hCpos hC0) hCpos
  have hZP := integral_ball_pos (d := d) δ.rP (r := rP) (mul_pos (by linarith) hρP)
    (by nlinarith) hPs.continuous (hnn _ _ hPpos hP0) hPpos
  set c := restrDens (d := d) δ.rC rC
  set p := restrDens (d := d) δ.rP rP
  have hc := isProbDens_restrDens δ.rC hCs.continuous (hnn _ _ hCpos hC0) hZC
  have hp := isProbDens_restrDens δ.rP hPs.continuous (hnn _ _ hPpos hP0) hZP
  have hcpt : HasCompactSupport fun x : Pos d => δ.rC ‖x‖ := by
    refine HasCompactSupport.intro (isCompact_closedBall (0 : Pos d) δ.ρC) fun x hx => ?_
    rw [Metric.mem_closedBall, dist_zero_right, not_le] at hx
    exact hC0 x hx.le
  obtain ⟨M, hM⟩ : ∃ M, ∀ x : Pos d, δ.rC ‖x‖ ≤ M := by
    obtain ⟨M, hM⟩ := hCs.continuous.norm.bddAbove_range_of_hasCompactSupport hcpt.norm
    exact ⟨M, fun x => (Real.le_norm_self _).trans (hM ⟨x, rfl⟩)⟩
  have hM0 : 0 ≤ M := (hnn _ _ hCpos hC0 0).trans (hM 0)
  have hcM : ∀ x, c x ≤ M / ∫ x in Metric.closedBall (0 : Pos d) rC, δ.rC ‖x‖ :=
    restrDens_le δ.rC hM hM0 hZC le_rfl
  have hcs : ∀ x, δ.ρC < ‖x‖ → c x = 0 := restrDens_eq_zero δ.rC (r := rC) (by nlinarith)
  have hps : ∀ x, δ.ρP < ‖x‖ → p x = 0 := restrDens_eq_zero δ.rP (r := rP) (by nlinarith)
  have h4' : ∀ j' : Fin d, (j'.val = 0 ∨ j'.val = d - 1) → ∀ σ : ℝ, (σ = 1 ∨ σ = -1) →
      δ.c₄ < (densLaw c
        (Metric.closedBall ((σ * δ.r) • EuclideanSpace.single j' (1 : ℝ)) δ.ρ₄)).toReal := by
    intro j' hj' σ hσ
    refine (h4 hd j' hj' σ hσ).trans_le ?_
    exact fourBall_restr (by nlinarith) hr.le hCs.continuous (hnn _ _ hCpos hC0) hC1 hZC j' σ hσ
  have hlim := ManyBalls.allowed_tendsto_one (by omega) c p hc hp hcM hcs hps δ.C₀ δ.R₀ δ.r
    δ.ρ₄ δ.c₄ h4'
  have hm2 : grpSize d = 2 := by simp [grpSize, hd]
  have hcp : cpLaw δ j = (densLaw c).prod (densLaw p) := cpLaw_eq_densLaw hδ j
  rw [hcp, hm2, hD3]
  exact hlim

/-- The allowed probability under the full group law `cpLaw δ j ⊗ θ` equals that under `cpLaw δ j`
(any probability law `θ` of the internal configuration), so `allowed_zero_tendsto` is uniform in `θ`. -/
theorem allowed_zero_prod_eq (δ : FailData d) (j : ℕ) [SigmaFinite (cpLaw δ j)] (n : ℕ)
    {Θ : Type*} [MeasurableSpace Θ] (θ : Measure Θ) [IsProbabilityMeasure θ] :
    Measure.pi (fun _ : Fin n => (cpLaw δ j).prod θ)
      {ω | IsAllowedCenters d 0 δ.D δ.ρC δ.ρP δ.C₀ δ.R₀ δ.r δ.ρ₄ δ.c₄ (grpSize d) n
        (fun i => (ω i).1.1) (fun i => (ω i).1.2)} =
      Measure.pi (fun _ : Fin n => cpLaw δ j)
        {x | IsAllowedCenters d 0 δ.D δ.ρC δ.ρP δ.C₀ δ.R₀ δ.r δ.ρ₄ δ.c₄ (grpSize d) n
          (fun i => (x i).1) (fun i => (x i).2)} :=
  pi_prod_setOf_fst (cpLaw δ j) θ (fun x : Fin n → Pos d × Pos d =>
    IsAllowedCenters d 0 δ.D δ.ρC δ.ρP δ.C₀ δ.R₀ δ.r δ.ρ₄ δ.c₄ (grpSize d) n
      (fun i => (x i).1) (fun i => (x i).2))

end KineticRiesz.Impl.LaneG.FailEnt
