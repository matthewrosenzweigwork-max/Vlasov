module

public import KineticRiesz.Impl.LaneG.FailEntAllowed
public import KineticRiesz.Impl.ManyAllowed

/-!
# th:failure, node F6c: `Q°_N` is a probability law, eventually in `n`

LANES amendment 34 (G1). For admissible data (`IsFailData d s δ`) on the whole th:failure range
`(0 < s ∧ s < d) ∨ (s = 0 ∧ 2 ≤ d)`, every restriction level `j` and coupling `lam`, eventually in
`n` the law `failLaw δ s j lam n` is a probability measure.

* `isProbabilityMeasure_cpLaw`: the restricted centre/boost law (from `cpLaw_eq_densLaw`);
* `isProbabilityMeasure_internalLaw`: the internal group law (pairs: `π, g, ϑ` normalised; triples:
  `χ` normalised; the push-forward needs no measurability, Mathlib's `map` instance);
* `eventually_allowed_ne_zero`: the allowed event has positive probability, eventually in `n`
  (`s > 0`: lane F's `eventually_allowed_ge`, built on lane B's `allowed_pos_cond_tendsto_one_ge`;
  `s = 0`: lane B's `allowed_tendsto_one` at `D = 3`, `m = 2`, with the four-ball masses of the
  restricted density bounded below by those of `rC`);
* `eventually_isProbabilityMeasure_failLaw` (F6c).

Reuse with provenance (staged): lane F `KineticRiesz.Impl.LaneG.FailEnt.{cpLaw_eq_densLaw,
eventually_allowed_ge, pi_prod_setOf_fst, restrDens, isProbDens_restrDens, restrDens_le,
restrDens_eq_zero, integral_ball_pos, densLaw_restrDens, restr_factor}`; lane B
`KineticRiesz.Impl.ManyBalls.allowed_tendsto_one`, `Deletion.isProbabilityMeasure_densLaw`.

Proof-internal helper for th:failure; unconditional (hypotheses: the th:failure range and the
approved internal predicate `IsFailData`).
-/

set_option autoImplicit false

public section
noncomputable section

namespace KineticRiesz.Impl.LaneG.Failure

open MeasureTheory Set Filter Topology ProbabilityTheory KineticRiesz KineticRiesz.LaneG
  KineticRiesz.Impl.LaneG.FailEnt
open scoped ENNReal

variable {d : ℕ}

/-- A nonnegative real density of integral one gives a probability measure. -/
theorem isProbabilityMeasure_withDensity_ofReal {α : Type*} [MeasurableSpace α] (μ : Measure α)
    {f : α → ℝ} (h0 : ∀ x, 0 ≤ f x) (h1 : ∫ x, f x ∂μ = 1) :
    IsProbabilityMeasure (μ.withDensity fun x => ENNReal.ofReal (f x)) := by
  have hint : Integrable f μ := Integrable.of_integral_ne_zero (by rw [h1]; exact one_ne_zero)
  constructor
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ h0), h1, ENNReal.ofReal_one]

theorem isProbabilityMeasure_cpLaw {s : ℝ} {δ : FailData d} (hδ : IsFailData d s δ) (j : ℕ) :
    IsProbabilityMeasure (cpLaw δ j) := by
  have hδ' := hδ
  obtain ⟨hρC, hρP, hCs, hPs, hCpos, hC0, hPpos, hP0, -⟩ := hδ'
  obtain ⟨hj1, hj2⟩ := restr_factor j
  have hnn : ∀ (f : ℝ → ℝ) (ρ : ℝ), (∀ x : Pos d, ‖x‖ < ρ → 0 < f ‖x‖) →
      (∀ x : Pos d, ρ ≤ ‖x‖ → f ‖x‖ = 0) → ∀ x : Pos d, 0 ≤ f ‖x‖ := fun f ρ hp h0 x => by
    rcases lt_or_ge ‖x‖ ρ with h | h
    · exact (hp x h).le
    · exact (h0 x h).ge
  have hZC := integral_ball_pos (d := d) δ.rC (r := (1 - 1 / ((j : ℝ) + 2)) * δ.ρC)
    (mul_pos (by linarith) hρC) (by nlinarith)
    hCs.continuous (hnn _ _ hCpos hC0) hCpos
  have hZP := integral_ball_pos (d := d) δ.rP (r := (1 - 1 / ((j : ℝ) + 2)) * δ.ρP)
    (mul_pos (by linarith) hρP) (by nlinarith)
    hPs.continuous (hnn _ _ hPpos hP0) hPpos
  have := Impl.Deletion.isProbabilityMeasure_densLaw
    (isProbDens_restrDens δ.rC hCs.continuous (hnn _ _ hCpos hC0) hZC)
  have := Impl.Deletion.isProbabilityMeasure_densLaw
    (isProbDens_restrDens δ.rP hPs.continuous (hnn _ _ hPpos hP0) hZP)
  rw [cpLaw_eq_densLaw hδ j]
  infer_instance

theorem isProbabilityMeasure_pairParamLaw (π ϑ : ℝ → ℝ) (g : Pos d → ℝ)
    (hπ0 : ∀ x, 0 ≤ π x) (hπ1 : ∫ x, π x = 1) (hϑ0 : ∀ x, 0 ≤ ϑ x) (hϑ1 : ∫ x, ϑ x = 1)
    (hg0 : ∀ x, 0 ≤ g x) (hg1 : ∫ x, g x ∂((volume : Measure (Pos d)).toSphere) = 1) :
    IsProbabilityMeasure (pairParamLaw π ϑ g) := by
  have := isProbabilityMeasure_withDensity_ofReal (volume : Measure ℝ) hπ0 hπ1
  have := isProbabilityMeasure_withDensity_ofReal (volume : Measure ℝ) hϑ0 hϑ1
  have := isProbabilityMeasure_withDensity_ofReal ((volume : Measure (Pos d)).toSphere)
    (f := fun n => g n) (fun x => hg0 x) hg1
  rw [pairParamLaw]
  infer_instance

theorem isProbabilityMeasure_internalLaw {s : ℝ} (hs : (0 < s ∧ s < d) ∨ (s = 0 ∧ 2 ≤ d))
    {δ : FailData d} (hδ : IsFailData d s δ) (lam : ℝ) (N : ℕ) :
    IsProbabilityMeasure (internalLaw δ s lam N) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, hpair, htri, -⟩ := hδ
  unfold internalLaw
  split_ifs with hd
  · obtain ⟨-, hπ0, hπ1, -, -, -, hϑ0, hϑ1, -, ε, hcap⟩ := hpair hd
    obtain ⟨-, -, -, -, hg0, -, hg1, -⟩ := hcap
    have := isProbabilityMeasure_pairParamLaw δ.π δ.ϑ δ.g hπ0 hπ1 hϑ0 hϑ1 hg0 hg1
    infer_instance
  · have hd1 : d = 1 := by
      rcases hs with ⟨h1, h2⟩ | ⟨-, h2⟩
      · have : (0 : ℝ) < d := h1.trans h2
        have : 0 < d := by exact_mod_cast this
        omega
      · exact absurd h2 hd
    obtain ⟨-, hχ0, hχ1, -⟩ := htri hd1
    have := isProbabilityMeasure_withDensity_ofReal (volume : Measure (Config d 2)) hχ0 hχ1
    infer_instance

/-- `s = 0`: the four-ball masses of the restricted, renormalised centre density dominate those of
`rC` (the balls lie inside the restriction ball, whose `rC`-mass is at most one). -/
theorem fourBall_restr {δ : FailData d} {r ρ₄ R : ℝ} (hR : r + ρ₄ ≤ R) (hr : 0 ≤ r)
    (hCs : Continuous fun x : Pos d => δ.rC ‖x‖) (hC0 : ∀ x : Pos d, 0 ≤ δ.rC ‖x‖)
    (hC1 : (∫ x : Pos d, δ.rC ‖x‖) = 1)
    (hZ : 0 < ∫ x in Metric.closedBall (0 : Pos d) R, δ.rC ‖x‖)
    (j : Fin d) (σ : ℝ) (hσ : σ = 1 ∨ σ = -1) :
    (∫ x in Metric.closedBall ((σ * r) • EuclideanSpace.single j (1 : ℝ)) ρ₄, δ.rC ‖x‖) ≤
      (densLaw (restrDens δ.rC R)
        (Metric.closedBall ((σ * r) • EuclideanSpace.single j (1 : ℝ)) ρ₄)).toReal := by
  set A := Metric.closedBall ((σ * r) • EuclideanSpace.single j (1 : ℝ)) ρ₄
  set B := Metric.closedBall (0 : Pos d) R
  set W := (volume : Measure (Pos d)).withDensity fun x => ENNReal.ofReal (δ.rC ‖x‖)
  have hW : IsProbabilityMeasure W := isProbabilityMeasure_withDensity_ofReal _ hC0 hC1
  have hAm : MeasurableSet A := Metric.isClosed_closedBall.measurableSet
  have hBm : MeasurableSet B := Metric.isClosed_closedBall.measurableSet
  have hAB : A ⊆ B := by
    intro x hx
    rw [Metric.mem_closedBall, dist_zero_right]
    rw [Metric.mem_closedBall, dist_eq_norm] at hx
    have hc : ‖(σ * r) • EuclideanSpace.single j (1 : ℝ)‖ = r := by
      rw [norm_smul, PiLp.norm_single, norm_one, mul_one, Real.norm_eq_abs, abs_mul]
      rcases hσ with rfl | rfl <;> simp [abs_of_nonneg hr]
    calc ‖x‖ = ‖(x - (σ * r) • EuclideanSpace.single j (1 : ℝ)) +
          (σ * r) • EuclideanSpace.single j (1 : ℝ)‖ := by rw [sub_add_cancel]
      _ ≤ _ := norm_add_le _ _
      _ ≤ ρ₄ + r := by rw [hc]; linarith
      _ ≤ R := by linarith
  have hWA : W A = ENNReal.ofReal (∫ x in A, δ.rC ‖x‖) := by
    rw [withDensity_apply _ hAm, ofReal_integral_eq_lintegral_ofReal
      (hCs.continuousOn.integrableOn_compact (isCompact_closedBall _ _)) (ae_of_all _ hC0)]
  have hB0 : W B ≠ 0 := by
    rw [withDensity_apply _ hBm, ← ofReal_integral_eq_lintegral_ofReal
      (hCs.continuousOn.integrableOn_compact (isCompact_closedBall _ _)) (ae_of_all _ hC0)]
    exact (ENNReal.ofReal_pos.2 hZ).ne'
  have hge : W A ≤ densLaw (restrDens δ.rC R) A := by
    rw [densLaw_restrDens _ hCs hC0 hZ, cond_apply hBm, Set.inter_eq_right.2 hAB]
    calc W A = 1 * W A := (one_mul _).symm
      _ ≤ (W B)⁻¹ * W A := by
          gcongr
          exact ENNReal.one_le_inv.2 prob_le_one
  have hfin : densLaw (restrDens δ.rC R) A ≠ ∞ := by
    rw [densLaw_restrDens _ hCs hC0 hZ]
    have := cond_isProbabilityMeasure_of_finite (μ := W) hB0 (measure_ne_top _ _)
    exact measure_ne_top _ _
  have hI0 : 0 ≤ ∫ x in A, δ.rC ‖x‖ := setIntegral_nonneg hAm fun x _ => hC0 x
  calc (∫ x in A, δ.rC ‖x‖) = (W A).toReal := by rw [hWA, ENNReal.toReal_ofReal hI0]
    _ ≤ _ := ENNReal.toReal_mono hfin hge

/-- The allowed event has positive probability under the `n`-fold group law, eventually in `n`. -/
theorem eventually_allowed_ne_zero {s : ℝ} (hs : (0 < s ∧ s < d) ∨ (s = 0 ∧ 2 ≤ d))
    {δ : FailData d} (hδ : IsFailData d s δ) (j : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ {Θ : Type} [MeasurableSpace Θ] (θ : Measure Θ) [IsProbabilityMeasure θ],
      Measure.pi (fun _ : Fin n => (cpLaw δ j).prod θ)
      {ω | IsAllowedCenters d s δ.D δ.ρC δ.ρP δ.C₀ δ.R₀ δ.r δ.ρ₄ δ.c₄ (grpSize d) n
        (fun i => (ω i).1.1) (fun i => (ω i).1.2)} ≠ 0 := by
  rcases hs with ⟨hs0, hsd⟩ | ⟨rfl, hd⟩
  · filter_upwards [eventually_allowed_ge hs0 hsd hδ j] with n hn Θ _ θ _
    exact (lt_of_lt_of_le (ENNReal.ofReal_pos.2 (by positivity)) (hn θ)).ne'
  · have hδ' := hδ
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
    have hev := hlim.eventually (lt_mem_nhds (by norm_num : (0 : ℝ≥0∞) < 1))
    have hm2 : grpSize d = 2 := by simp [grpSize, hd]
    have hcp : cpLaw δ j = (densLaw c).prod (densLaw p) := cpLaw_eq_densLaw hδ j
    have := isProbabilityMeasure_cpLaw hδ j
    filter_upwards [hev] with n hn Θ _ θ _
    have hset := pi_prod_setOf_fst (cpLaw δ j) θ (fun x : Fin n → Pos d × Pos d =>
      IsAllowedCenters d 0 δ.D δ.ρC δ.ρP δ.C₀ δ.R₀ δ.r δ.ρ₄ δ.c₄ (grpSize d) n
        (fun i => (x i).1) (fun i => (x i).2))
    simp only at hset
    rw [hset, hcp, hm2, hD3]
    exact hn.ne'

/-- F6c (LANES amendment 34, G1): for admissible data on the th:failure range, `Q°_N` is a
probability law eventually in `n`, for every restriction level `j` and coupling `lam`. -/
theorem eventually_isProbabilityMeasure_failLaw {s : ℝ}
    (hs : (0 < s ∧ s < d) ∨ (s = 0 ∧ 2 ≤ d)) {δ : FailData d} (hδ : IsFailData d s δ)
    (j : ℕ) (lam : ℝ) :
    ∀ᶠ n : ℕ in atTop, IsProbabilityMeasure (failLaw δ s j lam n) := by
  have := isProbabilityMeasure_cpLaw hδ j
  filter_upwards [eventually_allowed_ne_zero hs hδ j] with n hn
  have := isProbabilityMeasure_internalLaw hs hδ lam (grpSize d * n)
  exact isProbabilityMeasure_failLaw δ s j lam n (hn _)

end KineticRiesz.Impl.LaneG.Failure
