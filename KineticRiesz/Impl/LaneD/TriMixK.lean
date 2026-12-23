module

public import KineticRiesz.Impl.LaneG.FailEntLowerTriple
public import KineticRiesz.Impl.LaneG.FailEntZeroUpper

/-!
# th:failure (iv), d = 1 triples: a Lebesgue bound for the unpermuted law `failMix` (`s > 0`)

Source sec:jointentropy l.6434-6463, for triples (`m = 3`, `d = 1`, `0 < s < 1`): the central law has
bounded density on `Π T₁`, with the bound `p⁻¹ K₁ⁿ`, `K₁ = c₁ M (c^d)⁻² / 3^{2d}`, `c = (λ/N)^{1/s}`
(the triple internal law has the explicit density `χ ≤ M`; the centre/boost law has density `≤ c₁`; the
allowed event has probability `≥ p = 2^{-(n+1)}`), and the endpoint mixture costs a factor `2`.
So `failMix ≤ K · Leb` with `log K ≤ C N log N` (`log_failMixK3_le`).

* `isProbabilityMeasure_internalLaw_triple` — the triple internal law is a probability measure;
* `exists_failMix_le_triple` — UNCONDITIONAL; the triple analogue of lane F's `exists_failMix_le_pair`,
  following the staged `klDiv_failLaw_ge_triple` (`tripleGrp_le`, `centralLaw_le`, `failMix_le_of_central`);
* `log_failMixK3_le` — the logarithm of that constant over `b^{3n}` is `≤ n (C + (2d/s) log (3n))`.

UNCONDITIONAL. Author D (LANES 57). Consumer: I4-K for `s > 0` triples (TriI4K).
-/

set_option autoImplicit false

public section
noncomputable section

namespace KineticRiesz.Impl.LaneD.TriEnt

open MeasureTheory Set Filter Real InformationTheory ProbabilityTheory KineticRiesz
  KineticRiesz.LaneG KineticRiesz.Impl.LaneG.Failure KineticRiesz.Impl.LaneG.FailEnt
open scoped ENNReal

variable {d : ℕ}

/-- The triple internal law (`d = 1`) is a probability measure. -/
theorem isProbabilityMeasure_internalLaw_triple {s lam : ℝ} {δ : FailData d} (hd1 : d = 1)
    (hδ : IsFailData d s δ) (N : ℕ) : IsProbabilityMeasure (internalLaw δ s lam N) := by
  have hd : ¬ 2 ≤ d := by omega
  obtain ⟨-, hχ0, hχ1, -⟩ := chi_facts hd1 hδ
  have := KineticRiesz.Impl.LaneG.FailEnt.isProbabilityMeasure_withDensity_ofReal (volume : Measure (Config d 2)) hχ0 hχ1
  simp only [internalLaw, hd, dite_false]
  constructor
  set μ := (volume : Measure (Config d 2)).withDensity fun Y => ENNReal.ofReal (δ.χ Y)
  set g := fun Y : Config d 2 => castCfg (by simp [grpSize, hd] : 3 = grpSize d)
    (fun a => (((lam / N) ^ (1 / s)) • (meanZeroLift Y a).1, (meanZeroLift Y a).2) : Config d 3)
  by_cases hg : AEMeasurable g μ
  · rw [Measure.map_apply_of_aemeasurable hg MeasurableSet.univ, preimage_univ, measure_univ]
  · rw [Measure.map_of_not_aemeasurable_of_ne_zero hg (IsProbabilityMeasure.ne_zero _),
      Measure.dirac_apply_of_mem (mem_univ _)]

/-- **Lebesgue bound for triples (`d = 1`, `0 < s < 1`), unconditional.**
`failMix ≤ 2 p⁻¹ K₁ⁿ · Leb`, with `p = 2^{-(n+1)}` and `K₁ = c₁ (M ((c^d)⁻¹ (c^d)⁻¹)) / 3^{2d}`,
`c = (λ/N)^{1/s}`, for constants `c₁, M > 0` fixed before `n`. -/
theorem exists_failMix_le_triple (δ : FailData d) {s lam : ℝ} (hd : ¬ 2 ≤ d) (hs : 0 < s)
    (hsd : s < d) (hlam : 0 < lam) (hδ : IsFailData d s δ) (j : ℕ) :
    ∃ c₁ M : ℝ, 0 < c₁ ∧ 0 < M ∧ ∀ᶠ n : ℕ in atTop,
      IsProbabilityMeasure (failMix δ s j lam n) ∧
      ∀ A, MeasurableSet A → failMix δ s j lam n A ≤
        ENNReal.ofReal (2 * ((((1 : ℝ) / 2) ^ (n + 1))⁻¹ *
          (c₁ * (M * ((((lam / ((grpSize d * n : ℕ) : ℝ)) ^ (1 / s)) ^ d)⁻¹ *
            (((lam / ((grpSize d * n : ℕ) : ℝ)) ^ (1 / s)) ^ d)⁻¹)) / 3 ^ (2 * d)) ^ n)) *
          volume (A ∩ univ) := by
  have hd1 := eq_one_of_triple hd hs hsd
  obtain ⟨hχc, hχ0, -, hχcs⟩ := chi_facts hd1 hδ
  obtain ⟨Cχ, hCχ⟩ := hχc.bounded_above_of_compact_support hχcs
  have hχM : ∀ Y, δ.χ Y ≤ Cχ + 1 := fun Y => (le_abs_self _).trans ((hCχ Y).trans (by linarith))
  have hCχ0 : 0 ≤ Cχ := (abs_nonneg _).trans (hCχ 0)
  obtain ⟨Kc, hKc0, hKc⟩ := exists_cpLaw_le hδ j
  set U : Set (Phase d) := Metric.closedBall (0 : Pos d) ((1 - 1 / ((j : ℝ) + 2)) * δ.ρC) ×ˢ
    Metric.closedBall (0 : Pos d) ((1 - 1 / ((j : ℝ) + 2)) * δ.ρP) with hUdef
  have hU : MeasurableSet U :=
    Metric.isClosed_closedBall.measurableSet.prod Metric.isClosed_closedBall.measurableSet
  have hKc1 : ∀ A, MeasurableSet A → cpLaw δ j A ≤ ENNReal.ofReal (Kc + 1) * volume (A ∩ U) :=
    fun A hA => (hKc A hA).trans (by gcongr; linarith)
  refine ⟨Kc + 1, Cχ + 1, by linarith, by linarith, ?_⟩
  filter_upwards [eventually_allowed_ge hs hsd hδ j, eventually_ge_atTop 1] with n hal hn1
  set N := grpSize d * n with hN
  have hm3 : grpSize d = 3 := grpSize_three hd
  have hN1 : 1 ≤ N := Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero (by omega) (by omega))
  have := isProbabilityMeasure_internalLaw_triple (lam := lam) hd1 hδ N
  have := KineticRiesz.Impl.LaneG.FailEnt.isProbabilityMeasure_cpLaw hδ j
  have hpA := hal (internalLaw δ s lam N)
  have hp : (0 : ℝ) < (1 / 2) ^ (n + 1) := by positivity
  have hcl : IsProbabilityMeasure (centralLaw (cpLaw δ j) (internalLaw δ s lam N)
      (fun C P => IsAllowedCenters d s δ.D δ.ρC δ.ρP δ.C₀ δ.R₀ δ.r δ.ρ₄ δ.c₄ (grpSize d) n C P)
      (fun X => groupOrbitOf s (lam / (N : ℕ)) X)) :=
    isProbabilityMeasure_centralLaw _ _ _ _
      (ne_of_gt (lt_of_lt_of_le (ENNReal.ofReal_pos.2 hp) hpA))
  have hgrp := tripleGrp_le δ (s := s) hd hlam hN1 (by linarith) hχM (cpLaw δ j) hU
    (by linarith) hKc1
  set c : ℝ := (lam / N) ^ (1 / s) with hcdef
  set T₁ : Set (Config d (grpSize d)) := castCfg (grpSize_three hd) ⁻¹' (cfg3Equiv ⁻¹'
    (triInv ⁻¹' (U ×ˢ chiCarrier c (tsupport δ.χ)))) with hT₁def
  have hT₁ : MeasurableSet T₁ :=
    measurable_castCfg _ (cfg3Equiv.measurable (measurable_triInv (hU.prod
      (measurable_chiInv c (isClosed_tsupport _).measurableSet))))
  have hW : AEMeasurable (grpPhase (fun X => groupOrbitOf s (lam / (N : ℕ)) X))
      ((cpLaw δ j).prod (internalLaw δ s lam N)) := by
    have : grpPhase (fun X => groupOrbitOf s (lam / (N : ℕ)) X) =
        fun (ω : (Pos d × Pos d) × Config d (grpSize d)) a => (ω.1.1 + (ω.2 a).1, ω.1.2 + (ω.2 a).2) := by
      funext ω a; simp [grpPhase, groupOrbitOf_zero]
    rw [this]
    exact (by fun_prop : Measurable _).aemeasurable
  have hK₁ : 0 ≤ (Kc + 1) * ((Cχ + 1) * ((c ^ d)⁻¹ * (c ^ d)⁻¹)) / 3 ^ (2 * d) := by
    have h1 : 0 ≤ Kc + 1 := by linarith
    have h2 : 0 ≤ Cχ + 1 := by linarith
    have hc : 0 ≤ c := Real.rpow_nonneg (div_nonneg hlam.le (Nat.cast_nonneg _)) _
    positivity
  have hcK := centralLaw_le (cpLaw δ j) (internalLaw δ s lam N)
    (fun C P => IsAllowedCenters d s δ.D δ.ρC δ.ρP δ.C₀ δ.R₀ δ.r δ.ρ₄ δ.c₄ (grpSize d) n C P)
    (fun X => groupOrbitOf s (lam / (N : ℕ)) X) hT₁ hK₁ hp hW hgrp hpA
  exact failMix_le_of_central δ (Or.inl ⟨hs, hsd⟩) hlam j n
    (fun A hA => (hcK A hA).trans (by gcongr; exact inter_subset_left))

/-- The logarithm of the triple Lebesgue constant over `b^{3n}`. -/
theorem log_failMixK3_le {s lam c₁ M b : ℝ} (hs : 0 < s) (hlam : 0 < lam) (hc₁ : 0 < c₁)
    (hM : 0 < M) (hb : 0 < b) {n : ℕ} (hn : 1 ≤ n) :
    log (2 * ((((1 : ℝ) / 2) ^ (n + 1))⁻¹ *
          (c₁ * (M * ((((lam / ((3 * n : ℕ) : ℝ)) ^ (1 / s)) ^ d)⁻¹ *
            (((lam / ((3 * n : ℕ) : ℝ)) ^ (1 / s)) ^ d)⁻¹)) / 3 ^ (2 * d)) ^ n) / b ^ (3 * n)) ≤
      n * ((3 * log 2 + |log c₁| + |log M| + 2 * (d / s) * |log lam| + 3 * |log b|) +
        2 * (d / s) * log (3 * (n : ℝ))) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hN0 : (0 : ℝ) < ((3 * n : ℕ) : ℝ) := by push_cast; positivity
  have hq : 0 < lam / ((3 * n : ℕ) : ℝ) := div_pos hlam hN0
  have hc : 0 < (lam / ((3 * n : ℕ) : ℝ)) ^ (1 / s) := rpow_pos_of_pos hq _
  have hX : 0 < c₁ * (M * ((((lam / ((3 * n : ℕ) : ℝ)) ^ (1 / s)) ^ d)⁻¹ *
      (((lam / ((3 * n : ℕ) : ℝ)) ^ (1 / s)) ^ d)⁻¹)) / 3 ^ (2 * d) := by positivity
  rw [one_div, inv_pow, inv_inv]
  rw [log_div (by positivity) (by positivity), log_mul two_ne_zero (by positivity),
    log_mul (by positivity) (by positivity), log_pow, log_pow, log_pow,
    log_div (by positivity) (by positivity), log_mul hc₁.ne' (by positivity),
    log_mul hM.ne' (by positivity), log_mul (by positivity) (by positivity), log_inv, log_pow,
    log_rpow hq, log_div hlam.ne' hN0.ne', log_pow]
  have hl2 : 0 < log 2 := log_pos one_lt_two
  have hl3 : 0 < log 3 := log_pos (by norm_num)
  have hN : ((3 * n : ℕ) : ℝ) = 3 * (n : ℝ) := by push_cast; ring
  rw [hN]
  have hlogn : 0 ≤ log (3 * (n : ℝ)) := log_nonneg (by
    have : (1 : ℝ) ≤ n := by exact_mod_cast hn
    linarith)
  have hds : 0 ≤ (d : ℝ) / s := by positivity
  have ha1 := le_abs_self (log c₁)
  have ha2 := le_abs_self (log M)
  have ha3 := neg_abs_le (log b)
  have ha4 := neg_abs_le (log lam)
  have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  push_cast
  have e1 := mul_le_mul_of_nonneg_left ha1 hn0.le
  have e2 := mul_le_mul_of_nonneg_left ha2 hn0.le
  have e3 := mul_le_mul_of_nonneg_left ha3 hn0.le
  have e4 := mul_le_mul_of_nonneg_right hn1 hl2.le
  have e5 := mul_nonneg (mul_nonneg hn0.le hd0) hl3.le
  have e6 := mul_le_mul_of_nonneg_left ha4 (mul_nonneg hn0.le hds)
  have hsd : (d : ℝ) * (1 / s) = d / s := by ring
  have h7 : (n : ℝ) * ((d : ℝ) * (1 / s * (log lam - log (3 * (n : ℝ))))) =
      n * (d / s) * log lam - n * (d / s * log (3 * (n : ℝ))) := by ring
  nlinarith [h7]

end KineticRiesz.Impl.LaneD.TriEnt
