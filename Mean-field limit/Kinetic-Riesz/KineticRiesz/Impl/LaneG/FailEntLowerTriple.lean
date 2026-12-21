module

public import KineticRiesz.Impl.LaneG.FailEntLowerAsm
public import KineticRiesz.Impl.LaneG.FailEntPairDens
public import KineticRiesz.Impl.LaneG.FailEntRate
public import KineticRiesz.Impl.LaneG.FailEntTriple

/-!
# th:failure (iv), node Fiv2 (part d5-3): the lower half of I4-J+ for triples (`d = 1`)

Source: sec:jointentropy, l.6434-6469, for triples (`m = 3`, `d = 1`, `0 < s < 1`): the central law
has bounded density on `S = Π T₁` with `vol(T₁) = O(N^{-2d/s})` (the internal law has the explicit
density `χ`, FailureLawData), so `-log V - N log‖f‖∞ ≤ H(Q°_N | f^{⊗N})` gives
`H ≥ ((m-1)/m (d/s - 1) - ε) N log N` eventually.

* `exists_failF_le_triple`: `f° = failF δ s` is bounded for `d = 1` (UNCONDITIONAL);
* `klDiv_failLaw_ge_triple`: the lower bound against `prodLaw f` for EVERY bounded probability
  density `f` (UNCONDITIONAL: the triple internal law is explicit, no I1-tri input is used).
  The I4-J+ lower half for `d = 1` is the instance `f := failF δ s`, once `IsProbDensity (failF δ s)`
  is available for `d = 1` (measurability of `tripleU` on `tsupport χ`; see lane F's handback).

UNCONDITIONAL. Proof-internal helpers for th:failure; no frozen statement.
-/

set_option autoImplicit false

public section
noncomputable section

namespace KineticRiesz.Impl.LaneG.FailEnt

open MeasureTheory Set Filter InformationTheory ProbabilityTheory KineticRiesz
  KineticRiesz.LaneG KineticRiesz.Impl.LaneG.Failure
open scoped ENNReal Nat

variable {d : ℕ}

/-- `d = 1` from the triple regime `¬ 2 ≤ d`, `0 < s < d`. -/
theorem eq_one_of_triple {s : ℝ} (hd : ¬ 2 ≤ d) (hs : 0 < s) (hsd : s < d) : d = 1 := by
  have : 0 < d := by
    rcases Nat.eq_zero_or_pos d with h | h
    · subst h; simp at hsd; linarith
    · exact h
  omega

theorem isFiniteMeasureOnCompacts_config (m : ℕ) :
    IsFiniteMeasureOnCompacts (volume : Measure (Config d m)) := by
  have : SigmaFinite (volume : Measure (Phase d)) := Measure.prod.instSigmaFinite
  have : IsFiniteMeasureOnCompacts (volume : Measure (Phase d)) := by
    rw [Measure.volume_eq_prod]; infer_instance
  exact MeasureTheory.Measure.pi.isFiniteMeasureOnCompacts _

/-- The density `χ` of the triple central phase is a continuous, compactly supported probability
density (from `IsFailData`, `d = 1`). -/
theorem chi_facts {s : ℝ} {δ : FailData d} (hd1 : d = 1) (hδ : IsFailData d s δ) :
    Continuous δ.χ ∧ (∀ Y, 0 ≤ δ.χ Y) ∧ (∫ Y, δ.χ Y) = 1 ∧ HasCompactSupport δ.χ := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, htri, -⟩ := hδ
  obtain ⟨hχs, hχ0, hχ1, hχc, -⟩ := htri hd1
  exact ⟨hχs.continuous, hχ0, hχ1, hχc⟩

theorem rP_nonneg {s : ℝ} {δ : FailData d} (hδ : IsFailData d s δ) (v : Pos d) : 0 ≤ δ.rP ‖v‖ := by
  obtain ⟨-, -, -, -, -, -, hPpos, hP0, -⟩ := hδ
  rcases lt_or_ge ‖v‖ δ.ρP with h | h
  · exact (hPpos v h).le
  · exact (hP0 v h).ge

theorem rC_nonneg {s : ℝ} {δ : FailData d} (hδ : IsFailData d s δ) (x : Pos d) : 0 ≤ δ.rC ‖x‖ := by
  obtain ⟨-, -, -, -, hCpos, hC0, -⟩ := hδ
  rcases lt_or_ge ‖x‖ δ.ρC with h | h
  · exact (hCpos x h).le
  · exact (hC0 x h).ge

/-- Fiv2d5-3a: `f°` is bounded for triples (the `‖f°‖∞` of l.6463; UNCONDITIONAL). -/
theorem exists_failF_le_triple {s : ℝ} {δ : FailData d} (hd1 : d = 1) (hδ : IsFailData d s δ) :
    ∃ M : ℝ, ∀ z, failF δ s z ≤ M := by
  have hd : ¬ 2 ≤ d := by omega
  obtain ⟨hχc, hχ0, hχ1, hχcs⟩ := chi_facts hd1 hδ
  obtain ⟨Mc, Mp, hMc0, hMp0, hMc, hMp⟩ := exists_bound_rC_rP hδ
  have := isFiniteMeasureOnCompacts_config (d := d) 2
  have hχi : Integrable δ.χ := hχc.integrable_of_hasCompactSupport hχcs
  refine ⟨Mc * Mp, fun z => ?_⟩
  simp only [failF, hd, ite_false]
  have hI : ∀ a : Fin 3, (∫ Y, δ.rP ‖z.2 - tripleU s (meanZeroLift Y) a‖ * δ.χ Y) ≤ Mp := by
    intro a
    calc (∫ Y, δ.rP ‖z.2 - tripleU s (meanZeroLift Y) a‖ * δ.χ Y)
        ≤ ∫ Y, Mp * δ.χ Y :=
          integral_mono_of_nonneg (ae_of_all _ fun Y => mul_nonneg (rP_nonneg hδ _) (hχ0 Y))
            (hχi.const_mul Mp) (ae_of_all _ fun Y => mul_le_mul_of_nonneg_right (hMp _) (hχ0 Y))
      _ = Mp := by rw [integral_const_mul, hχ1, mul_one]
  have hI0 : ∀ a : Fin 3, 0 ≤ ∫ Y, δ.rP ‖z.2 - tripleU s (meanZeroLift Y) a‖ * δ.χ Y :=
    fun a => integral_nonneg fun Y => mul_nonneg (rP_nonneg hδ _) (hχ0 Y)
  have hS : (3 : ℝ)⁻¹ * ∑ a : Fin 3, ∫ Y, δ.rP ‖z.2 - tripleU s (meanZeroLift Y) a‖ * δ.χ Y ≤ Mp := by
    have := Finset.sum_le_sum fun a (_ : a ∈ (Finset.univ : Finset (Fin 3))) => hI a
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at this
    norm_num at this ⊢
    linarith
  have hS0 : 0 ≤ (3 : ℝ)⁻¹ * ∑ a : Fin 3, ∫ Y, δ.rP ‖z.2 - tripleU s (meanZeroLift Y) a‖ * δ.χ Y :=
    mul_nonneg (by norm_num) (Finset.sum_nonneg fun a _ => hI0 a)
  exact mul_le_mul (hMc _) hS hS0 hMc0

/-- `c^d · c^d = (λ^{d/s})² N^{-d(3-1)/s}` for `c = (λ/N)^{1/s}`. -/
theorem tri_scale_eq {lam s N : ℝ} (hlam : 0 < lam) (hN : 0 < N) (d : ℕ) :
    ((lam / N) ^ (1 / s)) ^ d * ((lam / N) ^ (1 / s)) ^ d =
      (lam ^ ((d : ℝ) / s) * lam ^ ((d : ℝ) / s)) * N ^ (-((d : ℝ) * ((3 : ℝ) - 1) / s)) := by
  have h1 : ((lam / N) ^ (1 / s)) ^ d = lam ^ ((d : ℝ) / s) / N ^ ((d : ℝ) / s) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (div_pos hlam hN).le,
      show 1 / s * (d : ℝ) = (d : ℝ) / s by ring, Real.div_rpow hlam.le hN.le]
  have h2 : N ^ (-((d : ℝ) * ((3 : ℝ) - 1) / s)) = (N ^ ((d : ℝ) / s) * N ^ ((d : ℝ) / s))⁻¹ := by
    rw [Real.rpow_neg hN.le, ← Real.rpow_add hN]
    congr 2
    ring
  rw [h1, h2]
  ring

/-- Fiv2d5-3 (UNCONDITIONAL): the lower half of I4-J+ for triples (`d = 1`), against `prodLaw f`
for every bounded probability density `f`, for every restriction level `j`. -/
theorem klDiv_failLaw_ge_triple (δ : FailData d) {s lam : ℝ} (hd : ¬ 2 ≤ d) (hs : 0 < s)
    (hsd : s < d) (hlam : 0 < lam) (hδ : IsFailData d s δ) {f : Phase d → ℝ} (hf : IsProbDensity f)
    (hfb : ∃ M : ℝ, ∀ z, f z ≤ M) :
    ∀ ε : ℝ, 0 < ε → ∀ j : ℕ, ∀ᶠ n : ℕ in atTop,
      ENNReal.ofReal ((((grpSize d : ℝ) - 1) / grpSize d * ((d : ℝ) / s - 1) - ε) *
          (((grpSize d * n : ℕ) : ℝ) * Real.log ((grpSize d * n : ℕ) : ℝ))) ≤
        klDiv (failLaw δ s j lam n) (prodLaw f (grpSize d * n)) := by
  intro ε hε j
  have hd1 := eq_one_of_triple hd hs hsd
  obtain ⟨hχc, hχ0, hχ1, hχcs⟩ := chi_facts hd1 hδ
  obtain ⟨Cχ, hCχ⟩ := hχc.bounded_above_of_compact_support hχcs
  have hχM : ∀ Y, δ.χ Y ≤ Cχ := fun Y => (le_abs_self _).trans (hCχ Y)
  have hCχ0 : 0 ≤ Cχ := (hχ0 0).trans (hχM 0)
  -- the support of `χ` has finite, positive volume
  set K := tsupport δ.χ with hKdef
  have hKm : MeasurableSet K := (isClosed_tsupport _).measurableSet
  have := isFiniteMeasureOnCompacts_config (d := d) 2
  have hKf : volume K ≠ ∞ := hχcs.isCompact.measure_lt_top.ne
  have hK0 : volume K ≠ 0 := by
    intro h0
    have hae : δ.χ =ᵐ[volume] 0 := by
      rw [Filter.EventuallyEq, ae_iff]
      refine measure_mono_null (fun Y hY => subset_tsupport _ hY) h0
    rw [integral_eq_zero_of_ae hae] at hχ1
    exact zero_ne_one hχ1
  -- the centre/boost carrier
  obtain ⟨Kc, hKc0, hKc⟩ := exists_cpLaw_le hδ j
  set U : Set (Phase d) := Metric.closedBall (0 : Pos d) ((1 - 1 / ((j : ℝ) + 2)) * δ.ρC) ×ˢ
    Metric.closedBall (0 : Pos d) ((1 - 1 / ((j : ℝ) + 2)) * δ.ρP) with hUdef
  have hU : MeasurableSet U :=
    Metric.isClosed_closedBall.measurableSet.prod Metric.isClosed_closedBall.measurableSet
  have hUf : volume U ≠ ∞ := by
    rw [hUdef, Measure.volume_eq_prod, Measure.prod_prod]
    exact ENNReal.mul_ne_top measure_closedBall_lt_top.ne measure_closedBall_lt_top.ne
  have hU0 : volume U ≠ 0 := by
    obtain ⟨hρC, hρP, -⟩ := hδ
    obtain ⟨hj1, -⟩ := restr_factor j
    rw [hUdef, Measure.volume_eq_prod, Measure.prod_prod]
    exact mul_ne_zero (Metric.measure_closedBall_pos _ _ (by nlinarith)).ne'
      (Metric.measure_closedBall_pos _ _ (by nlinarith)).ne'
  -- `f`
  obtain ⟨Mf, hMf⟩ := hfb
  have hMf0 : 0 < Mf := by
    by_contra hM; push Not at hM
    have h0 : ∀ z, f z = 0 := fun z => le_antisymm ((hMf z).trans hM) (hf.1 z)
    have := hf.2.2; simp only [h0, integral_zero] at this; exact zero_ne_one this
  -- the rate
  have hm3 : grpSize d = 3 := grpSize_three hd
  have hm1 : 1 ≤ grpSize d := by rw [hm3]; norm_num
  set a : ℝ := 3 ^ (2 * d) * (volume U).toReal * (volume K).toReal *
    (lam ^ ((d : ℝ) / s) * lam ^ ((d : ℝ) / s)) with ha
  have ha0 : 0 < a := by
    have := ENNReal.toReal_pos hU0 hUf
    have := ENNReal.toReal_pos hK0 hKf
    have := Real.rpow_pos_of_pos hlam ((d : ℝ) / s)
    positivity
  have hrate := eventually_rate_le_neg_log (m := grpSize d) (d := d) (s := s) hm1 hMf0 ha0 hε
  filter_upwards [hrate, eventually_allowed_ge hs hsd hδ j, eventually_ge_atTop 1] with n hr hal hn1
  set N := grpSize d * n with hN
  have hN1 : 1 ≤ N := Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero (by omega) (by omega))
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.2 hN1
  have : IsProbabilityMeasure (internalLaw δ s lam N) := by
    have := isProbabilityMeasure_withDensity_ofReal (volume : Measure (Config d 2)) hχ0 hχ1
    simp only [internalLaw, hd, dite_false]
    constructor
    set μ := (volume : Measure (Config d 2)).withDensity fun Y => ENNReal.ofReal (δ.χ Y)
    set g := fun Y : Config d 2 => castCfg (by simp [grpSize, hd] : 3 = grpSize d)
      (fun a => (((lam / N) ^ (1 / s)) • (meanZeroLift Y a).1, (meanZeroLift Y a).2) : Config d 3)
    by_cases hg : AEMeasurable g μ
    · rw [Measure.map_apply_of_aemeasurable hg MeasurableSet.univ, preimage_univ, measure_univ]
    · rw [Measure.map_of_not_aemeasurable_of_ne_zero hg (IsProbabilityMeasure.ne_zero _),
        Measure.dirac_apply_of_mem (mem_univ _)]
  have := isProbabilityMeasure_cpLaw hδ j
  have hpA := hal (internalLaw δ s lam N)
  have hp : (0 : ℝ) < (1 / 2) ^ (n + 1) := by positivity
  have hcl : IsProbabilityMeasure (centralLaw (cpLaw δ j) (internalLaw δ s lam N)
      (fun C P => IsAllowedCenters d s δ.D δ.ρC δ.ρP δ.C₀ δ.R₀ δ.r δ.ρ₄ δ.c₄ (grpSize d) n C P)
      (fun X => groupOrbitOf s (lam / (N : ℕ)) X)) :=
    isProbabilityMeasure_centralLaw _ _ _ _
      (ne_of_gt (lt_of_lt_of_le (ENNReal.ofReal_pos.2 hp) hpA))
  -- one group
  set c : ℝ := (lam / N) ^ (1 / s) with hcdef
  have hc : 0 < c := Real.rpow_pos_of_pos (div_pos hlam hNpos) _
  have hgrp := tripleGrp_le δ (s := s) hd hlam hN1 hCχ0 hχM (cpLaw δ j) hU hKc0 hKc
  set T₁ : Set (Config d (grpSize d)) := castCfg (grpSize_three hd) ⁻¹' (cfg3Equiv ⁻¹'
    (triInv ⁻¹' (U ×ˢ chiCarrier c K))) with hT₁def
  have hT₁ : MeasurableSet T₁ :=
    measurable_castCfg _ (cfg3Equiv.measurable (measurable_triInv (hU.prod (measurable_chiInv c hKm))))
  have hvol : volume T₁ = ENNReal.ofReal ((3 : ℝ) ^ (2 * d)) *
      (volume U * (ENNReal.ofReal (c ^ d) * ENNReal.ofReal (c ^ d) * volume K)) :=
    volume_tripleCarrier hd hU hc hKm
  have hT₁f : volume T₁ ≠ ∞ := by
    rw [hvol]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.mul_ne_top hUf
      (ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top) hKf))
  have hW : AEMeasurable (grpPhase (fun X => groupOrbitOf s (lam / (N : ℕ)) X))
      ((cpLaw δ j).prod (internalLaw δ s lam N)) := by
    have : grpPhase (fun X => groupOrbitOf s (lam / (N : ℕ)) X) =
        fun (ω : (Pos d × Pos d) × Config d (grpSize d)) a => (ω.1.1 + (ω.2 a).1, ω.1.2 + (ω.2 a).2) := by
      funext ω a; simp [grpPhase, groupOrbitOf_zero]
    rw [this]
    exact (by fun_prop : Measurable _).aemeasurable
  have hK₁ : 0 ≤ Kc * (Cχ * ((c ^ d)⁻¹ * (c ^ d)⁻¹)) / 3 ^ (2 * d) := by positivity
  have hcK := centralLaw_le (cpLaw δ j) (internalLaw δ s lam N)
    (fun C P => IsAllowedCenters d s δ.D δ.ρC δ.ρP δ.C₀ δ.R₀ δ.r δ.ρ₄ δ.c₄ (grpSize d) n C P)
    (fun X => groupOrbitOf s (lam / (N : ℕ)) X) hT₁ hK₁ hp hW hgrp hpA
  have hlow := neg_log_le_klDiv_failLaw δ (Or.inl ⟨hs, hsd⟩) hlam j n hf hMf hT₁ hT₁f hcK
  refine le_trans (ENNReal.ofReal_le_ofReal ?_) hlow
  -- `vol(T₁) = a N^{-d(m-1)/s}`
  have hm3r : (grpSize d : ℝ) = 3 := by rw [hm3]; norm_num
  have hvr : (volume T₁).toReal =
      a * ((N : ℕ) : ℝ) ^ (-((d : ℝ) * ((grpSize d : ℝ) - 1) / s)) := by
    rw [hvol, ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_ofReal (by positivity), hm3r, ha]
    have := tri_scale_eq (s := s) hlam hNpos d
    rw [← hcdef] at this
    calc (3 : ℝ) ^ (2 * d) * ((volume U).toReal * (c ^ d * c ^ d * (volume K).toReal))
        = 3 ^ (2 * d) * (volume U).toReal * (volume K).toReal * (c ^ d * c ^ d) := by ring
      _ = _ := by rw [this]; ring
  rw [hvr]
  exact hr

end KineticRiesz.Impl.LaneG.FailEnt
