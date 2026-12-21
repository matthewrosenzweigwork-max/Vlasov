module

public import KineticRiesz.Impl.LaneG.FailEntFiv3
public import KineticRiesz.Impl.LaneG.FailEntMixUpper
public import KineticRiesz.Impl.LaneG.FailEntGoodMarg
public import KineticRiesz.Impl.LaneG.FailFiv5Defs

/-!
# th:failure (iv), Fiv5h (sec:logpair, source l.6733-6739): polynomial density -> entropy `O_k(log N) + o(N)` (lane G)

The polynomial subdensity bound of the one-pair marginal (output of 5g, [DENS]) gives, together with the positivity
`b ≤ failF` on the endpoint configurations (C's proved `fiii4_pos`, transferred from `failLaw = symmLaw failMix` to `failMix`),
`H(onePairMarg | (f°)^{⊗k}) ≤ log(C n^a / b^k) = O(log n) ≤ ε n` ([ONEPAIR]).

* `klDiv_map_le_log_of_density` — UNCONDITIONAL, generic in the index map `e : Fin k → Fin (m n)` (any member pattern):
  `failMix.map (Z ↦ Z ∘ e) ≤ K • vol` and `b ≤ f` a.e. give `KL ≤ log(K / b^k)`;
* `eventually_log_poly_le` — UNCONDITIONAL real analysis: `log(C n^a / b^k) ≤ ε n` eventually;
* `failure_onePair_of_dens` — [5h] of Workers/F/shared/FIV5_IFACES.lean.txt, statement byte-copied by Workers/G/tools/mk_onepair.py
  (`2 ≤ d → IsFailData d 0 δ → DENS → ONEPAIR`); proved from the two above and `fiii4_pos`; CONDITIONAL only on the DENS premise
  (a sub-chain 5g output), never a provider, not counted until 5g closes.

Author G; reviewer B.
-/

set_option autoImplicit false

public section
noncomputable section

namespace KineticRiesz.Impl.LaneG.FailEnt

open MeasureTheory Set Filter Topology InformationTheory KineticRiesz KineticRiesz.LaneG
  KineticRiesz.Impl.LaneG.Failure KineticRiesz.Impl.LaneG.FailEnt
open scoped ENNReal

variable {d : ℕ}

/-- `log(C n^a / b^k) ≤ ε n` eventually. -/
theorem eventually_log_poly_le {C b ε : ℝ} (hC : 0 < C) (hb : 0 < b) (hε : 0 < ε) (a k : ℕ) :
    ∀ᶠ n : ℕ in atTop, Real.log (C * (n : ℝ) ^ a / b ^ k) ≤ ε * n := by
  have hc : 0 < ε / (2 * ((a : ℝ) + 1)) := by positivity
  have h1 : ∀ᶠ x : ℝ in atTop, ‖Real.log x‖ ≤ ε / (2 * ((a : ℝ) + 1)) * ‖x‖ :=
    Real.isLittleO_log_id_atTop.bound hc
  have h2 := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually h1
  filter_upwards [h2, eventually_ge_atTop 1,
    eventually_ge_atTop ⌈2 * (|Real.log C| + k * |Real.log b|) / ε⌉₊] with n hn hn1 hnc
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
  rw [Real.norm_of_nonneg (Real.log_natCast_nonneg n), Real.norm_of_nonneg hn0.le] at hn
  rw [Real.log_div (by positivity) (by positivity), Real.log_mul hC.ne' (by positivity),
    Real.log_pow, Real.log_pow]
  have hcn : 2 * (|Real.log C| + k * |Real.log b|) / ε ≤ n := (Nat.ceil_le).1 hnc
  have hcn' : 2 * (|Real.log C| + k * |Real.log b|) ≤ ε * n := by
    have := (div_le_iff₀ hε).1 hcn; linarith
  have e1 := le_abs_self (Real.log C)
  have e2 := neg_abs_le (Real.log b)
  have e3 : (a : ℝ) * Real.log n ≤ (a : ℝ) * (ε / (2 * ((a : ℝ) + 1)) * n) :=
    mul_le_mul_of_nonneg_left hn (Nat.cast_nonneg a)
  have e4 : (a : ℝ) * (ε / (2 * ((a : ℝ) + 1)) * n) ≤ ε * n / 2 := by
    have ha0 : (0 : ℝ) ≤ a := Nat.cast_nonneg a
    have : (a : ℝ) * (ε / (2 * ((a : ℝ) + 1)) * n) = (a / ((a : ℝ) + 1)) * (ε * n / 2) := by
      field_simp
    rw [this]
    have h3 : (a : ℝ) / ((a : ℝ) + 1) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
    have h4 : 0 ≤ ε * n / 2 := by positivity
    nlinarith
  have e5 : -((k : ℝ) * Real.log b) ≤ k * |Real.log b| := by
    have := mul_le_mul_of_nonneg_left (neg_le_abs (Real.log b)) (Nat.cast_nonneg k); linarith
  have hab : 0 ≤ k * |Real.log b| := by positivity
  nlinarith [abs_nonneg (Real.log C)]

/-- **5h generic step.** An a.e. lower bound `b ≤ f` of `failMix` and a polynomial density bound of any of its label marginals
give a logarithmic entropy bound. -/
theorem klDiv_map_le_log_of_density {s : ℝ} (δ : FailData d) (hf : IsProbDensity (failF δ s))
    (hfc : Continuous (failF δ s)) (j : ℕ) {lam : ℝ} {n k : ℕ} [IsProbabilityMeasure (failMix δ s j lam n)]
    (e : Fin k → Fin (grpSize d * n)) {K b : ℝ} (hK : 0 ≤ K) (hb : 0 < b)
    (hdens : (failMix δ s j lam n).map (fun Z (i : Fin k) => Z (e i)) ≤
      ENNReal.ofReal K • (volume : Measure (Config d k)))
    (hbd : ∀ᵐ Z ∂(failMix δ s j lam n), ∀ i, b ≤ failF δ s (Z i)) :
    klDiv ((failMix δ s j lam n).map (fun Z (i : Fin k) => Z (e i))) (prodLaw (failF δ s) k) ≤
      ENNReal.ofReal (Real.log (K / b ^ k)) := by
  have hem : Measurable fun (Z : Config d (grpSize d * n)) (i : Fin k) => Z (e i) :=
    measurable_pi_iff.2 fun i => measurable_pi_apply (e i)
  have : IsProbabilityMeasure ((failMix δ s j lam n).map (fun Z (i : Fin k) => Z (e i))) :=
    (Measure.isProbabilityMeasure_map_iff hem.aemeasurable).2 inferInstance
  refine klDiv_le_of_carrier_ae hf MeasurableSet.univ hK hb (fun A hA => ?_) (by simp) ?_
  · have := Measure.le_iff'.1 hdens A
    rw [Measure.smul_apply, smul_eq_mul] at this
    simpa only [inter_univ] using this
  · have hset : MeasurableSet {Z : Config d k | ∀ i, b ≤ failF δ s (Z i)} := by
      rw [Set.ofPred_forall]
      exact MeasurableSet.iInter fun i =>
        measurableSet_le measurable_const (hfc.measurable.comp (measurable_pi_apply i))
    rw [ae_map_iff hem.aemeasurable hset]
    filter_upwards [hbd] with Z hZ i
    exact hZ (e i)

/-- **5h** (FIV5_IFACES [5h], statement byte-copied). -/
theorem failure_onePair_of_dens (d : ℕ) (δ : FailData d) :
  2 ≤ d → IsFailData d 0 δ →
  (∀ lam : ℝ, 0 < lam → ∀ k : ℕ, 2 ≤ k → ∀ᶠ j : ℕ in atTop, ∃ C : ℝ, ∃ a : ℕ, 0 < C ∧
      ∀ᶠ n : ℕ in atTop, ∀ hk : k ≤ n,
        onePairMarg δ j lam n k hk ≤ ENNReal.ofReal (C * (n : ℝ) ^ a) • (volume : Measure (Config d k))) →
  ∀ lam : ℝ, 0 < lam → ∀ k : ℕ, 2 ≤ k → ∀ ε : ℝ, 0 < ε → ∀ᶠ j : ℕ in atTop, ∀ᶠ n : ℕ in atTop,
      ∀ hk : k ≤ n,
        klDiv (onePairMarg δ j lam n k hk) (prodLaw (failF δ 0) k) ≤ ENNReal.ofReal (ε * n) := by
  intro hd hδ hdens lam hlam k hk2 ε hε
  have hsr : (0 < (0 : ℝ) ∧ (0 : ℝ) < d) ∨ ((0 : ℝ) = 0 ∧ 2 ≤ d) := Or.inr ⟨rfl, hd⟩
  obtain ⟨hf, hfc, -⟩ := failF_pair_isProbDensity hd hδ
  filter_upwards [hdens lam hlam k hk2] with j hj
  obtain ⟨C, a, hC, hn⟩ := hj
  obtain ⟨b, hb, hbev⟩ := KineticRiesz.Impl.LaneC.FailIII.fiii4_pos d 0 δ hsr hδ
    (fun h => absurd h (by omega)) (fun h => absurd h (by omega)) j lam hlam
  filter_upwards [hn, hbev, eventually_isProbabilityMeasure_failMix hsr hδ j lam,
    eventually_log_poly_le hC hb hε a k] with n hdn hbn hP hlog hk
  have hbd : ∀ᵐ Z ∂(failMix δ 0 j lam n), ∀ i, b ≤ failF δ 0 (Z i) := by
    rw [failLaw_eq_symmLaw_failMix] at hbn
    rw [ae_iff] at hbn ⊢
    set V := toMeasurable (symmLaw (failMix δ 0 j lam n)) {Z | ¬ ∀ i, b ≤ failF δ 0 (Z i)}
    have hVm : MeasurableSet V := measurableSet_toMeasurable _ _
    have hV0 : failMix δ 0 j lam n V = 0 :=
      measure_eq_zero_of_symmLaw hVm (by rw [measure_toMeasurable]; exact hbn)
    exact measure_mono_null (subset_toMeasurable _ _) hV0
  have hmain := klDiv_map_le_log_of_density δ hf hfc j (lam := lam) (n := n) (k := k)
    (fun i => onePairIdx (two_le_grpSize d) hk i) (K := C * (n : ℝ) ^ a) (b := b)
    (by positivity) hb (hdn hk) hbd
  exact hmain.trans (ENNReal.ofReal_le_ofReal hlog)

end KineticRiesz.Impl.LaneG.FailEnt
