module

public import KineticRiesz.Impl.LaneG.FailEntLabelMix
public import KineticRiesz.Impl.LaneG.FailEntUpper
public import KineticRiesz.Impl.LaneG.FailEntPerm
public import KineticRiesz.LaneG.FailureProb

/-!
# th:failure (iv), Fiv4/Fiv5a: the different-groups part of a fixed marginal

Source: l.6316-6324 (eq:dom) and l.6489-6497 ("`H(ν_{N,k} | (f°)^{⊗k}) ≤ log(1+o(1))`").

* `symmLaw_apply_univ`, `isProbabilityMeasure_of_symmLaw`, `eventually_isProbabilityMeasure_failMix`
  (UNCONDITIONAL; from G's staged F6c `eventually_isProbabilityMeasure_failLaw`, provenance G): the
  pre-relabelling mixture is eventually a probability measure (N3 of B's I3-Dk review).
* `klDiv_le_of_smul_le` (UNCONDITIONAL, generic): `c • μ ≤ ν` for probability measures gives
  `KL(μ | ν) ≤ log c⁻¹`.
* `klDiv_goodMarg_le_of_I3Dk` (CONDITIONAL on I3-Dk, hypothesis `hI3` = the th:failure instantiation in
  Workers/G/shared/I3Dk.lean.txt (c5525798) verbatim; distinct name; never a provider; not counted): the
  good-pattern term of `klDiv_margLE_symmLaw_le` (labels in distinct groups) is eventually `≤ ε`.
  `hf : IsProbDensity (failF δ s)` is an internal helper hypothesis; the consumer discharges it
  (`failF_pair_isProbDensity` for `2 ≤ d`; `failF_triple_isProbDensity_of_reg` for `d = 1`).

Author F.
-/

set_option autoImplicit false

public section
noncomputable section

namespace KineticRiesz.Impl.LaneG.FailEnt

open MeasureTheory Set Filter Real InformationTheory KineticRiesz KineticRiesz.LaneG
  KineticRiesz.Impl.LaneG.Failure
open scoped ENNReal

section Symm

variable {d N : ℕ}

theorem symmLaw_apply_univ (μ : Measure (Config d N)) : symmLaw μ univ = μ univ := by
  have hc : (Fintype.card (Equiv.Perm (Fin N)) : ℝ≥0∞) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  rw [symmLaw, Measure.smul_apply, Measure.coe_finsetSum, Finset.sum_apply]
  simp only [Measure.map_apply (measurable_comp_perm _) MeasurableSet.univ, Set.preimage_univ,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul, smul_eq_mul, ← mul_assoc]
  rw [ENNReal.inv_mul_cancel hc (ENNReal.natCast_ne_top _), one_mul]

theorem isProbabilityMeasure_of_symmLaw {μ : Measure (Config d N)}
    [IsProbabilityMeasure (symmLaw μ)] : IsProbabilityMeasure μ :=
  ⟨by rw [← symmLaw_apply_univ]; exact measure_univ⟩

end Symm

/-- The pre-relabelling mixture is eventually a probability measure (from G's F6c). -/
theorem eventually_isProbabilityMeasure_failMix {d : ℕ} {s : ℝ}
    (hs : (0 < s ∧ s < d) ∨ (s = 0 ∧ 2 ≤ d)) {δ : FailData d} (hδ : IsFailData d s δ)
    (j : ℕ) (lam : ℝ) :
    ∀ᶠ n : ℕ in atTop, IsProbabilityMeasure (failMix δ s j lam n) := by
  filter_upwards [eventually_isProbabilityMeasure_failLaw hs hδ j lam] with n hn
  rw [failLaw_eq_symmLaw_failMix] at hn
  exact isProbabilityMeasure_of_symmLaw

/-- A probability law dominated by `c⁻¹` times another has relative entropy at most `log c⁻¹`. -/
theorem klDiv_le_of_smul_le {α : Type*} [MeasurableSpace α] {μ ν : Measure α}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {c : ℝ} (hc : 0 < c)
    (hle : ENNReal.ofReal c • μ ≤ ν) :
    klDiv μ ν ≤ ENNReal.ofReal (log c⁻¹) := by
  set K : ℝ := c⁻¹ with hKdef
  have hK : 0 ≤ K := inv_nonneg.2 hc.le
  have hle' : ∀ A, MeasurableSet A → μ A ≤ ENNReal.ofReal K * ν A := fun A _ => by
    have h1 : (ENNReal.ofReal c • μ) A ≤ ν A := Measure.le_iff'.1 hle A
    rw [Measure.smul_apply, smul_eq_mul] at h1
    calc μ A = ENNReal.ofReal K * (ENNReal.ofReal c * μ A) := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul hK, hKdef, inv_mul_cancel₀ hc.ne', ENNReal.ofReal_one,
            one_mul]
      _ ≤ ENNReal.ofReal K * ν A := by gcongr
  have hac : μ ≪ ν := Measure.AbsolutelyContinuous.mk fun A hA h0 => by
    have := hle' A hA; rw [h0, mul_zero] at this; exact le_antisymm this bot_le
  have heq := Measure.withDensity_rnDeriv_eq μ ν hac
  set r := μ.rnDeriv ν with hr
  have hrm : Measurable r := Measure.measurable_rnDeriv μ ν
  have hrle : r ≤ᵐ[ν] fun _ => ENNReal.ofReal K := by
    refine ae_le_of_forall_setLIntegral_le_of_sigmaFinite hrm fun A hA _ => ?_
    rw [setLIntegral_const]
    exact (Measure.setLIntegral_rnDeriv_le A).trans (hle' A hA)
  set h : α → ℝ := fun x => min (r x).toReal K with hh
  have hm : Measurable h := hrm.ennreal_toReal.min measurable_const
  have h0 : ∀ x, 0 ≤ h x := fun x => le_min ENNReal.toReal_nonneg hK
  have hKb : ∀ x, h x ≤ K := fun x => min_le_right _ _
  have hμ : μ = ν.withDensity fun x => ENNReal.ofReal (h x) := by
    conv_lhs => rw [← heq]
    refine withDensity_congr_ae ?_
    filter_upwards [hrle] with x hx
    have hfin : r x ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hx
    simp only [hh]
    rw [min_eq_left (by
      rw [← ENNReal.toReal_ofReal hK]; exact ENNReal.toReal_mono ENNReal.ofReal_ne_top hx),
      ENNReal.ofReal_toReal hfin]
  have h1 : ∫ x, h x ∂ν = 1 := by
    have hu : (ν.withDensity fun x => ENNReal.ofReal (h x)) univ = 1 := by
      rw [← hμ]; exact measure_univ
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at hu
    rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ h0) hm.aestronglyMeasurable, hu,
      ENNReal.toReal_one]
  rw [hμ]
  exact klDiv_withDensity_le_log hm h0 hKb h1

/-- CONDITIONAL on I3-Dk (hypothesis `hI3`, the th:failure instantiation verbatim): the good-pattern
term of `klDiv_margLE_symmLaw_le` (the `k` sampled labels lie in distinct groups) is eventually at most
`ε`. -/
theorem klDiv_goodMarg_le_of_I3Dk {d : ℕ} {s : ℝ} (hs : (0 < s ∧ s < d) ∨ (s = 0 ∧ 2 ≤ d))
    {δ : FailData d} (hδ : IsFailData d s δ) (hf : IsProbDensity (failF δ s))
    (hI3 :
      ∀ lam : ℝ, 0 < lam → ∀ k : ℕ, 1 ≤ k → ∀ ε : ℝ, 0 < ε → ∀ᶠ j : ℕ in atTop, ∀ᶠ n : ℕ in atTop,
        ∀ hk : k ≤ grpSize d * n,
          ENNReal.ofReal (1 - ε) •
              ((((Finset.univ.filter fun σ : Equiv.Perm (Fin (grpSize d * n)) =>
                    Function.Injective fun i : Fin k =>
                      grpIdx (m := grpSize d) (σ (Fin.castLE hk i))).card : ℝ≥0∞)⁻¹) •
                ∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin (grpSize d * n)) =>
                    Function.Injective fun i : Fin k => grpIdx (m := grpSize d) (σ (Fin.castLE hk i))),
                  (failMix δ s j lam n).map fun Z (i : Fin k) => Z (σ (Fin.castLE hk i))) ≤
            prodLaw (failF δ s) k) :
    ∀ lam : ℝ, 0 < lam → ∀ k : ℕ, 1 ≤ k → ∀ ε : ℝ, 0 < ε → ∀ᶠ j : ℕ in atTop, ∀ᶠ n : ℕ in atTop,
      ∀ hk : k ≤ grpSize d * n,
        (((Finset.univ : Finset (Equiv.Perm (Fin (grpSize d * n)))).filter (fun σ =>
              Function.Injective fun i : Fin k => grpIdx (m := grpSize d) (σ (Fin.castLE hk i)))).card /
            (Finset.univ : Finset (Equiv.Perm (Fin (grpSize d * n)))).card : ℝ≥0∞) *
          klDiv ((((Finset.univ : Finset (Equiv.Perm (Fin (grpSize d * n)))).filter (fun σ =>
              Function.Injective fun i : Fin k =>
                grpIdx (m := grpSize d) (σ (Fin.castLE hk i)))).card : ℝ≥0∞)⁻¹ •
            ∑ σ ∈ (Finset.univ : Finset (Equiv.Perm (Fin (grpSize d * n)))).filter (fun σ =>
                Function.Injective fun i : Fin k => grpIdx (m := grpSize d) (σ (Fin.castLE hk i))),
              (failMix δ s j lam n).map
                (fun Z : Config d (grpSize d * n) => fun i : Fin k => Z (σ (Fin.castLE hk i))))
            (prodLaw (failF δ s) k) ≤ ENNReal.ofReal ε := by
  intro lam hlam k hk1 ε hε
  set ε' : ℝ := 1 - exp (-ε) with hε'
  have hexp : exp (-ε) < 1 := by rw [← exp_zero]; exact exp_lt_exp.2 (by linarith)
  have hε'0 : 0 < ε' := by rw [hε']; linarith
  have hc : 1 - ε' = exp (-ε) := by rw [hε']; ring
  filter_upwards [hI3 lam hlam k hk1 ε' hε'0] with j hj
  filter_upwards [hj, eventually_isProbabilityMeasure_failMix hs hδ j lam] with n hn hP hk
  have := KineticRiesz.LaneE.prodLaw_isProbabilityMeasure hf k
  set S := (Finset.univ : Finset (Equiv.Perm (Fin (grpSize d * n)))).filter (fun σ =>
    Function.Injective fun i : Fin k => grpIdx (m := grpSize d) (σ (Fin.castLE hk i))) with hS
  rcases S.eq_empty_or_nonempty with h0 | hne
  · rw [h0, Finset.card_empty, Nat.cast_zero, ENNReal.zero_div, zero_mul]
    exact zero_le
  have hproj : Measurable (fun Z : Config d (grpSize d * n) => fun i : Fin k => Z (Fin.castLE hk i)) :=
    measurable_pi_iff.mpr fun i => measurable_pi_apply _
  have hmaps : ∀ σ : Equiv.Perm (Fin (grpSize d * n)), IsProbabilityMeasure ((failMix δ s j lam n).map
      (fun Z : Config d (grpSize d * n) => fun i : Fin k => Z (σ (Fin.castLE hk i)))) := fun σ =>
    (Measure.isProbabilityMeasure_map_iff
      (measurable_pi_iff.mpr fun i => measurable_pi_apply _).aemeasurable).2 inferInstance
  have := isProbabilityMeasure_avg (fun σ : Equiv.Perm (Fin (grpSize d * n)) =>
    (failMix δ s j lam n).map
      (fun Z : Config d (grpSize d * n) => fun i : Fin k => Z (σ (Fin.castLE hk i)))) S hne
  have hkl := klDiv_le_of_smul_le (c := 1 - ε') (by rw [hc]; exact exp_pos _) (hn hk)
  rw [hc, ← exp_neg, neg_neg, log_exp] at hkl
  have hw : ((S.card : ℝ≥0∞) / (Finset.univ : Finset (Equiv.Perm (Fin (grpSize d * n)))).card) ≤ 1 := by
    refine ENNReal.div_le_of_le_mul ?_
    rw [one_mul]; exact_mod_cast Finset.card_filter_le _ _
  calc _ ≤ 1 * ENNReal.ofReal ε := mul_le_mul' hw hkl
    _ = ENNReal.ofReal ε := one_mul _

end KineticRiesz.Impl.LaneG.FailEnt
