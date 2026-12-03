import Mathlib
import TerminalFieldCoulomb.Hierarchy.Acceptance

/-!
# The accepted initial law (A13 G3; manuscript the corresponding source passage, the corresponding source passage)

For a standard launch `(X₀, V₀)` (i.i.d. points of density `f₀`) and an independent uniform
variable `ξ` on `[0, 1]`, the accepted event is `𝒜 = {ξ < acceptFactor(X₀)}`
(`acceptFactor = χ(U/R)` off the diagonals, `0` on them). This file proves:

* `map_launch_eq_pi`, `pi_densityLaw`: the joint law of `Z = (Z₁, …, Z_N)` is
  `f₀^{⊗N}(z) dz`;
* `lintegral_accepted`: `E[F(Z); 𝒜] = ∫ f₀^{⊗N}(z) acceptFactor(x(z)) F(z) dz` for measurable
  `F ≥ 0`; in particular `p_N = P(𝒜) = ∫ f₀^{⊗N} acceptFactor` (`acceptProb_eq`);
* `accepted_law` (G3): if `p_N > 0`, the conditional law of `Z` given acceptance has density
  `G_N⁰ = p_N⁻¹ f₀^{⊗N} acceptFactor` (the prepared density of `prepared_density_C1c`);
* `acceptProb_ge_half` (the corresponding source passage): `p_N ≥ 1/2` for all `N ≥ N₀` and `R ≥ 1`, with `N₀` chosen
  before the cut-offs, `R` and the probability space (from `acceptance_prep`, `P(𝒜ᶜ) ≤ C/(NR)`).
-/

namespace TerminalFieldCoulomb.Hierarchy

open Set Filter Topology Metric Function MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal
open TerminalFieldCoulomb.Potential TerminalFieldCoulomb.Prep

section Law

variable {N : ℕ} {f₀ : Phase → ℝ}

/-- The product density `∏ᵢ f₀(zᵢ)`. -/
theorem pi_densityLaw (hf₀ : IsAdmissibleDatum f₀) :
    Measure.pi (fun _ : Fin N => densityLaw f₀) =
      volume.withDensity fun z : Fin N → Phase => ENNReal.ofReal (∏ i, f₀ (z i)) := by
  have hfi : Integrable f₀ := hf₀.2.1.continuous.integrable_of_hasCompactSupport hf₀.2.2.1
  have : IsFiniteMeasure (densityLaw f₀) := isFiniteMeasure_withDensity_ofReal hfi.2
  refine Measure.pi_eq fun s hs => ?_
  have hgi : ∀ i, Integrable ((s i).indicator f₀) := fun i => hfi.indicator (hs i)
  have hpt : ∀ z : Fin N → Phase, (univ.pi s).indicator
      (fun z : Fin N → Phase => ENNReal.ofReal (∏ i, f₀ (z i))) z =
      ENNReal.ofReal (∏ i, (s i).indicator f₀ (z i)) := by
    intro z
    by_cases hz : z ∈ univ.pi s
    · rw [indicator_of_mem hz]
      congr 1
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [indicator_of_mem (hz i (mem_univ i))]
    · rw [indicator_of_notMem hz]
      simp only [Set.mem_pi, mem_univ, true_implies, not_forall] at hz
      obtain ⟨i, hi⟩ := hz
      rw [Finset.prod_eq_zero (Finset.mem_univ i) (indicator_of_notMem hi _), ENNReal.ofReal_zero]
  rw [withDensity_apply _ (MeasurableSet.univ_pi hs), ← lintegral_indicator
    (MeasurableSet.univ_pi hs)]
  simp_rw [hpt]
  have hint : Integrable (fun z : Fin N → Phase => ∏ i, (s i).indicator f₀ (z i))
      (Measure.pi fun _ => volume) := Integrable.fintype_prod hgi
  have hnn : ∀ z : Fin N → Phase, 0 ≤ ∏ i, (s i).indicator f₀ (z i) := fun z =>
    Finset.prod_nonneg fun i _ => indicator_nonneg (fun y _ => hf₀.1 y) _
  rw [show (volume : Measure (Fin N → Phase)) = Measure.pi fun _ => volume from rfl,
    ← ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall hnn),
    integral_fintype_prod_eq_prod, ENNReal.ofReal_prod_of_nonneg
      (fun i _ => integral_nonneg fun y => indicator_nonneg (fun y _ => hf₀.1 y) _)]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [ofReal_integral_eq_lintegral_ofReal (hgi i)
      (Eventually.of_forall fun y => indicator_nonneg (fun y _ => hf₀.1 y) _),
    densityLaw, withDensity_apply _ (hs i), ← lintegral_indicator (hs i)]
  refine lintegral_congr fun y => ?_
  by_cases hy : y ∈ s i
  · simp [indicator_of_mem hy]
  · simp [indicator_of_notMem hy]

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {X₀ V₀ : Ω → Fin N → Space} {W : Fin N → ℝ≥0 → Ω → Space}

theorem measurable_launch (hL : IsStandardLaunch P N f₀ X₀ V₀ W) :
    Measurable fun ω i => phase (X₀ ω i) (V₀ ω i) :=
  measurable_pi_iff.2 fun i => measurable_Z₀ hL i

/-- **Joint law of the launch**: `Z = (phase (X₀ i) (V₀ i))ᵢ` has density `∏ f₀(zᵢ)`. -/
theorem map_launch_eq_pi (hf₀ : IsAdmissibleDatum f₀) (hL : IsStandardLaunch P N f₀ X₀ V₀ W) :
    P.map (fun ω i => phase (X₀ ω i) (V₀ ω i)) =
      volume.withDensity fun z : Fin N → Phase => ENNReal.ofReal (∏ i, f₀ (z i)) := by
  rw [← pi_densityLaw hf₀, hL.2.2.2.2.2.1.map_fun_eq_pi_map
    (fun i => (measurable_Z₀ hL i).aemeasurable)]
  congr 1
  funext i
  exact (hL.2.2.2.2.1 i).map_eq

end Law

section Accept

variable {N : ℕ} {f₀ : Phase → ℝ} {χ η : ℝ → ℝ} {L R : ℝ}
  {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {X₀ V₀ : Ω → Fin N → Space} {W : Fin N → ℝ≥0 → Ω → Space} {ξ : Ω → ℝ}

omit [IsProbabilityMeasure P] in
/-- `P(ξ < c) = c` for a uniform variable on `[0, 1]` and `c ∈ [0, 1]`. -/
theorem prob_lt_uniform (hξm : Measurable ξ) (hξ : HasLaw ξ (volume.restrict (Icc (0 : ℝ) 1)) P)
    {c : ℝ} (hc : c ∈ Icc (0 : ℝ) 1) : P {ω | ξ ω < c} = ENNReal.ofReal c := by
  have : P {ω | ξ ω < c} = (P.map ξ) (Iio c) := by
    rw [Measure.map_apply hξm measurableSet_Iio]; rfl
  rw [this, hξ.map_eq, Measure.restrict_apply measurableSet_Iio,
    show Iio c ∩ Icc 0 1 = Ico 0 c by
      ext u; simp only [mem_inter_iff, mem_Iio, mem_Icc, mem_Ico]; constructor
      · rintro ⟨h1, h2, -⟩; exact ⟨h2, h1⟩
      · rintro ⟨h1, h2⟩; exact ⟨h2, h1, by linarith [hc.2]⟩, Real.volume_Ico, sub_zero]

/-- **Accepted expectation**: `E[F(Z); 𝒜] = ∫ f₀^{⊗N}(z) acceptFactor(x(z)) F(z) dz`. -/
theorem lintegral_accepted (hf₀ : IsAdmissibleDatum f₀) (hη : IsExcessCut η L) (hL0 : 0 ≤ L)
    (hχ : IsAcceptCut χ) (hR : 0 < R) (hN : 1 ≤ N) (hL : IsStandardLaunch P N f₀ X₀ V₀ W)
    (hξm : Measurable ξ) (hξ : HasLaw ξ (volume.restrict (Icc (0 : ℝ) 1)) P)
    (hind : IndepFun ξ (fun ω => (X₀ ω, V₀ ω)) P)
    (F : (Fin N → Phase) → ℝ≥0∞) (hF : Measurable F) :
    ∫⁻ ω in {ω | ξ ω < acceptFactor χ η R N (X₀ ω)}, F (fun i => phase (X₀ ω i) (V₀ ω i)) ∂P =
      ∫⁻ z : Fin N → Phase, ENNReal.ofReal ((∏ i, f₀ (z i)) * acceptFactor χ η R N (fun i => (z i).pos)) *
        F z := by
  have hacc_c : Continuous (acceptFactor χ η R N) :=
    (contDiff_acceptFactor hη hL0 hχ hR hN).continuous
  have hpair : Measurable fun ω => (X₀ ω, V₀ ω) := hL.1
  set Φ : (Fin N → Space) × (Fin N → Space) → (Fin N → Phase) :=
    fun p i => phase (p.1 i) (p.2 i) with hΦ
  have hΦm : Measurable Φ := measurable_pi_iff.2 fun i =>
    (WithLp.measurable_toLp 2 (Space × Space)).comp
      (((measurable_pi_apply i).comp measurable_fst).prodMk
        ((measurable_pi_apply i).comp measurable_snd))
  set A := {ω | ξ ω < acceptFactor χ η R N (X₀ ω)}
  have hset : MeasurableSet {q : ((Fin N → Space) × (Fin N → Space)) × ℝ |
      q.2 < acceptFactor χ η R N q.1.1} :=
    measurableSet_lt measurable_snd (hacc_c.measurable.comp (measurable_fst.comp measurable_fst))
  set H : (Fin N → Space) × (Fin N → Space) → ℝ → ℝ≥0∞ := fun p u =>
    F (Φ p) * {q : ((Fin N → Space) × (Fin N → Space)) × ℝ |
      q.2 < acceptFactor χ η R N q.1.1}.indicator 1 (p, u) with hH
  have hHm : Measurable (uncurry H) :=
    (hF.comp (hΦm.comp measurable_fst)).mul (measurable_one.indicator hset)
  have hAm : MeasurableSet A :=
    measurableSet_lt hξm (hacc_c.measurable.comp (measurable_fst.comp hpair))
  have h1 : ∫⁻ ω in A, F (fun i => phase (X₀ ω i) (V₀ ω i)) ∂P =
      ∫⁻ ω, H (X₀ ω, V₀ ω) (ξ ω) ∂P := by
    rw [← lintegral_indicator hAm]
    refine lintegral_congr fun ω => ?_
    by_cases hω : ω ∈ A
    · simp only [hH, indicator_of_mem hω, Φ]
      rw [indicator_of_mem (show ((X₀ ω, V₀ ω), ξ ω) ∈ {q : ((Fin N → Space) × (Fin N → Space))
        × ℝ | q.2 < acceptFactor χ η R N q.1.1} from hω), Pi.one_apply, mul_one]
    · simp only [hH, indicator_of_notMem hω]
      rw [indicator_of_notMem (show ((X₀ ω, V₀ ω), ξ ω) ∉ {q : ((Fin N → Space) ×
        (Fin N → Space)) × ℝ | q.2 < acceptFactor χ η R N q.1.1} from hω), mul_zero]
  have hinner : ∀ p, ∫⁻ ω, H p (ξ ω) ∂P =
      F (Φ p) * ENNReal.ofReal (acceptFactor χ η R N p.1) := by
    intro p
    have hm : Measurable fun ω => {q : ((Fin N → Space) × (Fin N → Space)) × ℝ |
        q.2 < acceptFactor χ η R N q.1.1}.indicator
          (1 : ((Fin N → Space) × (Fin N → Space)) × ℝ → ℝ≥0∞) (p, ξ ω) :=
      (measurable_one.indicator hset).comp (measurable_const.prodMk hξm)
    simp only [hH]
    rw [lintegral_const_mul _ hm]
    congr 1
    have e : (fun ω => {q : ((Fin N → Space) × (Fin N → Space)) × ℝ |
        q.2 < acceptFactor χ η R N q.1.1}.indicator
          (1 : ((Fin N → Space) × (Fin N → Space)) × ℝ → ℝ≥0∞) (p, ξ ω)) =
        {ω | ξ ω < acceptFactor χ η R N p.1}.indicator 1 := by
      funext ω; simp only [Set.indicator, mem_setOf_eq, Pi.one_apply]
    rw [e, lintegral_indicator_one (measurableSet_lt hξm measurable_const)]
    exact prob_lt_uniform hξm hξ (acceptFactor_mem hχ _)
  rw [h1, lintegral_indep_pair hpair hξm hind.symm H hHm]
  simp_rw [hinner]
  have hG : Measurable fun z : Fin N → Phase =>
      F z * ENNReal.ofReal (acceptFactor χ η R N (fun i => (z i).pos)) :=
    hF.mul (ENNReal.measurable_ofReal.comp (hacc_c.measurable.comp
      (measurable_pi_iff.2 fun i => Comparison.measurable_pos.comp (measurable_pi_apply i))))
  have e2 : (fun p : (Fin N → Space) × (Fin N → Space) =>
      F (Φ p) * ENNReal.ofReal (acceptFactor χ η R N p.1)) =
      (fun z : Fin N → Phase => F z * ENNReal.ofReal (acceptFactor χ η R N
        (fun i => (z i).pos))) ∘ Φ := by
    funext p; rfl
  rw [e2]
  have e4 := lintegral_map (μ := P.map fun ω => (X₀ ω, V₀ ω)) hG hΦm
  refine Eq.trans e4.symm ?_
  rw [Measure.map_map hΦm hpair]
  have e3 : Φ ∘ (fun ω => (X₀ ω, V₀ ω)) = fun ω i => phase (X₀ ω i) (V₀ ω i) := rfl
  have hρm : Measurable fun z : Fin N → Phase => ENNReal.ofReal (∏ i, f₀ (z i)) :=
    ENNReal.measurable_ofReal.comp (Finset.measurable_prod _ fun i _ =>
      hf₀.2.1.continuous.measurable.comp (measurable_pi_apply i))
  rw [e3, map_launch_eq_pi hf₀ hL, lintegral_withDensity_eq_lintegral_mul _ hρm hG]
  refine lintegral_congr fun z => ?_
  simp only [Pi.mul_apply]
  rw [ENNReal.ofReal_mul (Finset.prod_nonneg fun i _ => hf₀.1 _)]
  ring

/-- `p_N = P(𝒜) = ∫ f₀^{⊗N} acceptFactor`. -/
theorem acceptProb_eq (hf₀ : IsAdmissibleDatum f₀) (hη : IsExcessCut η L) (hL0 : 0 ≤ L)
    (hχ : IsAcceptCut χ) (hR : 0 < R) (hN : 1 ≤ N) (hL : IsStandardLaunch P N f₀ X₀ V₀ W)
    (hξm : Measurable ξ) (hξ : HasLaw ξ (volume.restrict (Icc (0 : ℝ) 1)) P)
    (hind : IndepFun ξ (fun ω => (X₀ ω, V₀ ω)) P) :
    P {ω | ξ ω < acceptFactor χ η R N (X₀ ω)} =
      ∫⁻ z : Fin N → Phase, ENNReal.ofReal ((∏ i, f₀ (z i)) * acceptFactor χ η R N (fun i => (z i).pos)) := by
  have h := lintegral_accepted hf₀ hη hL0 hχ hR hN hL hξm hξ hind (fun _ => 1) measurable_const
  simp only [mul_one, lintegral_const, Measure.restrict_apply MeasurableSet.univ, univ_inter,
    one_mul] at h
  exact h

/-- **The conditional law given acceptance** (A13 G3, the corresponding source passage/the corresponding source passage): if `p_N = P(𝒜) > 0`, the law of
`Z` under `P(· | 𝒜)` has density `G_N⁰ = p_N⁻¹ f₀^{⊗N} acceptFactor`. -/
theorem accepted_law (hf₀ : IsAdmissibleDatum f₀) (hη : IsExcessCut η L) (hL0 : 0 ≤ L)
    (hχ : IsAcceptCut χ) (hR : 0 < R) (hN : 1 ≤ N) (hL : IsStandardLaunch P N f₀ X₀ V₀ W)
    (hξm : Measurable ξ) (hξ : HasLaw ξ (volume.restrict (Icc (0 : ℝ) 1)) P)
    (hind : IndepFun ξ (fun ω => (X₀ ω, V₀ ω)) P)
    (hp : 0 < P.real {ω | ξ ω < acceptFactor χ η R N (X₀ ω)}) :
    (P[|{ω | ξ ω < acceptFactor χ η R N (X₀ ω)}]).map (fun ω i => phase (X₀ ω i) (V₀ ω i)) =
      volume.withDensity fun z : Fin N → Phase =>
        ENNReal.ofReal ((P.real {ω | ξ ω < acceptFactor χ η R N (X₀ ω)})⁻¹ *
          (∏ i, f₀ (z i)) * acceptFactor χ η R N (fun i => (z i).pos)) := by
  set A := {ω | ξ ω < acceptFactor χ η R N (X₀ ω)}
  have hacc_c : Continuous (acceptFactor χ η R N) :=
    (contDiff_acceptFactor hη hL0 hχ hR hN).continuous
  have hAm : MeasurableSet A :=
    measurableSet_lt hξm (hacc_c.measurable.comp (measurable_fst.comp hL.1))
  have hZm := measurable_launch hL
  have hPA : (P A)⁻¹ = ENNReal.ofReal (P.real A)⁻¹ := by
    rw [ENNReal.ofReal_inv_of_pos hp, measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)]
  ext B hB
  rw [Measure.map_apply hZm hB, cond_apply hAm, withDensity_apply _ hB]
  have h := lintegral_accepted hf₀ hη hL0 hχ hR hN hL hξm hξ hind (B.indicator 1)
    (measurable_one.indicator hB)
  have e1 : P (A ∩ (fun ω i => phase (X₀ ω i) (V₀ ω i)) ⁻¹' B) =
      ∫⁻ ω in A, B.indicator 1 (fun i => phase (X₀ ω i) (V₀ ω i)) ∂P := by
    rw [← lintegral_indicator_one (hAm.inter (hZm hB)), ← lintegral_indicator hAm]
    refine lintegral_congr fun ω => ?_
    by_cases h1 : ω ∈ A <;> by_cases h2 : (fun i => phase (X₀ ω i) (V₀ ω i)) ∈ B <;>
      simp [Set.indicator, h1, h2]
  have hGm : Measurable fun z : Fin N → Phase =>
      ENNReal.ofReal ((∏ i, f₀ (z i)) * acceptFactor χ η R N (fun i => (z i).pos)) *
        B.indicator 1 z :=
    (ENNReal.measurable_ofReal.comp ((Finset.measurable_prod _ fun i _ =>
      hf₀.2.1.continuous.measurable.comp (measurable_pi_apply i)).mul
        (hacc_c.measurable.comp (measurable_pi_iff.2 fun i =>
          Comparison.measurable_pos.comp (measurable_pi_apply i))))).mul
      (measurable_one.indicator hB)
  rw [e1, h, hPA, ← lintegral_const_mul _ hGm, ← lintegral_indicator hB]
  refine lintegral_congr fun z => ?_
  by_cases hz : z ∈ B
  · simp only [indicator_of_mem hz, Pi.one_apply, mul_one]
    rw [← ENNReal.ofReal_mul (inv_nonneg.2 hp.le), mul_assoc]
  · simp [indicator_of_notMem hz]

/-- **`p_N ≥ 1/2` eventually** (the corresponding source passage): `N₀` depends only on `f₀` and `L` (chosen before the cuts,
`R`, the probability space and the sample); for `N ≥ N₀` and `R ≥ 1`, `P(𝒜) ≥ 1/2`. -/
theorem acceptProb_ge_half (hf₀ : IsAdmissibleDatum f₀) :
    ∃ L₀ : ℝ, ∀ L : ℝ, L₀ ≤ L → ∃ N₀ : ℕ, ∀ η : ℝ → ℝ, IsExcessCut η L →
      ∀ χ : ℝ → ℝ, IsAcceptCut χ → ∀ N : ℕ, N₀ ≤ N → 1 ≤ N → ∀ R : ℝ, 1 ≤ R →
      ∀ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (X₀ V₀ : Ω → Fin N → Space) (W : Fin N → ℝ≥0 → Ω → Space) (ξ : Ω → ℝ),
        IsStandardLaunch P N f₀ X₀ V₀ W → Measurable ξ →
        HasLaw ξ (volume.restrict (Icc (0 : ℝ) 1)) P →
        IndepFun ξ (fun ω => (X₀ ω, V₀ ω)) P →
        1 / 2 ≤ P.real {ω | ξ ω < acceptFactor χ η R N (X₀ ω)} := by
  obtain ⟨L₀, hL₀⟩ := acceptance_prep hf₀
  refine ⟨max L₀ 0, fun L hL => ?_⟩
  have hL0 : 0 ≤ L := (le_max_right _ _).trans hL
  obtain ⟨C, C₀, hC0, h⟩ := hL₀ L ((le_max_left _ _).trans hL)
  refine ⟨⌈2 * C⌉₊, fun η hη χ hχ N hN₀ hN R hR Ω _ P _ X₀ V₀ W ξ hL' hξm hξ hind => ?_⟩
  obtain ⟨hrej, -, -⟩ := h η hη χ hχ N hN R (by linarith) P X₀ V₀ W ξ hL' hξm hξ hind
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have h2C : 2 * C ≤ N := (Nat.le_ceil _).trans (by exact_mod_cast hN₀)
  have hbound : C / (N * R) ≤ 1 / 2 := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  have hacc_c : Continuous (acceptFactor χ η R N) :=
    (contDiff_acceptFactor hη hL0 hχ (by linarith) hN).continuous
  set A := {ω | ξ ω < acceptFactor χ η R N (X₀ ω)}
  have hAm : MeasurableSet A :=
    measurableSet_lt hξm (hacc_c.measurable.comp (measurable_fst.comp hL'.1))
  have hcompl : Aᶜ = {ω | acceptFactor χ η R N (X₀ ω) ≤ ξ ω} := by
    ext ω; simp only [A, mem_compl_iff, mem_setOf_eq, not_lt]
  have hc : P.real Aᶜ ≤ C / (N * R) := by
    rw [measureReal_def, hcompl]
    exact ENNReal.toReal_le_of_le_ofReal (by positivity) hrej
  have := probReal_compl_eq_one_sub (μ := P) hAm
  linarith

end Accept

end TerminalFieldCoulomb.Hierarchy
