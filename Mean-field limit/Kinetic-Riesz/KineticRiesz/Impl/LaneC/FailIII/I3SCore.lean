module

public import KineticRiesz.Impl.LaneC.FailIII.Fiii4Pos
public import KineticRiesz.Impl.LaneG.FailEntMixK
public import KineticRiesz.Impl.LaneG.FailEntZeroUpper
public import KineticRiesz.Impl.LaneG.FailEntTripleDens
public import KineticRiesz.Impl.LaneG.FailEntDeficitMap
public import KineticRiesz.Impl.LaneD.PairI1Log
public import KineticRiesz.Impl.LaneD.PairCentralSpec

/-!
# th:failure (iii), node Fiii6: I3-S, a bounded relative density of `Q°` w.r.t. `(f°)^{⊗N}`

Source l.6440-6463 (sec:jointentropy, consumer side of sec:many): the central law has a bounded
Lebesgue density for each `N` (pairs `s > 0`: I1-pos; pairs `s = 0`: I1-log, density `≤ e^{C N}`;
triples `d = 1`: the explicit density `χ`), volume preservation transfers it to either endpoint
(factor `2`), the label average keeps it, and on the endpoint configurations `f° ≥ b` (Fiii4-pos), so
`(f°)^{⊗N} ≥ b^N` Lebesgue there. Hence `Q° = (f°)^{⊗N}.withDensity g` with `0 ≤ g ≤ K / b^N`.

* `symmLaw_le_of_le` (the label average keeps a Lebesgue bound);
* `exists_relDens_of_ae` (generic: Lebesgue bound plus a.s. lower bound of `f` ⇒ bounded relative density);
* `failMix_le_zero` (pairs, `s = 0`; the bound inside F's `klDiv_failLaw_le_zero_of_I1log_Fiii4pos`,
  provenance F, with I1-log discharged by D's proved `i1log` and the spec by D's `pairCentral_spec_ae_all`);
* `failMix_le_triple` (`d = 1`; the bound inside F's `klDiv_failLaw_ge_triple`, provenance F);
* `failMix_le_all`, `i3s_core` (the I3-S conclusion under the I3-S v2 premises).

Author C (sub-chain (iii)), reviewer B.
-/

set_option autoImplicit false

public section
noncomputable section

namespace KineticRiesz.Impl.LaneC.FailIII

open MeasureTheory Set Filter Topology KineticRiesz KineticRiesz.LaneG
  KineticRiesz.Impl.LaneG.Failure KineticRiesz.Impl.LaneG.FailEnt
open scoped ENNReal Nat

variable {d : ℕ}

/-- The label average keeps a Lebesgue bound. -/
theorem symmLaw_le_of_le {N : ℕ} {μ : Measure (Config d N)} {K : ℝ}
    (hμ : ∀ A, MeasurableSet A → μ A ≤ ENNReal.ofReal K * volume A) :
    ∀ A, MeasurableSet A → symmLaw μ A ≤ ENNReal.ofReal K * volume A := by
  intro A hA
  rw [symmLaw_apply μ hA]
  calc ((Fintype.card (Equiv.Perm (Fin N)) : ℝ≥0∞)⁻¹) *
        ∑ σ : Equiv.Perm (Fin N), μ ((fun Z : Config d N => Z ∘ σ) ⁻¹' A)
      ≤ ((Fintype.card (Equiv.Perm (Fin N)) : ℝ≥0∞)⁻¹) *
        ∑ _σ : Equiv.Perm (Fin N), ENNReal.ofReal K * volume A := by
        gcongr with σ
        calc μ ((fun Z : Config d N => Z ∘ σ) ⁻¹' A)
            ≤ ENNReal.ofReal K * volume ((fun Z : Config d N => Z ∘ σ) ⁻¹' A) :=
              hμ _ (measurable_comp_perm σ hA)
          _ = ENNReal.ofReal K * volume A := by
              rw [(measurePreserving_comp_perm σ).measure_preimage hA.nullMeasurableSet]
    _ = ENNReal.ofReal K * volume A := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc,
          ENNReal.inv_mul_cancel (by simp [Fintype.card_ne_zero]) (ENNReal.natCast_ne_top _),
          one_mul]

/-- Generic: a law with a Lebesgue bound, almost surely carried by `{∀ i, b ≤ f (Z i)}`, has a bounded
density with respect to `f^{⊗N}`. -/
theorem exists_relDens_of_ae {f : Phase d → ℝ} (hf : IsProbDensity f) {N : ℕ}
    {μ : Measure (Config d N)} {K b : ℝ} (hb : 0 < b)
    (hμ : ∀ A, MeasurableSet A → μ A ≤ ENNReal.ofReal K * volume A)
    (hpos : ∀ᵐ Z ∂μ, ∀ i, b ≤ f (Z i)) :
    ∃ g : Config d N → ℝ, Measurable g ∧ (∃ C : ℝ, ∀ Z, g Z ∈ Icc 0 C) ∧
      μ = (prodLaw f N).withDensity fun Z => ENNReal.ofReal (g Z) := by
  have := KineticRiesz.LaneE.prodLaw_isProbabilityMeasure hf N
  set S : Set (Config d N) := {Z | ∀ i, b ≤ f (Z i)} with hS
  set U := toMeasurable μ Sᶜ with hUdef
  have hUm : MeasurableSet U := measurableSet_toMeasurable _ _
  have hU0 : μ U = 0 := by rw [hUdef, measure_toMeasurable]; exact ae_iff.1 hpos
  have hSU : Sᶜ ⊆ U := subset_toMeasurable _ _
  set K' : ℝ := max K 0 with hK'
  have hK'0 : 0 ≤ K' := le_max_right _ _
  have hμT : μ Uᶜᶜ = 0 := by rw [compl_compl]; exact hU0
  have hμ' : ∀ A, MeasurableSet A → μ A ≤ ENNReal.ofReal K' * volume (A ∩ Uᶜ) := fun A hA => by
    calc μ A = μ (A ∩ Uᶜ) := (measure_inter_conull hμT).symm
      _ ≤ ENNReal.ofReal K * volume (A ∩ Uᶜ) := hμ _ (hA.inter hUm.compl)
      _ ≤ ENNReal.ofReal K' * volume (A ∩ Uᶜ) := by
          gcongr; exact le_max_left _ _
  have hTb : ∀ Z ∈ Uᶜ, ∀ i, b ≤ f (Z i) := fun Z hZ => by
    by_contra hn
    exact hZ (hSU hn)
  obtain ⟨h, hm, h0, hle, -, heq⟩ := exists_relDens_of_le (ν := prodLaw f N) hUm.compl hK'0
    (pow_pos hb N) hμ' hμT (le_prodLaw_of_le hf hb.le hUm.compl hTb)
  exact ⟨h, hm, ⟨K' / b ^ N, fun Z => ⟨h0 Z, hle Z⟩⟩, heq⟩

/-- `failMix` at `s = 0` (pairs) has a Lebesgue bound, eventually in `n`. The construction is the one
inside F's `klDiv_failLaw_le_zero_of_I1log_Fiii4pos` (provenance F), with I1-log from D's `i1log`. -/
theorem failMix_le_zero (δ : FailData d) {lam : ℝ} (hd : 2 ≤ d) (hlam : 0 < lam)
    (hδ : IsFailData d 0 δ) (j : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∃ K : ℝ, ∀ A, MeasurableSet A →
      failMix δ 0 j lam n A ≤ ENNReal.ofReal K * volume A := by
  have hm := grpSize_two hd
  have hspec := KineticRiesz.Impl.LaneD.PairCentralSpec.pairCentral_spec_ae_all δ hd le_rfl hlam hδ
  have hδ' := hδ
  obtain ⟨-, -, -, -, -, -, -, -, -, -, hpair, -⟩ := hδ'
  obtain ⟨hπs, hπ0, hπ1, hπc, hπI, hϑs, hϑ0, hϑ1, hϑc, ε₀, hcapd⟩ := hpair hd
  obtain ⟨-, hε₀, hε₂, hgs, hg0, hgU, hg1, -, hcap⟩ := hcapd
  set e := EuclideanSpace.single (⟨d - 1, by omega⟩ : Fin d) (1 : ℝ)
  have hgc : HasCompactSupport δ.g :=
    HasCompactSupport.intro (isCompact_closedBall e ε₀) fun x hx => by
      by_contra hne
      exact hx (Metric.ball_subset_closedBall (hgU x hne))
  obtain ⟨Cπ, hCπ⟩ := hπs.continuous.bounded_above_of_compact_support hπc
  obtain ⟨Cϑ, hCϑ⟩ := hϑs.continuous.bounded_above_of_compact_support hϑc
  obtain ⟨Cg, hCg⟩ := hgs.continuous.bounded_above_of_compact_support hgc
  obtain ⟨c₁, C₁, _hc₁, hC₁, hev⟩ := KineticRiesz.Impl.LaneD.PairI1Log.i1log d hd δ.π δ.ϑ δ.g ε₀
    (tsupport δ.π)
    (tsupport δ.ϑ) hπs.continuous.measurable hϑs.continuous.measurable hπ0 hϑ0 hπ1 hϑ1 hπc hπI hϑc
    (fun x hx => subset_tsupport _ hx) (fun x hx => subset_tsupport _ hx)
    ⟨max Cπ Cϑ, fun x => ⟨(le_abs_self _).trans ((hCπ x).trans (le_max_left _ _)),
      (le_abs_self _).trans ((hCϑ x).trans (le_max_right _ _))⟩⟩
    hgs.continuous.measurable hg0 ⟨Cg, fun x => (le_abs_self _).trans (hCg x)⟩ hg1 hε₀ hε₂
    (fun a b ha hb hga hgb => hcap a b ha hb (hgU a hga) (hgU b hgb)) lam hlam
  obtain ⟨Kc, hKc0, hKc⟩ := exists_cpLaw_le hδ j
  set U : Set (Phase d) := Metric.closedBall (0 : Pos d) ((1 - 1 / ((j : ℝ) + 2)) * δ.ρC) ×ˢ
    Metric.closedBall (0 : Pos d) ((1 - 1 / ((j : ℝ) + 2)) * δ.ρP) with hUdef
  have hU : MeasurableSet U :=
    Metric.isClosed_closedBall.measurableSet.prod Metric.isClosed_closedBall.measurableSet
  have hKc1 : ∀ A, MeasurableSet A → cpLaw δ j A ≤ ENNReal.ofReal (Kc + 1) * volume (A ∩ U) :=
    fun A hA => (hKc A hA).trans (by gcongr; linarith)
  have := KineticRiesz.Impl.LaneG.FailEnt.isProbabilityMeasure_cpLaw hδ j
  have hNt : Tendsto (fun n : ℕ => grpSize d * n) atTop atTop :=
    tendsto_id.const_mul_atTop' (by rw [hm]; norm_num)
  have hpt := (allowed_zero_tendsto hd hδ j).eventually_const_lt
    (show ENNReal.ofReal (1 / 2) < 1 by rw [ENNReal.ofReal_lt_one]; norm_num)
  filter_upwards [hNt.eventually hev, hpt, eventually_ge_atTop 1] with n hρn hpn hn1
  set N := grpSize d * n with hNdef
  have hN1 : 1 ≤ N := Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero (by rw [hm]; norm_num) (by omega))
  obtain ⟨ρ, hρm, hψ, hρle, -⟩ := hρn (pairCentral 0 lam N) (hspec N hN1)
  set P := pairParamLaw δ.π δ.ϑ δ.g with hPdef
  have : NeZero d := ⟨by omega⟩
  have : Nontrivial (Pos d) :=
    Module.nontrivial_of_finrank_pos (R := ℝ) (by rw [finrank_euclideanSpace_fin]; omega)
  have : NullSingletonClass (volume : Measure (Pos d)) := inferInstance
  have : NullSingletonClass (volume : Measure (Phase d)) := by
    rw [Measure.volume_eq_prod]; infer_instance
  have hψ' : P.map (fun q => pairCentral 0 lam N q 0) = (volume : Measure (Phase d)).withDensity ρ :=
    hψ
  have hX0m : AEMeasurable (fun q => pairCentral 0 lam N q 0) P := by
    by_contra hne
    by_cases hP : P = 0
    · exact hne (hP ▸ aemeasurable_zero_measure)
    · rw [Measure.map_of_not_aemeasurable_of_ne_zero hne hP] at hψ'
      have h1 := congrArg (fun μ : Measure (Phase d) => μ {Classical.ofNonempty}) hψ'
      rw [Measure.dirac_apply_of_mem (mem_singleton _),
        withDensity_absolutelyContinuous _ _ (measure_singleton _)] at h1
      exact one_ne_zero h1
  have hanti : ∀ᵐ q ∂P, pairCentral 0 lam N q 1 = -pairCentral 0 lam N q 0 := by
    filter_upwards [hspec N hN1] with q hq
    obtain ⟨k, -, -, -, -, -, w, hw, hw0⟩ := hq
    obtain ⟨a1, a2⟩ := pair_antisymm hw 0
    rw [hw0] at a1 a2
    exact Prod.ext a1 a2
  have hpcm : AEMeasurable (pairCentral 0 lam N) P := by
    refine AEMeasurable.congr (f := fun q => ![pairCentral 0 lam N q 0, -pairCentral 0 lam N q 0])
      (AEMeasurable.of_eval fun i => ?_) ?_
    · fin_cases i
      · exact hX0m
      · exact hX0m.neg
    · filter_upwards [hanti] with q hq
      funext i
      fin_cases i <;> simp [hq]
  have hφm : AEMeasurable (fun q => castCfg hm.symm (pairCentral 0 lam N q)) P :=
    (measurable_castCfg _).comp_aemeasurable hpcm
  have hint' : internalLaw δ 0 lam N = P.map fun q => castCfg hm.symm (pairCentral 0 lam N q) := by
    simp only [internalLaw, hd, dite_true, hPdef]
  have := isProbabilityMeasure_internalLaw_pair (lam := lam) hd hδ N
  have hW : ∀ᵐ X ∂(internalLaw δ 0 lam N),
      castCfg hm (groupOrbitOf 0 (lam / N) X 0) = castCfg hm X ∧
        castCfg hm X 1 = -castCfg hm X 0 := by
    simp only [groupOrbitOf_zero, true_and]
    rw [hint']
    refine (ae_map_iff hφm (measurableSet_eq_fun (f := fun X : Config d (grpSize d) => castCfg hm X 1)
      (g := fun X : Config d (grpSize d) => -castCfg hm X 0)
      ((measurable_pi_apply (1 : Fin 2)).comp (measurable_castCfg hm))
      ((measurable_pi_apply (0 : Fin 2)).comp (measurable_castCfg hm)).neg)).2 ?_
    filter_upwards [hanti] with q hq
    simpa [castCfg_castCfg] using hq
  have hρfin : ∀ z, ρ z ≠ ⊤ := fun z => ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hρle z)
  have hθ : (internalLaw δ 0 lam N).map (fun X => ((1 : ℝ) • (castCfg hm X 0).1, (castCfg hm X 0).2)) =
      (volume : Measure (Phase d)).withDensity fun z => ENNReal.ofReal ((ρ z).toReal) := by
    have hgm : Measurable (fun X : Config d (grpSize d) =>
        ((1 : ℝ) • (castCfg hm X 0).1, (castCfg hm X 0).2)) :=
      (measurable_smulFst 1).comp ((measurable_pi_apply (0 : Fin 2)).comp (measurable_castCfg hm))
    have hρeq : (fun z => ENNReal.ofReal ((ρ z).toReal)) = ρ :=
      funext fun z => ENNReal.ofReal_toReal (hρfin z)
    rw [hρeq, hint', AEMeasurable.map_map_of_aemeasurable hgm.aemeasurable hφm, ← hψ']
    congr 1
    funext q
    simp [castCfg_castCfg]
  set M : ℝ := Real.exp (C₁ * N) with hMdef
  have hρM : ∀ z, (ρ z).toReal ≤ M := fun z =>
    ENNReal.toReal_le_of_le_ofReal (Real.exp_pos _).le (hρle z)
  have hgrp := pairGrp_le_cast hm (W := fun X => groupOrbitOf 0 (lam / (N : ℕ)) X) hU
    MeasurableSet.univ (by linarith : (0 : ℝ) ≤ Kc + 1) (Real.exp_pos _).le one_pos hKc1 hW hρM
    (fun z hz => absurd (mem_univ z) hz) hθ
  set K₁ : ℝ := (Kc + 1) * (M * 1 ^ d) / 2 ^ (2 * d) with hK₁def
  have hK₁ : 0 < K₁ := by
    have : 0 < Kc + 1 := by linarith
    positivity
  have hWm : AEMeasurable (grpPhase (fun X => groupOrbitOf 0 (lam / (N : ℕ)) X))
      ((cpLaw δ j).prod (internalLaw δ 0 lam N)) := by
    have : grpPhase (fun X => groupOrbitOf 0 (lam / (N : ℕ)) X) =
        fun (ω : (Pos d × Pos d) × Config d (grpSize d)) a =>
          (ω.1.1 + (ω.2 a).1, ω.1.2 + (ω.2 a).2) := by
      funext ω a; simp [grpPhase, groupOrbitOf_zero]
    rw [this]
    exact (by fun_prop : Measurable _).aemeasurable
  have hPeq := allowed_zero_prod_eq δ j n (internalLaw δ 0 lam N)
  have hpA : ENNReal.ofReal (1 / 2) ≤
      Measure.pi (fun _ : Fin n => (cpLaw δ j).prod (internalLaw δ 0 lam N))
      {ω | IsAllowedCenters d 0 δ.D δ.ρC δ.ρP δ.C₀ δ.R₀ δ.r δ.ρ₄ δ.c₄ (grpSize d) n
        (fun i => (ω i).1.1) (fun i => (ω i).1.2)} := by rw [hPeq]; exact hpn.le
  have hpos : Measure.pi (fun _ : Fin n => (cpLaw δ j).prod (internalLaw δ 0 lam N))
      {ω | IsAllowedCenters d 0 δ.D δ.ρC δ.ρP δ.C₀ δ.R₀ δ.r δ.ρ₄ δ.c₄ (grpSize d) n
        (fun i => (ω i).1.1) (fun i => (ω i).1.2)} ≠ 0 :=
    ne_of_gt (lt_of_lt_of_le (ENNReal.ofReal_pos.2 (by norm_num)) hpA)
  have := isProbabilityMeasure_centralLaw (cpLaw δ j) (internalLaw δ 0 lam N)
    (fun C P => IsAllowedCenters d 0 δ.D δ.ρC δ.ρP δ.C₀ δ.R₀ δ.r δ.ρ₄ δ.c₄ (grpSize d) n C P)
    (fun X => groupOrbitOf 0 (lam / (N : ℕ)) X) hpos
  set T₁ : Set (Config d (grpSize d)) := castCfg hm ⁻¹' (MeasurableEquiv.finTwoArrow ⁻¹'
    (pmInv ⁻¹' (U ×ˢ (smulFst (1 : ℝ) ⁻¹' (univ : Set (Phase d)))))) with hT₁def
  have hT₁ : MeasurableSet T₁ :=
    measurable_castCfg _ (MeasurableEquiv.finTwoArrow.measurable
      (measurable_pmInv (hU.prod (measurable_smulFst 1 MeasurableSet.univ))))
  have hcK := centralLaw_le (cpLaw δ j) (internalLaw δ 0 lam N)
    (fun C P => IsAllowedCenters d 0 δ.D δ.ρC δ.ρP δ.C₀ δ.R₀ δ.r δ.ρ₄ δ.c₄ (grpSize d) n C P)
    (fun X => groupOrbitOf 0 (lam / (N : ℕ)) X) hT₁ hK₁.le (by norm_num : (0 : ℝ) < 1 / 2) hWm
    hgrp hpA
  obtain ⟨-, hmix⟩ := failMix_le_of_central δ (Or.inr ⟨rfl, hd⟩) hlam j n
    (fun A hA => (hcK A hA).trans (by gcongr; exact inter_subset_left))
  exact ⟨_, fun A hA => (hmix A hA).trans_eq (by rw [inter_univ])⟩

/-- `failMix` for triples (`d = 1`, `0 < s < 1`) has a Lebesgue bound, eventually in `n`. The construction
is the one inside F's `klDiv_failLaw_ge_triple` (provenance F). -/
theorem failMix_le_triple (δ : FailData d) {s lam : ℝ} (hd : ¬ 2 ≤ d) (hs : 0 < s) (hsd : s < d)
    (hlam : 0 < lam) (hδ : IsFailData d s δ) (j : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∃ K : ℝ, ∀ A, MeasurableSet A →
      failMix δ s j lam n A ≤ ENNReal.ofReal K * volume A := by
  have hd1 := eq_one_of_triple hd hs hsd
  obtain ⟨hχc, hχ0, -, hχcs⟩ := chi_facts hd1 hδ
  obtain ⟨Cχ, hCχ⟩ := hχc.bounded_above_of_compact_support hχcs
  have hχM : ∀ Y, δ.χ Y ≤ Cχ := fun Y => (le_abs_self _).trans (hCχ Y)
  have hCχ0 : 0 ≤ Cχ := (hχ0 0).trans (hχM 0)
  have hKm : MeasurableSet (tsupport δ.χ) := (isClosed_tsupport _).measurableSet
  obtain ⟨Kc, hKc0, hKc⟩ := exists_cpLaw_le hδ j
  set U : Set (Phase d) := Metric.closedBall (0 : Pos d) ((1 - 1 / ((j : ℝ) + 2)) * δ.ρC) ×ˢ
    Metric.closedBall (0 : Pos d) ((1 - 1 / ((j : ℝ) + 2)) * δ.ρP) with hUdef
  have hU : MeasurableSet U :=
    Metric.isClosed_closedBall.measurableSet.prod Metric.isClosed_closedBall.measurableSet
  filter_upwards [eventually_allowed_ge hs hsd hδ j, eventually_ge_atTop 1] with n hal hn1
  set N := grpSize d * n with hN
  have hN1 : 1 ≤ N :=
    Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero (by rw [grpSize_three hd]; norm_num) (by omega))
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.2 hN1
  have : IsProbabilityMeasure (internalLaw δ s lam N) :=
    KineticRiesz.Impl.LaneG.Failure.isProbabilityMeasure_internalLaw (Or.inl ⟨hs, hsd⟩) hδ lam N
  have := KineticRiesz.Impl.LaneG.FailEnt.isProbabilityMeasure_cpLaw hδ j
  have hpA := hal (internalLaw δ s lam N)
  have hp : (0 : ℝ) < (1 / 2) ^ (n + 1) := by positivity
  have hcl : IsProbabilityMeasure (centralLaw (cpLaw δ j) (internalLaw δ s lam N)
      (fun C P => IsAllowedCenters d s δ.D δ.ρC δ.ρP δ.C₀ δ.R₀ δ.r δ.ρ₄ δ.c₄ (grpSize d) n C P)
      (fun X => groupOrbitOf s (lam / (N : ℕ)) X)) :=
    isProbabilityMeasure_centralLaw _ _ _ _
      (ne_of_gt (lt_of_lt_of_le (ENNReal.ofReal_pos.2 hp) hpA))
  set c : ℝ := (lam / N) ^ (1 / s) with hcdef
  have hc : 0 < c := Real.rpow_pos_of_pos (div_pos hlam hNpos) _
  have hgrp := tripleGrp_le δ (s := s) hd hlam hN1 hCχ0 hχM (cpLaw δ j) hU hKc0 hKc
  set T₁ : Set (Config d (grpSize d)) := castCfg (grpSize_three hd) ⁻¹' (cfg3Equiv ⁻¹'
    (triInv ⁻¹' (U ×ˢ chiCarrier c (tsupport δ.χ)))) with hT₁def
  have hT₁ : MeasurableSet T₁ :=
    measurable_castCfg _ (cfg3Equiv.measurable
      (measurable_triInv (hU.prod (measurable_chiInv c hKm))))
  have hW : AEMeasurable (grpPhase (fun X => groupOrbitOf s (lam / (N : ℕ)) X))
      ((cpLaw δ j).prod (internalLaw δ s lam N)) := by
    have : grpPhase (fun X => groupOrbitOf s (lam / (N : ℕ)) X) =
        fun (ω : (Pos d × Pos d) × Config d (grpSize d)) a =>
          (ω.1.1 + (ω.2 a).1, ω.1.2 + (ω.2 a).2) := by
      funext ω a; simp [grpPhase, groupOrbitOf_zero]
    rw [this]
    exact (by fun_prop : Measurable _).aemeasurable
  have hK₁ : 0 ≤ Kc * (Cχ * ((c ^ d)⁻¹ * (c ^ d)⁻¹)) / 3 ^ (2 * d) := by positivity
  have hcK := centralLaw_le (cpLaw δ j) (internalLaw δ s lam N)
    (fun C P => IsAllowedCenters d s δ.D δ.ρC δ.ρP δ.C₀ δ.R₀ δ.r δ.ρ₄ δ.c₄ (grpSize d) n C P)
    (fun X => groupOrbitOf s (lam / (N : ℕ)) X) hT₁ hK₁ hp hW hgrp hpA
  obtain ⟨-, hmix⟩ := failMix_le_of_central δ (Or.inl ⟨hs, hsd⟩) hlam j n
    (fun A hA => (hcK A hA).trans (by gcongr; exact inter_subset_left))
  exact ⟨_, fun A hA => (hmix A hA).trans_eq (by rw [inter_univ])⟩

/-- `failMix` has a Lebesgue bound, eventually in `n`, in the full range. -/
theorem failMix_le_all (δ : FailData d) {s lam : ℝ} (hs : (0 < s ∧ s < d) ∨ (s = 0 ∧ 2 ≤ d))
    (hlam : 0 < lam) (hδ : IsFailData d s δ) (j : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∃ K : ℝ, ∀ A, MeasurableSet A →
      failMix δ s j lam n A ≤ ENNReal.ofReal K * volume A := by
  rcases hs with ⟨hs0, hsd⟩ | ⟨rfl, hd⟩
  · by_cases hd : 2 ≤ d
    · obtain ⟨c₁, M, -, -, hev⟩ := exists_failMix_le_pair δ hd hs0 hsd hlam hδ j
      filter_upwards [hev] with n hn
      exact ⟨_, fun A hA => (hn.2 A hA).trans_eq (by rw [inter_univ])⟩
    · exact failMix_le_triple δ hd hs0 hsd hlam hδ j
  · exact failMix_le_zero δ hd hlam hδ j

/-- Fiii6 core: the I3-S conclusion (bounded relative density of `Q°` w.r.t. `(f°)^{⊗N}`, eventually
in `n`, for every level `j` and coupling `lam > 0`) under the I3-S v2 premises. -/
theorem i3s_core (d : ℕ) (s : ℝ) (δ : FailData d) (hs : (0 < s ∧ s < d) ∨ (s = 0 ∧ 2 ≤ d))
    (hδ : IsFailData d s δ) (hReg : d = 1 → IsFailData1Reg d s δ)
    (hDisp : d = 1 → ∃ c : ℝ, 0 < c ∧ ∀ Y ∈ tsupport δ.χ, ∀ u : ℝ → Config d 3, IsGroupOrbit s 1 u →
      u 0 = meanZeroLift Y → ∀ τ : ℝ, ∀ a b : Fin 3, a ≠ b →
        c * (1 + |τ|) ≤ ‖(u τ a).1 - (u τ b).1‖) :
    ∀ j : ℕ, ∀ lam : ℝ, 0 < lam → ∀ᶠ n : ℕ in atTop,
      ∃ g : Config d (grpSize d * n) → ℝ, Measurable g ∧ (∃ C : ℝ, ∀ Z, g Z ∈ Icc 0 C) ∧
        failLaw δ s j lam n =
          (prodLaw (failF δ s) (grpSize d * n)).withDensity fun Z => ENNReal.ofReal (g Z) := by
  intro j lam hlam
  have hf : IsProbDensity (failF δ s) := by
    by_cases hd : 2 ≤ d
    · exact (failF_pair_isProbDensity hd hδ).1
    · have hd1 : d = 1 := by
        rcases hs with ⟨h0, h1⟩ | ⟨-, h2⟩
        · have : (0 : ℝ) < d := lt_trans h0 h1
          have : 0 < d := by exact_mod_cast this
          omega
        · omega
      exact failF_triple_isProbDensity_of_reg hd1 hδ (hReg hd1)
  obtain ⟨b, hb, hevb⟩ := fiii4_pos d s δ hs hδ hReg hDisp j lam hlam
  filter_upwards [hevb, failMix_le_all δ hs hlam hδ j] with n hn hK
  obtain ⟨K, hK⟩ := hK
  refine exists_relDens_of_ae hf hb (K := K) (fun A hA => ?_) hn
  rw [failLaw_eq_symmLaw_failMix]
  exact symmLaw_le_of_le hK A hA

end KineticRiesz.Impl.LaneC.FailIII
