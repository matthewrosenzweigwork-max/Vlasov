module

public import KineticRiesz.Impl.LaneG.FailEntLowerAsm
public import KineticRiesz.Impl.LaneG.FailEntPairDens
public import KineticRiesz.Impl.LaneG.FailEntRate
public import KineticRiesz.Impl.LaneG.FailEntVol

/-!
# th:failure (iv), node Fiv2 (part d4-8): the lower half of I4-J+ for pairs, CONDITIONAL on I1-pos

Source: sec:jointentropy, l.6434-6469 (pairs, `m = 2`, `d ≥ 2`, `0 < s < d`): the central law has
bounded density on `S = Π T₁` with `vol(T₁) = c N^{-d/s}` (l.6434-6447, I1-pos for the internal
phase), so `-log V - N log‖f°‖∞ ≤ H(Q°_N | (f°)^{⊗N})` gives
`H ≥ ((m-1)/m (d/s - 1) - ε) N log N` eventually.

* `map_univ_of_isProbabilityMeasure`: a push-forward of a probability law has total mass one
  (a non-AE-measurable push-forward is a Dirac mass);
* `internalGrp_le_core`: the body of `internalGrp_le` with the I1-pos density identity for the one
  `N` used as an input (so the caller keeps the compact support of `ρ₀`); UNCONDITIONAL;
* `klDiv_failLaw_ge_pair_of_I1pos`: CONDITIONAL on I1-pos (`hI1`, byte-identical to the staged
  `internalGrp_le_of_isFailData` premise, which is the SplitIfaces3 I1-pos body) and on the a.e.
  pair-orbit spec of `pairCentral` for every `N ≥ 1` (`hspec`, coordinator-approved explicit
  premise, same text as in `internalGrp_le_of_isFailData`). Distinct name; never a provider; not
  counted until sub-chain (i) closes.

Ingredients (all staged, lane F): `internalGrp_le` body, `exists_cpLaw_le`, `centralLaw_le`,
`eventually_allowed_ge`, `volume_pairCarrier`, `neg_log_le_klDiv_failLaw`,
`eventually_rate_le_neg_log` (`abs_logPartCount_sub_le`), `failF_pair_isProbDensity`.
-/

set_option autoImplicit false

public section
noncomputable section

namespace KineticRiesz.Impl.LaneG.FailEnt

open MeasureTheory Set Filter InformationTheory ProbabilityTheory KineticRiesz
  KineticRiesz.LaneG KineticRiesz.Impl.LaneG.Failure
open scoped ENNReal Nat

variable {d : ℕ}

theorem map_univ_of_isProbabilityMeasure {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) [IsProbabilityMeasure μ] (f : α → β) : μ.map f univ = 1 := by
  by_cases hf : AEMeasurable f μ
  · rw [Measure.map_apply_of_aemeasurable hf MeasurableSet.univ, preimage_univ, measure_univ]
  · rw [Measure.map_of_not_aemeasurable_of_ne_zero hf (IsProbabilityMeasure.ne_zero _),
      Measure.dirac_apply_of_mem (mem_univ _)]

/-- The body of `internalGrp_le`, with the I1-pos density identity for one `N` as input. -/
theorem internalGrp_le_core (δ : FailData d) {s lam : ℝ} (hd : 2 ≤ d) (hδ : IsFailData d s δ)
    {ρ₀ : Phase d → ℝ} {M : ℝ} (hMb : ∀ z, ρ₀ z ∈ Icc 0 M) {N : ℕ} (hN : 1 ≤ N)
    (hspec : ∀ᵐ q ∂(pairParamLaw δ.π δ.ϑ δ.g), ∃ k : PairParam d, IsPairParamDomain s k ∧
        k.1 = q.1 ∧ pairNMinus s k = q.2.1 ∧ pairNPlus s k = q.2.2.1 ∧ k.2.2.2.2 = q.2.2.2 ∧
        ∃ w, IsPairOrbit s lam N k w ∧ w 0 = pairCentral s lam N q)
    (hψ : (pairParamLaw δ.π δ.ϑ δ.g).map
        (fun q => (((N : ℝ) ^ (1 / s)) • (pairCentral s lam N q 0).1, (pairCentral s lam N q 0).2)) =
      (volume : Measure (Phase d)).withDensity fun z => ENNReal.ofReal (ρ₀ z))
    (cp : Measure (Pos d × Pos d)) [IsFiniteMeasure cp] {U : Set (Phase d)} (hU : MeasurableSet U)
    {c₁ : ℝ} (hc₁ : 0 ≤ c₁) (hcp : ∀ A, MeasurableSet A → cp A ≤ ENNReal.ofReal c₁ * volume (A ∩ U)) :
    ∀ A, MeasurableSet A →
      (cp.prod (internalLaw δ s lam N)).map (grpPhase (groupOrbitOf s (lam / N))) A ≤
        ENNReal.ofReal (c₁ * (M * ((N : ℝ) ^ (1 / s)) ^ d) / 2 ^ (2 * d)) *
          volume (A ∩ castCfg (grpSize_two hd) ⁻¹' (MeasurableEquiv.finTwoArrow ⁻¹'
            (pmInv ⁻¹' (U ×ˢ (smulFst ((N : ℝ) ^ (1 / s)) ⁻¹' tsupport ρ₀))))) := by
  have hm := grpSize_two hd
  set L : ℝ := (N : ℝ) ^ (1 / s) with hLdef
  have hL : 0 < L := Real.rpow_pos_of_pos (Nat.cast_pos.2 hN) _
  set P := pairParamLaw δ.π δ.ϑ δ.g with hPdef
  have : NeZero d := ⟨by omega⟩
  have : Nontrivial (Pos d) :=
    Module.nontrivial_of_finrank_pos (R := ℝ) (by rw [finrank_euclideanSpace_fin]; omega)
  have : NullSingletonClass (volume : Measure (Pos d)) := inferInstance
  have : NullSingletonClass (volume : Measure (Phase d)) := by
    rw [Measure.volume_eq_prod]; infer_instance
  -- AEMeasurability of the rescaled central phase (else its law would be a Dirac)
  have hψm : AEMeasurable (fun q => (L • (pairCentral s lam N q 0).1, (pairCentral s lam N q 0).2)) P := by
    by_contra hne
    by_cases hP : P = 0
    · exact hne (hP ▸ aemeasurable_zero_measure)
    · rw [Measure.map_of_not_aemeasurable_of_ne_zero hne hP] at hψ
      have h1 := congrArg (fun μ : Measure (Phase d) => μ {Classical.ofNonempty}) hψ
      rw [Measure.dirac_apply_of_mem (mem_singleton _),
        withDensity_absolutelyContinuous _ _ (measure_singleton _)] at h1
      exact one_ne_zero h1
  have hX0m : AEMeasurable (fun q => pairCentral s lam N q 0) P :=
    ((measurable_smulFst L⁻¹).comp_aemeasurable hψm).congr (ae_of_all _ fun q => by
      simp [smulFst, smul_smul, inv_mul_cancel₀ hL.ne'])
  have hanti : ∀ᵐ q ∂P, pairCentral s lam N q 1 = -pairCentral s lam N q 0 := by
    filter_upwards [hspec] with q hq
    obtain ⟨k, -, -, -, -, -, w, hw, hw0⟩ := hq
    obtain ⟨a1, a2⟩ := pair_antisymm hw 0
    rw [hw0] at a1 a2
    exact Prod.ext a1 a2
  have hpcm : AEMeasurable (pairCentral s lam N) P := by
    refine AEMeasurable.congr (f := fun q => ![pairCentral s lam N q 0, -pairCentral s lam N q 0])
      (AEMeasurable.of_eval fun i => ?_) ?_
    · fin_cases i
      · exact hX0m
      · exact hX0m.neg
    · filter_upwards [hanti] with q hq
      funext i
      fin_cases i <;> simp [hq]
  have hφm : AEMeasurable (fun q => castCfg hm.symm (pairCentral s lam N q)) P :=
    (measurable_castCfg _).comp_aemeasurable hpcm
  have hint : internalLaw δ s lam N = P.map fun q => castCfg hm.symm (pairCentral s lam N q) := by
    simp only [internalLaw, hd, dite_true, hPdef]
  have : IsProbabilityMeasure (internalLaw δ s lam N) := isProbabilityMeasure_internalLaw_pair hd hδ N
  have hW : ∀ᵐ X ∂(internalLaw δ s lam N),
      castCfg hm (groupOrbitOf s (lam / N) X 0) = castCfg hm X ∧
        castCfg hm X 1 = -castCfg hm X 0 := by
    simp only [groupOrbitOf_zero, true_and]
    rw [hint]
    refine (ae_map_iff hφm (measurableSet_eq_fun (f := fun X : Config d (grpSize d) => castCfg hm X 1)
      (g := fun X : Config d (grpSize d) => -castCfg hm X 0)
      ((measurable_pi_apply (1 : Fin 2)).comp (measurable_castCfg hm))
      ((measurable_pi_apply (0 : Fin 2)).comp (measurable_castCfg hm)).neg)).2 ?_
    filter_upwards [hanti] with q hq
    simpa [castCfg_castCfg] using hq
  have hθ : (internalLaw δ s lam N).map (fun X => (L • (castCfg hm X 0).1, (castCfg hm X 0).2)) =
      (volume : Measure (Phase d)).withDensity fun z => ENNReal.ofReal (ρ₀ z) := by
    have hgm : Measurable (fun X : Config d (grpSize d) => (L • (castCfg hm X 0).1, (castCfg hm X 0).2)) :=
      (measurable_smulFst L).comp ((measurable_pi_apply (0 : Fin 2)).comp (measurable_castCfg hm))
    rw [hint, AEMeasurable.map_map_of_aemeasurable hgm.aemeasurable hφm, ← hψ]
    congr 1
  exact pairGrp_le_cast hm hU (isClosed_tsupport _).measurableSet hc₁ ((hMb 0).1.trans (hMb 0).2) hL
    hcp hW (fun z => (hMb z).2) (fun z hz => image_eq_zero_of_notMem_tsupport hz) hθ

/-- Fiv2d4-8 (CONDITIONAL on I1-pos and the a.e. pair-orbit spec; never a provider): the lower half
of I4-J+ for pairs, for every restriction level `j`. -/
theorem klDiv_failLaw_ge_pair_of_I1pos (δ : FailData d) {s lam : ℝ} (hd : 2 ≤ d) (hs : 0 < s)
    (hsd : s < d) (hlam : 0 < lam) (hδ : IsFailData d s δ)
    (hI1 :
  2 ≤ d → 0 < s → s < d →
  ∀ (π ϑ : ℝ → ℝ) (g : Pos d → ℝ) (ε : ℝ) (Kp Ku : Set ℝ),
    Measurable π → Measurable ϑ → (∀ x, 0 ≤ π x) → (∀ x, 0 ≤ ϑ x) →
    (∫ x, π x = 1) → (∫ x, ϑ x = 1) → IsCompact Kp → Kp ⊆ Ioi 0 → IsCompact Ku →
    (∀ x, π x ≠ 0 → x ∈ Kp) → (∀ x, ϑ x ≠ 0 → x ∈ Ku) → (∃ M, ∀ x, π x ≤ M ∧ ϑ x ≤ M) →
    Measurable g → (∀ x, 0 ≤ g x) → (∃ M, ∀ x, g x ≤ M) →
    (∫ x, g x ∂((volume : Measure (Pos d)).toSphere)) = 1 → 0 < ε → 2 * ε < 1 →
    (∀ a b : Pos d, ‖a‖ = 1 → ‖b‖ = 1 → g a ≠ 0 → g b ≠ 0 → |inner ℝ a (srcS d b)| ≤ 2 * ε) →
    ∀ lam : ℝ, 0 < lam →
    ∃ ρ₀ : Phase d → ℝ, Measurable ρ₀ ∧ (∃ M, ∀ z, ρ₀ z ∈ Icc 0 M) ∧ HasCompactSupport ρ₀ ∧
      ∀ N : ℕ, 1 ≤ N → ∀ Ψ : ℝ × Pos d × Pos d × ℝ → Config d 2,
        (∀ᵐ q ∂(((volume : Measure ℝ).withDensity fun x => ENNReal.ofReal (π x)).prod
            (((((volume : Measure (Pos d)).toSphere).withDensity fun n => ENNReal.ofReal (g n)).map
                Subtype.val).prod
              ((((((volume : Measure (Pos d)).toSphere).withDensity fun n => ENNReal.ofReal (g n)).map
                  Subtype.val).map (srcS d)).prod
                ((volume : Measure ℝ).withDensity fun x => ENNReal.ofReal (ϑ x))))),
          ∃ k : PairParam d, IsPairParamDomain s k ∧ k.1 = q.1 ∧ pairNMinus s k = q.2.1 ∧
            pairNPlus s k = q.2.2.1 ∧ k.2.2.2.2 = q.2.2.2 ∧ ∃ w, IsPairOrbit s lam N k w ∧ w 0 = Ψ q) →
        (((volume : Measure ℝ).withDensity fun x => ENNReal.ofReal (π x)).prod
            (((((volume : Measure (Pos d)).toSphere).withDensity fun n => ENNReal.ofReal (g n)).map
                Subtype.val).prod
              ((((((volume : Measure (Pos d)).toSphere).withDensity fun n => ENNReal.ofReal (g n)).map
                  Subtype.val).map (srcS d)).prod
                ((volume : Measure ℝ).withDensity fun x => ENNReal.ofReal (ϑ x))))).map
          (fun q => (((N : ℝ) ^ (1 / s)) • (Ψ q 0).1, (Ψ q 0).2)) =
          (volume : Measure (Phase d)).withDensity fun z => ENNReal.ofReal (ρ₀ z))
    (hspec : ∀ N : ℕ, 1 ≤ N →
      (∀ᵐ q ∂(pairParamLaw δ.π δ.ϑ δ.g), ∃ k : PairParam d, IsPairParamDomain s k ∧ k.1 = q.1 ∧
        pairNMinus s k = q.2.1 ∧ pairNPlus s k = q.2.2.1 ∧ k.2.2.2.2 = q.2.2.2 ∧
        ∃ w, IsPairOrbit s lam N k w ∧ w 0 = pairCentral s lam N q)) :
    ∀ ε : ℝ, 0 < ε → ∀ j : ℕ, ∀ᶠ n : ℕ in atTop,
      ENNReal.ofReal ((((grpSize d : ℝ) - 1) / grpSize d * ((d : ℝ) / s - 1) - ε) *
          (((grpSize d * n : ℕ) : ℝ) * Real.log ((grpSize d * n : ℕ) : ℝ))) ≤
        klDiv (failLaw δ s j lam n) (prodLaw (failF δ s) (grpSize d * n)) := by
  intro ε hε j
  -- the I1-pos density `ρ₀` (compactly supported, bounded), premises from `IsFailData`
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
  obtain ⟨ρ₀, -, ⟨M₀, hMb⟩, hρcs, hρ⟩ := hI1 hd hs hsd δ.π δ.ϑ δ.g ε₀ (tsupport δ.π)
    (tsupport δ.ϑ) hπs.continuous.measurable hϑs.continuous.measurable hπ0 hϑ0 hπ1 hϑ1 hπc hπI hϑc
    (fun x hx => subset_tsupport _ hx) (fun x hx => subset_tsupport _ hx)
    ⟨max Cπ Cϑ, fun x => ⟨(le_abs_self _).trans ((hCπ x).trans (le_max_left _ _)),
      (le_abs_self _).trans ((hCϑ x).trans (le_max_right _ _))⟩⟩
    hgs.continuous.measurable hg0 ⟨Cg, fun x => (le_abs_self _).trans (hCg x)⟩ hg1 hε₀ hε₂
    (fun a b ha hb hga hgb => hcap a b ha hb (hgU a hga) (hgU b hgb)) lam hlam
  have hM₀ : 0 ≤ M₀ := (hMb 0).1.trans (hMb 0).2
  have hP : IsProbabilityMeasure (pairParamLaw δ.π δ.ϑ δ.g) :=
    isProbabilityMeasure_pairParamLaw hπ0 hπ1 hϑ0 hϑ1 hg0 hg1
  -- the volume of `tsupport ρ₀` is finite and positive
  set K := tsupport ρ₀ with hKdef
  have hKm : MeasurableSet K := (isClosed_tsupport _).measurableSet
  have hKf : volume K ≠ ∞ := hρcs.isCompact.measure_lt_top.ne
  have hK0 : volume K ≠ 0 := by
    intro h0
    have heq := hρ 1 le_rfl (pairCentral s lam 1) (hspec 1 le_rfl)
    have h1 := map_univ_of_isProbabilityMeasure (pairParamLaw δ.π δ.ϑ δ.g)
      (fun q => ((((1 : ℕ) : ℝ) ^ (1 / s)) • (pairCentral s lam 1 q 0).1, (pairCentral s lam 1 q 0).2))
    have hnull : volume (Function.support ρ₀) = 0 := measure_mono_null (subset_tsupport _) h0
    have hae : ∀ᵐ z ∂(volume : Measure (Phase d)), ENNReal.ofReal (ρ₀ z) = 0 := by
      rw [ae_iff]
      refine measure_mono_null (fun z hz => ?_) hnull
      by_contra h
      exact hz (by rw [Function.notMem_support.1 h, ENNReal.ofReal_zero])
    unfold pairParamLaw at h1
    rw [heq, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      lintegral_congr_ae hae] at h1
    simp at h1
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
  -- `f°`
  obtain ⟨hf, -, -⟩ := failF_pair_isProbDensity hd hδ
  obtain ⟨Mf, hMf⟩ := exists_failF_le hd hδ
  have hMf0 : 0 < Mf := by
    by_contra hM; push Not at hM
    have h0 : ∀ z, failF δ s z = 0 := fun z => le_antisymm ((hMf z).trans hM) (hf.1 z)
    have := hf.2.2; simp only [h0, integral_zero] at this; exact zero_ne_one this
  -- the rate
  have hm1 : 1 ≤ grpSize d := by rw [grpSize_two hd]; norm_num
  set a : ℝ := 2 ^ (2 * d) * (volume U).toReal * (volume K).toReal with ha
  have ha0 : 0 < a := by
    have := ENNReal.toReal_pos hU0 hUf
    have := ENNReal.toReal_pos hK0 hKf
    positivity
  have hrate := eventually_rate_le_neg_log (m := grpSize d) (d := d) (s := s) hm1 hMf0 ha0 hε
  filter_upwards [hrate, eventually_allowed_ge hs hsd hδ j, eventually_ge_atTop 1] with n hr hal hn1
  set N := grpSize d * n with hN
  have hN1 : 1 ≤ N := Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero (by omega) (by omega))
  have := isProbabilityMeasure_internalLaw_pair (lam := lam) hd hδ N
  have := isProbabilityMeasure_cpLaw hδ j
  have hpA := hal (internalLaw δ s lam N)
  have hp : (0 : ℝ) < (1 / 2) ^ (n + 1) := by positivity
  have hcl : IsProbabilityMeasure (centralLaw (cpLaw δ j) (internalLaw δ s lam N)
      (fun C P => IsAllowedCenters d s δ.D δ.ρC δ.ρP δ.C₀ δ.R₀ δ.r δ.ρ₄ δ.c₄ (grpSize d) n C P)
      (fun X => groupOrbitOf s (lam / (N : ℕ)) X)) :=
    isProbabilityMeasure_centralLaw _ _ _ _
      (ne_of_gt (lt_of_lt_of_le (ENNReal.ofReal_pos.2 hp) hpA))
  -- one group
  set L : ℝ := (N : ℝ) ^ (1 / s) with hLdef
  have hL : 0 < L := Real.rpow_pos_of_pos (Nat.cast_pos.2 hN1) _
  have hgrp := internalGrp_le_core δ hd hδ hMb hN1 (hspec N hN1)
    (hρ N hN1 (pairCentral s lam N) (hspec N hN1)) (cpLaw δ j) hU hKc0 hKc
  set T₁ : Set (Config d (grpSize d)) := castCfg (grpSize_two hd) ⁻¹' (MeasurableEquiv.finTwoArrow ⁻¹'
    (pmInv ⁻¹' (U ×ˢ (smulFst L ⁻¹' K)))) with hT₁def
  have hT₁ : MeasurableSet T₁ :=
    measurable_castCfg _ (MeasurableEquiv.finTwoArrow.measurable
      (measurable_pmInv (hU.prod (measurable_smulFst L hKm))))
  have hvol : volume T₁ = ENNReal.ofReal ((2 : ℝ) ^ (2 * d)) *
      (volume U * (ENNReal.ofReal (L ^ d)⁻¹ * volume K)) := volume_pairCarrier hd hU hKm hL
  have hT₁f : volume T₁ ≠ ∞ := by
    rw [hvol]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (ENNReal.mul_ne_top hUf (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hKf))
  have hW : AEMeasurable (grpPhase (fun X => groupOrbitOf s (lam / (N : ℕ)) X))
      ((cpLaw δ j).prod (internalLaw δ s lam N)) := by
    have : grpPhase (fun X => groupOrbitOf s (lam / (N : ℕ)) X) =
        fun (ω : (Pos d × Pos d) × Config d (grpSize d)) a => (ω.1.1 + (ω.2 a).1, ω.1.2 + (ω.2 a).2) := by
      funext ω a; simp [grpPhase, groupOrbitOf_zero]
    rw [this]
    exact (by fun_prop : Measurable _).aemeasurable
  have hK₁ : 0 ≤ Kc * (M₀ * L ^ d) / 2 ^ (2 * d) := by positivity
  have hcK := centralLaw_le (cpLaw δ j) (internalLaw δ s lam N)
    (fun C P => IsAllowedCenters d s δ.D δ.ρC δ.ρP δ.C₀ δ.R₀ δ.r δ.ρ₄ δ.c₄ (grpSize d) n C P)
    (fun X => groupOrbitOf s (lam / (N : ℕ)) X) hT₁ hK₁ hp hW hgrp hpA
  have hlow := neg_log_le_klDiv_failLaw δ (Or.inl ⟨hs, hsd⟩) hlam j n hf hMf hT₁ hT₁f hcK
  refine le_trans (ENNReal.ofReal_le_ofReal ?_) hlow
  -- `vol(T₁) = a N^{-d(m-1)/s}`
  have hm2 : (grpSize d : ℝ) = 2 := by rw [grpSize_two hd]; norm_num
  have hLd : (L ^ d)⁻¹ = ((N : ℕ) : ℝ) ^ (-((d : ℝ) * ((grpSize d : ℝ) - 1) / s)) := by
    rw [hm2, Real.rpow_neg (Nat.cast_nonneg _), hLdef, ← Real.rpow_natCast ((N : ℝ) ^ (1 / s)) d,
      ← Real.rpow_mul (Nat.cast_nonneg _)]
    congr 2
    ring
  have hvr : (volume T₁).toReal =
      a * ((N : ℕ) : ℝ) ^ (-((d : ℝ) * ((grpSize d : ℝ) - 1) / s)) := by
    rw [hvol, ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_ofReal (by positivity), hLd, ha]
    ring
  rw [hvr]
  exact hr

end KineticRiesz.Impl.LaneG.FailEnt
