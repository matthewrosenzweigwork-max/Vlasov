module

public import KineticRiesz.Impl.LaneG.FailEntZeroLower

/-!
# th:failure (iv), node Fiv3 (part 7): the upper half of I4-J0 and the I4-J0 v2 obligation, CONDITIONAL (lane F)

Source sec:jointentropy l.6447-6469 at `s = 0` (pairs, `N = 2n`): the central law has Lebesgue
density at most `P(allowed)⁻¹ (K_c e^{C₁N} / 2^{2d})ⁿ` (I1-log density `≤ e^{C₁N}`), the endpoint
mixture at most twice that, and with the Fiii4-pos lower bound `b_j` of `f°` on the endpoint
configurations `H(Q° | (f°)^{⊗N}) ≤ log K - N log b_j ≤ (C₁ + 1) N²` eventually.

* `failMix_le_of_central` (UNCONDITIONAL): a Lebesgue bound `K` of the central law gives `2K` for
  the endpoint mixture, which is then a probability law;
* `klDiv_failLaw_le_zero_of_I1log_Fiii4pos` (CONDITIONAL on I1-log, the `s = 0` spec and Fiii4-pos at
  `s := 0`; `C = C₁ + 1` before `∀ j`);
* `failure_I4J0_of_I1log_Fiii4pos` (CONDITIONAL; conclusion = the I4-J0 v2 Block 3 obligation text
  of Workers/G/shared/I4J0_v2.lean.txt (73c74de9), verbatim).

Never providers; not counted until sub-chains (i) and (iii) close.
-/

set_option autoImplicit false

public section
noncomputable section

namespace KineticRiesz.Impl.LaneG.FailEnt

open MeasureTheory Set Filter InformationTheory ProbabilityTheory KineticRiesz
  KineticRiesz.LaneG KineticRiesz.Impl.LaneG.Failure
open scoped ENNReal Nat Finset

variable {d : ℕ}

/-- A Lebesgue bound `K` of the central law gives the bound `2K` for the endpoint mixture. -/
theorem failMix_le_of_central (δ : FailData d) {s lam : ℝ}
    (hs : (0 < s ∧ s < d) ∨ (s = 0 ∧ 2 ≤ d)) (hlam : 0 < lam) (j n : ℕ)
    [IsProbabilityMeasure (centralLaw (cpLaw δ j) (internalLaw δ s lam (grpSize d * n))
      (fun C P => IsAllowedCenters d s δ.D δ.ρC δ.ρP δ.C₀ δ.R₀ δ.r δ.ρ₄ δ.c₄ (grpSize d) n C P)
      (fun X => groupOrbitOf s (lam / (grpSize d * n : ℕ)) X))] {K : ℝ}
    (hK : ∀ A, MeasurableSet A →
      centralLaw (cpLaw δ j) (internalLaw δ s lam (grpSize d * n))
        (fun C P => IsAllowedCenters d s δ.D δ.ρC δ.ρP δ.C₀ δ.R₀ δ.r δ.ρ₄ δ.c₄ (grpSize d) n C P)
        (fun X => groupOrbitOf s (lam / (grpSize d * n : ℕ)) X) A ≤ ENNReal.ofReal K * volume A) :
    IsProbabilityMeasure (failMix δ s j lam n) ∧
      ∀ A, MeasurableSet A → failMix δ s j lam n A ≤ ENNReal.ofReal (2 * K) * volume (A ∩ univ) := by
  set N := grpSize d * n with hN
  set h := stepH δ.H N with hhdef
  have hh : 0 ≤ h := Real.rpow_nonneg (Nat.cast_nonneg _) _
  set μc := centralLaw (cpLaw δ j) (internalLaw δ s lam N)
    (fun C P => IsAllowedCenters d s δ.D δ.ρC δ.ρP δ.C₀ δ.R₀ δ.r δ.ρ₄ δ.c₄ (grpSize d) n C P)
    (fun X => groupOrbitOf s (lam / (N : ℕ)) X) with hμc
  have htm : -h ∈ Icc (-h) h := left_mem_Icc.2 (by linarith)
  have htp : h ∈ Icc (-h) h := right_mem_Icc.2 (by linarith)
  have hK' : ∀ A, MeasurableSet A → μc A ≤ ENNReal.ofReal K * volume (A ∩ univ) := fun A hA => by
    rw [inter_univ]; exact hK A hA
  have hμS : μc (univ : Set (Config d N))ᶜ = 0 := by simp
  obtain ⟨-, -, hTmc, hTmb⟩ := map_exactFlowAt_le_endSet hs hlam hh htm MeasurableSet.univ hK' hμS
  obtain ⟨hTp', -, hTpc', hTpb'⟩ := map_exactFlowAt_le_endSet hs hlam hh htp MeasurableSet.univ hK' hμS
  obtain ⟨-, -, hTpc, hTpb⟩ := map_phaseMap_le (srcS d) hTp' hTpb' hTpc'
  have hfm := failMix_eq_map δ hs hlam j n
  have hmix := mixLaw_le_of_le hTmb hTpb hTmc hTpc
  rw [← hfm] at hmix
  have hEm := measurable_exactFlowAt (N := N) hs hlam hh htm
  have hEp := measurable_exactFlowAt (N := N) hs hlam hh htp
  refine ⟨?_, fun A hA => (hmix.2 A hA).trans (by gcongr; exact subset_univ _)⟩
  rw [hfm]
  have : IsProbabilityMeasure (μc.map (exactFlowAt (odeField s lam) (-h) h (-h))) :=
    (Measure.isProbabilityMeasure_map_iff hEm.aemeasurable).2 inferInstance
  have : IsProbabilityMeasure ((μc.map (exactFlowAt (odeField s lam) (-h) h h)).map
      (phaseMap (srcS d))) := by
    have : IsProbabilityMeasure (μc.map (exactFlowAt (odeField s lam) (-h) h h)) :=
      (Measure.isProbabilityMeasure_map_iff hEp.aemeasurable).2 inferInstance
    exact (Measure.isProbabilityMeasure_map_iff (measurable_phaseMap' _).aemeasurable).2 inferInstance
  constructor
  rw [mixLaw, Measure.smul_apply, Measure.add_apply, measure_univ, measure_univ, smul_eq_mul,
    one_add_one_eq_two]
  exact ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top

/-- Fiv3 upper half (CONDITIONAL on I1-log, the `s = 0` a.e. pair-orbit spec and Fiii4-pos at
`s := 0`; never a provider, not counted): `H(Q°_N | (f°)^{⊗N}) ≤ C N²`, `C = C₁ + 1` fixed by I1-log
before `j`. -/
theorem klDiv_failLaw_le_zero_of_I1log_Fiii4pos (δ : FailData d) {lam : ℝ} (hd : 2 ≤ d)
    (hlam : 0 < lam) (hδ : IsFailData d 0 δ)
    (hI1 :
  2 ≤ d →
  ∀ (π ϑ : ℝ → ℝ) (g : Pos d → ℝ) (ε : ℝ) (Kp Ku : Set ℝ),
    Measurable π → Measurable ϑ → (∀ x, 0 ≤ π x) → (∀ x, 0 ≤ ϑ x) →
    (∫ x, π x = 1) → (∫ x, ϑ x = 1) → IsCompact Kp → Kp ⊆ Ioi 0 → IsCompact Ku →
    (∀ x, π x ≠ 0 → x ∈ Kp) → (∀ x, ϑ x ≠ 0 → x ∈ Ku) → (∃ M, ∀ x, π x ≤ M ∧ ϑ x ≤ M) →
    Measurable g → (∀ x, 0 ≤ g x) → (∃ M, ∀ x, g x ≤ M) →
    (∫ x, g x ∂((volume : Measure (Pos d)).toSphere)) = 1 → 0 < ε → 2 * ε < 1 →
    (∀ a b : Pos d, ‖a‖ = 1 → ‖b‖ = 1 → g a ≠ 0 → g b ≠ 0 → |inner ℝ a (srcS d b)| ≤ 2 * ε) →
    ∀ lam : ℝ, 0 < lam →
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ᶠ N : ℕ in atTop, ∀ Ψ : ℝ × Pos d × Pos d × ℝ → Config d 2,
        (∀ᵐ q ∂(((volume : Measure ℝ).withDensity fun x => ENNReal.ofReal (π x)).prod
            (((((volume : Measure (Pos d)).toSphere).withDensity fun n => ENNReal.ofReal (g n)).map
                Subtype.val).prod
              ((((((volume : Measure (Pos d)).toSphere).withDensity fun n => ENNReal.ofReal (g n)).map
                  Subtype.val).map (srcS d)).prod
                ((volume : Measure ℝ).withDensity fun x => ENNReal.ofReal (ϑ x))))),
          ∃ k : PairParam d, IsPairParamDomain 0 k ∧ k.1 = q.1 ∧ pairNMinus 0 k = q.2.1 ∧
            pairNPlus 0 k = q.2.2.1 ∧ k.2.2.2.2 = q.2.2.2 ∧ ∃ w, IsPairOrbit 0 lam N k w ∧ w 0 = Ψ q) →
        ∃ ρ : Phase d → ℝ≥0∞, Measurable ρ ∧
          (((volume : Measure ℝ).withDensity fun x => ENNReal.ofReal (π x)).prod
            (((((volume : Measure (Pos d)).toSphere).withDensity fun n => ENNReal.ofReal (g n)).map
                Subtype.val).prod
              ((((((volume : Measure (Pos d)).toSphere).withDensity fun n => ENNReal.ofReal (g n)).map
                  Subtype.val).map (srcS d)).prod
                ((volume : Measure ℝ).withDensity fun x => ENNReal.ofReal (ϑ x))))).map
            (fun q => Ψ q 0) = (volume : Measure (Phase d)).withDensity ρ ∧
          (∀ z, ρ z ≤ ENNReal.ofReal (Real.exp (C * N))) ∧
          c * N ≤ ∫ z, Real.log (ρ z).toReal ∂((volume : Measure (Phase d)).withDensity ρ))
    (hpos :
  ((0 : ℝ) < 0 ∧ (0 : ℝ) < d) ∨ ((0 : ℝ) = 0 ∧ 2 ≤ d) → IsFailData d 0 δ →
  ∀ j : ℕ, ∀ lam : ℝ, 0 < lam → ∃ b : ℝ, 0 < b ∧ ∀ᶠ n : ℕ in atTop,
    ∀ᵐ Z ∂(failLaw δ 0 j lam n), ∀ i, b ≤ failF δ 0 (Z i))
    (hspec : ∀ N : ℕ, 1 ≤ N →
      (∀ᵐ q ∂(pairParamLaw δ.π δ.ϑ δ.g), ∃ k : PairParam d, IsPairParamDomain 0 k ∧ k.1 = q.1 ∧
        pairNMinus 0 k = q.2.1 ∧ pairNPlus 0 k = q.2.2.1 ∧ k.2.2.2.2 = q.2.2.2 ∧
        ∃ w, IsPairOrbit 0 lam N k w ∧ w 0 = pairCentral 0 lam N q)) :
    ∃ C : ℝ, 0 < C ∧ ∀ j : ℕ, ∀ᶠ n : ℕ in atTop,
      klDiv (failLaw δ 0 j lam n) (prodLaw (failF δ 0) (grpSize d * n)) ≤
        ENNReal.ofReal (C * ((grpSize d * n : ℕ) : ℝ) ^ 2) := by
  have hm := grpSize_two hd
  -- the I1-log constant `C₁` (premises from `IsFailData`; independent of `j`)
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
  obtain ⟨c₁, C₁, _hc₁, hC₁, hev⟩ := hI1 hd δ.π δ.ϑ δ.g ε₀ (tsupport δ.π)
    (tsupport δ.ϑ) hπs.continuous.measurable hϑs.continuous.measurable hπ0 hϑ0 hπ1 hϑ1 hπc hπI hϑc
    (fun x hx => subset_tsupport _ hx) (fun x hx => subset_tsupport _ hx)
    ⟨max Cπ Cϑ, fun x => ⟨(le_abs_self _).trans ((hCπ x).trans (le_max_left _ _)),
      (le_abs_self _).trans ((hCϑ x).trans (le_max_right _ _))⟩⟩
    hgs.continuous.measurable hg0 ⟨Cg, fun x => (le_abs_self _).trans (hCg x)⟩ hg1 hε₀ hε₂
    (fun a b ha hb hga hgb => hcap a b ha hb (hgU a hga) (hgU b hgb)) lam hlam
  refine ⟨C₁ + 1, by linarith, fun j => ?_⟩
  obtain ⟨hf, -, -⟩ := failF_pair_isProbDensity (s := 0) hd hδ
  obtain ⟨b, hb, hevb⟩ := klDiv_failLaw_le_of_Fiii4pos δ 0 hpos (Or.inr ⟨rfl, hd⟩) hδ hf j hlam
  -- the centre/boost carrier and bound (`Kc + 1 > 0`)
  obtain ⟨Kc, hKc0, hKc⟩ := exists_cpLaw_le hδ j
  set U : Set (Phase d) := Metric.closedBall (0 : Pos d) ((1 - 1 / ((j : ℝ) + 2)) * δ.ρC) ×ˢ
    Metric.closedBall (0 : Pos d) ((1 - 1 / ((j : ℝ) + 2)) * δ.ρP) with hUdef
  have hU : MeasurableSet U :=
    Metric.isClosed_closedBall.measurableSet.prod Metric.isClosed_closedBall.measurableSet
  have hKc1 : ∀ A, MeasurableSet A → cpLaw δ j A ≤ ENNReal.ofReal (Kc + 1) * volume (A ∩ U) :=
    fun A hA => (hKc A hA).trans (by gcongr; linarith)
  have := isProbabilityMeasure_cpLaw hδ j
  have hNt : Tendsto (fun n : ℕ => grpSize d * n) atTop atTop :=
    tendsto_id.const_mul_atTop' (by rw [hm]; norm_num)
  have hpt := (allowed_zero_tendsto hd hδ j).eventually_const_lt
    (show ENNReal.ofReal (1 / 2) < 1 by rw [ENNReal.ofReal_lt_one]; norm_num)
  filter_upwards [hNt.eventually hev, hpt, hevb,
    hNt.eventually (eventually_lin_log_le_sq (show (0 : ℝ) < 1 by norm_num)
      (|Real.log (Kc + 1)| + |Real.log b| + 2)), eventually_ge_atTop 1]
    with n hρn hpn hbn hrn hn1
  set N := grpSize d * n with hNdef
  have hN1 : 1 ≤ N := Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero (by rw [hm]; norm_num) (by omega))
  have hNr : (N : ℝ) = 2 * n := by rw [hNdef, hm]; push_cast; ring
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN1
  obtain ⟨ρ, hρm, hψ, hρle, -⟩ := hρn (pairCentral 0 lam N) (hspec N hN1)
  -- the internal law in the variables of `pairGrp_le_cast` (`L = 1`, `K₀ = univ`)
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
    have hρeq : (fun z => ENNReal.ofReal ((ρ z).toReal)) = ρ := funext fun z => ENNReal.ofReal_toReal (hρfin z)
    rw [hρeq, hint', AEMeasurable.map_map_of_aemeasurable hgm.aemeasurable hφm, ← hψ']
    congr 1
    funext q
    simp [castCfg_castCfg]
  set M : ℝ := Real.exp (C₁ * N) with hMdef
  have hρM : ∀ z, (ρ z).toReal ≤ M := fun z =>
    ENNReal.toReal_le_of_le_ofReal (Real.exp_pos _).le (hρle z)
  have hgrp := pairGrp_le_cast hm (W := fun X => groupOrbitOf 0 (lam / (N : ℕ)) X) hU MeasurableSet.univ
    (by linarith : (0 : ℝ) ≤ Kc + 1) (Real.exp_pos _).le one_pos hKc1 hW hρM (fun z hz => absurd (mem_univ z) hz) hθ
  -- the central law: `≤ 2 · (Kc+1) M / 2^{2d})ⁿ vol`
  set K₁ : ℝ := (Kc + 1) * (M * 1 ^ d) / 2 ^ (2 * d) with hK₁def
  have hK₁ : 0 < K₁ := by
    have : 0 < Kc + 1 := by linarith
    positivity
  have hWm : AEMeasurable (grpPhase (fun X => groupOrbitOf 0 (lam / (N : ℕ)) X))
      ((cpLaw δ j).prod (internalLaw δ 0 lam N)) := by
    have : grpPhase (fun X => groupOrbitOf 0 (lam / (N : ℕ)) X) =
        fun (ω : (Pos d × Pos d) × Config d (grpSize d)) a => (ω.1.1 + (ω.2 a).1, ω.1.2 + (ω.2 a).2) := by
      funext ω a; simp [grpPhase, groupOrbitOf_zero]
    rw [this]
    exact (by fun_prop : Measurable _).aemeasurable
  have hPeq := allowed_zero_prod_eq δ j n (internalLaw δ 0 lam N)
  have hpA : ENNReal.ofReal (1 / 2) ≤ Measure.pi (fun _ : Fin n => (cpLaw δ j).prod (internalLaw δ 0 lam N))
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
    (fun X => groupOrbitOf 0 (lam / (N : ℕ)) X) hT₁ hK₁.le (by norm_num : (0 : ℝ) < 1 / 2) hWm hgrp hpA
  set K : ℝ := (1 / 2)⁻¹ * K₁ ^ n with hKdef
  have hK : 0 < K := by positivity
  have hcK' : ∀ A, MeasurableSet A → centralLaw (cpLaw δ j) (internalLaw δ 0 lam N)
      (fun C P => IsAllowedCenters d 0 δ.D δ.ρC δ.ρP δ.C₀ δ.R₀ δ.r δ.ρ₄ δ.c₄ (grpSize d) n C P)
      (fun X => groupOrbitOf 0 (lam / (N : ℕ)) X) A ≤ ENNReal.ofReal K * volume A :=
    fun A hA => (hcK A hA).trans (by gcongr; exact inter_subset_left)
  obtain ⟨hmixP, hmix⟩ := failMix_le_of_central δ (Or.inr ⟨rfl, hd⟩) hlam j n hcK'
  have hG : ∀ Z : Config d (grpSize d * n),
      #{σ : Equiv.Perm (Fin (grpSize d * n)) | Z ∘ σ ∈ (univ : Set (Config d (grpSize d * n)))} ≤
        N ! := by
    intro Z
    refine (Finset.card_filter_le _ _).trans ?_
    simp [Fintype.card_perm, hNdef]
  have hKL := hbn univ (2 * K) (N !) MeasurableSet.univ (by positivity) hmixP hmix (by simp)
    (fun Z => by convert hG Z)
  refine hKL.trans (ENNReal.ofReal_le_ofReal ?_)
  -- `log(N! (2K / b^N) / N!) = log(2K) - N log b ≤ (C₁+1) N²`
  have hfac : ((N ! : ℕ) : ℝ) ≠ 0 := by exact_mod_cast N.factorial_ne_zero
  have hKc1p : 0 < Kc + 1 := by linarith
  have hsimp : ((N ! : ℕ) : ℝ) * (2 * K / b ^ N) / ((N ! : ℕ) : ℝ) = 2 * K / b ^ N := by
    field_simp
  rw [hsimp, Real.log_div (by positivity) (by positivity), Real.log_mul (by norm_num) hK.ne',
    hKdef, Real.log_mul (by norm_num) (by positivity), Real.log_pow, Real.log_pow, hK₁def,
    Real.log_div (by positivity) (by positivity), Real.log_mul hKc1p.ne' (by positivity),
    one_pow, mul_one, hMdef, Real.log_exp, Real.log_pow]
  have hl2 : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num); linarith
  have hl20 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hinv : Real.log ((1 / 2 : ℝ)⁻¹) = Real.log 2 := by norm_num
  rw [hinv]
  have hNlog : 0 ≤ (N : ℝ) * Real.log N := mul_nonneg hN0.le (Real.log_nonneg (by exact_mod_cast hN1))
  have hxN : (n : ℝ) ≤ N := by rw [hNr]; have : (0 : ℝ) ≤ n := Nat.cast_nonneg _; linarith
  have e1 : (n : ℝ) * Real.log (Kc + 1) ≤ N * |Real.log (Kc + 1)| :=
    (mul_le_mul_of_nonneg_left (le_abs_self _) (Nat.cast_nonneg _)).trans
      (mul_le_mul_of_nonneg_right hxN (abs_nonneg _))
  have e2 : -((N : ℝ) * Real.log b) ≤ N * |Real.log b| := by
    have := mul_le_mul_of_nonneg_left (neg_le_abs (Real.log b)) hN0.le; linarith
  have e3 : 0 ≤ (n : ℝ) * ((2 * d : ℕ) * Real.log 2) := by positivity
  have e4 : (n : ℝ) * (C₁ * N) ≤ C₁ * (N : ℝ) ^ 2 := by
    have : (n : ℝ) * (C₁ * N) = C₁ * (N : ℝ) ^ 2 / 2 := by rw [hNr]; ring
    rw [this]; nlinarith [sq_nonneg (N : ℝ)]
  have hNc : ((grpSize d : ℝ) * n) = N := by rw [hNdef]; push_cast; ring
  push_cast at e3 ⊢
  rw [hNc]
  have hN1r : (1 : ℝ) ≤ N := by exact_mod_cast hN1
  have hlin : Real.log 2 + Real.log 2 ≤ 2 * (N : ℝ) := by linarith
  have hexp : (|Real.log (Kc + 1)| + |Real.log b| + 2) * (N : ℝ) =
      N * |Real.log (Kc + 1)| + N * |Real.log b| + 2 * N := by ring
  rw [hexp] at hrn
  have e5 : (n : ℝ) * (Real.log (Kc + 1) + C₁ * N - 2 * d * Real.log 2) =
      n * Real.log (Kc + 1) + n * (C₁ * N) - n * (2 * d * Real.log 2) := by ring
  rw [e5]
  nlinarith

/-- Fiv3 (CONDITIONAL on I1-log, the `s = 0` a.e. pair-orbit spec for every `lam > 0`, and
Fiii4-pos at `s := 0`; never a provider, not counted): the I4-J0 v2 obligation of sub-chain (iv),
Block 3 of Workers/G/shared/I4J0_v2.lean.txt verbatim as the conclusion. -/
theorem failure_I4J0_of_I1log_Fiii4pos (δ : FailData d) (hd : 2 ≤ d) (hδ : IsFailData d 0 δ)
    (hI1 :
  2 ≤ d →
  ∀ (π ϑ : ℝ → ℝ) (g : Pos d → ℝ) (ε : ℝ) (Kp Ku : Set ℝ),
    Measurable π → Measurable ϑ → (∀ x, 0 ≤ π x) → (∀ x, 0 ≤ ϑ x) →
    (∫ x, π x = 1) → (∫ x, ϑ x = 1) → IsCompact Kp → Kp ⊆ Ioi 0 → IsCompact Ku →
    (∀ x, π x ≠ 0 → x ∈ Kp) → (∀ x, ϑ x ≠ 0 → x ∈ Ku) → (∃ M, ∀ x, π x ≤ M ∧ ϑ x ≤ M) →
    Measurable g → (∀ x, 0 ≤ g x) → (∃ M, ∀ x, g x ≤ M) →
    (∫ x, g x ∂((volume : Measure (Pos d)).toSphere)) = 1 → 0 < ε → 2 * ε < 1 →
    (∀ a b : Pos d, ‖a‖ = 1 → ‖b‖ = 1 → g a ≠ 0 → g b ≠ 0 → |inner ℝ a (srcS d b)| ≤ 2 * ε) →
    ∀ lam : ℝ, 0 < lam →
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ᶠ N : ℕ in atTop, ∀ Ψ : ℝ × Pos d × Pos d × ℝ → Config d 2,
        (∀ᵐ q ∂(((volume : Measure ℝ).withDensity fun x => ENNReal.ofReal (π x)).prod
            (((((volume : Measure (Pos d)).toSphere).withDensity fun n => ENNReal.ofReal (g n)).map
                Subtype.val).prod
              ((((((volume : Measure (Pos d)).toSphere).withDensity fun n => ENNReal.ofReal (g n)).map
                  Subtype.val).map (srcS d)).prod
                ((volume : Measure ℝ).withDensity fun x => ENNReal.ofReal (ϑ x))))),
          ∃ k : PairParam d, IsPairParamDomain 0 k ∧ k.1 = q.1 ∧ pairNMinus 0 k = q.2.1 ∧
            pairNPlus 0 k = q.2.2.1 ∧ k.2.2.2.2 = q.2.2.2 ∧ ∃ w, IsPairOrbit 0 lam N k w ∧ w 0 = Ψ q) →
        ∃ ρ : Phase d → ℝ≥0∞, Measurable ρ ∧
          (((volume : Measure ℝ).withDensity fun x => ENNReal.ofReal (π x)).prod
            (((((volume : Measure (Pos d)).toSphere).withDensity fun n => ENNReal.ofReal (g n)).map
                Subtype.val).prod
              ((((((volume : Measure (Pos d)).toSphere).withDensity fun n => ENNReal.ofReal (g n)).map
                  Subtype.val).map (srcS d)).prod
                ((volume : Measure ℝ).withDensity fun x => ENNReal.ofReal (ϑ x))))).map
            (fun q => Ψ q 0) = (volume : Measure (Phase d)).withDensity ρ ∧
          (∀ z, ρ z ≤ ENNReal.ofReal (Real.exp (C * N))) ∧
          c * N ≤ ∫ z, Real.log (ρ z).toReal ∂((volume : Measure (Phase d)).withDensity ρ))
    (hpos :
  ((0 : ℝ) < 0 ∧ (0 : ℝ) < d) ∨ ((0 : ℝ) = 0 ∧ 2 ≤ d) → IsFailData d 0 δ →
  ∀ j : ℕ, ∀ lam : ℝ, 0 < lam → ∃ b : ℝ, 0 < b ∧ ∀ᶠ n : ℕ in atTop,
    ∀ᵐ Z ∂(failLaw δ 0 j lam n), ∀ i, b ≤ failF δ 0 (Z i))
    (hspec : ∀ lam : ℝ, 0 < lam → ∀ N : ℕ, 1 ≤ N →
      (∀ᵐ q ∂(pairParamLaw δ.π δ.ϑ δ.g), ∃ k : PairParam d, IsPairParamDomain 0 k ∧ k.1 = q.1 ∧
        pairNMinus 0 k = q.2.1 ∧ pairNPlus 0 k = q.2.2.1 ∧ k.2.2.2.2 = q.2.2.2 ∧
        ∃ w, IsPairOrbit 0 lam N k w ∧ w 0 = pairCentral 0 lam N q)) :
  ∀ lam : ℝ, 0 < lam → ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ᶠ j : ℕ in atTop, ∀ᶠ n : ℕ in atTop,
    ENNReal.ofReal (c * ((grpSize d * n : ℕ) : ℝ) ^ 2) ≤
      InformationTheory.klDiv (failLaw δ 0 j lam n) (prodLaw (failF δ 0) (grpSize d * n)) ∧
    InformationTheory.klDiv (failLaw δ 0 j lam n) (prodLaw (failF δ 0) (grpSize d * n)) ≤
      ENNReal.ofReal (C * ((grpSize d * n : ℕ) : ℝ) ^ 2) := by
  intro lam hlam
  obtain ⟨c, hc, hlo⟩ := klDiv_failLaw_ge_zero_of_I1log δ hd hlam hδ hI1 (hspec lam hlam)
  obtain ⟨C, hC, hup⟩ := klDiv_failLaw_le_zero_of_I1log_Fiii4pos δ hd hlam hδ hI1 hpos (hspec lam hlam)
  exact ⟨c, C, hc, hC, Eventually.of_forall fun j => (hlo j).and (hup j)⟩

end KineticRiesz.Impl.LaneG.FailEnt
