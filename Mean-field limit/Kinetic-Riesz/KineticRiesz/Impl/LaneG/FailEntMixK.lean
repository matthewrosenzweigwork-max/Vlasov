module

public import KineticRiesz.Impl.LaneG.FailEntSpecDisch
public import KineticRiesz.Impl.LaneD.PairI1Pos

/-!
# th:failure (iv), node Fiv4-B5a: a Lebesgue bound for the unpermuted law `failMix` (pairs, `s > 0`)

Source sec:jointentropy l.6434-6463: the central law has bounded density on `Π T₁`, with the bound
`p⁻¹ K₁ⁿ`, `K₁ = c₁ M N^{d/s} / 2^{2d}` (I1-pos for the internal phase, the centre/boost law, the allowed
event of probability `≥ p = 2^{-(n+1)}`), and the endpoint mixture costs a factor `2`. So `failMix ≤ K · Leb`
with `log K ≤ C N log N`.

* `exists_failMix_le_pair` — UNCONDITIONAL. I1-pos from D's proved `i1pos d s` (LaneD.PairI1Pos, R191,
  provenance D), the a.e. spec from D's `pairCentral_spec_ae_all` (LaneD.PairCentralSpec, provenance D);
  the rest is my staged FailEnt chain (`internalGrp_le_core`, `centralLaw_le`, `exists_cpLaw_le`,
  `eventually_allowed_ge`, `failMix_le_of_central`), following `klDiv_failLaw_ge_pair_of_I1pos`.

Author F. Consumer: Fiv4-B5 assembly (I4-K, `s > 0`, pairs).
-/

set_option autoImplicit false

public section
noncomputable section

namespace KineticRiesz.Impl.LaneG.FailEnt

open MeasureTheory Set Filter InformationTheory ProbabilityTheory KineticRiesz
  KineticRiesz.LaneG KineticRiesz.Impl.LaneG.Failure KineticRiesz.Impl.LaneD.PairCentralSpec
open scoped ENNReal Nat

variable {d : ℕ}

/-- **Fiv4-B5a (pairs, `s > 0`), unconditional.** `failMix ≤ 2 p⁻¹ K₁ⁿ · Leb`, with
`p = 2^{-(n+1)}` and `K₁ = c₁ (M N^{d/s}) / 2^{2d}` for constants `c₁, M > 0` fixed before `n`. -/
theorem exists_failMix_le_pair (δ : FailData d) {s lam : ℝ} (hd : 2 ≤ d) (hs : 0 < s)
    (hsd : s < d) (hlam : 0 < lam) (hδ : IsFailData d s δ) (j : ℕ) :
    ∃ c₁ M : ℝ, 0 < c₁ ∧ 0 < M ∧ ∀ᶠ n : ℕ in atTop,
      IsProbabilityMeasure (failMix δ s j lam n) ∧
      ∀ A, MeasurableSet A → failMix δ s j lam n A ≤
        ENNReal.ofReal (2 * ((((1 : ℝ) / 2) ^ (n + 1))⁻¹ *
          (c₁ * (M * ((((grpSize d * n : ℕ) : ℝ)) ^ (1 / s)) ^ d) / 2 ^ (2 * d)) ^ n)) *
          volume (A ∩ univ) := by
  have hspec := pairCentral_spec_ae_all δ hd hs.le hlam hδ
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
  obtain ⟨ρ₀, -, ⟨M₀, hMb⟩, -, hρ⟩ := KineticRiesz.Impl.LaneD.PairI1Pos.i1pos d s hd hs hsd
    δ.π δ.ϑ δ.g ε₀ (tsupport δ.π)
    (tsupport δ.ϑ) hπs.continuous.measurable hϑs.continuous.measurable hπ0 hϑ0 hπ1 hϑ1 hπc hπI hϑc
    (fun x hx => subset_tsupport _ hx) (fun x hx => subset_tsupport _ hx)
    ⟨max Cπ Cϑ, fun x => ⟨(le_abs_self _).trans ((hCπ x).trans (le_max_left _ _)),
      (le_abs_self _).trans ((hCϑ x).trans (le_max_right _ _))⟩⟩
    hgs.continuous.measurable hg0 ⟨Cg, fun x => (le_abs_self _).trans (hCg x)⟩ hg1 hε₀ hε₂
    (fun a b ha hb hga hgb => hcap a b ha hb (hgU a hga) (hgU b hgb)) lam hlam
  have hM₀ : 0 ≤ M₀ := (hMb 0).1.trans (hMb 0).2
  have hMb' : ∀ z, ρ₀ z ∈ Icc 0 (M₀ + 1) := fun z => ⟨(hMb z).1, (hMb z).2.trans (by linarith)⟩
  obtain ⟨Kc, hKc0, hKc⟩ := exists_cpLaw_le hδ j
  set U : Set (Phase d) := Metric.closedBall (0 : Pos d) ((1 - 1 / ((j : ℝ) + 2)) * δ.ρC) ×ˢ
    Metric.closedBall (0 : Pos d) ((1 - 1 / ((j : ℝ) + 2)) * δ.ρP) with hUdef
  have hU : MeasurableSet U :=
    Metric.isClosed_closedBall.measurableSet.prod Metric.isClosed_closedBall.measurableSet
  have hKc1 : ∀ A, MeasurableSet A → cpLaw δ j A ≤ ENNReal.ofReal (Kc + 1) * volume (A ∩ U) :=
    fun A hA => (hKc A hA).trans (by gcongr; linarith)
  refine ⟨Kc + 1, M₀ + 1, by linarith, by linarith, ?_⟩
  filter_upwards [eventually_allowed_ge hs hsd hδ j, eventually_ge_atTop 1] with n hal hn1
  set N := grpSize d * n with hN
  have hN1 : 1 ≤ N := Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero (by rw [grpSize_two hd]; norm_num)
    (by omega))
  have := isProbabilityMeasure_internalLaw_pair (lam := lam) hd hδ N
  have := isProbabilityMeasure_cpLaw hδ j
  have hpA := hal (internalLaw δ s lam N)
  have hp : (0 : ℝ) < (1 / 2) ^ (n + 1) := by positivity
  have hcl : IsProbabilityMeasure (centralLaw (cpLaw δ j) (internalLaw δ s lam N)
      (fun C P => IsAllowedCenters d s δ.D δ.ρC δ.ρP δ.C₀ δ.R₀ δ.r δ.ρ₄ δ.c₄ (grpSize d) n C P)
      (fun X => groupOrbitOf s (lam / (N : ℕ)) X)) :=
    isProbabilityMeasure_centralLaw _ _ _ _
      (ne_of_gt (lt_of_lt_of_le (ENNReal.ofReal_pos.2 hp) hpA))
  set L : ℝ := (N : ℝ) ^ (1 / s) with hLdef
  have hL : 0 < L := Real.rpow_pos_of_pos (Nat.cast_pos.2 hN1) _
  have hgrp := internalGrp_le_core δ hd hδ hMb' hN1 (hspec N hN1)
    (hρ N hN1 (pairCentral s lam N) (hspec N hN1)) (cpLaw δ j) hU (by linarith) hKc1
  set T₁ : Set (Config d (grpSize d)) := castCfg (grpSize_two hd) ⁻¹' (MeasurableEquiv.finTwoArrow ⁻¹'
    (pmInv ⁻¹' (U ×ˢ (smulFst L ⁻¹' tsupport ρ₀)))) with hT₁def
  have hT₁ : MeasurableSet T₁ :=
    measurable_castCfg _ (MeasurableEquiv.finTwoArrow.measurable
      (measurable_pmInv (hU.prod (measurable_smulFst L (isClosed_tsupport _).measurableSet))))
  have hW : AEMeasurable (grpPhase (fun X => groupOrbitOf s (lam / (N : ℕ)) X))
      ((cpLaw δ j).prod (internalLaw δ s lam N)) := by
    have : grpPhase (fun X => groupOrbitOf s (lam / (N : ℕ)) X) =
        fun (ω : (Pos d × Pos d) × Config d (grpSize d)) a => (ω.1.1 + (ω.2 a).1, ω.1.2 + (ω.2 a).2) := by
      funext ω a; simp [grpPhase, groupOrbitOf_zero]
    rw [this]
    exact (by fun_prop : Measurable _).aemeasurable
  have hK₁ : 0 ≤ (Kc + 1) * ((M₀ + 1) * L ^ d) / 2 ^ (2 * d) := by
    have : 0 ≤ Kc + 1 := by linarith
    positivity
  have hcK := centralLaw_le (cpLaw δ j) (internalLaw δ s lam N)
    (fun C P => IsAllowedCenters d s δ.D δ.ρC δ.ρP δ.C₀ δ.R₀ δ.r δ.ρ₄ δ.c₄ (grpSize d) n C P)
    (fun X => groupOrbitOf s (lam / (N : ℕ)) X) hT₁ hK₁ hp hW hgrp hpA
  exact failMix_le_of_central δ (Or.inl ⟨hs, hsd⟩) hlam j n
    (fun A hA => (hcK A hA).trans (by gcongr; exact inter_subset_left))
end KineticRiesz.Impl.LaneG.FailEnt
