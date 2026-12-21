module

public import KineticRiesz.Impl.LaneG.FailEntPairCast
public import KineticRiesz.LaneG.PairOrbit
public import KineticRiesz.Frozen.LaneG.SrcS

/-!
# th:failure (iv), node Fiv2 (part d2c, second half): the pair group law of `failLaw` (lane F)

Source: sec:jointentropy, l.6434-6440 (relative position at scale `N^{-1/s}`, bounded factors per
group). CONDITIONAL helper: it takes the interface I1-pos (sub-chain (i), unproved) as the
hypothesis `hI1`, byte-identical to its text in G's SplitIfaces3, and I1-pos's own premises on
the pair data `δ.π, δ.ϑ, δ.g` and the a.e. pair-orbit spec for `pairCentral` (coordinator ruling).

* `groupOrbitOf_zero`: the chosen group motion passes through its initial phase;
* `internalGrp_le`: one pair group of `failLaw` (internal law `internalLaw`, motion
  `groupOrbitOf`) has Lebesgue density at most `c₁ M N^{d/s} / 2^{2d}` on an explicit carrier,
  for every centre/boost law `cp ≤ c₁ · volume` on `U`. AEMeasurability of `pairCentral` is
  derived (a pushforward along a non-AEMeasurable map is a Dirac, which charges a point, while
  I1-pos makes the law absolutely continuous).

Provenance: `pair_antisymm` (G, staged `LaneG.PairOrbit`); `castCfg`, `internalLaw`,
`pairParamLaw`, `pairCentral`, `groupOrbitOf` (G, staged `LaneG.FailureLawData`).
-/

set_option autoImplicit false

public section
noncomputable section

namespace KineticRiesz.Impl.LaneG.FailEnt

open MeasureTheory Set Filter KineticRiesz.LaneG KineticRiesz.Impl.LaneG.Failure
open scoped ENNReal

variable {d : ℕ}

theorem grpSize_two (hd : 2 ≤ d) : grpSize d = 2 := by simp [grpSize, hd]

theorem groupOrbitOf_zero {m : ℕ} (s c : ℝ) (X : Config d m) : groupOrbitOf s c X 0 = X := by
  unfold groupOrbitOf
  split_ifs with h
  · exact (Classical.choose_spec h).2
  · rfl

theorem castCfg_castCfg {a b : ℕ} (h : a = b) (h' : b = a) (Z : Config d a) :
    castCfg h' (castCfg h Z) = Z := by
  funext i; simp [castCfg]

theorem measurable_castCfg {a b : ℕ} (h : a = b) : Measurable (castCfg (d := d) h) :=
  Measurable.of_eval fun _ => measurable_pi_apply _

/-- Fiv2d2c (CONDITIONAL on I1-pos): Lebesgue bound for one pair group of `failLaw`. -/
theorem internalGrp_le (δ : FailData d) {s lam : ℝ} (hd : 2 ≤ d) (hs : 0 < s) (hsd : s < d)
    (hlam : 0 < lam)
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
    {ε : ℝ} {Kp Ku : Set ℝ} (hπm : Measurable δ.π) (hϑm : Measurable δ.ϑ) (hπ0 : ∀ x, 0 ≤ δ.π x)
    (hϑ0 : ∀ x, 0 ≤ δ.ϑ x) (hπ1 : ∫ x, δ.π x = 1) (hϑ1 : ∫ x, δ.ϑ x = 1) (hKp : IsCompact Kp)
    (hKp0 : Kp ⊆ Ioi 0) (hKu : IsCompact Ku) (hπK : ∀ x, δ.π x ≠ 0 → x ∈ Kp)
    (hϑK : ∀ x, δ.ϑ x ≠ 0 → x ∈ Ku) (hπϑ : ∃ M, ∀ x, δ.π x ≤ M ∧ δ.ϑ x ≤ M) (hgm : Measurable δ.g)
    (hg0 : ∀ x, 0 ≤ δ.g x) (hgM : ∃ M, ∀ x, δ.g x ≤ M)
    (hg1 : (∫ x, δ.g x ∂((volume : Measure (Pos d)).toSphere)) = 1) (hε : 0 < ε) (hε2 : 2 * ε < 1)
    (hcap : ∀ a b : Pos d, ‖a‖ = 1 → ‖b‖ = 1 → δ.g a ≠ 0 → δ.g b ≠ 0 →
      |inner ℝ a (srcS d b)| ≤ 2 * ε) :
    ∃ ρ₀ : Phase d → ℝ, ∃ M : ℝ, 0 ≤ M ∧ ∀ N : ℕ, 1 ≤ N →
      (∀ᵐ q ∂(pairParamLaw δ.π δ.ϑ δ.g), ∃ k : PairParam d, IsPairParamDomain s k ∧ k.1 = q.1 ∧
        pairNMinus s k = q.2.1 ∧ pairNPlus s k = q.2.2.1 ∧ k.2.2.2.2 = q.2.2.2 ∧
        ∃ w, IsPairOrbit s lam N k w ∧ w 0 = pairCentral s lam N q) →
      ∀ (cp : Measure (Pos d × Pos d)) [IsFiniteMeasure cp] {U : Set (Phase d)}, MeasurableSet U →
        ∀ {c₁ : ℝ}, 0 ≤ c₁ → (∀ A, MeasurableSet A → cp A ≤ ENNReal.ofReal c₁ * volume (A ∩ U)) →
        ∀ A, MeasurableSet A →
          (cp.prod (internalLaw δ s lam N)).map (grpPhase (groupOrbitOf s (lam / N))) A ≤
            ENNReal.ofReal (c₁ * (M * ((N : ℝ) ^ (1 / s)) ^ d) / 2 ^ (2 * d)) *
              volume (A ∩ castCfg (grpSize_two hd) ⁻¹' (MeasurableEquiv.finTwoArrow ⁻¹'
                (pmInv ⁻¹' (U ×ˢ (smulFst ((N : ℝ) ^ (1 / s)) ⁻¹' tsupport ρ₀))))) := by
  obtain ⟨ρ₀, -, ⟨M, hMb⟩, -, hρ⟩ := hI1 hd hs hsd δ.π δ.ϑ δ.g ε Kp Ku hπm hϑm hπ0 hϑ0 hπ1 hϑ1
    hKp hKp0 hKu hπK hϑK hπϑ hgm hg0 hgM hg1 hε hε2 hcap lam hlam
  refine ⟨ρ₀, M, (hMb 0).1.trans (hMb 0).2, fun N hN hspec cp _ U hU c₁ hc₁ hcp => ?_⟩
  have hm := grpSize_two hd
  set L : ℝ := (N : ℝ) ^ (1 / s) with hLdef
  have hL : 0 < L := Real.rpow_pos_of_pos (Nat.cast_pos.2 hN) _
  set P := pairParamLaw δ.π δ.ϑ δ.g with hPdef
  have hψ : P.map (fun q => (L • (pairCentral s lam N q 0).1, (pairCentral s lam N q 0).2)) =
      (volume : Measure (Phase d)).withDensity fun z => ENNReal.ofReal (ρ₀ z) :=
    hρ N hN (pairCentral s lam N) hspec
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
  have hPfin : IsFiniteMeasure P := by
    have : IsFiniteMeasure ((volume : Measure ℝ).withDensity fun x => ENNReal.ofReal (δ.π x)) :=
      isFiniteMeasure_withDensity_ofReal
        (Integrable.of_integral_ne_zero (by rw [hπ1]; exact one_ne_zero)).2
    have : IsFiniteMeasure ((volume : Measure ℝ).withDensity fun x => ENNReal.ofReal (δ.ϑ x)) :=
      isFiniteMeasure_withDensity_ofReal
        (Integrable.of_integral_ne_zero (by rw [hϑ1]; exact one_ne_zero)).2
    have : IsFiniteMeasure (((volume : Measure (Pos d)).toSphere).withDensity
        fun n => ENNReal.ofReal (δ.g n)) :=
      isFiniteMeasure_withDensity_ofReal
        (Integrable.of_integral_ne_zero (by rw [hg1]; exact one_ne_zero)).2
    rw [hPdef, pairParamLaw]
    infer_instance
  have : IsFiniteMeasure (internalLaw δ s lam N) := by rw [hint]; infer_instance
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

end KineticRiesz.Impl.LaneG.FailEnt
