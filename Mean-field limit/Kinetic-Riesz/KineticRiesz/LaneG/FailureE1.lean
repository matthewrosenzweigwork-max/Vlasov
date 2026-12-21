module

public import KineticRiesz.LaneG.FailureCentralGen
public import KineticRiesz.LaneG.FailureProb
public import KineticRiesz.LaneG.FailureAllowedMeas
public import KineticRiesz.Impl.LaneG.FailEntLower
public import KineticRiesz.Impl.LaneG.FailEntAllowedZero

/-!
# th:failure, sub-chain (v), node Fv5e step E1: failLaw expectations as integrals on parameter space

PRD-56 (accepted), B's conditions C2/C3 and R-B1. For a measurable, permutation- and `srcS`-invariant
`G ≥ 0`, the `failLaw` expectation equals the normalised integral, over the allowed event of the
parameter space `(Fin n → (Pos d × Pos d) × ℝ × Pos d × Pos d × ℝ)`, of the average of `G` over the
two endpoints of the exact motion. Everything is proved: measurability of the exact motion (staged
`FailEnt.measurable_exactFlowAt`, from G's `failure_I2_iface`), of the allowed event (staged
`measurableSet_allowed_pos` / `measurableSet_allowed_zero`), of the central configuration map, and the
product/conditioning transport. The only input that is not proved here is the a.e.-measurability of
`pairCentral`, which enters as the accepted I1-M statement (premise `hI1M`, byte-identical to
Workers/G/shared/I1M.lean.txt 4ee5efad): the E1 theorem is CONDITIONAL on it (distinct name, R-M1, R-B1).

* `lintegral_symmLaw`: a permutation-invariant `G` does not see `symmLaw`;
* `measurableSet_allowed_fst`: the allowed event on any parameter space `Fin n → (Pos d × Pos d) × Θ`;
* `lintegral_failLawGen_map`: the generic identity for `failLawGen` with group law `ν.map φ`, `φ` equal
  a.e. (coordinatewise under the product) to a measurable `φ'`;
* `fv5e_lintegral_failLaw_le_of_I1M`: statement (B) (E1), conditional on I1-M.
-/

set_option autoImplicit false

public section
noncomputable section

namespace KineticRiesz.Impl.LaneG.Failure

open MeasureTheory Set Filter Topology ProbabilityTheory KineticRiesz.LaneG
open scoped ENNReal

variable {d : ℕ}

/-- A permutation-invariant measurable `G` has the same integral under `symmLaw μ` as under `μ`. -/
theorem lintegral_symmLaw {N : ℕ} {G : Config d N → ℝ≥0∞} (hG : Measurable G)
    (hperm : ∀ (σ : Equiv.Perm (Fin N)) (Z : Config d N), G (Z ∘ σ) = G Z) (μ : Measure (Config d N)) :
    ∫⁻ Z, G Z ∂(symmLaw μ) = ∫⁻ Z, G Z ∂μ := by
  unfold symmLaw
  rw [lintegral_smul_measure, lintegral_finsetSum_measure]
  simp_rw [lintegral_map hG (measurable_comp_perm _), hperm]
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, smul_eq_mul, ← mul_assoc,
    ENNReal.inv_mul_cancel (by simp [Fintype.card_ne_zero]) (ENNReal.natCast_ne_top _), one_mul]

/-- The allowed event is measurable on any parameter space `Fin n → (Pos d × Pos d) × Θ`. -/
theorem measurableSet_allowed_fst {Θ : Type*} [MeasurableSpace Θ] {s : ℝ}
    (hsr : (0 < s ∧ s < d) ∨ s = 0) (D ρC ρP C₀ R₀ r ρ₄ c : ℝ) (m n : ℕ) :
    MeasurableSet {ω : Fin n → (Pos d × Pos d) × Θ |
      IsAllowedCenters d s D ρC ρP C₀ R₀ r ρ₄ c m n (fun i => (ω i).1.1) (fun i => (ω i).1.2)} := by
  have hf : Measurable (fun ω : Fin n → (Pos d × Pos d) × Θ => fun i => (ω i).1) := by
    fun_prop
  rcases hsr with ⟨hs, -⟩ | rfl
  · exact hf (measurableSet_allowed_pos hs D ρC ρP C₀ R₀ r ρ₄ c m n)
  · exact hf (FailEnt.measurableSet_allowed_zero D ρC ρP C₀ R₀ r ρ₄ c m n)

/-- The central configuration at time `0` is a measurable function of the group data. -/
theorem measurable_grpConfig_zero {m n : ℕ} (W : Config d m → ℝ → Config d m)
    (hW0 : ∀ X, W X 0 = X) :
    Measurable (fun ω : Fin n → (Pos d × Pos d) × Config d m =>
      grpConfig (fun i => (ω i).1.1) (fun i => (ω i).1.2) (fun i => W (ω i).2) 0) := by
  have e : (fun ω : Fin n → (Pos d × Pos d) × Config d m =>
      grpConfig (fun i => (ω i).1.1) (fun i => (ω i).1.2) (fun i => W (ω i).2) 0) =
      fun ω j => ((ω (finProdFinEquiv.symm j).2).1.1 + (0 : ℝ) • (ω (finProdFinEquiv.symm j).2).1.2 +
          ((ω (finProdFinEquiv.symm j).2).2 (finProdFinEquiv.symm j).1).1,
        (ω (finProdFinEquiv.symm j).2).1.2 +
          ((ω (finProdFinEquiv.symm j).2).2 (finProdFinEquiv.symm j).1).2) := by
    funext ω j
    simp only [grpConfig, hW0]
  rw [e]
  fun_prop

/-- **Generic E1 identity.** Group law `ν.map φ`, with `φ` coordinatewise a.e. equal to a measurable
`φ'` under the product law of the parameters. -/
theorem lintegral_failLawGen_map {m n : ℕ} {Ξ : Type*} [MeasurableSpace Ξ] {s lam H : ℝ}
    (hs' : (0 < s ∧ s < d) ∨ (s = 0 ∧ 2 ≤ d)) (hlam : 0 < lam) (hH : 0 ≤ stepH H (m * n))
    (cp : Measure (Pos d × Pos d)) [IsProbabilityMeasure cp] (ν : Measure Ξ) [IsProbabilityMeasure ν]
    (φ φ' : Ξ → Config d m) (hφ' : Measurable φ')
    (hpi : Measure.pi (fun _ : Fin n => cp.prod (ν.map φ)) =
      Measure.pi (fun _ : Fin n => cp.prod (ν.map φ')))
    (hae : ∀ᵐ ω ∂(Measure.pi fun _ : Fin n => cp.prod ν), ∀ i, φ' (ω i).2 = φ (ω i).2)
    (allowed : (Fin n → Pos d) → (Fin n → Pos d) → Prop)
    (hAt : MeasurableSet {ω : Fin n → (Pos d × Pos d) × Config d m |
      allowed (fun i => (ω i).1.1) (fun i => (ω i).1.2)})
    (W : Config d m → ℝ → Config d m) (hW0 : ∀ X, W X 0 = X)
    {G : Config d (m * n) → ℝ≥0∞} (hG : Measurable G)
    (hperm : ∀ (σ : Equiv.Perm (Fin (m * n))) (Z : Config d (m * n)), G (Z ∘ σ) = G Z)
    (hS : ∀ Z : Config d (m * n), G (fun i => (srcS d (Z i).1, srcS d (Z i).2)) = G Z) :
    ∫⁻ Z, G Z ∂(failLawGen s lam H cp (ν.map φ) allowed W) =
      (Measure.pi (fun _ : Fin n => cp.prod ν)
        {ω | allowed (fun i => (ω i).1.1) (fun i => (ω i).1.2)})⁻¹ *
      ∫⁻ ω in {ω | allowed (fun i => (ω i).1.1) (fun i => (ω i).1.2)},
        (2 : ℝ≥0∞)⁻¹ *
          (G (exactFlowAt (odeField s lam) (-stepH H (m * n)) (stepH H (m * n)) (-stepH H (m * n))
              (grpConfig (fun i => (ω i).1.1) (fun i => (ω i).1.2) (fun i => W (φ (ω i).2)) 0)) +
           G (exactFlowAt (odeField s lam) (-stepH H (m * n)) (stepH H (m * n)) (stepH H (m * n))
              (grpConfig (fun i => (ω i).1.1) (fun i => (ω i).1.2) (fun i => W (φ (ω i).2)) 0)))
        ∂(Measure.pi fun _ : Fin n => cp.prod ν) := by
  have hΦm : Measurable (exactFlowAt (odeField s lam) (-stepH H (m * n)) (stepH H (m * n))
      (-stepH H (m * n)) : Config d (m * n) → Config d (m * n)) :=
    FailEnt.measurable_exactFlowAt hs' hlam hH ⟨le_rfl, by linarith⟩
  have hΦp : Measurable (exactFlowAt (odeField s lam) (-stepH H (m * n)) (stepH H (m * n))
      (stepH H (m * n)) : Config d (m * n) → Config d (m * n)) :=
    FailEnt.measurable_exactFlowAt hs' hlam hH ⟨by linarith, le_rfl⟩
  set Φm := (exactFlowAt (odeField s lam) (-stepH H (m * n)) (stepH H (m * n))
      (-stepH H (m * n)) : Config d (m * n) → Config d (m * n)) with hΦmdef
  set Φp := (exactFlowAt (odeField s lam) (-stepH H (m * n)) (stepH H (m * n))
      (stepH H (m * n)) : Config d (m * n) → Config d (m * n)) with hΦpdef
  have hGm : Measurable fun Z => G (Φm Z) := hG.comp hΦm
  have hGp : Measurable fun Z => G (Φp Z) := hG.comp hΦp
  -- step 1: failLawGen → centralLaw
  have h1 : ∀ μ : Measure (Config d (m * n)),
      ∫⁻ Z, G Z ∂(eqTwoLaw (srcS d) μ Φm Φp) = ∫⁻ Z, (2 : ℝ≥0∞)⁻¹ * (G (Φm Z) + G (Φp Z)) ∂μ := by
    intro μ
    unfold eqTwoLaw
    rw [lintegral_symmLaw hG hperm]
    unfold mixLaw
    rw [lintegral_smul_measure, lintegral_add_measure, lintegral_map hG hΦm,
      lintegral_map hG (show Measurable (fun Z i => ((srcS d) (Φp Z i).1, (srcS d) (Φp Z i).2)) from
        (measurable_phaseMap _).comp hΦp)]
    simp only [hS, smul_eq_mul]
    rw [lintegral_const_mul _ (show Measurable fun Z => G (Φm Z) + G (Φp Z) from hGm.add hGp),
      lintegral_add_left hGm]
  -- step 2: the central law as a map of the parameter product law
  set μs := Measure.pi (fun _ : Fin n => cp.prod ν) with hμs
  set Ψ' : (Fin n → (Pos d × Pos d) × Ξ) → (Fin n → (Pos d × Pos d) × Config d m) :=
    fun ω i => ((ω i).1, φ' (ω i).2) with hΨ'def
  have hΨ' : Measurable Ψ' := by
    rw [hΨ'def]
    exact Measurable.of_eval fun i => (measurable_pi_apply i).fst.prodMk
      (hφ'.comp (measurable_pi_apply i).snd)
  have hmap : Measure.pi (fun _ : Fin n => cp.prod (ν.map φ')) = μs.map Ψ' := by
    have e1 : cp.prod (ν.map φ') = (cp.prod ν).map (Prod.map id φ') := by
      rw [← Measure.map_prod_map cp ν measurable_id hφ', Measure.map_id]
    have : IsProbabilityMeasure ((cp.prod ν).map (Prod.map id φ')) := inferInstance
    rw [e1]
    exact (Measure.pi_map_pi (fun _ => (measurable_id.prodMap hφ').aemeasurable)).symm
  have hGc := measurable_grpConfig_zero (n := n) W hW0
  set Gc := (fun ω : Fin n → (Pos d × Pos d) × Config d m =>
      grpConfig (fun i => (ω i).1.1) (fun i => (ω i).1.2) (fun i => W (ω i).2) 0) with hGcdef
  set At := {ω : Fin n → (Pos d × Pos d) × Config d m |
      allowed (fun i => (ω i).1.1) (fun i => (ω i).1.2)} with hAtdef
  set As := {ω : Fin n → (Pos d × Pos d) × Ξ |
      allowed (fun i => (ω i).1.1) (fun i => (ω i).1.2)} with hAsdef
  have hpre : Ψ' ⁻¹' At = As := rfl
  have hcen : centralLaw cp (ν.map φ) allowed W = ((μs As)⁻¹ • μs.restrict As).map (Gc ∘ Ψ') := by
    unfold centralLaw
    rw [hpi, hmap]
    unfold ProbabilityTheory.cond
    rw [Measure.restrict_map hΨ' hAt, Measure.map_apply hΨ' hAt, hpre,
      Measure.map_smul _ hGc.aemeasurable, Measure.map_map hGc hΨ',
      Measure.map_smul _ (hGc.comp hΨ').aemeasurable]
  have hF : Measurable fun Z => (2 : ℝ≥0∞)⁻¹ * (G (Φm Z) + G (Φp Z)) :=
    measurable_const.mul (hGm.add hGp)
  unfold failLawGen
  rw [h1, hcen, lintegral_map hF (hGc.comp hΨ'), lintegral_smul_measure, smul_eq_mul]
  congr 1
  refine lintegral_congr_ae (ae_restrict_of_ae (hae.mono fun ω hω => ?_))
  simp only [Function.comp, hGcdef, hΨ'def, hω]

/-- **Fv5e step E1, CONDITIONAL on I1-M** (statement (B), accepted by B; R-B1, R-M1: distinct name, not
counted until I1-M is proved). (B) byte-copied from shared/Fv1Pairs_Fv5e_stmt.lean.txt (9e4609cb); the premise
`hI1M` is the I1-M text of shared/I1M.lean.txt (4ee5efad), byte-copied (R-M2); tools/mk_E1.py. -/
theorem fv5e_lintegral_failLaw_le_of_I1M
    (hI1M :
  ∀ (d : ℕ) (s : ℝ) (δ : FailData d), 2 ≤ d → ((0 < s ∧ s < d) ∨ s = 0) → IsFailData d s δ →
    ∀ lam : ℝ, 0 < lam → ∀ N : ℕ, 1 ≤ N →
      AEMeasurable (pairCentral s lam N) (pairParamLaw δ.π δ.ϑ δ.g)) :
  ∀ (d : ℕ) (s : ℝ) (δ : FailData d) (hd : 2 ≤ d), ((0 < s ∧ s < d) ∨ s = 0) → IsFailData d s δ →
  ∀ (j : ℕ) (lam : ℝ), 0 < lam → ∀ n : ℕ,
  ∀ G : Config d (grpSize d * n) → ℝ≥0∞, Measurable G →
    (∀ (σ : Equiv.Perm (Fin (grpSize d * n))) (Z : Config d (grpSize d * n)), G (Z ∘ σ) = G Z) →
    (∀ Z : Config d (grpSize d * n), G (fun i => (srcS d (Z i).1, srcS d (Z i).2)) = G Z) →
    Measure.pi (fun _ : Fin n => (cpLaw δ j).prod (pairParamLaw δ.π δ.ϑ δ.g))
        {ω | IsAllowedCenters d s δ.D δ.ρC δ.ρP δ.C₀ δ.R₀ δ.r δ.ρ₄ δ.c₄ (grpSize d) n
          (fun i => (ω i).1.1) (fun i => (ω i).1.2)} ≠ 0 →
    ∫⁻ Z, G Z ∂(failLaw δ s j lam n) ≤
      (Measure.pi (fun _ : Fin n => (cpLaw δ j).prod (pairParamLaw δ.π δ.ϑ δ.g))
        {ω | IsAllowedCenters d s δ.D δ.ρC δ.ρP δ.C₀ δ.R₀ δ.r δ.ρ₄ δ.c₄ (grpSize d) n
          (fun i => (ω i).1.1) (fun i => (ω i).1.2)})⁻¹ *
      ∫⁻ ω in {ω | IsAllowedCenters d s δ.D δ.ρC δ.ρP δ.C₀ δ.R₀ δ.r δ.ρ₄ δ.c₄ (grpSize d) n
          (fun i => (ω i).1.1) (fun i => (ω i).1.2)},
        (2 : ℝ≥0∞)⁻¹ *
          (G (exactFlowAt (odeField s lam) (-stepH δ.H (grpSize d * n)) (stepH δ.H (grpSize d * n))
              (-stepH δ.H (grpSize d * n))
              (grpConfig (fun i => (ω i).1.1) (fun i => (ω i).1.2) (fun i => groupOrbitOf s
                (lam / (grpSize d * n : ℕ)) (castCfg (by simp [grpSize, hd])
                  (pairCentral s lam (grpSize d * n) (ω i).2))) 0)) +
           G (exactFlowAt (odeField s lam) (-stepH δ.H (grpSize d * n)) (stepH δ.H (grpSize d * n))
              (stepH δ.H (grpSize d * n))
              (grpConfig (fun i => (ω i).1.1) (fun i => (ω i).1.2) (fun i => groupOrbitOf s
                (lam / (grpSize d * n : ℕ)) (castCfg (by simp [grpSize, hd])
                  (pairCentral s lam (grpSize d * n) (ω i).2))) 0)))
        ∂(Measure.pi (fun _ : Fin n => (cpLaw δ j).prod (pairParamLaw δ.π δ.ϑ δ.g))) := by
  intro d s δ hd hsr hδ j lam hlam n G hG hperm hS _
  have hs' : (0 < s ∧ s < d) ∨ (s = 0 ∧ 2 ≤ d) := hsr.imp id (fun h => ⟨h, hd⟩)
  obtain ⟨-, -, -, -, -, -, -, -, -, -, hpair, -⟩ := id hδ
  obtain ⟨-, hπ0, hπ1, -, -, -, hϑ0, hϑ1, -, ε, hcap⟩ := hpair hd
  obtain ⟨-, -, -, -, hg0, -, hg1, -⟩ := hcap
  have := isProbabilityMeasure_pairParamLaw δ.π δ.ϑ δ.g hπ0 hπ1 hϑ0 hϑ1 hg0 hg1
  have := isProbabilityMeasure_cpLaw hδ j
  have hm : 2 = grpSize d := by simp [grpSize, hd]
  obtain ⟨φ', hφ'm, hφφ'⟩ : ∃ φ' : ℝ × Pos d × Pos d × ℝ → Config d (grpSize d), Measurable φ' ∧
      (1 ≤ n → (fun q => castCfg hm (pairCentral s lam (grpSize d * n) q)) =ᵐ[pairParamLaw δ.π δ.ϑ δ.g]
        φ') := by
    by_cases hn : 1 ≤ n
    · have hN : 1 ≤ grpSize d * n := by
        have : 1 ≤ grpSize d := by simp [grpSize, hd]
        nlinarith
      have hφ : AEMeasurable (fun q => castCfg hm (pairCentral s lam (grpSize d * n) q))
          (pairParamLaw δ.π δ.ϑ δ.g) :=
        (FailEnt.measurable_castCfg hm).comp_aemeasurable (hI1M d s δ hd hsr hδ lam hlam _ hN)
      exact ⟨hφ.mk _, hφ.measurable_mk, fun _ => hφ.ae_eq_mk⟩
    · exact ⟨fun _ => 0, measurable_const, fun h => absurd h hn⟩
  have hpi : Measure.pi (fun _ : Fin n => (cpLaw δ j).prod ((pairParamLaw δ.π δ.ϑ δ.g).map
        (fun q => castCfg hm (pairCentral s lam (grpSize d * n) q)))) =
      Measure.pi (fun _ : Fin n => (cpLaw δ j).prod ((pairParamLaw δ.π δ.ϑ δ.g).map φ')) := by
    by_cases hn : 1 ≤ n
    · rw [Measure.map_congr (hφφ' hn)]
    · obtain rfl : n = 0 := by omega
      rw [Measure.pi_of_empty, Measure.pi_of_empty]
  have hae : ∀ᵐ ω ∂(Measure.pi fun _ : Fin n => (cpLaw δ j).prod (pairParamLaw δ.π δ.ϑ δ.g)),
      ∀ i, φ' (ω i).2 = castCfg hm (pairCentral s lam (grpSize d * n) (ω i).2) := by
    rw [ae_all_iff]
    intro i
    have hn : 1 ≤ n := by have := i.pos; omega
    exact (Measure.tendsto_eval_ae_ae
      (μ := fun _ : Fin n => (cpLaw δ j).prod (pairParamLaw δ.π δ.ϑ δ.g)) (i := i)).eventually
      (Measure.quasiMeasurePreserving_snd.ae ((hφφ' hn).mono fun q hq => hq.symm))
  have hH : 0 ≤ stepH δ.H (grpSize d * n) := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hint : internalLaw δ s lam (grpSize d * n) = (pairParamLaw δ.π δ.ϑ δ.g).map
      (fun q => castCfg hm (pairCentral s lam (grpSize d * n) q)) := by
    simp only [internalLaw, hd, dite_true]
  unfold failLaw
  rw [hint, lintegral_failLawGen_map hs' hlam hH (cpLaw δ j) (pairParamLaw δ.π δ.ϑ δ.g) _ φ' hφ'm hpi
    hae _ (measurableSet_allowed_fst hsr _ _ _ _ _ _ _ _ _ _) _
    (groupOrbitOf_apply_zero s _) hG hperm hS]

end KineticRiesz.Impl.LaneG.Failure
