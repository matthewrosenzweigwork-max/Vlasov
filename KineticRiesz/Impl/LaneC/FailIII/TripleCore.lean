module

public import KineticRiesz.Impl.LaneC.FailIII.PairCore
public import KineticRiesz.Impl.LaneC.FailIII.TripleMember
public import KineticRiesz.Impl.LaneC.FailIII.BranchTriple
public import KineticRiesz.Impl.LaneC.FailIII.BranchTriplePlus
public import KineticRiesz.Impl.LaneG.FailEntTripleDens

/-!
# th:failure (iii), node Fiii5 (5e, triples `d = 1`): the per-selection bound

The triple analogue of `PairCore.pair_per_g`: `failMix_map_le_sepOff` (E1+E2), `branch_triple_minus/plus`, the `phaseMap (srcS 1)` change of
variables, and `sum_branch_le_gen` with the central-phase kernel `TripleMember.triple_kernel_minus/plus` (`M = 3`, `Yinv_tripleInt`, `phaseRev`).
Author C (sub-chain (iii)), reviewer B.
-/

set_option autoImplicit false

public section
noncomputable section

namespace KineticRiesz.Impl.LaneC.FailIII

open MeasureTheory ProbabilityTheory Set Filter Metric KineticRiesz KineticRiesz.LaneG
  KineticRiesz.Impl.LaneG.Failure KineticRiesz.Impl.LaneG.FailEnt KineticRiesz.Impl.LaneD.FailTriple
open scoped ENNReal NNReal

theorem internalLaw_one_eq {s : ℝ} (δ : FailData 1) (lam : ℝ) (N : ℕ) :
    internalLaw δ s lam N = (muChi δ).map (tripleInt s lam N) := by
  rw [internalLaw_one]; rfl

theorem measurable_failF_one {s : ℝ} {δ : FailData 1} (hδ : IsFailData 1 s δ)
    (hReg : IsFailData1Reg 1 s δ) : Measurable (failF δ s) := by
  have hδ' := hδ
  obtain ⟨-, -, hCs, hPs, -⟩ := hδ'
  have hUm := measurable_Ut hReg
  have hχm : Measurable δ.χ := (chi_facts (rfl : (1 : ℕ) = 1) hδ).1.measurable
  have hI : ∀ (b : Fin 3) (z : Phase 1), ∫ Y, δ.rP ‖z.2 - tripleU s (meanZeroLift Y) b‖ * δ.χ Y =
      ∫ Y, δ.rP ‖z.2 - Ut s δ b Y‖ * δ.χ Y := by
    intro b z
    refine integral_congr_ae (Eventually.of_forall fun Y => ?_)
    by_cases hY : Y ∈ tsupport δ.χ
    · simp only [Ut_of_mem hY]
    · have : δ.χ Y = 0 := image_eq_zero_of_notMem_tsupport hY
      simp [this]
  have hF : failF δ s = fun z : Phase 1 => δ.rC ‖z.1‖ *
      ((3 : ℝ)⁻¹ * ∑ b : Fin 3, ∫ Y, δ.rP ‖z.2 - Ut s δ b Y‖ * δ.χ Y) := by
    funext z
    rw [failF_one]
    simp only [hI]
  rw [hF]
  refine (hCs.continuous.measurable.comp measurable_fst).mul (measurable_const.mul ?_)
  refine Finset.measurable_sum _ fun b _ => ?_
  have hjoint : Measurable fun p : Phase 1 × Config 1 2 => δ.rP ‖p.1.2 - Ut s δ b p.2‖ * δ.χ p.2 :=
    (hPs.continuous.measurable.comp ((measurable_snd.comp measurable_fst).sub
      ((hUm b).comp measurable_snd))).mul (hχm.comp measurable_snd)
  haveI h1 : SigmaFinite (volume : Measure (Phase 1)) := Measure.prod.instSigmaFinite
  haveI h2 : SigmaFinite (volume : Measure (Config 1 2)) := inferInstance
  have hsm := StronglyMeasurable.integral_prod_right' (ν := (volume : Measure (Config 1 2)))
    hjoint.stronglyMeasurable
  exact hsm.measurable

theorem triple_per_g {s : ℝ} (hs : 0 < s) (hs1 : s < 1) {δ : FailData 1} (hδ : IsFailData 1 s δ)
    (hReg : IsFailData1Reg 1 s δ) (hDisp : IsFailData1Disp s δ) {lam : ℝ} (hlam : 0 < lam) {mm : ℝ≥0}
    (hmm : 1 < mm) (k j : ℕ) {ε₀ ε₁ : ℝ} (hε₀ : 0 < ε₀) (hε₁ : 0 < ε₁) :
    ∀ᶠ n : ℕ in atTop, ∀ g : Fin k → Fin n, Function.Injective g → ∀ B : Set (Config 1 k),
      MeasurableSet B →
      ENNReal.ofReal (1 - ε₀) *
          ∑ a : Fin k → Fin (grpSize 1), ((failMix δ s j lam n).map (pick (secIdx g a))) B ≤
        (ENNReal.ofReal (((∫ x in closedBall (0 : Pos 1) (radIn j δ.ρC), δ.rC ‖x‖) *
            (∫ x in closedBall (0 : Pos 1) (radIn j δ.ρP), δ.rP ‖x‖))⁻¹) ^ k *
          (ENNReal.ofReal (1 + ε₁) ^ k * (mm : ℝ≥0∞))) * (grpSize 1 : ℝ≥0∞) ^ k *
          prodLaw (failF δ s) k B := by
  classical
  have hm : grpSize 1 = 3 := by simp [grpSize]
  have hs' : (0 < s ∧ s < ((1 : ℕ) : ℝ)) ∨ (s = 0 ∧ 2 ≤ 1) := Or.inl ⟨hs, by simpa using hs1⟩
  haveI hprob : ∀ N, IsProbabilityMeasure (internalLaw δ s lam N) := fun N =>
    isProbabilityMeasure_internalLaw hs' hδ lam N
  have hθ : ∀ N : ℕ, ∀ᵐ X ∂(internalLaw δ s lam N), ∃ Y ∈ tsupport δ.χ, castCfg hm X = tripleInt s lam N Y :=
    fun N => by
      filter_upwards [ae_internalLaw_mem_tripleInt hδ lam N] with X hX
      obtain ⟨Y, hY, rfl⟩ := hX
      exact ⟨Y, hY, rfl⟩
  have hδ' := hδ
  obtain ⟨-, -, hCs, hPs, -⟩ := hδ'
  have hδ'' := hδ
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, htri, -⟩ := hδ''
  obtain ⟨-, -, -, -, -, hχrev, -⟩ := htri rfl
  obtain ⟨hχc, hχ0, hχ1, hχs⟩ := chi_facts (rfl : (1 : ℕ) = 1) hδ
  have hχm : Measurable δ.χ := hχc.measurable
  have hfpd := failF_triple_isProbDensity_of_reg (rfl : (1 : ℕ) = 1) hδ hReg
  have hfm := measurable_failF_one hδ hReg
  have hcm : Measurable fun y : Phase 1 => ENNReal.ofReal (failF δ s y) :=
    ENNReal.measurable_ofReal.comp hfm
  filter_upwards [failMix_map_le_sepOff hs' hδ hlam j k hε₀ (α := Config 1 k),
    branch_triple_minus hm hs hs1 hδ hReg hDisp hlam hmm k j hε₁ (internalLaw δ s lam) hθ,
    branch_triple_plus hm hs hs1 hδ hReg hDisp hlam hmm k j hε₁ (internalLaw δ s lam) hθ,
    eventually_ge_atTop 1] with n hn hm1 hm2 hn1
  intro g hg B hB
  set C₁ : ℝ≥0∞ := ENNReal.ofReal (((∫ x in closedBall (0 : Pos 1) (radIn j δ.ρC), δ.rC ‖x‖) *
            (∫ x in closedBall (0 : Pos 1) (radIn j δ.ρP), δ.rP ‖x‖))⁻¹) ^ k with hC₁
  set C₂ : ℝ≥0∞ := ENNReal.ofReal (1 + ε₁) ^ k * (mm : ℝ≥0∞) with hC₂
  have hC₁t : C₁ ≠ ∞ := ENNReal.pow_ne_top ENNReal.ofReal_ne_top
  have hC₂t : C₂ ≠ ∞ := ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.ofReal_ne_top) ENNReal.coe_ne_top
  set N := grpSize 1 * n with hN
  have hN0 : 0 < N := by
    rw [hN, hm]; omega
  set μ := muChi δ with hμ
  haveI : IsProbabilityMeasure μ :=
    KineticRiesz.Impl.LaneG.FailEnt.isProbabilityMeasure_withDensity_ofReal (volume : Measure (Config 1 2)) hχ0 hχ1
  set G : Config 1 2 → Config 1 (grpSize 1) := tripleInt s lam N with hG
  have hmeas : AEMeasurable G μ := (continuous_tripleInt s lam N).measurable.aemeasurable
  have hint : internalLaw δ s lam N = μ.map G := internalLaw_one_eq δ lam N
  have hUm := measurable_Ut hReg
  set Φm : Fin 3 → Config 1 2 → Phase 1 → ℝ≥0∞ := fun b Y y =>
    ENNReal.ofReal (δ.rC ‖y.1‖ * δ.rP ‖y.2 - Ut s δ b Y‖) with hΦm
  set Φp : Fin 3 → Config 1 2 → Phase 1 → ℝ≥0∞ := fun b Y y =>
    ENNReal.ofReal (δ.rC ‖y.1‖ * δ.rP ‖y.2 - Ut s δ b (phaseRev Y)‖) with hΦp
  have hΦmm : ∀ b, Measurable (Function.uncurry (Φm b)) := fun b =>
    measurable_kernel_uncurry hCs.continuous hPs.continuous (Ut s δ b) (hUm b)
  have hΦpm : ∀ b, Measurable (Function.uncurry (Φp b)) := fun b =>
    measurable_kernel_uncurry hCs.continuous hPs.continuous (fun Y => Ut s δ b (phaseRev Y))
      ((hUm b).comp measurePreserving_phaseRev.measurable)
  set Ξm : Fin 3 → Config 1 (grpSize 1) → Phase 1 → ℝ≥0∞ := fun b θ y =>
    ENNReal.ofReal (δ.rC ‖y.1‖ * δ.rP ‖y.2 -
      tripleU s (meanZeroLift (Yinv s lam N (castCfg hm θ))) b‖) with hΞm
  set Ξp : Fin 3 → Config 1 (grpSize 1) → Phase 1 → ℝ≥0∞ := fun b θ x =>
    ENNReal.ofReal (δ.rC ‖srcS 1 x.1‖ * δ.rP ‖srcS 1 x.2 +
      tripleU s (velRevL (meanZeroLift (Yinv s lam N (castCfg hm θ)))) b‖) with hΞp
  have hYinv : ∀ Y : Config 1 2, Yinv s lam N (castCfg hm (G Y)) = Y := fun Y =>
    Yinv_tripleInt hlam hN0 Y
  have haeM : ∀ᵐ Y ∂μ, ∀ b y, Ξm b (G Y) y = Φm b Y y := by
    filter_upwards [ae_muChi_mem hχm] with Y hY b y
    simp only [hΞm, hΦm, hYinv, Ut_of_mem hY]
  have haeP : ∀ᵐ Y ∂μ, ∀ b y, Ξp b (G Y) y = Φp b Y y := by
    filter_upwards [ae_muChi_mem hχm] with Y hY b y
    have hrev : tripleU s (velRevL (meanZeroLift Y)) b = Ut s δ b (phaseRev Y) := by
      rw [← meanZeroLift_phaseRev, Ut_of_mem (phaseRev_mem_tsupport hχrev hY)]
    simp only [hΞp, hΦp, hYinv, hrev, srcS_one, norm_neg]
    rw [neg_add_eq_sub, norm_sub_rev]
  have hAm := sum_branch_le_gen μ hmeas k 3 hC₁t hC₂t Ξm Φm hΦmm haeM
    (fun y => ENNReal.ofReal (failF δ s y)) hcm 3 (fun y => triple_kernel_minus hδ hReg y) hB
  have hAp := sum_branch_le_gen μ hmeas k 3 hC₁t hC₂t Ξp Φp hΦpm haeP
    (fun y => ENNReal.ofReal (failF δ s y)) hcm 3 (fun y => triple_kernel_plus hδ hReg y) hB
  have hPL : prodLaw (failF δ s) k B =
      ∫⁻ ys in B, ∏ l, ENNReal.ofReal (failF δ s (ys l)) ∂(volume : Measure (Config 1 k)) :=
    prodLaw_apply hfpd.1 hfm k hB
  have hper : ∀ a : Fin k → Fin 3,
      ENNReal.ofReal (1 - ε₀) * ((failMix δ s j lam n).map
          (pick (secIdx g (fun l => Fin.cast hm.symm (a l))))) B ≤
        2⁻¹ * ((∫⁻ θs, C₁ * (C₂ * ∫⁻ y in B, ∏ l, Ξm (a l) (θs l) (y l)
              ∂(volume : Measure (Config 1 k))) ∂(Measure.pi fun _ : Fin k => internalLaw δ s lam N)) +
          ∫⁻ θs, C₁ * (C₂ * ∫⁻ y in B, ∏ l, Ξp (a l) (θs l) (y l)
              ∂(volume : Measure (Config 1 k))) ∂(Measure.pi fun _ : Fin k => internalLaw δ s lam N)) := by
    intro a
    have hsel := @hn (fun i : Fin n => ∃ l, g l = i) (Classical.decPred _) (@card_sel_le n k g (Classical.decPred _))
      (pick (secIdx g (fun l => Fin.cast hm.symm (a l)))) (measurable_pick _) B hB
    refine hsel.trans ?_
    gcongr
    · exact hm1 g hg a B hB
    · have := hm2 g hg a (phaseMap (srcS 1) ⁻¹' B) (measurableSet_phaseMap_preimage _ hB)
      refine this.trans (le_of_eq ?_)
      refine lintegral_congr fun θs => ?_
      rw [lintegral_phaseMap_preimage (srcS 1) (srcS_srcS 1)]
      rfl
  simp only [hint] at hper
  have hsum : ∑ a' : Fin k → Fin (grpSize 1), ((failMix δ s j lam n).map (pick (secIdx g a'))) B =
      ∑ a : Fin k → Fin 3, ((failMix δ s j lam n).map
        (pick (secIdx g (fun l => Fin.cast hm.symm (a l))))) B :=
    sum_cast hm (fun a' => ((failMix δ s j lam n).map (pick (secIdx g a'))) B)
  have h3k : (grpSize 1 : ℝ≥0∞) = 3 := by rw [hm]; norm_num
  rw [hsum, Finset.mul_sum, h3k]
  calc ∑ a : Fin k → Fin 3, ENNReal.ofReal (1 - ε₀) * ((failMix δ s j lam n).map
          (pick (secIdx g (fun l => Fin.cast hm.symm (a l))))) B
      ≤ ∑ a : Fin k → Fin 3, 2⁻¹ * ((∫⁻ θs, C₁ * (C₂ * ∫⁻ y in B, ∏ l, Ξm (a l) (θs l) (y l)
              ∂(volume : Measure (Config 1 k))) ∂(Measure.pi fun _ : Fin k => μ.map G)) +
          ∫⁻ θs, C₁ * (C₂ * ∫⁻ y in B, ∏ l, Ξp (a l) (θs l) (y l)
              ∂(volume : Measure (Config 1 k))) ∂(Measure.pi fun _ : Fin k => μ.map G)) :=
        Finset.sum_le_sum fun a _ => hper a
    _ = 2⁻¹ * ((∑ a : Fin k → Fin 3, ∫⁻ θs, C₁ * (C₂ * ∫⁻ y in B, ∏ l, Ξm (a l) (θs l) (y l)
              ∂(volume : Measure (Config 1 k))) ∂(Measure.pi fun _ : Fin k => μ.map G)) +
          ∑ a : Fin k → Fin 3, ∫⁻ θs, C₁ * (C₂ * ∫⁻ y in B, ∏ l, Ξp (a l) (θs l) (y l)
              ∂(volume : Measure (Config 1 k))) ∂(Measure.pi fun _ : Fin k => μ.map G)) := by
        rw [← Finset.mul_sum, Finset.sum_add_distrib]
    _ ≤ 2⁻¹ * (C₁ * (C₂ * (3 ^ k * ∫⁻ y in B, ∏ l, ENNReal.ofReal (failF δ s (y l))
              ∂(volume : Measure (Config 1 k)))) +
          C₁ * (C₂ * (3 ^ k * ∫⁻ y in B, ∏ l, ENNReal.ofReal (failF δ s (y l))
              ∂(volume : Measure (Config 1 k))))) := by gcongr
    _ = C₁ * C₂ * 3 ^ k * prodLaw (failF δ s) k B := by
        rw [hPL, ← two_mul, ← mul_assoc, ENNReal.inv_mul_cancel two_ne_zero (by norm_num), one_mul]
        ring

end KineticRiesz.Impl.LaneC.FailIII
