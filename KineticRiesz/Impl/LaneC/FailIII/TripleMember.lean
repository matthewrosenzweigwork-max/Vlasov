module

public import KineticRiesz.Impl.LaneC.FailIII.EndpointOne
public import KineticRiesz.Impl.LaneC.FailIII.PosOne
public import KineticRiesz.Impl.LaneG.FailEntLowerTriple
public import KineticRiesz.LaneG.FailureDataReg

/-!
# th:failure (iii), node Fiii5 (5d, triples `d = 1`): the one-member kernel of the central phase law is `3 f°`

* `Ut s δ b`: the limiting incoming velocity of member `b` as a function of the central phase, set to `0` off `tsupport χ`
  (a measurable function, equal to `tripleU s (meanZeroLift ·) b` on `tsupport χ`, where `χ`-a.e. all the mass lies);
* `triple_kernel_minus`: `∑ b, ∫⁻ Y, ofReal (rC ‖y.1‖ * rP ‖y.2 - Ut b Y‖) ∂(χ dY) = 3 * ofReal (f° y)`;
* `triple_kernel_plus`: the same with the reversed central phase `phaseRev Y` (`χ` is reversal invariant, Lebesgue measure preserved).
Author C (sub-chain (iii)), reviewer B.
-/

set_option autoImplicit false

public section
noncomputable section

namespace KineticRiesz.Impl.LaneC.FailIII

open MeasureTheory Set Filter Topology Metric KineticRiesz KineticRiesz.LaneG
  KineticRiesz.Impl.LaneG.Failure KineticRiesz.Impl.LaneG.FailEnt
open scoped ENNReal

/-- The central-phase law of triples (`d = 1`): Lebesgue measure with density `χ`. -/
@[expose] def muChi (δ : FailData 1) : Measure (Config 1 2) :=
  (volume : Measure (Config 1 2)).withDensity fun Y => ENNReal.ofReal (δ.χ Y)

theorem phaseRev_phaseRev (Y : Config 1 2) : phaseRev (phaseRev Y) = Y := by
  funext a; simp [phaseRev]

theorem measurePreserving_phaseRev : MeasurePreserving phaseRev (volume : Measure (Config 1 2)) volume := by
  have hL : MeasurePreserving (fun z : Phase 1 => (z.1, -z.2)) volume volume := by
    rw [Measure.volume_eq_prod]
    exact (MeasurePreserving.id _).prod (Measure.measurePreserving_neg _)
  exact measurePreserving_pi (fun _ : Fin 2 => (volume : Measure (Phase 1))) (fun _ => volume) fun _ => hL

theorem measurableEmbedding_phaseRev : MeasurableEmbedding (phaseRev : Config 1 2 → Config 1 2) :=
  (MeasurableEquiv.mk ⟨phaseRev, phaseRev, phaseRev_phaseRev, phaseRev_phaseRev⟩
    measurePreserving_phaseRev.measurable measurePreserving_phaseRev.measurable).measurableEmbedding

theorem map_phaseRev_muChi {δ : FailData 1} (hχrev : ∀ Y : Config 1 2, δ.χ (phaseRev Y) = δ.χ Y) :
    (muChi δ).map phaseRev = muChi δ := by
  ext B hB
  rw [Measure.map_apply measurePreserving_phaseRev.measurable hB, muChi,
    withDensity_apply _ (measurePreserving_phaseRev.measurable hB), withDensity_apply _ hB]
  have := measurePreserving_phaseRev.setLIntegral_comp_preimage_emb measurableEmbedding_phaseRev
    (fun Y => ENNReal.ofReal (δ.χ Y)) B
  simpa only [hχrev] using this

theorem lintegral_phaseRev_muChi {δ : FailData 1} (hχrev : ∀ Y : Config 1 2, δ.χ (phaseRev Y) = δ.χ Y)
    (F : Config 1 2 → ℝ≥0∞) : ∫⁻ Y, F (phaseRev Y) ∂(muChi δ) = ∫⁻ Y, F Y ∂(muChi δ) := by
  calc ∫⁻ Y, F (phaseRev Y) ∂(muChi δ) = ∫⁻ Y, F Y ∂((muChi δ).map phaseRev) :=
        (measurableEmbedding_phaseRev.lintegral_map F).symm
    _ = ∫⁻ Y, F Y ∂(muChi δ) := by rw [map_phaseRev_muChi hχrev]

/-- Limiting incoming velocity of member `b`, as a measurable function of the central phase (`0` off `tsupport χ`). -/
@[expose] def Ut (s : ℝ) (δ : FailData 1) (b : Fin 3) (Y : Config 1 2) : Pos 1 :=
  (tsupport δ.χ).indicator (fun Y => tripleU s (meanZeroLift Y) b) Y

theorem Ut_of_mem {s : ℝ} {δ : FailData 1} {b : Fin 3} {Y : Config 1 2} (hY : Y ∈ tsupport δ.χ) :
    Ut s δ b Y = tripleU s (meanZeroLift Y) b := by
  simp [Ut, hY]

theorem measurable_Ut {s : ℝ} {δ : FailData 1} (hReg : IsFailData1Reg 1 s δ) (b : Fin 3) :
    Measurable (Ut s δ b) := by
  classical
  have : Ut s δ b = (tsupport δ.χ).piecewise (fun Y => tripleU s (meanZeroLift Y) b) 0 := by
    funext Y; simp [Ut, Set.piecewise_eq_indicator]
  rw [this]
  exact (hReg b).measurable_piecewise continuousOn_const (isClosed_tsupport _).measurableSet

theorem ae_muChi_mem {δ : FailData 1} (hχm : Measurable δ.χ) : ∀ᵐ Y ∂(muChi δ), Y ∈ tsupport δ.χ := by
  rw [muChi, ae_withDensity_iff hχm.ennreal_ofReal]
  refine ae_of_all _ fun Y hY => subset_tsupport _ ?_
  intro h0
  exact hY (by rw [h0, ENNReal.ofReal_zero])

theorem triple_kernel_minus {s : ℝ} {δ : FailData 1} (hδ : IsFailData 1 s δ)
    (hReg : IsFailData1Reg 1 s δ) (y : Phase 1) :
    ∑ b : Fin 3, ∫⁻ Y, ENNReal.ofReal (δ.rC ‖y.1‖ * δ.rP ‖y.2 - Ut s δ b Y‖) ∂(muChi δ) =
      3 * ENNReal.ofReal (failF δ s y) := by
  obtain ⟨hχc, hχ0, hχ1, hχs⟩ := chi_facts (rfl : (1 : ℕ) = 1) hδ
  have hδ' := hδ
  obtain ⟨-, -, hCs, hPs, hCpos, hC0, hPpos, hP0, -⟩ := hδ'
  have hrC0 : 0 ≤ δ.rC ‖y.1‖ := rC_nonneg hδ y.1
  have hrP0 : ∀ v : Pos 1, 0 ≤ δ.rP ‖v‖ := rP_nonneg hδ
  have hPsupp := hasCompactSupport_rad_norm (d := 1) hP0
  obtain ⟨B, hB⟩ := hPs.continuous.bounded_above_of_compact_support hPsupp
  have hχi : Integrable δ.χ := Integrable.of_integral_ne_zero (by rw [hχ1]; exact one_ne_zero)
  have hUm := measurable_Ut hReg
  have hχm : Measurable δ.χ := hχc.measurable
  -- the integrals `I_b` of `failF`, as `lintegral`s against `χ dY`
  have hmeasP : ∀ b : Fin 3, Measurable fun Y : Config 1 2 => δ.rP ‖y.2 - Ut s δ b Y‖ := fun b =>
    hPs.continuous.measurable.comp (measurable_const.sub (hUm b))
  have hI : ∀ b : Fin 3, ENNReal.ofReal (∫ Y, δ.rP ‖y.2 - tripleU s (meanZeroLift Y) b‖ * δ.χ Y) =
      ∫⁻ Y, ENNReal.ofReal (δ.rP ‖y.2 - Ut s δ b Y‖) ∂(muChi δ) := by
    intro b
    have hpt : ∀ Y : Config 1 2, δ.rP ‖y.2 - tripleU s (meanZeroLift Y) b‖ * δ.χ Y =
        δ.rP ‖y.2 - Ut s δ b Y‖ * δ.χ Y := by
      intro Y
      by_cases hY : Y ∈ tsupport δ.χ
      · rw [Ut_of_mem hY]
      · have : δ.χ Y = 0 := image_eq_zero_of_notMem_tsupport hY
        simp [this]
    simp_rw [hpt]
    have hint : Integrable fun Y => δ.rP ‖y.2 - Ut s δ b Y‖ * δ.χ Y := by
      refine Integrable.mono' (hχi.const_mul B)
        ((hmeasP b).mul hχm).aestronglyMeasurable (Eventually.of_forall fun Y => ?_)
      rw [Real.norm_of_nonneg (mul_nonneg (hrP0 _) (hχ0 Y))]
      exact mul_le_mul_of_nonneg_right ((le_abs_self _).trans (by simpa using hB _)) (hχ0 Y)
    rw [ofReal_integral_eq_lintegral_ofReal hint
      (Eventually.of_forall fun Y => mul_nonneg (hrP0 _) (hχ0 Y)), muChi,
      lintegral_withDensity_eq_lintegral_mul _ hχm.ennreal_ofReal (hmeasP b).ennreal_ofReal]
    refine lintegral_congr fun Y => ?_
    simp only [Pi.mul_apply]
    rw [ENNReal.ofReal_mul (hrP0 _), mul_comm]
  have hK : ∀ b : Fin 3, ∫⁻ Y, ENNReal.ofReal (δ.rC ‖y.1‖ * δ.rP ‖y.2 - Ut s δ b Y‖) ∂(muChi δ) =
      ENNReal.ofReal (δ.rC ‖y.1‖) *
        ENNReal.ofReal (∫ Y, δ.rP ‖y.2 - tripleU s (meanZeroLift Y) b‖ * δ.χ Y) := by
    intro b
    rw [hI b]
    simp_rw [ENNReal.ofReal_mul hrC0]
    exact lintegral_const_mul _ (hmeasP b).ennreal_ofReal
  simp only [hK]
  have hnn : ∀ b : Fin 3, 0 ≤ ∫ Y, δ.rP ‖y.2 - tripleU s (meanZeroLift Y) b‖ * δ.χ Y := fun b =>
    integral_nonneg fun Y => mul_nonneg (hrP0 _) (hχ0 Y)
  rw [← Finset.mul_sum, ← ENNReal.ofReal_sum_of_nonneg fun b _ => hnn b, ← ENNReal.ofReal_mul hrC0,
    failF_one, ← ENNReal.ofReal_ofNat 3, ← ENNReal.ofReal_mul (by norm_num)]
  congr 1
  ring

theorem triple_kernel_plus {s : ℝ} {δ : FailData 1} (hδ : IsFailData 1 s δ)
    (hReg : IsFailData1Reg 1 s δ) (y : Phase 1) :
    ∑ b : Fin 3, ∫⁻ Y, ENNReal.ofReal (δ.rC ‖y.1‖ * δ.rP ‖y.2 - Ut s δ b (phaseRev Y)‖) ∂(muChi δ) =
      3 * ENNReal.ofReal (failF δ s y) := by
  have hδ' := hδ
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, htri, -⟩ := hδ'
  obtain ⟨-, -, -, -, -, hχrev, -⟩ := htri rfl
  have h1 : ∀ b : Fin 3, ∫⁻ Y, ENNReal.ofReal (δ.rC ‖y.1‖ * δ.rP ‖y.2 - Ut s δ b (phaseRev Y)‖) ∂(muChi δ) =
      ∫⁻ Y, ENNReal.ofReal (δ.rC ‖y.1‖ * δ.rP ‖y.2 - Ut s δ b Y‖) ∂(muChi δ) := fun b =>
    lintegral_phaseRev_muChi hχrev (fun Y => ENNReal.ofReal (δ.rC ‖y.1‖ * δ.rP ‖y.2 - Ut s δ b Y‖))
  simp only [h1]
  exact triple_kernel_minus hδ hReg y

end KineticRiesz.Impl.LaneC.FailIII
