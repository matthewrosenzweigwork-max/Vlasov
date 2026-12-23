module

public import KineticRiesz.LaneG.PolarLaw
public import KineticRiesz.LaneG.Sec5Symmetry
public import KineticRiesz.Impl.LaneG.FailEntPairDens
public import KineticRiesz.Impl.LaneG.FailEntLowerTriple
public import KineticRiesz.Impl.LaneC.FailIII.EndpointClose
public import KineticRiesz.LaneG.FailureLawData
public import KineticRiesz.Impl.LaneC.FailIII.EndpointClose

/-!
# th:failure (iii), node Fiii5 (5d, pairs): the law of `q.1 • q.2.1` under the pair parameters is the `p n₋` law

`lintegral_capLawPlus`: integrals against G's `capLawPlus π g` (the law of `p n₋`, polar form) are the
iterated integrals against the `π`-density and the cap law (`π` supported in `(0, ∞)`).
`lintegral_pairParamLaw_minus/plus`: the same for `q.1 • q.2.1` and `q.1 • srcS q.2.2.1` under `pairParamLaw`.
Author C (sub-chain (iii)), reviewer B.
-/

set_option autoImplicit false

public section
noncomputable section

namespace KineticRiesz.Impl.LaneC.FailIII

open MeasureTheory Set Filter Metric KineticRiesz KineticRiesz.LaneG KineticRiesz.Impl.LaneG.FailEnt KineticRiesz.Impl.LaneG.Failure
open scoped ENNReal

variable {d : ℕ}

/-- The cap law of `n₋` on the ambient space. -/
@[expose] def capN (g : Pos d → ℝ) : Measure (Pos d) :=
  (((volume : Measure (Pos d)).toSphere).withDensity fun n => ENNReal.ofReal (g n)).map Subtype.val

theorem lintegral_Ioi_withDensity {π : ℝ → ℝ} (hπm : Measurable π) (hπpos : ∀ r, π r ≠ 0 → 0 < r)
    {G : ℝ → ℝ≥0∞} (hG : Measurable G) :
    ∫⁻ r : Ioi (0 : ℝ), G r ∂(((volume : Measure ℝ).comap (Subtype.val : Ioi (0 : ℝ) → ℝ)).withDensity
        fun r => ENNReal.ofReal (π r)) =
      ∫⁻ x, G x ∂((volume : Measure ℝ).withDensity fun x => ENNReal.ofReal (π x)) := by
  have hπ : Measurable fun x : ℝ => ENNReal.ofReal (π x) := ENNReal.measurable_ofReal.comp hπm
  have hπ' : Measurable fun r : Ioi (0 : ℝ) => ENNReal.ofReal (π r) :=
    hπ.comp measurable_subtype_coe
  have e1 : ∫⁻ r : Ioi (0 : ℝ), G r ∂(((volume : Measure ℝ).comap (Subtype.val : Ioi (0 : ℝ) → ℝ)).withDensity
        fun r => ENNReal.ofReal (π r)) =
      ∫⁻ r : Ioi (0 : ℝ), ((fun r : Ioi (0 : ℝ) => ENNReal.ofReal (π r)) * fun r : Ioi (0 : ℝ) => G r) r
        ∂((volume : Measure ℝ).comap (Subtype.val : Ioi (0 : ℝ) → ℝ)) :=
    lintegral_withDensity_eq_lintegral_mul _ hπ' (hG.comp measurable_subtype_coe)
  have e2 := lintegral_withDensity_eq_lintegral_mul (volume : Measure ℝ) hπ hG
  rw [e1, e2]
  have := lintegral_subtype_comap (μ := (volume : Measure ℝ)) (s := Ioi (0 : ℝ)) measurableSet_Ioi
    (fun x => (ENNReal.ofReal (π x)) * G x)
  simp only [Pi.mul_apply] at this ⊢
  rw [this]
  refine setLIntegral_eq_of_support_subset ?_
  intro x hx
  by_contra h0
  rw [mem_Ioi, not_lt] at h0
  apply hx
  have : π x = 0 := by
    by_contra hne
    exact absurd (hπpos x hne) (not_lt.2 h0)
  simp [this]

theorem lintegral_capLawPlus {π : ℝ → ℝ} {g : Pos d → ℝ} (hπm : Measurable π)
    (hπpos : ∀ r, π r ≠ 0 → 0 < r) (hgm : Measurable g) {F : Pos d → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ u, F u ∂(capLawPlus π g) =
      ∫⁻ x, ∫⁻ n, F (x • n) ∂(capN g) ∂((volume : Measure ℝ).withDensity fun x => ENNReal.ofReal (π x)) := by
  have hm : Measurable fun q : sphere (0 : Pos d) 1 × Ioi (0 : ℝ) => (q.2 : ℝ) • (q.1 : Pos d) :=
    ((continuous_subtype_val.comp continuous_snd).smul (continuous_subtype_val.comp continuous_fst)).measurable
  have hG1 : Measurable fun n : sphere (0 : Pos d) 1 => ENNReal.ofReal (g n) :=
    ENNReal.measurable_ofReal.comp (hgm.comp measurable_subtype_coe)
  have hlam0 : (volume : Measure ℝ).comap (Subtype.val : Ioi (0 : ℝ) → ℝ) = Measure.volumeIoiPow 0 := by
    simp only [Measure.volumeIoiPow, pow_zero, ENNReal.ofReal_one]
    exact (withDensity_one).symm
  have : SFinite ((volume : Measure ℝ).comap (Subtype.val : Ioi (0 : ℝ) → ℝ)) := by
    rw [hlam0]; infer_instance
  rw [capLawPlus, lintegral_map hF hm]
  have e3 : ∫⁻ q : sphere (0 : Pos d) 1 × Ioi (0 : ℝ), F ((q.2 : ℝ) • (q.1 : Pos d)) ∂(
      (((volume : Measure (Pos d)).toSphere).withDensity fun n => ENNReal.ofReal (g n)).prod
        (((volume : Measure ℝ).comap (Subtype.val : Ioi (0 : ℝ) → ℝ)).withDensity
          fun r => ENNReal.ofReal (π r))) =
      ∫⁻ n, ∫⁻ r : Ioi (0 : ℝ), F ((r : ℝ) • (n : Pos d)) ∂(((volume : Measure ℝ).comap
        (Subtype.val : Ioi (0 : ℝ) → ℝ)).withDensity fun r => ENNReal.ofReal (π r))
        ∂(((volume : Measure (Pos d)).toSphere).withDensity fun n => ENNReal.ofReal (g n)) :=
    lintegral_prod (fun q : sphere (0 : Pos d) 1 × Ioi (0 : ℝ) => F ((q.2 : ℝ) • (q.1 : Pos d)))
      (hF.comp hm).aemeasurable
  rw [e3]
  have h1 : ∀ n : sphere (0 : Pos d) 1, ∫⁻ r : Ioi (0 : ℝ), F ((r : ℝ) • (n : Pos d)) ∂(((volume : Measure ℝ).comap
      (Subtype.val : Ioi (0 : ℝ) → ℝ)).withDensity fun r => ENNReal.ofReal (π r)) =
      ∫⁻ x, F (x • (n : Pos d)) ∂((volume : Measure ℝ).withDensity fun x => ENNReal.ofReal (π x)) :=
    fun n => lintegral_Ioi_withDensity hπm hπpos (G := fun x => F (x • (n : Pos d)))
      (hF.comp (measurable_id.smul_const _))
  simp only [h1]
  have hmm : Measurable (Function.uncurry fun (n : sphere (0 : Pos d) 1) (x : ℝ) => F (x • (n : Pos d))) :=
    hF.comp (measurable_snd.smul (measurable_subtype_coe.comp measurable_fst))
  rw [lintegral_lintegral_swap hmm.aemeasurable]
  refine lintegral_congr fun x => ?_
  rw [capN]
  exact (lintegral_map (f := fun n : Pos d => F (x • n)) (hF.comp (measurable_id.const_smul x))
    measurable_subtype_coe).symm

theorem lintegral_prod_fst_of_prob {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] (μ : Measure α)
    (ν : Measure β) [SFinite μ] [SFinite ν] [IsProbabilityMeasure ν] {f : α → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ p, f p.1 ∂(μ.prod ν) = ∫⁻ a, f a ∂μ := by
  have := lintegral_prod (μ := μ) (ν := ν) (fun p : α × β => f p.1) (hf.comp measurable_fst).aemeasurable
  rw [this]
  simp [lintegral_const]

theorem lintegral_prod_snd_of_prob {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] (μ : Measure α)
    (ν : Measure β) [SFinite μ] [SFinite ν] [IsProbabilityMeasure μ] {f : β → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ p, f p.2 ∂(μ.prod ν) = ∫⁻ b, f b ∂ν := by
  have := lintegral_prod (μ := μ) (ν := ν) (fun p : α × β => f p.2) (hf.comp measurable_snd).aemeasurable
  rw [this]
  simp [lintegral_const]

theorem lintegral_prod_prod_fst {α β γ : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace γ] (μ : Measure α) (ν₁ : Measure β) (ν₂ : Measure γ) [SFinite μ] [SFinite ν₁]
    [SFinite ν₂] [IsProbabilityMeasure ν₂] (G : α → β → ℝ≥0∞) (hG : Measurable (Function.uncurry G)) :
    ∫⁻ q : α × β × γ, G q.1 q.2.1 ∂(μ.prod (ν₁.prod ν₂)) = ∫⁻ a, ∫⁻ b, G a b ∂ν₁ ∂μ := by
  have hm : Measurable fun q : α × β × γ => G q.1 q.2.1 :=
    hG.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd))
  rw [lintegral_prod (μ := μ) (ν := ν₁.prod ν₂) (fun q : α × β × γ => G q.1 q.2.1) hm.aemeasurable]
  refine lintegral_congr fun a => ?_
  exact lintegral_prod_fst_of_prob ν₁ ν₂ (f := fun b => G a b) (hG.comp measurable_prodMk_left)

theorem lintegral_prod_prod_prod_snd {α β γ δ : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace γ] [MeasurableSpace δ] (μ : Measure α) (ν₁ : Measure β) (ν₂ : Measure γ)
    (ν₃ : Measure δ) [SFinite μ] [SFinite ν₁] [SFinite ν₂] [SFinite ν₃] [IsProbabilityMeasure ν₁]
    [IsProbabilityMeasure ν₃] (G : α → γ → ℝ≥0∞) (hG : Measurable (Function.uncurry G)) :
    ∫⁻ q : α × β × γ × δ, G q.1 q.2.2.1 ∂(μ.prod (ν₁.prod (ν₂.prod ν₃))) = ∫⁻ a, ∫⁻ c, G a c ∂ν₂ ∂μ := by
  have hm : Measurable fun q : α × β × γ × δ => G q.1 q.2.2.1 :=
    hG.comp (measurable_fst.prodMk (measurable_fst.comp (measurable_snd.comp measurable_snd)))
  rw [lintegral_prod (μ := μ) (ν := ν₁.prod (ν₂.prod ν₃))
    (fun q : α × β × γ × δ => G q.1 q.2.2.1) hm.aemeasurable]
  refine lintegral_congr fun a => ?_
  have h1 := lintegral_prod_snd_of_prob ν₁ (ν₂.prod ν₃) (f := fun w : γ × δ => G a w.1)
    ((hG.comp measurable_prodMk_left).comp measurable_fst)
  have h2 := lintegral_prod_fst_of_prob ν₂ ν₃ (f := fun c => G a c) (hG.comp measurable_prodMk_left)
  exact h1.trans h2

theorem srcS_srcS (d : ℕ) (x : Pos d) : srcS d (srcS d x) = x := isSec5Symmetry_srcS d x

/-- The three probability factors of `pairParamLaw`. -/
theorem pairParamLaw_probs {π ϑ : ℝ → ℝ} {g : Pos d → ℝ} (hπ0 : ∀ x, 0 ≤ π x) (hπ1 : ∫ x, π x = 1)
    (hϑ0 : ∀ x, 0 ≤ ϑ x) (hϑ1 : ∫ x, ϑ x = 1) (hg0 : ∀ x, 0 ≤ g x)
    (hg1 : ∫ x, g x ∂((volume : Measure (Pos d)).toSphere) = 1) :
    IsProbabilityMeasure ((volume : Measure ℝ).withDensity fun x => ENNReal.ofReal (π x)) ∧
    IsProbabilityMeasure ((volume : Measure ℝ).withDensity fun x => ENNReal.ofReal (ϑ x)) ∧
    IsProbabilityMeasure (capN g) := by
  refine ⟨KineticRiesz.Impl.LaneG.FailEnt.isProbabilityMeasure_withDensity_ofReal (volume : Measure ℝ) hπ0 hπ1,
    KineticRiesz.Impl.LaneG.FailEnt.isProbabilityMeasure_withDensity_ofReal (volume : Measure ℝ) hϑ0 hϑ1, ?_⟩
  have hG := KineticRiesz.Impl.LaneG.FailEnt.isProbabilityMeasure_withDensity_ofReal ((volume : Measure (Pos d)).toSphere)
    (f := fun n => g n) (fun x => hg0 x) hg1
  exact (Measure.isProbabilityMeasure_map_iff measurable_subtype_coe.aemeasurable).2 hG

theorem lintegral_pairParamLaw_minus {π ϑ : ℝ → ℝ} {g : Pos d → ℝ} (hπm : Measurable π)
    (hπpos : ∀ r, π r ≠ 0 → 0 < r) (hgm : Measurable g) (hπ0 : ∀ x, 0 ≤ π x) (hπ1 : ∫ x, π x = 1)
    (hϑ0 : ∀ x, 0 ≤ ϑ x) (hϑ1 : ∫ x, ϑ x = 1) (hg0 : ∀ x, 0 ≤ g x)
    (hg1 : ∫ x, g x ∂((volume : Measure (Pos d)).toSphere) = 1) {F : Pos d → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ q, F (q.1 • q.2.1) ∂(pairParamLaw π ϑ g) = ∫⁻ u, F u ∂(capLawPlus π g) := by
  obtain ⟨-, hD, hB⟩ := pairParamLaw_probs hπ0 hπ1 hϑ0 hϑ1 hg0 hg1
  have hBn : IsProbabilityMeasure ((capN g).map (srcS d)) :=
    (Measure.isProbabilityMeasure_map_iff (srcS d).continuous.measurable.aemeasurable).2 hB
  rw [lintegral_capLawPlus hπm hπpos hgm hF]
  have hG : Measurable (Function.uncurry fun (x : ℝ) (n : Pos d) => F (x • n)) :=
    hF.comp (measurable_fst.smul measurable_snd)
  exact lintegral_prod_prod_fst ((volume : Measure ℝ).withDensity fun x => ENNReal.ofReal (π x))
    (capN g) (((capN g).map (srcS d)).prod ((volume : Measure ℝ).withDensity fun x => ENNReal.ofReal (ϑ x)))
    (fun x n => F (x • n)) hG

theorem lintegral_pairParamLaw_plus {π ϑ : ℝ → ℝ} {g : Pos d → ℝ} (hπm : Measurable π)
    (hπpos : ∀ r, π r ≠ 0 → 0 < r) (hgm : Measurable g) (hπ0 : ∀ x, 0 ≤ π x) (hπ1 : ∫ x, π x = 1)
    (hϑ0 : ∀ x, 0 ≤ ϑ x) (hϑ1 : ∫ x, ϑ x = 1) (hg0 : ∀ x, 0 ≤ g x)
    (hg1 : ∫ x, g x ∂((volume : Measure (Pos d)).toSphere) = 1) {F : Pos d → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ q, F (q.1 • srcS d q.2.2.1) ∂(pairParamLaw π ϑ g) = ∫⁻ u, F u ∂(capLawPlus π g) := by
  obtain ⟨-, hD, hB⟩ := pairParamLaw_probs hπ0 hπ1 hϑ0 hϑ1 hg0 hg1
  have hSm : Measurable (srcS d) := (srcS d).continuous.measurable
  rw [lintegral_capLawPlus hπm hπpos hgm hF]
  have hG : Measurable (Function.uncurry fun (x : ℝ) (n : Pos d) => F (x • srcS d n)) :=
    hF.comp (measurable_fst.smul (hSm.comp measurable_snd))
  have h0 := lintegral_prod_prod_prod_snd ((volume : Measure ℝ).withDensity fun x => ENNReal.ofReal (π x))
    (capN g) ((capN g).map (srcS d)) ((volume : Measure ℝ).withDensity fun x => ENNReal.ofReal (ϑ x))
    (fun x n => F (x • srcS d n)) hG
  refine h0.trans (lintegral_congr fun x => ?_)
  have h3 := lintegral_map (μ := capN g) (f := fun w => F (x • srcS d w))
    (hF.comp ((measurable_id.const_smul x).comp hSm)) hSm
  simp only [srcS_srcS] at h3
  exact h3

theorem pair_data_facts {s : ℝ} {δ : FailData d} (hd : 2 ≤ d) (hδ : IsFailData d s δ) :
    Measurable δ.π ∧ (∀ r, δ.π r ≠ 0 → 0 < r) ∧ Measurable δ.g ∧ (∀ x, 0 ≤ δ.π x) ∧
      (∫ x, δ.π x) = 1 ∧ (∀ x, 0 ≤ δ.ϑ x) ∧ (∫ x, δ.ϑ x) = 1 ∧ (∀ x, 0 ≤ δ.g x) ∧
      (∫ x, δ.g x ∂((volume : Measure (Pos d)).toSphere)) = 1 := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, hpair, -⟩ := hδ
  obtain ⟨hπs, hπ0, hπ1, hπc, hπI, -, hϑ0, hϑ1, -, ε, hcapd⟩ := hpair hd
  obtain ⟨-, -, -, hgs, hg0, -, hg1, -, -⟩ := hcapd
  exact ⟨hπs.continuous.measurable, fun r hr => hπI (subset_tsupport _ hr), hgs.continuous.measurable,
    hπ0, hπ1, hϑ0, hϑ1, hg0, hg1⟩

theorem ofReal_failF_pair {s : ℝ} {δ : FailData d} (hd : 2 ≤ d) (hδ : IsFailData d s δ) (y : Phase d) :
    ENNReal.ofReal (failF δ s y) = ENNReal.ofReal (δ.rC ‖y.1‖) *
      ∫⁻ u, ENNReal.ofReal (δ.rP ‖y.2 - u‖) ∂(capLawU δ.π δ.g) := by
  have hd1 : 1 ≤ d := by omega
  have hδ' := hδ
  obtain ⟨-, -, hCs, hPs, hCpos, hC0, hPpos, hP0, hC1, hP1, hpair, -⟩ := hδ'
  obtain ⟨hπs, hπ0, hπ1, hπc, hπI, -, -, -, -, ε, hcapd⟩ := hpair hd
  obtain ⟨-, -, -, hgs, hg0, -, hg1, -, -⟩ := hcapd
  set rP' : ℝ → ℝ := fun t => δ.rP |t| with hrP'
  have hnP : (fun x : Pos d => rP' ‖x‖) = fun x => δ.rP ‖x‖ := funext fun x => by simp [hrP']
  have hrPc : Continuous rP' :=
    KineticRiesz.Impl.LaneG.FailEnt.continuous_rad_abs hd1 (by exact hPs.continuous)
  have hrPs : HasCompactSupport rP' :=
    KineticRiesz.Impl.LaneG.FailEnt.hasCompactSupport_rad_abs hd1 hP0
  obtain ⟨B, hB⟩ := hrPc.bounded_above_of_compact_support hrPs
  have hint := fcirc_integrand_integrable hd1 hrPc.measurable (B := B)
    (fun r => by rw [← Real.norm_eq_abs]; exact hB r) hπs.continuous.measurable hπ0 hg0
    (hπs.continuous.integrable_of_hasCompactSupport hπc) hgs.continuous y.2
  have hint' : Integrable fun u => δ.rP ‖y.2 - u‖ * pairVelDens δ.π δ.g u := by
    simpa only [hrP', abs_norm] using hint
  have hrP0 : ∀ v : Pos d, 0 ≤ δ.rP ‖v‖ := fun v => by
    rcases lt_or_ge ‖v‖ δ.ρP with h | h
    · exact (hPpos v h).le
    · exact (hP0 v h).ge
  have hrC0 : 0 ≤ δ.rC ‖y.1‖ := by
    rcases lt_or_ge ‖y.1‖ δ.ρC with h | h
    · exact (hCpos _ h).le
    · exact (hC0 _ h).ge
  have hnn : ∀ u, 0 ≤ δ.rP ‖y.2 - u‖ * pairVelDens δ.π δ.g u := fun u =>
    mul_nonneg (hrP0 _) (pairVelDens_nonneg hπ0 hg0 u)
  have hmeas : Measurable fun u : Pos d => ENNReal.ofReal (δ.rP ‖y.2 - u‖) :=
    ENNReal.measurable_ofReal.comp (hPs.continuous.comp (continuous_const.sub continuous_id)).measurable
  rw [failF_of_two_le _ _ hd]
  show ENNReal.ofReal (δ.rC ‖y.1‖ * ∫ u, δ.rP ‖y.2 - u‖ * pairVelDens δ.π δ.g u) = _
  rw [ENNReal.ofReal_mul hrC0, ofReal_integral_eq_lintegral_ofReal hint' (Eventually.of_forall hnn),
    capLawU_eq hd1 hπs.continuous.measurable hgs.continuous.measurable hπ0 hg0,
    lintegral_withDensity_eq_lintegral_mul (volume : Measure (Pos d))
      (f := fun u => ENNReal.ofReal (pairVelDens δ.π δ.g u))
      (ENNReal.measurable_ofReal.comp (measurable_pairVelDens hπs.continuous.measurable
        hgs.continuous.measurable)) hmeas]
  congr 1
  refine lintegral_congr fun u => ?_
  simp only [Pi.mul_apply]
  rw [ENNReal.ofReal_mul (hrP0 _), mul_comm]

theorem sum_sgn_lintegral_capLawPlus {π : ℝ → ℝ} {g : Pos d → ℝ} {G : Pos d → ℝ≥0∞} (hG : Measurable G) :
    ∑ b : Fin 2, ∫⁻ u, G (pairSgn b • u) ∂(capLawPlus π g) = 2 * ∫⁻ u, G u ∂(capLawU π g) := by
  have hneg : Measurable (Neg.neg : Pos d → Pos d) := measurable_neg
  rw [Fin.sum_univ_two, capLawU, lintegral_smul_measure, lintegral_add_measure,
    lintegral_map hG hneg]
  have h0 : pairSgn 0 = 1 := by simp [pairSgn]
  have h1 : pairSgn 1 = -1 := by simp [pairSgn]
  simp only [h0, h1, one_smul, neg_smul]
  simp only [smul_eq_mul]
  rw [← mul_assoc, ENNReal.mul_inv_cancel two_ne_zero (by norm_num), one_mul]

theorem pair_kernel_gen {s : ℝ} {δ : FailData d} (hd : 2 ≤ d) (hδ : IsFailData d s δ)
    (E : ℝ × Pos d × Pos d × ℝ → Pos d)
    (hE : ∀ F : Pos d → ℝ≥0∞, Measurable F →
      ∫⁻ q, F (E q) ∂(pairParamLaw δ.π δ.ϑ δ.g) = ∫⁻ u, F u ∂(capLawPlus δ.π δ.g)) (y : Phase d) :
    ∑ b : Fin 2, ∫⁻ q, ENNReal.ofReal (δ.rC ‖y.1‖ * δ.rP ‖y.2 - pairSgn b • E q‖)
        ∂(pairParamLaw δ.π δ.ϑ δ.g) = 2 * ENNReal.ofReal (failF δ s y) := by
  have hδ' := hδ
  obtain ⟨-, -, hCs, hPs, hCpos, hC0, hPpos, hP0, hC1, hP1, hpair, -⟩ := hδ'
  have hrC0 : 0 ≤ δ.rC ‖y.1‖ := by
    rcases lt_or_ge ‖y.1‖ δ.ρC with h | h
    · exact (hCpos _ h).le
    · exact (hC0 _ h).ge
  have hrP0 : ∀ v : Pos d, 0 ≤ δ.rP ‖v‖ := fun v => by
    rcases lt_or_ge ‖v‖ δ.ρP with h | h
    · exact (hPpos v h).le
    · exact (hP0 v h).ge
  set G : Pos d → ℝ≥0∞ := fun u => ENNReal.ofReal (δ.rC ‖y.1‖ * δ.rP ‖y.2 - u‖) with hGdef
  have hGm : Measurable G :=
    ENNReal.measurable_ofReal.comp (measurable_const.mul
      (hPs.continuous.comp (continuous_const.sub continuous_id)).measurable)
  have hGb : ∀ b : Fin 2, Measurable fun u : Pos d => G (pairSgn b • u) :=
    fun b => hGm.comp (show Measurable fun u : Pos d => pairSgn b • u from (continuous_id.const_smul (pairSgn b)).measurable)
  have h1 : ∀ b : Fin 2, ∫⁻ q, ENNReal.ofReal (δ.rC ‖y.1‖ * δ.rP ‖y.2 - pairSgn b • E q‖)
      ∂(pairParamLaw δ.π δ.ϑ δ.g) = ∫⁻ u, G (pairSgn b • u) ∂(capLawPlus δ.π δ.g) :=
    fun b => hE (fun u => G (pairSgn b • u)) (hGb b)
  simp only [h1]
  rw [sum_sgn_lintegral_capLawPlus hGm]
  congr 1
  have hmeas : Measurable fun u : Pos d => ENNReal.ofReal (δ.rP ‖y.2 - u‖) :=
    ENNReal.measurable_ofReal.comp (hPs.continuous.comp (continuous_const.sub continuous_id)).measurable
  rw [ofReal_failF_pair hd hδ y, ← lintegral_const_mul _ hmeas]
  refine lintegral_congr fun u => ?_
  simp only [hGdef]
  rw [ENNReal.ofReal_mul hrC0]

theorem pair_kernel_minus {s : ℝ} {δ : FailData d} (hd : 2 ≤ d) (hδ : IsFailData d s δ) (y : Phase d) :
    ∑ b : Fin 2, ∫⁻ q, ENNReal.ofReal (δ.rC ‖y.1‖ * δ.rP ‖y.2 - pairSgn b • (q.1 • q.2.1)‖)
        ∂(pairParamLaw δ.π δ.ϑ δ.g) = 2 * ENNReal.ofReal (failF δ s y) := by
  obtain ⟨hπm, hπpos, hgm, hπ0, hπ1, hϑ0, hϑ1, hg0, hg1⟩ := pair_data_facts hd hδ
  exact pair_kernel_gen hd hδ (fun q => q.1 • q.2.1)
    (fun F hF => lintegral_pairParamLaw_minus hπm hπpos hgm hπ0 hπ1 hϑ0 hϑ1 hg0 hg1 hF) y

theorem pair_kernel_plus {s : ℝ} {δ : FailData d} (hd : 2 ≤ d) (hδ : IsFailData d s δ) (y : Phase d) :
    ∑ b : Fin 2, ∫⁻ q, ENNReal.ofReal (δ.rC ‖y.1‖ * δ.rP ‖y.2 - pairSgn b • (q.1 • srcS d q.2.2.1)‖)
        ∂(pairParamLaw δ.π δ.ϑ δ.g) = 2 * ENNReal.ofReal (failF δ s y) := by
  obtain ⟨hπm, hπpos, hgm, hπ0, hπ1, hϑ0, hϑ1, hg0, hg1⟩ := pair_data_facts hd hδ
  exact pair_kernel_gen hd hδ (fun q => q.1 • srcS d q.2.2.1)
    (fun F hF => lintegral_pairParamLaw_plus hπm hπpos hgm hπ0 hπ1 hϑ0 hϑ1 hg0 hg1 hF) y

end KineticRiesz.Impl.LaneC.FailIII
