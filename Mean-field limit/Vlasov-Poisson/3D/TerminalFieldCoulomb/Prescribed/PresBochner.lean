import Mathlib
import TerminalFieldCoulomb.Prescribed.PresFlowVolume

/-!
# Bochner form of `pres_flow_volume` (advisory A11; consumers the corresponding source passage, the corresponding source passage, the corresponding source passage)

The reviewed `pres_flow_volume_*` identities are in `lintegral` form:
`∫⁻ g(z) E[φ(Y_t(z))] dz = ∫⁻ η φ` for measurable `φ ≥ 0`. The consumers integrate real
functions against the transition operator `presTransition` (a Bochner integral over the noise).
This file proves the bridge.

* `presTransition_pos_eq`: for measurable `φ ≥ 0` (or bounded measurable `φ`),
  `P_{s,t}(φ ∘ pos)` is the real part of the noise `lintegral` and is measurable in `z`.
* `integral_mul_presTransition_of_nonneg`: for measurable `g ≥ 0`, `φ ≥ 0` with `η φ` integrable,
  `z ↦ g(z) P_{s,t}(φ ∘ pos)(z)` is integrable and `∫ g P_{s,t}(φ ∘ pos) = ∫ η φ`.
* `integral_mul_presTransition_of_bdd`: the same for bounded measurable signed `φ` when `∫⁻ η < ∞`.
* `marginal_bochner`: the real density `η.toReal` (measurable, `0 ≤ η ≤ C`, integrable, mass
  `(∫⁻ η).toReal`) with both identities; instances `pres_flow_volume_initial_bochner`,
  `pres_flow_volume_majorant_bochner`, `pres_flow_volume_weight_bochner`.
-/

namespace TerminalFieldCoulomb.Prescribed

open Set Filter Topology Metric MeasureTheory ProbabilityTheory Function
open scoped NNReal ENNReal
open TerminalFieldCoulomb.Glassey

universe u

section Bridge

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  {B : ℝ≥0 → Ω → Space} {E : ℝ → Space → Space} {ν : ℝ}

/-- Measurable version of the noise-path integrand and its lintegral. -/
theorem exists_measurable_presTransition_pos (hBm : ∀ r, Measurable (B r))
    (hBc : ∀ᵐ ω ∂P, Continuous fun r => B r ω) (hE : IsLipSpaceField E) (s t : ℝ) :
    ∃ gp : Ω → C(ℝ, Space), Measurable gp ∧ (∀ᵐ ω ∂P, ⇑(gp ω) = noisePath B ν ω) ∧
      Measurable (uncurry fun (z : Phase) (ω : Ω) => (presFlow E (gp ω) s z t).pos) := by
  obtain ⟨gp, hgp, hgpe⟩ := exists_measurable_path (P := P) hBm hBc ν
  refine ⟨gp, hgp, hgpe, ?_⟩
  have hum : Measurable (uncurry fun (z : Phase) (ω : Ω) => presFlow E (gp ω) s z t) :=
    measurable_uncurry_of_continuous_of_measurable
      (fun ω => continuous_presFlow_initial (gp ω) s t)
      (fun z => (continuous_presFlow_path hE s t z).measurable.comp hgp)
  exact continuous_pos.measurable.comp hum

/-- For measurable `φ ≥ 0`, `P_{s,t}(φ ∘ pos)(z)` is the real part of the noise lintegral, and
`z ↦ ∫⁻ ω, φ(Y_t(z))` is measurable. -/
theorem presTransition_pos_eq [IsProbabilityMeasure P] (hBm : ∀ r, Measurable (B r))
    (hBc : ∀ᵐ ω ∂P, Continuous fun r => B r ω) (hE : IsLipSpaceField E) (s t : ℝ)
    {φ : Space → ℝ} (hφm : Measurable φ) (hφ0 : ∀ y, 0 ≤ φ y) :
    Measurable (fun z => ∫⁻ ω, ENNReal.ofReal (φ (presFlow E (noisePath B ν ω) s z t).pos) ∂P) ∧
      ∀ z, presTransition P B ν E s t (fun z => φ z.pos) z =
        (∫⁻ ω, ENNReal.ofReal (φ (presFlow E (noisePath B ν ω) s z t).pos) ∂P).toReal := by
  obtain ⟨gp, hgp, hgpe, hum⟩ := exists_measurable_presTransition_pos (ν := ν) hBm hBc hE s t
  have hae : ∀ z, (fun ω => φ (presFlow E (noisePath B ν ω) s z t).pos) =ᵐ[P]
      fun ω => φ (presFlow E (gp ω) s z t).pos := fun z => by
    filter_upwards [hgpe] with ω hω
    rw [hω]
  have hmz : ∀ z, Measurable fun ω => φ (presFlow E (gp ω) s z t).pos := fun z =>
    hφm.comp (hum.comp measurable_prodMk_left)
  refine ⟨?_, fun z => ?_⟩
  · have hF : Measurable (uncurry fun (z : Phase) (ω : Ω) =>
        ENNReal.ofReal (φ (presFlow E (gp ω) s z t).pos)) :=
      ENNReal.measurable_ofReal.comp (hφm.comp hum)
    have h := hF.lintegral_prod_right' (ν := P)
    have e : (fun z => ∫⁻ ω, ENNReal.ofReal (φ (presFlow E (noisePath B ν ω) s z t).pos) ∂P) =
        fun z => ∫⁻ ω, uncurry (fun (z : Phase) (ω : Ω) =>
          ENNReal.ofReal (φ (presFlow E (gp ω) s z t).pos)) (z, ω) ∂P := funext fun z =>
      lintegral_congr_ae (by filter_upwards [hae z] with ω hω; simp only [uncurry_apply_pair, hω])
    rw [e]; exact h
  · unfold presTransition
    rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun ω => hφ0 _)
      ((hmz z).aestronglyMeasurable.congr (hae z).symm)]

/-- **Bochner bridge, `φ ≥ 0`.** -/
theorem integral_mul_presTransition_of_nonneg [IsProbabilityMeasure P] (hBm : ∀ r, Measurable (B r))
    (hBc : ∀ᵐ ω ∂P, Continuous fun r => B r ω) (hE : IsLipSpaceField E) (s t : ℝ)
    {g : Phase → ℝ} (hgm : Measurable g) (hg0 : ∀ z, 0 ≤ g z) {η : Space → ℝ≥0∞}
    (hηt : ∀ y, η y ≠ ⊤)
    (hid : ∀ φ : Space → ℝ≥0∞, Measurable φ →
      ∫⁻ z, ENNReal.ofReal (g z) * ∫⁻ ω, φ (presFlow E (noisePath B ν ω) s z t).pos ∂P =
        ∫⁻ y, η y * φ y)
    {φ : Space → ℝ} (hφm : Measurable φ) (hφ0 : ∀ y, 0 ≤ φ y)
    (hint : Integrable (fun y => (η y).toReal * φ y)) :
    Integrable (fun z => g z * presTransition P B ν E s t (fun z => φ z.pos) z) ∧
      ∫ z, g z * presTransition P B ν E s t (fun z => φ z.pos) z = ∫ y, (η y).toReal * φ y := by
  obtain ⟨hLm, hLeq⟩ := presTransition_pos_eq (ν := ν) hBm hBc hE s t hφm hφ0
  set L := fun z => ∫⁻ ω, ENNReal.ofReal (φ (presFlow E (noisePath B ν ω) s z t).pos) ∂P
  set F : Phase → ℝ≥0∞ := fun z => ENNReal.ofReal (g z) * L z with hF
  have hFm : Measurable F := (ENNReal.measurable_ofReal.comp hgm).mul hLm
  have hfun : (fun z => g z * presTransition P B ν E s t (fun z => φ z.pos) z) =
      fun z => (F z).toReal := funext fun z => by
    rw [hLeq z, hF, ENNReal.toReal_mul, ENNReal.toReal_ofReal (hg0 z)]
  have hRHS : ∫⁻ y, ENNReal.ofReal ((η y).toReal * φ y) = ∫⁻ z, F z := by
    have h := hid _ (ENNReal.measurable_ofReal.comp hφm)
    calc ∫⁻ y, ENNReal.ofReal ((η y).toReal * φ y) = ∫⁻ y, η y * (ENNReal.ofReal ∘ φ) y :=
          lintegral_congr fun y => by
            rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal (hηt y)]; rfl
      _ = ∫⁻ z, F z := h.symm
  have hfin : ∫⁻ z, F z ≠ ⊤ := by
    rw [← hRHS]
    exact (hint.lintegral_lt_top).ne
  rw [hfun]
  refine ⟨integrable_toReal_of_lintegral_ne_top hFm.aemeasurable hfin, ?_⟩
  rw [integral_toReal hFm.aemeasurable (ae_lt_top hFm hfin),
    integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun y =>
      mul_nonneg ENNReal.toReal_nonneg (hφ0 y)) hint.aestronglyMeasurable, hRHS]

/-- **Bochner bridge, bounded signed `φ`** (requires finite mass `∫⁻ η < ∞`). -/
theorem integral_mul_presTransition_of_bdd [IsProbabilityMeasure P] (hBm : ∀ r, Measurable (B r))
    (hBc : ∀ᵐ ω ∂P, Continuous fun r => B r ω) (hE : IsLipSpaceField E) (s t : ℝ)
    {g : Phase → ℝ} (hgm : Measurable g) (hg0 : ∀ z, 0 ≤ g z) {η : Space → ℝ≥0∞}
    (hηm : Measurable η) (hηt : ∀ y, η y ≠ ⊤) (hmass : ∫⁻ y, η y ≠ ⊤)
    (hid : ∀ φ : Space → ℝ≥0∞, Measurable φ →
      ∫⁻ z, ENNReal.ofReal (g z) * ∫⁻ ω, φ (presFlow E (noisePath B ν ω) s z t).pos ∂P =
        ∫⁻ y, η y * φ y)
    {φ : Space → ℝ} (hφm : Measurable φ) {K : ℝ} (hK : ∀ y, |φ y| ≤ K) :
    Integrable (fun z => g z * presTransition P B ν E s t (fun z => φ z.pos) z) ∧
      ∫ z, g z * presTransition P B ν E s t (fun z => φ z.pos) z = ∫ y, (η y).toReal * φ y := by
  have hηi : Integrable fun y => (η y).toReal :=
    integrable_toReal_of_lintegral_ne_top hηm.aemeasurable hmass
  set φp : Space → ℝ := fun y => max (φ y) 0
  set φn : Space → ℝ := fun y => max (-φ y) 0
  have hpm : Measurable φp := hφm.max measurable_const
  have hnm : Measurable φn := hφm.neg.max measurable_const
  have hK0 : ∀ y, 0 ≤ K := fun y => (abs_nonneg _).trans (hK y)
  have hbd : ∀ ψ : Space → ℝ, Measurable ψ → (∀ y, |ψ y| ≤ K) →
      Integrable fun y => (η y).toReal * ψ y := fun ψ hψm hψK => by
    refine (hηi.mul_const K).mono' (hηi.aestronglyMeasurable.mul hψm.aestronglyMeasurable)
      (Eventually.of_forall fun y => ?_)
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg ENNReal.toReal_nonneg]
    exact mul_le_mul_of_nonneg_left (hψK y) ENNReal.toReal_nonneg
  have hpK : ∀ y, |φp y| ≤ K := fun y => by
    rw [abs_of_nonneg (le_max_right _ _)]
    exact max_le ((le_abs_self _).trans (hK y)) (hK0 y)
  have hnK : ∀ y, |φn y| ≤ K := fun y => by
    rw [abs_of_nonneg (le_max_right _ _)]
    exact max_le ((neg_le_abs _).trans (hK y)) (hK0 y)
  obtain ⟨hpi, hpe⟩ := integral_mul_presTransition_of_nonneg hBm hBc hE s t hgm hg0 hηt hid
    hpm (fun y => le_max_right _ _) (hbd φp hpm hpK)
  obtain ⟨hni, hne⟩ := integral_mul_presTransition_of_nonneg hBm hBc hE s t hgm hg0 hηt hid
    hnm (fun y => le_max_right _ _) (hbd φn hnm hnK)
  -- linearity of the transition operator on bounded functions
  obtain ⟨gp, hgp, hgpe, hum⟩ := exists_measurable_presTransition_pos (ν := ν) hBm hBc hE s t
  have hint : ∀ ψ : Space → ℝ, Measurable ψ → (∀ y, |ψ y| ≤ K) → ∀ z,
      Integrable (fun ω => ψ (presFlow E (noisePath B ν ω) s z t).pos) P := fun ψ hψm hψK z => by
    have hm : AEStronglyMeasurable (fun ω => ψ (presFlow E (noisePath B ν ω) s z t).pos) P :=
      (hψm.comp (hum.comp (measurable_prodMk_left (x := z)))).aestronglyMeasurable.congr
        (by filter_upwards [hgpe] with ω hω; simp only [comp_apply, uncurry_apply_pair, hω])
    exact (integrable_const K).mono' hm (Eventually.of_forall fun ω => by
      rw [Real.norm_eq_abs]; exact hψK _)
  have hsplit : ∀ z, presTransition P B ν E s t (fun z => φ z.pos) z =
      presTransition P B ν E s t (fun z => φp z.pos) z -
        presTransition P B ν E s t (fun z => φn z.pos) z := fun z => by
    unfold presTransition
    rw [← integral_sub (hint φp hpm hpK z) (hint φn hnm hnK z)]
    congr 1; funext ω
    simp only [φp, φn]
    exact (max_zero_sub_max_neg_zero_eq_self _).symm
  have hfun : (fun z => g z * presTransition P B ν E s t (fun z => φ z.pos) z) =
      fun z => g z * presTransition P B ν E s t (fun z => φp z.pos) z -
        g z * presTransition P B ν E s t (fun z => φn z.pos) z :=
    funext fun z => by rw [hsplit z, mul_sub]
  have hφeq : (fun y => (η y).toReal * φ y) =
      fun y => (η y).toReal * φp y - (η y).toReal * φn y := funext fun y => by
    rw [← mul_sub]; simp only [φp, φn]; rw [max_zero_sub_max_neg_zero_eq_self]
  rw [hfun, hφeq]
  refine ⟨hpi.sub hni, ?_⟩
  rw [integral_sub hpi hni, integral_sub (hbd φp hpm hpK) (hbd φn hnm hnK), hpe, hne]

/-- **Real marginal density with both Bochner identities** (from a `pres_flow_volume` output). -/
theorem marginal_bochner [IsProbabilityMeasure P] (hBm : ∀ r, Measurable (B r))
    (hBc : ∀ᵐ ω ∂P, Continuous fun r => B r ω) (hE : IsLipSpaceField E) (s t : ℝ)
    {g : Phase → ℝ} (hgm : Measurable g) (hg0 : ∀ z, 0 ≤ g z) {η : Space → ℝ≥0∞}
    (hηm : Measurable η) {C : ℝ≥0∞} (hC : C ≠ ⊤) (hηC : ∀ y, η y ≤ C) (hmass : ∫⁻ y, η y ≠ ⊤)
    (hid : ∀ φ : Space → ℝ≥0∞, Measurable φ →
      ∫⁻ z, ENNReal.ofReal (g z) * ∫⁻ ω, φ (presFlow E (noisePath B ν ω) s z t).pos ∂P =
        ∫⁻ y, η y * φ y) :
    Measurable (fun y => (η y).toReal) ∧ (∀ y, 0 ≤ (η y).toReal) ∧
      (∀ y, (η y).toReal ≤ C.toReal) ∧ Integrable (fun y => (η y).toReal) ∧
      ∫ y, (η y).toReal = (∫⁻ y, η y).toReal ∧
      (∀ φ : Space → ℝ, Measurable φ → (∀ y, 0 ≤ φ y) →
        Integrable (fun y => (η y).toReal * φ y) →
        Integrable (fun z => g z * presTransition P B ν E s t (fun z => φ z.pos) z) ∧
        ∫ z, g z * presTransition P B ν E s t (fun z => φ z.pos) z =
          ∫ y, (η y).toReal * φ y) ∧
      ∀ (φ : Space → ℝ) (K : ℝ), Measurable φ → (∀ y, |φ y| ≤ K) →
        Integrable (fun z => g z * presTransition P B ν E s t (fun z => φ z.pos) z) ∧
        ∫ z, g z * presTransition P B ν E s t (fun z => φ z.pos) z =
          ∫ y, (η y).toReal * φ y := by
  have hηt : ∀ y, η y ≠ ⊤ := fun y => ne_top_of_le_ne_top hC (hηC y)
  obtain ⟨hi, h0, hint, hC'⟩ := marginal_toReal hηm hC hηC hmass.lt_top
  exact ⟨ENNReal.measurable_toReal.comp hηm, h0, hC', hi, hint,
    fun φ hφm hφ0 hφi => integral_mul_presTransition_of_nonneg hBm hBc hE s t hgm hg0 hηt hid
      hφm hφ0 hφi,
    fun φ K hφm hK => integral_mul_presTransition_of_bdd hBm hBc hE s t hgm hg0 hηm hηt hmass hid
      hφm hK⟩

end Bridge

/-! ### Instances -/

/-- **`pres_flow_volume` for `f₀`, Bochner form** (the corresponding source passage, consumed at the corresponding source passage/the corresponding source passage): the real
spatial marginal `η` of the prescribed evolution of `f₀` is a probability density bounded by
`C = C(T, M, f₀)`, and `∫ f₀ P_{s,t}(φ ∘ pos) = ∫ η φ` for measurable `φ ≥ 0` with `η φ`
integrable and for bounded measurable `φ`. -/
theorem pres_flow_volume_initial_bochner {f₀ : Phase → ℝ} (hf₀ : IsAdmissibleDatum f₀) (T M : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (B : ℝ≥0 → Ω → Space), IsBrownian3 P B → ∀ ν ∈ Icc (0 : ℝ) 1,
      ∀ (E : ℝ → Space → Space) (DE : ℝ → Space → Space →L[ℝ] Space), IsC1SpaceField E DE →
        (∀ r x, ‖E r x‖ ≤ M) → ∀ s t : ℝ, 0 ≤ s → s ≤ t → t ≤ T →
      ∃ η : Space → ℝ, Measurable η ∧ (∀ y, 0 ≤ η y) ∧ (∀ y, η y ≤ C) ∧ Integrable η ∧
        ∫ y, η y = 1 ∧
        (∀ φ : Space → ℝ, Measurable φ → (∀ y, 0 ≤ φ y) → Integrable (fun y => η y * φ y) →
          Integrable (fun z => f₀ z * presTransition P B ν E s t (fun z => φ z.pos) z) ∧
          ∫ z, f₀ z * presTransition P B ν E s t (fun z => φ z.pos) z = ∫ y, η y * φ y) ∧
        ∀ (φ : Space → ℝ) (K : ℝ), Measurable φ → (∀ y, |φ y| ≤ K) →
          Integrable (fun z => f₀ z * presTransition P B ν E s t (fun z => φ z.pos) z) ∧
          ∫ z, f₀ z * presTransition P B ν E s t (fun z => φ z.pos) z = ∫ y, η y * φ y := by
  obtain ⟨C, hC, h⟩ := pres_flow_volume_initial.{u} hf₀ T M
  refine ⟨C.toReal, ENNReal.toReal_nonneg, fun P _ B hB ν hν E DE hE hM s t hs hst htT => ?_⟩
  obtain ⟨η, hηm, hηC, hmass, hid⟩ := h P B hB ν hν E DE hE hM s t hs hst htT
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := marginal_bochner hB.1 hB.ae_continuous
    hE.toIsLipSpaceField s t hf₀.2.1.continuous.measurable hf₀.1 hηm hC hηC
    (by rw [hmass]; exact ENNReal.one_ne_top) hid
  exact ⟨_, h1, h2, h3, h4, by rw [h5, hmass, ENNReal.toReal_one], h6, h7⟩

/-- **`pres_flow_volume` for the majorant `f_s⁰ + |∇_v f_s⁰|`, Bochner form** (the corresponding source passage, consumed at
the corresponding source passage), uniformly in `s ∈ [0, T]`: mass and supremum of the real marginal are `≤ C`. -/
theorem pres_flow_volume_majorant_bochner {f₀ : Phase → ℝ} {f : ℝ → Phase → ℝ}
    (hf : IsC1VlasovPoissonSolution 1 f₀ f) (hfs : HasLocallyBoundedSupport f) (T M : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (B : ℝ≥0 → Ω → Space), IsBrownian3 P B → ∀ ν ∈ Icc (0 : ℝ) 1,
      ∀ (E : ℝ → Space → Space) (DE : ℝ → Space → Space →L[ℝ] Space), IsC1SpaceField E DE →
        (∀ r x, ‖E r x‖ ≤ M) → ∀ s t : ℝ, 0 ≤ s → s ≤ t → t ≤ T →
      ∃ η : Space → ℝ, Measurable η ∧ (∀ y, 0 ≤ η y) ∧ (∀ y, η y ≤ C) ∧ Integrable η ∧
        ∫ y, η y ≤ C ∧
        (∀ φ : Space → ℝ, Measurable φ → (∀ y, 0 ≤ φ y) → Integrable (fun y => η y * φ y) →
          Integrable (fun z => velMajorant f s z *
            presTransition P B ν E s t (fun z => φ z.pos) z) ∧
          ∫ z, velMajorant f s z * presTransition P B ν E s t (fun z => φ z.pos) z =
            ∫ y, η y * φ y) ∧
        ∀ (φ : Space → ℝ) (K : ℝ), Measurable φ → (∀ y, |φ y| ≤ K) →
          Integrable (fun z => velMajorant f s z *
            presTransition P B ν E s t (fun z => φ z.pos) z) ∧
          ∫ z, velMajorant f s z * presTransition P B ν E s t (fun z => φ z.pos) z =
            ∫ y, η y * φ y := by
  obtain ⟨C, hC, h⟩ := pres_flow_volume_majorant.{u} hf hfs T M
  obtain ⟨c, R, -, hmaj⟩ := velMajorant_bounds hf hfs T
  refine ⟨C.toReal, ENNReal.toReal_nonneg, fun P _ B hB ν hν E DE hE hM s t hs hst htT => ?_⟩
  obtain ⟨η, hηm, hηC, -, hmassC, hid⟩ := h P B hB ν hν E DE hE hM s t hs hst htT
  obtain ⟨hcont, h0, -, -⟩ := hmaj s ⟨hs, hst.trans htT⟩
  have hmass : ∫⁻ y, η y ≠ ⊤ := ne_top_of_le_ne_top hC hmassC
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := marginal_bochner hB.1 hB.ae_continuous
    hE.toIsLipSpaceField s t hcont.measurable h0 hηm hC hηC hmass hid
  exact ⟨_, h1, h2, h3, h4, by rw [h5]; exact ENNReal.toReal_mono hC hmassC, h6, h7⟩

/-- **`pres_flow_volume` for the weight `σ = (1 + |z|²)⁻⁸`, Bochner form** (the corresponding source passage, consumed at
the corresponding source passage): the real marginal of the prescribed evolution of `σ` has supremum `≤ C = C(T, M)` and mass
`∫ σ`. -/
theorem pres_flow_volume_weight_bochner (T M : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (B : ℝ≥0 → Ω → Space), IsBrownian3 P B → ∀ ν ∈ Icc (0 : ℝ) 1,
      ∀ (E : ℝ → Space → Space) (DE : ℝ → Space → Space →L[ℝ] Space), IsC1SpaceField E DE →
        (∀ r x, ‖E r x‖ ≤ M) → ∀ s t : ℝ, 0 ≤ s → s ≤ t → t ≤ T →
      ∃ η : Space → ℝ, Measurable η ∧ (∀ y, 0 ≤ η y) ∧ (∀ y, η y ≤ C) ∧ Integrable η ∧
        ∫ y, η y = ∫ z : Phase, presWeight z ∧
        (∀ φ : Space → ℝ, Measurable φ → (∀ y, 0 ≤ φ y) → Integrable (fun y => η y * φ y) →
          Integrable (fun z => presWeight z * presTransition P B ν E s t (fun z => φ z.pos) z) ∧
          ∫ z, presWeight z * presTransition P B ν E s t (fun z => φ z.pos) z =
            ∫ y, η y * φ y) ∧
        ∀ (φ : Space → ℝ) (K : ℝ), Measurable φ → (∀ y, |φ y| ≤ K) →
          Integrable (fun z => presWeight z * presTransition P B ν E s t (fun z => φ z.pos) z) ∧
          ∫ z, presWeight z * presTransition P B ν E s t (fun z => φ z.pos) z =
            ∫ y, η y * φ y := by
  obtain ⟨C, hC, hσ, h⟩ := pres_flow_volume_weight.{u} T M
  refine ⟨C.toReal, ENNReal.toReal_nonneg, fun P _ B hB ν hν E DE hE hM s t hs hst htT => ?_⟩
  have hσm : Measurable fun z : Phase => presWeight z := continuous_presWeight.measurable
  obtain ⟨η, hηm, hηC, hmass, hid⟩ := h P B hB ν hν E DE hE hM s t hs hst htT
    (fun z => ENNReal.ofReal (presWeight z)) (ENNReal.measurable_ofReal.comp hσm)
    (fun z => le_rfl)
  have hmass' : ∫⁻ y, η y ≠ ⊤ := by rw [hmass]; exact hσ.ne
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := marginal_bochner hB.1 hB.ae_continuous
    hE.toIsLipSpaceField s t hσm (fun z => presWeight_nonneg z) hηm hC hηC hmass' hid
  refine ⟨_, h1, h2, h3, h4, ?_, h6, h7⟩
  rw [h5, hmass, integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun z =>
    presWeight_nonneg z) hσm.aestronglyMeasurable]

end TerminalFieldCoulomb.Prescribed
