module

public import KineticRiesz.Impl.LaneE.X5cUnifGt
public import KineticRiesz.Impl.LaneE.X5dStabLip

/-!
# th:main approximation chain, X5c.2 input: uniform-horizon Lipschitz smallness above Coulomb

`superder_unif` and `lip_small_unif` are X5d.7 (`norm_rieszField_sub_lip_superder`, PRD-51) and the
Lipschitz part of X5d.8 (`x5d_lip_small`) with constants chosen at horizon `T` and valid for every
horizon `T' ≤ T`. Proofs verbatim, with `density_gap_unif`, `abs_slice_sub_le_lipV_unif`, `super_unif`
and `stab_gt_unif` in place of their fixed-horizon versions. The bound `ΛF` on the slab-Lipschitz sum
of the second datum stays a parameter here; X5c.2 derives it from x5a_approx (PRD-51 seal-check note).
-/

set_option autoImplicit false

@[expose] public section

namespace KineticRiesz.Impl.LaneE.X5c

open MeasureTheory Set Filter Topology Metric
open scoped ENNReal NNReal
open KineticRiesz KineticRiesz.Impl.LaneE.X5d

variable {d : ℕ}

/-- eq:superder (X5d.7, PRD-51), uniform in the horizon `T' ≤ T`. -/
theorem superder_unif (hd : 2 ≤ d) {s : ℝ} (hs0 : 0 ≤ s)
    (hsd : s < (d : ℝ) - 1) (hsd2 : (d : ℝ) - 2 < s) {f₀ : Phase d → ℝ} (hf₀0 : ∀ z, 0 ≤ f₀ z)
    {g : Phase d → ℝ} (hgf : g =ᵐ[volume] f₀)
    (hsup : (∑' ν : Fin d → ℤ, ⨆ z ∈ velocitySlab ν, ENNReal.ofReal (g z)) < ⊤)
    (hlipg : (∑' ν : Fin d → ℤ, ⨆ z ∈ velocitySlab ν, ⨆ z' ∈ velocitySlab ν,
      ⨆ (_ : z ≠ z'), edist (g z) (g z') / edist z z') < ⊤)
    (T : ℝ) (R L M : ℝ≥0) (ΛF : ℝ≥0∞) (hΛF : ΛF ≠ ⊤) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ T' : ℝ, T' ≤ T → ∀ r : ℝ, 0 < r → ∀ (F₀ : Phase d → ℝ) (Φ Φ' : ℝ → Phase d → Phase d),
      Integrable f₀ → Integrable F₀ → (∀ z, 0 ≤ F₀ z) →
      (∑' ν : Fin d → ℤ, ⨆ z ∈ velocitySlab ν, ENNReal.ofReal (F₀ z)) < ⊤ →
      (∑' ν : Fin d → ℤ, ⨆ z ∈ velocitySlab ν, ⨆ z' ∈ velocitySlab ν,
        ⨆ (_ : z ≠ z'), edist (F₀ z) (F₀ z') / edist z z') ≤ ΛF →
      IsRieszCharSol s f₀ T' Φ → IsRieszCharSol s F₀ T' Φ' →
      (volume.withDensity fun z => ENNReal.ofReal (f₀ z)) univ ≤ M →
      (volume.withDensity fun z => ENNReal.ofReal (F₀ z)) univ ≤ M →
      (∀ t ∈ Icc (0 : ℝ) T', (pushDensity f₀ Φ t).map Prod.fst ≤ (R : ℝ≥0∞) • volume) →
      (∀ t ∈ Icc (0 : ℝ) T', (pushDensity f₀ Φ' t).map Prod.fst ≤ (R : ℝ≥0∞) • volume) →
      (∀ t ∈ Icc (0 : ℝ) T', (pushDensity F₀ Φ' t).map Prod.fst ≤ (R : ℝ≥0∞) • volume) →
      (∀ t ∈ Icc (0 : ℝ) T', LipschitzWith L (rieszField s ((pushDensity f₀ Φ t).map Prod.fst))) →
      (∀ t ∈ Icc (0 : ℝ) T', LipschitzWith L (rieszField s ((pushDensity F₀ Φ' t).map Prod.fst))) →
      ∀ t ∈ Icc (0 : ℝ) T', ∀ δ : ℝ, 0 < δ → ∫ z, |f₀ z - F₀ z| ≤ δ →
      ∀ D : ℝ, 0 < D → (∀ z, ‖Φ t z - Φ' t z‖ ≤ D) → ∀ x x' : Pos d, ‖x - x'‖ ≤ 1 →
      ‖(rieszField s ((pushDensity f₀ Φ t).map Prod.fst) x -
          rieszField s ((pushDensity F₀ Φ' t).map Prod.fst) x) -
        (rieszField s ((pushDensity f₀ Φ t).map Prod.fst) x' -
          rieszField s ((pushDensity F₀ Φ' t).map Prod.fst) x')‖ ≤
        (C * innerC d s r + C * (outerC d s r + 8 / r) *
          (δ + δ ^ ((1 : ℝ) / (d + 1)) + δ ^ (1 - (s + 1) / d) + D)) * ‖x - x'‖ := by
  have hd1 : 1 ≤ d := by omega
  have hs1 : s + 1 < d := by linarith
  have hsd2' : (d : ℝ) < s + 2 := by linarith
  set B : ℝ≥0 := ⟨superB d s R M, superB_nonneg hs1 R M⟩ with hBdef
  obtain ⟨C₀, hC₀⟩ := density_gap_unif hf₀0 hgf hsup hlipg T L B
  obtain ⟨Cs, hCs0, hCs⟩ := super_unif hd hs0 hsd hsd2 hf₀0 hgf hsup hlipg T R L M
  have hgc := LaneA.continuous_of_slabLip_sum hlipg
  have hg0 := KineticRiesz.Impl.IntFlow.nonneg_of_continuous hgc hf₀0 hgf
  set ΛA := lipVConst g L B T with hΛAdef
  set ΛB := lipVBound d ΛF L B T with hΛBdef
  have hΛA0 : 0 ≤ ΛA := lipVConst_nonneg _ _ _ _
  have hΛB0 : 0 ≤ ΛB := lipVBound_nonneg _ _ _ _ _
  set G0 := max C₀ 0 + 2 * (R : ℝ) with hG0def
  have hG00 : 0 ≤ G0 := by positivity
  set I := interpConst d (ΛA + ΛB) with hIdef
  have hI0 : 0 ≤ I := interpConst_nonneg _ _
  set C := ΛA + ΛB + G0 + I + Cs with hCdef
  refine ⟨C, by positivity, ?_⟩
  intro T' hT'T r hr F₀ Φ Φ' hf₀ hF₀ hF₀0 hsupF hlipF h h' hMf hMF hρ hρ' hρF hLip hLip' t ht δ hδ hfF
    D hD0 hsupD x x' hxx
  have hlipF' : (∑' ν : Fin d → ℤ, ⨆ z ∈ velocitySlab ν, ⨆ z' ∈ velocitySlab ν,
      ⨆ (_ : z ≠ z'), edist (F₀ z) (F₀ z') / edist z z') < ⊤ := lt_of_le_of_lt hlipF hΛF.lt_top
  have hFc := LaneA.continuous_of_slabLip_sum hlipF'
  have hc : Continuous (Φ t) := LaneA.rieszCharSol_continuous_slice h ht
  have hc' : Continuous (Φ' t) := LaneA.rieszCharSol_continuous_slice h' ht
  have hBf : ∀ u ∈ Icc (0 : ℝ) T', ∀ y, ‖rieszField s ((pushDensity f₀ Φ u).map Prod.fst) y‖ ≤ B :=
    fun u hu y => LaneA.field_bound hd1 hs0 hs1 (hρ u hu)
      (pushDensity_map_fst_univ_le (LaneA.rieszCharSol_continuous_slice h hu).measurable hMf) y
  have hBF : ∀ u ∈ Icc (0 : ℝ) T', ∀ y, ‖rieszField s ((pushDensity F₀ Φ' u).map Prod.fst) y‖ ≤ B :=
    fun u hu y => LaneA.field_bound hd1 hs0 hs1 (hρF u hu)
      (pushDensity_map_fst_univ_le (LaneA.rieszCharSol_continuous_slice h' hu).measurable hMF) y
  have hint := h.field_integrable
  have hint' := h'.field_integrable
  have heq := h.flow_eq
  have heq' := h'.flow_eq
  have hmeas := fun y => KineticRiesz.Impl.IntFlow.rieszCharSol_force_meas h y
  have hmeas' := fun y => KineticRiesz.Impl.IntFlow.rieszCharSol_force_meas h' y
  obtain ⟨Ψ, -, hΨ, hΨL⟩ :=
    KineticRiesz.Impl.IntFlow.intFlow_lipschitz_inverse hLip hBf hmeas hint heq t ht
  obtain ⟨Ψ', -, hΨ', hΨL'⟩ :=
    KineticRiesz.Impl.IntFlow.intFlow_lipschitz_inverse hLip' hBF hmeas' hint' heq' t ht
  obtain ⟨-, -, -, hΨm', hmp'⟩ :=
    KineticRiesz.LaneA.flow_inv_props hLip' hBF hmeas' hint' heq' ht hΨ'
  have hρr := KineticRiesz.Impl.IntFlow.pushDensity_map_fst hf₀0 hgf hsup hlipg hLip hBf hmeas
    hint heq ht hΨ
  have hρr'' := KineticRiesz.Impl.IntFlow.pushDensity_map_fst hf₀0 hgf hsup hlipg hLip' hBF hmeas'
    hint' heq' ht hΨ'
  have hρr' := KineticRiesz.Impl.IntFlow.pushDensity_map_fst hF₀0 (EventuallyEq.refl _ _) hsupF
    hlipF' hLip' hBF hmeas' hint' heq' ht hΨ'
  set ρ : Pos d → ℝ := fun y => ∫ v, g (Ψ (y, v)) with hρdef
  set ρ'' : Pos d → ℝ := fun y => ∫ v, g (Ψ' (y, v)) with hρ''def
  set ρ' : Pos d → ℝ := fun y => ∫ v, F₀ (Ψ' (y, v)) with hρ'def
  have hrm : Measurable ρ :=
    ((hgc.comp hΨL.continuous).stronglyMeasurable.integral_prod_right'
      (ν := (volume : Measure (Pos d)))).measurable
  have hrm'' : Measurable ρ'' :=
    ((hgc.comp hΨL'.continuous).stronglyMeasurable.integral_prod_right'
      (ν := (volume : Measure (Pos d)))).measurable
  have hrm' : Measurable ρ' :=
    ((hFc.comp hΨL'.continuous).stronglyMeasurable.integral_prod_right'
      (ν := (volume : Measure (Pos d)))).measurable
  have hr0 : ∀ y, 0 ≤ ρ y := fun y => integral_nonneg (fun v => hg0 _)
  have hr0'' : ∀ y, 0 ≤ ρ'' y := fun y => integral_nonneg (fun v => hg0 _)
  have hr0' : ∀ y, 0 ≤ ρ' y := fun y => integral_nonneg (fun v => hF₀0 _)
  -- unit-scale Lipschitz bounds (eq:lipV)
  have hlρ : ∀ y y' : Pos d, ‖y - y'‖ ≤ 1 → |ρ y - ρ y'| ≤ ΛA * ‖y - y'‖ := fun y y' hyy =>
    abs_slice_sub_le_lipV_unif hf₀0 hgf hsup hlipg hT'T hLip hBf hint heq ht hΨ hyy
  have hlρ'' : ∀ y y' : Pos d, ‖y - y'‖ ≤ 1 → |ρ'' y - ρ'' y'| ≤ ΛA * ‖y - y'‖ := fun y y' hyy =>
    abs_slice_sub_le_lipV_unif hf₀0 hgf hsup hlipg hT'T hLip' hBF hint' heq' ht hΨ' hyy
  have hlρ' : ∀ y y' : Pos d, ‖y - y'‖ ≤ 1 → |ρ' y - ρ' y'| ≤ ΛB * ‖y - y'‖ := fun y y' hyy =>
    (abs_slice_sub_le_lipV_unif hF₀0 (EventuallyEq.refl _ _) hsupF hlipF' hT'T hLip' hBF hint' heq' ht hΨ'
      hyy).trans (mul_le_mul_of_nonneg_right (lipVConst_le_lipVBound hΛF hlipF L B T)
        (norm_nonneg _))
  -- masses, integrability, pointwise bounds
  have hMρ : volume.withDensity (fun y => ENNReal.ofReal (ρ y)) univ ≤ M := by
    rw [← hρr]; exact pushDensity_map_fst_univ_le hc.measurable hMf
  have hMρ'' : volume.withDensity (fun y => ENNReal.ofReal (ρ'' y)) univ ≤ M := by
    rw [← hρr'']; exact pushDensity_map_fst_univ_le hc'.measurable hMf
  have hMρ' : volume.withDensity (fun y => ENNReal.ofReal (ρ' y)) univ ≤ M := by
    rw [← hρr']; exact pushDensity_map_fst_univ_le hc'.measurable hMF
  have hri := integrable_of_withDensity_univ hr0 hrm hMρ
  have hri'' := integrable_of_withDensity_univ hr0'' hrm'' hMρ''
  have hri' := integrable_of_withDensity_univ hr0' hrm' hMρ'
  have hRρ : ∀ y, ρ y ≤ R := N6.le_of_withDensity_le (continuous_of_unitLip hlρ)
    (by rw [← hρr]; exact hρ t ht)
  have hRρ'' : ∀ y, ρ'' y ≤ R := N6.le_of_withDensity_le (continuous_of_unitLip hlρ'')
    (by rw [← hρr'']; exact hρ' t ht)
  have hRρ' : ∀ y, ρ' y ≤ R := N6.le_of_withDensity_le (continuous_of_unitLip hlρ')
    (by rw [← hρr']; exact hρF t ht)
  -- density gap, all `D > 0` (C3)
  have hgap : ∀ y, |ρ y - ρ'' y| ≤ G0 * D := fun y => by
    rcases le_or_gt D 1 with hD1 | hD1
    · have h1 := hC₀ T' hT'T _ _ Φ Φ' hLip hBf hint heq hLip' hBF hint' heq' t ht Ψ Ψ' hΨ hΨ' D hD1
        hsupD y
      have h2 : C₀ * D ≤ G0 * D :=
        mul_le_mul_of_nonneg_right (by rw [hG0def]; linarith [le_max_left C₀ 0, R.coe_nonneg])
          hD0.le
      exact h1.trans h2
    · have h1 : |ρ y - ρ'' y| ≤ R := by
        rw [abs_le]; constructor <;> linarith [hr0 y, hr0'' y, hRρ y, hRρ'' y]
      have h2 : (R : ℝ) ≤ G0 * D := by
        have : (R : ℝ) ≤ 2 * R := by linarith [R.coe_nonneg]
        have : 2 * (R : ℝ) ≤ G0 := by rw [hG0def]; linarith [le_max_right C₀ 0]
        nlinarith
      exact h1.trans h2
  -- `L¹` gap of the data along `Φ'`
  have hgi : Integrable g := hf₀.congr hgf.symm
  have hL1 : ∫ y, |ρ'' y - ρ' y| ≤ δ := by
    refine (integral_abs_slice_sub_le hΨm' hmp' hgi hF₀
      (fun y => integrable_slice_of_sup hf₀0 hgf hsup
        (ENNReal.ne_top_of_tsum_ne_top hlipg.ne) hLip' hBF hint' heq' ht hΨ' y)
      (fun y => integrable_slice_of_sup hF₀0 (EventuallyEq.refl _ _) hsupF
        (ENNReal.ne_top_of_tsum_ne_top hlipF'.ne) hLip' hBF hint' heq' ht hΨ' y)).trans ?_
    refine le_of_eq_of_le (integral_congr_ae ?_) hfF
    filter_upwards [hgf] with z hz
    rw [hz]
  -- sup bound (eq:super)
  have hQ : ∀ z, ‖rieszField s (volume.withDensity fun y => ENNReal.ofReal (ρ y)) z -
      rieszField s (volume.withDensity fun y => ENNReal.ofReal (ρ' y)) z‖ ≤
      Cs * (δ ^ (1 - (s + 1) / d) + D) := fun z => by
    have := hCs T' hT'T F₀ Φ Φ' hf₀ hF₀ hF₀0 h h' hMf hMF hρ hρ' hρF hLip hLip' t ht δ hδ hfF D hD0
      hsupD z z (by rw [sub_self, norm_zero]; exact hD0.le)
    rwa [hρr, hρr'] at this
  rw [hρr, hρr']
  have hcore := superder_core hd1 hs0 hs1 hsd2' hr0 hr0' hrm hrm' hri hri' hRρ hRρ' hΛA0 hΛB0
    hlρ hlρ'' hlρ' hgap (hri''.sub hri') hL1 hQ hr hxx
  refine hcore.trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
  exact superder_arith hr (innerC_nonneg hs1 hr) (outerC_nonneg hs0 hsd2' hr) hD0.le hδ.le
    (Real.rpow_nonneg hδ.le _) (Real.rpow_nonneg hδ.le _) (by rw [hCdef]; linarith)
    (by rw [hCdef]; linarith) (by rw [hCdef]; linarith) (by rw [hCdef]; linarith) hCs0

/-- X5d.8 Lipschitz part (PRD-51 C1, unit scale), uniform in the horizon `T' ≤ T`. -/
theorem lip_small_unif (hd : 2 ≤ d) {s : ℝ} (hs0 : 0 ≤ s)
    (hsd : s < (d : ℝ) - 1) (hsd2 : (d : ℝ) - 2 < s) {f₀ : Phase d → ℝ} (hf₀0 : ∀ z, 0 ≤ f₀ z)
    {g : Phase d → ℝ} (hgf : g =ᵐ[volume] f₀)
    (hsup : (∑' ν : Fin d → ℤ, ⨆ z ∈ velocitySlab ν, ENNReal.ofReal (g z)) < ⊤)
    (hlipg : (∑' ν : Fin d → ℤ, ⨆ z ∈ velocitySlab ν, ⨆ z' ∈ velocitySlab ν,
      ⨆ (_ : z ≠ z'), edist (g z) (g z') / edist z z') < ⊤)
    (T : ℝ) (R L M : ℝ≥0) (ΛF : ℝ≥0∞) (hΛF : ΛF ≠ ⊤) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ T' : ℝ, T' ≤ T → ∀ (F₀ : Phase d → ℝ) (Φ Φ' : ℝ → Phase d → Phase d),
      Integrable f₀ → Integrable F₀ → (∀ z, 0 ≤ F₀ z) →
      (∑' ν : Fin d → ℤ, ⨆ z ∈ velocitySlab ν, ENNReal.ofReal (F₀ z)) < ⊤ →
      (∑' ν : Fin d → ℤ, ⨆ z ∈ velocitySlab ν, ⨆ z' ∈ velocitySlab ν,
        ⨆ (_ : z ≠ z'), edist (F₀ z) (F₀ z') / edist z z') ≤ ΛF →
      IsRieszCharSol s f₀ T' Φ → IsRieszCharSol s F₀ T' Φ' →
      (volume.withDensity fun z => ENNReal.ofReal (f₀ z)) univ ≤ M →
      (volume.withDensity fun z => ENNReal.ofReal (F₀ z)) univ ≤ M →
      (∀ t ∈ Icc (0 : ℝ) T', (pushDensity f₀ Φ t).map Prod.fst ≤ (R : ℝ≥0∞) • volume) →
      (∀ t ∈ Icc (0 : ℝ) T', (pushDensity f₀ Φ' t).map Prod.fst ≤ (R : ℝ≥0∞) • volume) →
      (∀ t ∈ Icc (0 : ℝ) T', (pushDensity F₀ Φ' t).map Prod.fst ≤ (R : ℝ≥0∞) • volume) →
      (∀ t ∈ Icc (0 : ℝ) T', LipschitzWith L (rieszField s ((pushDensity f₀ Φ t).map Prod.fst))) →
      (∀ t ∈ Icc (0 : ℝ) T', LipschitzWith L (rieszField s ((pushDensity F₀ Φ' t).map Prod.fst))) →
      ∀ δ : ℝ, 0 < δ → δ ≤ δ₀ → ∫ z, |f₀ z - F₀ z| ≤ δ →
      ∀ t ∈ Icc (0 : ℝ) T', ∀ x x' : Pos d, ‖x - x'‖ ≤ 1 →
      ‖(rieszField s ((pushDensity f₀ Φ t).map Prod.fst) x -
          rieszField s ((pushDensity F₀ Φ' t).map Prod.fst) x) -
        (rieszField s ((pushDensity f₀ Φ t).map Prod.fst) x' -
          rieszField s ((pushDensity F₀ Φ' t).map Prod.fst) x')‖ ≤ ε * ‖x - x'‖ := by
  have hs1 : s + 1 < d := by linarith
  have hdpos : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  obtain ⟨C₁, hC₁0, hsder⟩ := superder_unif hd hs0 hsd hsd2 hf₀0 hgf hsup hlipg
    T R L M ΛF hΛF
  obtain ⟨C₂, hC₂0, hst⟩ := stab_gt_unif hd hs0 hsd hsd2 hf₀0 hgf hsup hlipg T R L M
  set p := (d : ℝ) - (s + 1) with hpdef
  have hp : 0 < p := by rw [hpdef]; linarith
  set β := 1 - (s + 1) / d with hβdef
  have hβ : 0 < β := by rw [hβdef, sub_pos, div_lt_one hdpos]; exact hs1
  set e := (1 : ℝ) / (d + 1) with hedef
  have he : 0 < e := by rw [hedef]; positivity
  -- choice of `r`
  have hcr : ContinuousAt (fun r : ℝ => C₁ * innerC d s r) 0 := by
    unfold innerC
    exact continuousAt_const.mul (continuousAt_const.mul
      ((Real.continuousAt_rpow_const 0 _ (Or.inr hp.le)).div_const _))
  have hcr0 : (fun r : ℝ => C₁ * innerC d s r) 0 = 0 := by
    simp only [innerC, ← hpdef, Real.zero_rpow hp.ne', zero_div, mul_zero]
  obtain ⟨r, hr, hrε⟩ := exists_pos_le_of_continuousAt hcr hcr0 (half_pos hε)
  have hrle := hrε r hr.le le_rfl
  set Kr := C₁ * (outerC d s r + 8 / r) with hKrdef
  -- choice of `δ₀`
  set φ : ℝ → ℝ := fun δ => Kr * (δ + δ ^ e + δ ^ β + (C₂ + 1) * δ ^ β) with hφdef
  have hcφ : ContinuousAt φ 0 := by
    have h1 := Real.continuousAt_rpow_const 0 e (Or.inr he.le)
    have h2 := Real.continuousAt_rpow_const 0 β (Or.inr hβ.le)
    exact continuousAt_const.mul (((continuousAt_id.add h1).add h2).add (continuousAt_const.mul h2))
  have hφ0 : φ 0 = 0 := by
    simp only [hφdef, Real.zero_rpow he.ne', Real.zero_rpow hβ.ne']; ring
  obtain ⟨δ₀, hδ₀, hδε⟩ := exists_pos_le_of_continuousAt hcφ hφ0 (half_pos hε)
  refine ⟨δ₀, hδ₀, ?_⟩
  intro T' hT'T F₀ Φ Φ' hf₀ hF₀ hF₀0 hsupF hlipF h h' hMf hMF hρ hρ' hρF hLip hLip' δ hδ hδδ₀ hfF t ht
    x x' hxx
  have hδβ : 0 < δ ^ β := Real.rpow_pos_of_pos hδ _
  set D := (C₂ + 1) * δ ^ β with hDdef
  have hD : 0 < D := by positivity
  have hdisp : ∀ z, ‖Φ t z - Φ' t z‖ ≤ D := fun z =>
    (hst T' hT'T F₀ Φ Φ' hf₀ hF₀ hF₀0 h h' hMf hMF hρ hρ' hρF hLip hLip' δ hδ hfF t ht z).trans
      (by rw [hDdef]; nlinarith)
  have hmain := hsder T' hT'T r hr F₀ Φ Φ' hf₀ hF₀ hF₀0 hsupF hlipF h h' hMf hMF hρ hρ' hρF hLip hLip'
    t ht δ hδ hfF D hD hdisp x x' hxx
  have hφδ : φ δ ≤ ε / 2 := hδε δ hδ.le hδδ₀
  refine hmain.trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
  have e1 : C₁ * (outerC d s r + 8 / r) * (δ + δ ^ e + δ ^ β + D) = φ δ := by
    simp only [hφdef, hKrdef, hDdef]
  rw [e1]
  linarith

end KineticRiesz.Impl.LaneE.X5c
