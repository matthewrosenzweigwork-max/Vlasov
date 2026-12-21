module

public import KineticRiesz.Impl.LaneE.X5cExt
public import KineticRiesz.Impl.LaneE.X5dStab

/-!
# th:main approximation chain, X5c.2 input: uniform-horizon stability above Coulomb

`super_unif` and `stab_gt_unif` are X5d.5 (`norm_rieszField_sub_le_super`) and X5d.8
(`x5d_stab_gt`) with the constant chosen at horizon `T` and valid for every horizon `T' ≤ T`. The
proofs are those of X5d.5/X5d.8 verbatim, with Lane B's `density_gap` replaced by `density_gap_unif`
(free-flow extension, `X5cExt`) and the Gronwall constant taken at `|T|`.
-/

set_option autoImplicit false

@[expose] public section

namespace KineticRiesz.Impl.LaneE.X5c

open MeasureTheory Set Filter Topology Metric
open scoped ENNReal NNReal
open KineticRiesz KineticRiesz.Impl.LaneE.X5d

variable {d : ℕ}

/-- eq:super (X5d.5), uniform in the horizon `T' ≤ T`. -/
theorem super_unif (hd : 2 ≤ d) {s : ℝ} (hs0 : 0 ≤ s)
    (hsd : s < (d : ℝ) - 1) (hsd2 : (d : ℝ) - 2 < s) {f₀ : Phase d → ℝ} (hf₀0 : ∀ z, 0 ≤ f₀ z)
    {g : Phase d → ℝ} (hgf : g =ᵐ[volume] f₀)
    (hsup : (∑' ν : Fin d → ℤ, ⨆ z ∈ velocitySlab ν, ENNReal.ofReal (g z)) < ⊤)
    (hlipg : (∑' ν : Fin d → ℤ, ⨆ z ∈ velocitySlab ν, ⨆ z' ∈ velocitySlab ν,
      ⨆ (_ : z ≠ z'), edist (g z) (g z') / edist z z') < ⊤)
    (T : ℝ) (R L M : ℝ≥0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ T' : ℝ, T' ≤ T → ∀ (F₀ : Phase d → ℝ) (Φ Φ' : ℝ → Phase d → Phase d),
      Integrable f₀ → Integrable F₀ → (∀ z, 0 ≤ F₀ z) →
      IsRieszCharSol s f₀ T' Φ → IsRieszCharSol s F₀ T' Φ' →
      (volume.withDensity fun z => ENNReal.ofReal (f₀ z)) univ ≤ M →
      (volume.withDensity fun z => ENNReal.ofReal (F₀ z)) univ ≤ M →
      (∀ t ∈ Icc (0 : ℝ) T', (pushDensity f₀ Φ t).map Prod.fst ≤ (R : ℝ≥0∞) • volume) →
      (∀ t ∈ Icc (0 : ℝ) T', (pushDensity f₀ Φ' t).map Prod.fst ≤ (R : ℝ≥0∞) • volume) →
      (∀ t ∈ Icc (0 : ℝ) T', (pushDensity F₀ Φ' t).map Prod.fst ≤ (R : ℝ≥0∞) • volume) →
      (∀ t ∈ Icc (0 : ℝ) T', LipschitzWith L (rieszField s ((pushDensity f₀ Φ t).map Prod.fst))) →
      (∀ t ∈ Icc (0 : ℝ) T', LipschitzWith L (rieszField s ((pushDensity F₀ Φ' t).map Prod.fst))) →
      ∀ t ∈ Icc (0 : ℝ) T', ∀ δ : ℝ, 0 < δ → ∫ z, |f₀ z - F₀ z| ≤ δ →
      ∀ D : ℝ, 0 < D → (∀ z, ‖Φ t z - Φ' t z‖ ≤ D) → ∀ x x' : Pos d, ‖x - x'‖ ≤ D →
      ‖rieszField s ((pushDensity f₀ Φ t).map Prod.fst) x -
          rieszField s ((pushDensity F₀ Φ' t).map Prod.fst) x'‖ ≤
        C * (δ ^ (1 - (s + 1) / d) + D) := by
  have hd1 : 1 ≤ d := by omega
  have hs1 : s + 1 < d := by linarith
  set B : ℝ≥0 := ⟨superB d s R M, superB_nonneg hs1 R M⟩ with hBdef
  obtain ⟨C₀, hC₀⟩ := density_gap_unif hf₀0 hgf hsup hlipg T L B
  have hgc := LaneA.continuous_of_slabLip_sum hlipg
  have hg0 := KineticRiesz.Impl.IntFlow.nonneg_of_continuous hgc hf₀0 hgf
  set N := LaneA.nearConst d s with hN
  have hN0 : 0 ≤ N := LaneA.nearConst_nonneg hs1
  set V1 := (d : ℝ) * volume.real (ball (0 : Pos d) 1) * (2 ^ (d - 1) * 2) with hV1
  have hV10 : 0 ≤ V1 := by positivity
  set cF := (s + 3) * 2 ^ (s + 2) with hcF
  have hcF0 : 0 ≤ cF := by positivity
  have hmc0 := massConst_nonneg hs1 R
  have hB0 := superB_nonneg hs1 R M
  set C := (L : ℝ) + max C₀ 0 * N + cF * M + R * V1 + 12 * superB d s R M + massConst d s R
    with hCdef
  have hC0 : 0 ≤ C := by positivity
  refine ⟨C, hC0, ?_⟩
  intro T' hT'T F₀ Φ Φ' hf₀ hF₀ hF₀0 h h' hMf hMF hρ hρ' hρF hLip hLip' t ht δ hδ hfF D hD0 hsupD x x' hxx
  have hβ : 0 ≤ δ ^ (1 - (s + 1) / d) := Real.rpow_nonneg hδ.le _
  have hc : Continuous (Φ t) := LaneA.rieszCharSol_continuous_slice h ht
  have hc' : Continuous (Φ' t) := LaneA.rieszCharSol_continuous_slice h' ht
  have hBf : ∀ u ∈ Icc (0 : ℝ) T', ∀ y, ‖rieszField s ((pushDensity f₀ Φ u).map Prod.fst) y‖ ≤ B :=
    fun u hu y => LaneA.field_bound hd1 hs0 hs1 (hρ u hu)
      (pushDensity_map_fst_univ_le (LaneA.rieszCharSol_continuous_slice h hu).measurable hMf) y
  have hBF : ∀ u ∈ Icc (0 : ℝ) T', ∀ y, ‖rieszField s ((pushDensity F₀ Φ' u).map Prod.fst) y‖ ≤ B :=
    fun u hu y => LaneA.field_bound hd1 hs0 hs1 (hρF u hu)
      (pushDensity_map_fst_univ_le (LaneA.rieszCharSol_continuous_slice h' hu).measurable hMF) y
  -- large displacements: boundedness
  rcases le_or_gt D (1 / 6) with hD | hD
  swap
  · calc _ ≤ ‖rieszField s ((pushDensity f₀ Φ t).map Prod.fst) x‖ +
          ‖rieszField s ((pushDensity F₀ Φ' t).map Prod.fst) x'‖ := norm_sub_le _ _
      _ ≤ superB d s R M + superB d s R M := add_le_add (hBf t ht x) (hBF t ht x')
      _ ≤ 12 * superB d s R M * D := by nlinarith
      _ ≤ C * (δ ^ (1 - (s + 1) / d) + D) := by
          have h1 : 12 * superB d s R M ≤ C := by
            rw [hCdef]
            have : 0 ≤ max C₀ 0 * N := mul_nonneg (le_max_right _ _) hN0
            have : 0 ≤ cF * M := mul_nonneg hcF0 M.coe_nonneg
            have : 0 ≤ (R : ℝ) * V1 := mul_nonneg R.coe_nonneg hV10
            have : (0 : ℝ) ≤ L := L.coe_nonneg
            linarith
          nlinarith
  -- small displacements
  have hX : Measurable (fun z => (Φ t z).1) := measurable_fst.comp hc.measurable
  have hX' : Measurable (fun z => (Φ' t z).1) := measurable_fst.comp hc'.measurable
  have hmapf := LaneA.pushDensity_map_fst f₀ hc.measurable
  have hmapf' := LaneA.pushDensity_map_fst f₀ hc'.measurable
  have hmapF' := LaneA.pushDensity_map_fst F₀ hc'.measurable
  -- term 1: Lipschitz in the evaluation point
  have hfirst : ‖rieszField s ((pushDensity f₀ Φ t).map Prod.fst) x -
      rieszField s ((pushDensity f₀ Φ t).map Prod.fst) x'‖ ≤ L * D := by
    have := (hLip t ht).dist_le_mul x x'
    rw [dist_eq_norm, dist_eq_norm] at this
    exact this.trans (mul_le_mul_of_nonneg_left hxx L.coe_nonneg)
  -- term 2: same density, two flows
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
  have hρr := KineticRiesz.Impl.IntFlow.pushDensity_map_fst hf₀0 hgf hsup hlipg hLip hBf hmeas
    hint heq ht hΨ
  have hρr' := KineticRiesz.Impl.IntFlow.pushDensity_map_fst hf₀0 hgf hsup hlipg hLip' hBF hmeas'
    hint' heq' ht hΨ'
  have hrm : Measurable (fun y : Pos d => ∫ v, g (Ψ (y, v))) := by
    have hsm : StronglyMeasurable (fun p : Phase d => g (Ψ p)) :=
      (hgc.comp hΨL.continuous).stronglyMeasurable
    exact (hsm.integral_prod_right' (ν := (volume : Measure (Pos d)))).measurable
  have hrm' : Measurable (fun y : Pos d => ∫ v, g (Ψ' (y, v))) := by
    have hsm : StronglyMeasurable (fun p : Phase d => g (Ψ' p)) :=
      (hgc.comp hΨL'.continuous).stronglyMeasurable
    exact (hsm.integral_prod_right' (ν := (volume : Measure (Pos d)))).measurable
  have hr0 : ∀ y : Pos d, 0 ≤ ∫ v, g (Ψ (y, v)) := fun y => integral_nonneg (fun v => hg0 _)
  have hr0' : ∀ y : Pos d, 0 ≤ ∫ v, g (Ψ' (y, v)) := fun y => integral_nonneg (fun v => hg0 _)
  have hgapr : ∀ y : Pos d, |(∫ v, g (Ψ (y, v))) - ∫ v, g (Ψ' (y, v))| ≤ max C₀ 0 * D := fun y =>
    (hC₀ T' hT'T _ _ Φ Φ' hLip hBf hint heq hLip' hBF hint' heq' t ht Ψ Ψ' hΨ hΨ' D (by linarith)
      hsupD y).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hD0.le)
  have hXX : ∀ w, ‖(Φ t w).1 - (Φ' t w).1‖ ≤ D := fun w =>
    (norm_fst_le (Φ t w - Φ' t w)).trans (hsupD w)
  have hρX : (volume.withDensity fun z => ENNReal.ofReal (f₀ z)).map (fun z => (Φ t z).1) ≤
      (R : ℝ≥0∞) • volume := by rw [← hmapf]; exact hρ t ht
  have hρX' : (volume.withDensity fun z => ENNReal.ofReal (f₀ z)).map (fun z => (Φ' t z).1) ≤
      (R : ℝ≥0∞) • volume := by rw [← hmapf']; exact hρ' t ht
  have hρFX' : (volume.withDensity fun z => ENNReal.ofReal (F₀ z)).map (fun z => (Φ' t z).1) ≤
      (R : ℝ≥0∞) • volume := by rw [← hmapF']; exact hρF t ht
  have hsecond := same_density_gap hd1 hs0 hs1 hMf hX hX' hρX hrm hrm' hr0 hr0'
    (by rw [← hmapf]; exact hρr) (by rw [← hmapf']; exact hρr') (by positivity) hgapr x'
    (integrable_force_map hd1 hs0 hs1 hf₀0 hf₀ hX hρX x')
    (integrable_force_map hd1 hs0 hs1 hf₀0 hf₀ hX' hρX' x') hD0 hD hXX
  rw [← hmapf, ← hmapf'] at hsecond
  -- term 3: change of density along `Φ'`
  have hthird := norm_rieszField_sub_le_mass hd1 hs0 hs1 hf₀0 hF₀0 hf₀ hF₀ hX' hρX' hρFX' hδ hfF x'
  rw [← hmapf', ← hmapF'] at hthird
  set a := rieszField s ((pushDensity f₀ Φ t).map Prod.fst) x
  set b := rieszField s ((pushDensity f₀ Φ t).map Prod.fst) x'
  set b' := rieszField s ((pushDensity f₀ Φ' t).map Prod.fst) x'
  set c := rieszField s ((pushDensity F₀ Φ' t).map Prod.fst) x'
  have hdec : a - c = (a - b) + ((b - b') + (b' - c)) := by abel
  calc ‖a - c‖ ≤ ‖a - b‖ + (‖b - b'‖ + ‖b' - c‖) := by
        rw [hdec]; exact (norm_add_le _ _).trans (add_le_add le_rfl (norm_add_le _ _))
    _ ≤ L * D + ((max C₀ 0 * D) * N + (cF * D * M +
          R * (d * volume.real (ball (0 : Pos d) 1) * (2 ^ (d - 1) * (2 * D)))) +
          massConst d s R * δ ^ (1 - (s + 1) / d)) :=
        add_le_add hfirst (add_le_add hsecond hthird)
    _ = ((L : ℝ) + max C₀ 0 * N + cF * M + R * V1) * D + massConst d s R * δ ^ (1 - (s + 1) / d) := by
        rw [hV1]; ring
    _ ≤ C * (δ ^ (1 - (s + 1) / d) + D) := by
        have hle1 : (L : ℝ) + max C₀ 0 * N + cF * M + R * V1 ≤ C := by
          rw [hCdef]; nlinarith
        have hle2 : massConst d s R ≤ C := by
          rw [hCdef]
          have : 0 ≤ max C₀ 0 * N := mul_nonneg (le_max_right _ _) hN0
          have : 0 ≤ cF * M := mul_nonneg hcF0 M.coe_nonneg
          have : 0 ≤ (R : ℝ) * V1 := mul_nonneg R.coe_nonneg hV10
          have : (0 : ℝ) ≤ L := L.coe_nonneg
          linarith
        nlinarith


/-- X5d.8 above Coulomb, uniform in the horizon `T' ≤ T`. -/
theorem stab_gt_unif (hd : 2 ≤ d) {s : ℝ} (hs0 : 0 ≤ s)
    (hsd : s < (d : ℝ) - 1) (hsd2 : (d : ℝ) - 2 < s) {f₀ : Phase d → ℝ} (hf₀0 : ∀ z, 0 ≤ f₀ z)
    {g : Phase d → ℝ} (hgf : g =ᵐ[volume] f₀)
    (hsup : (∑' ν : Fin d → ℤ, ⨆ z ∈ velocitySlab ν, ENNReal.ofReal (g z)) < ⊤)
    (hlipg : (∑' ν : Fin d → ℤ, ⨆ z ∈ velocitySlab ν, ⨆ z' ∈ velocitySlab ν,
      ⨆ (_ : z ≠ z'), edist (g z) (g z') / edist z z') < ⊤)
    (T : ℝ) (R L M : ℝ≥0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ T' : ℝ, T' ≤ T → ∀ (F₀ : Phase d → ℝ) (Φ Φ' : ℝ → Phase d → Phase d),
      Integrable f₀ → Integrable F₀ → (∀ z, 0 ≤ F₀ z) →
      IsRieszCharSol s f₀ T' Φ → IsRieszCharSol s F₀ T' Φ' →
      (volume.withDensity fun z => ENNReal.ofReal (f₀ z)) univ ≤ M →
      (volume.withDensity fun z => ENNReal.ofReal (F₀ z)) univ ≤ M →
      (∀ t ∈ Icc (0 : ℝ) T', (pushDensity f₀ Φ t).map Prod.fst ≤ (R : ℝ≥0∞) • volume) →
      (∀ t ∈ Icc (0 : ℝ) T', (pushDensity f₀ Φ' t).map Prod.fst ≤ (R : ℝ≥0∞) • volume) →
      (∀ t ∈ Icc (0 : ℝ) T', (pushDensity F₀ Φ' t).map Prod.fst ≤ (R : ℝ≥0∞) • volume) →
      (∀ t ∈ Icc (0 : ℝ) T', LipschitzWith L (rieszField s ((pushDensity f₀ Φ t).map Prod.fst))) →
      (∀ t ∈ Icc (0 : ℝ) T', LipschitzWith L (rieszField s ((pushDensity F₀ Φ' t).map Prod.fst))) →
      ∀ δ : ℝ, 0 < δ → ∫ z, |f₀ z - F₀ z| ≤ δ →
      ∀ t ∈ Icc (0 : ℝ) T', ∀ z, ‖Φ t z - Φ' t z‖ ≤ C * δ ^ (1 - (s + 1) / d) := by
  have hd1 : 1 ≤ d := by omega
  have hs1 : s + 1 < d := by linarith
  obtain ⟨Cs, hCs0, hCs⟩ := super_unif hd hs0 hsd hsd2 hf₀0 hgf hsup hlipg T R L M
  set K := 1 + Cs with hKdef
  have hK0 : 0 ≤ K := by positivity
  set C := 2 * (1 + |T| * Cs) * Real.exp (K * |T|) with hCdef
  refine ⟨C, by positivity, ?_⟩
  intro T' hT'T F₀ Φ Φ' hf₀ hF₀ hF₀0 h h' hMf hMF hρ hρ' hρF hLip hLip' δ hδ hfF t ht z
  have hT : 0 ≤ T' := ht.1.trans ht.2
  have hTabs : T' ≤ |T| := hT'T.trans (le_abs_self T)
  set β := 1 - (s + 1) / d with hβdef
  set η := δ ^ β with hηdef
  have hη : 0 < η := Real.rpow_pos_of_pos hδ _
  have hBf := field_bound_sol hd1 hs0 hs1 h hMf hρ
  have hBF := field_bound_sol hd1 hs0 hs1 h' hMF hρF
  obtain ⟨hle, hcont, hD0, hDnn⟩ :=
    dispSup_props h.field_integrable h.flow_eq h'.field_integrable h'.flow_eq hBf hBF hT
  set a := η * (1 + T' * Cs) with hadef
  have ha : 0 < a := by rw [hadef]; positivity
  set Dη : ℝ → ℝ := fun u => dispSup Φ Φ' u + η with hDηdef
  have hDηc : ContinuousOn Dη (Icc 0 T') := hcont.add continuousOn_const
  have hDη0 : Dη 0 ≤ a := by
    simp only [hDηdef, hD0, zero_add, hadef]
    have : 0 ≤ η * (T' * Cs) := by positivity
    nlinarith
  have hineq : ∀ τ ∈ Icc (0 : ℝ) T', Dη τ ≤ a + ∫ u in (0 : ℝ)..τ, K * Dη u := by
    intro τ hτ
    have hsub : Icc (0 : ℝ) τ ⊆ Icc 0 T' := Icc_subset_Icc_right hτ.2
    have hDc : ContinuousOn Dη (Icc 0 τ) := hDηc.mono hsub
    have hgi : IntervalIntegrable (fun u => Cs * (η + Dη u)) volume 0 τ := by
      refine ContinuousOn.intervalIntegrable ?_
      rw [uIcc_of_le hτ.1]; exact continuousOn_const.mul (continuousOn_const.add hDc)
    have hDi : IntervalIntegrable (fun u => dispSup Φ Φ' u + Cs * (η + Dη u)) volume 0 τ := by
      refine ContinuousOn.intervalIntegrable ?_
      rw [uIcc_of_le hτ.1]
      exact (hcont.mono hsub).add (continuousOn_const.mul (continuousOn_const.add hDc))
    have hKi : IntervalIntegrable (fun u => K * Dη u + Cs * η) volume 0 τ := by
      refine ContinuousOn.intervalIntegrable ?_
      rw [uIcc_of_le hτ.1]; exact (continuousOn_const.mul hDc).add continuousOn_const
    have hstep := dispSup_le_integral h.field_integrable h.flow_eq h'.field_integrable h'.flow_eq
      hBf hBF hτ hgi (fun u hu w => by
        have hu' := hsub hu
        have hpos : 0 < Dη u := by simp only [hDηdef]; linarith [hDnn u hu']
        have hdisp : ∀ w', ‖Φ u w' - Φ' u w'‖ ≤ Dη u := fun w' =>
          (hle u hu' w').trans (by simp only [hDηdef]; linarith)
        exact hCs T' hT'T F₀ Φ Φ' hf₀ hF₀ hF₀0 h h' hMf hMF hρ hρ' hρF hLip hLip' u hu' δ hδ hfF (Dη u)
          hpos hdisp _ _ ((norm_fst_le _).trans (hdisp w)))
    have hmono : ∫ u in (0 : ℝ)..τ, (dispSup Φ Φ' u + Cs * (η + Dη u)) ≤
        ∫ u in (0 : ℝ)..τ, (K * Dη u + Cs * η) := by
      refine intervalIntegral.integral_mono_on hτ.1 hDi hKi (fun u hu => ?_)
      have h2 : dispSup Φ Φ' u ≤ Dη u := by simp only [hDηdef]; linarith
      rw [hKdef]; nlinarith
    have hsplit : ∫ u in (0 : ℝ)..τ, (K * Dη u + Cs * η) =
        (∫ u in (0 : ℝ)..τ, K * Dη u) + τ * (Cs * η) := by
      rw [intervalIntegral.integral_add
        (by refine ContinuousOn.intervalIntegrable ?_; rw [uIcc_of_le hτ.1]
            exact continuousOn_const.mul hDc) intervalIntegrable_const,
        intervalIntegral.integral_const, sub_zero, smul_eq_mul]
    have hτm : τ * (Cs * η) ≤ T' * Cs * η := by
      have : 0 ≤ Cs * η := by positivity
      nlinarith [hτ.2]
    show dispSup Φ Φ' τ + η ≤ a + _
    rw [hadef]; nlinarith
  have hfin := lt_gronwall hK0 (show a < 2 * a by linarith) hDηc hDη0 hineq t ht
  have hexp : Real.exp (K * t) ≤ Real.exp (K * |T|) :=
    Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (ht.2.trans hTabs) hK0)
  have hT'' : 1 + T' * Cs ≤ 1 + |T| * Cs := by nlinarith
  calc ‖Φ t z - Φ' t z‖ ≤ dispSup Φ Φ' t := hle t ht z
    _ ≤ Dη t := by simp only [hDηdef]; linarith
    _ ≤ 2 * a * Real.exp (K * t) := hfin.le
    _ ≤ C * η := by
        rw [hCdef, hadef]
        have : 0 ≤ 1 + T' * Cs := by positivity
        have he : 0 ≤ Real.exp (K * t) := (Real.exp_pos _).le
        calc 2 * (η * (1 + T' * Cs)) * Real.exp (K * t)
            ≤ 2 * (η * (1 + |T| * Cs)) * Real.exp (K * |T|) := by gcongr
          _ = _ := by ring

end KineticRiesz.Impl.LaneE.X5c
