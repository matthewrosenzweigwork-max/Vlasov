module

public import KineticRiesz.LaneG.FailureUStat
public import KineticRiesz.LaneG.FailurePotential
public import KineticRiesz.Frozen.Shared.particleEnergy
public import KineticRiesz.Frozen.Shared.vlasovEnergy
public import KineticRiesz.Frozen.Shared.VlasovEnergyFinite
public import KineticRiesz.Frozen.Shared.prodLaw

/-!
# th:failure, node F18b: energy convergence in mean for the product law

Consumer: th:failure conjunct 5 (`EnergyCond`) along particle numbers not divisible by `m`, where
`Q_N = f₀^{⊗N}` (source l.6811). For `f` with bounded spatial density, finite kinetic energy and
(for `s = 0`) a finite `log(1+|x|)` moment, `H(f)` is finite and `E_{f^{⊗N}} |H_N - H(f)| → 0`:
the kinetic part by the `L¹` law of large numbers for means, the interaction by the one for pair sums
(`FailureUStat`). The pair potential is integrable under `f ⊗ f` by lane F's near/far bound
(`restore_pair_pos`, `restore_pair_neg`) with the ball integrability of `FailurePotential`.
-/

set_option autoImplicit false

public section
noncomputable section

namespace KineticRiesz.Impl.LaneG.Failure

open MeasureTheory Set Metric Filter Topology KineticRiesz KineticRiesz.Impl.LaneF
open scoped ENNReal

variable {d : ℕ}

theorem measurable_spatialDensityL {f : Phase d → ℝ} (hfm : Measurable f) :
    Measurable (spatialDensityL f) :=
  (ENNReal.measurable_ofReal.comp hfm).lintegral_prod_right'

theorem lintegral_fst_densMeas {f : Phase d → ℝ} (hfm : Measurable f) {F : Pos d → ℝ≥0∞}
    (hFm : Measurable F) :
    ∫⁻ z, F z.1 ∂(densMeas f) = ∫⁻ x, F x * spatialDensityL f x := by
  unfold densMeas
  rw [lintegral_withDensity_eq_lintegral_mul _
    (show Measurable fun z : Phase d => ENNReal.ofReal (f z) from ENNReal.measurable_ofReal.comp hfm)
    (show Measurable fun z : Phase d => F z.1 from hFm.comp measurable_fst)]
  simp only [Pi.mul_apply]
  rw [Measure.volume_eq_prod, lintegral_prod (fun z : Phase d => ENNReal.ofReal (f z) * F z.1)
    (show Measurable fun z : Phase d => ENNReal.ofReal (f z) * F z.1 from
      (ENNReal.measurable_ofReal.comp hfm).mul (hFm.comp measurable_fst)).aemeasurable]
  refine lintegral_congr fun x => ?_
  rw [spatialDensityL, ← lintegral_const_mul (F x)
    (show Measurable fun v : Pos d => ENNReal.ofReal (f (x, v)) from
      ENNReal.measurable_ofReal.comp (hfm.comp measurable_prodMk_left))]
  exact lintegral_congr fun v => mul_comm _ _

theorem lintegral_pair_densMeas {f : Phase d → ℝ} (hfm : Measurable f)
    {G : Pos d × Pos d → ℝ≥0∞} (hG : Measurable G) :
    ∫⁻ p : Phase d × Phase d, G (p.1.1, p.2.1) ∂((densMeas f).prod (densMeas f)) =
      ∫⁻ q : Pos d × Pos d, G q * spatialDensityL f q.1 * spatialDensityL f q.2 := by
  have hρm := measurable_spatialDensityL hfm
  have : SFinite (densMeas f) := by unfold densMeas; infer_instance
  rw [lintegral_prod (fun p : Phase d × Phase d => G (p.1.1, p.2.1))
    (show Measurable fun p : Phase d × Phase d => G (p.1.1, p.2.1) from
      hG.comp (by fun_prop)).aemeasurable]
  have h1 : ∀ z : Phase d, ∫⁻ w, G (z.1, w.1) ∂(densMeas f) =
      ∫⁻ y, G (z.1, y) * spatialDensityL f y ∂volume := fun z =>
    lintegral_fst_densMeas hfm (hG.comp measurable_prodMk_left)
  simp_rw [h1]
  have hHm : Measurable fun x : Pos d => ∫⁻ y, G (x, y) * spatialDensityL f y :=
    (hG.mul (hρm.comp measurable_snd)).lintegral_prod_right'
  rw [lintegral_fst_densMeas hfm hHm, Measure.volume_eq_prod,
    lintegral_prod (fun q : Pos d × Pos d => G q * spatialDensityL f q.1 * spatialDensityL f q.2)
      (show Measurable fun q : Pos d × Pos d => G q * spatialDensityL f q.1 * spatialDensityL f q.2
        from (hG.mul (hρm.comp measurable_fst)).mul (hρm.comp measurable_snd)).aemeasurable]
  refine lintegral_congr fun x => ?_
  rw [← lintegral_mul_const (spatialDensityL f x)
    (show Measurable fun y : Pos d => G (x, y) * spatialDensityL f y from
      (hG.comp measurable_prodMk_left).mul hρm)]
  exact lintegral_congr fun y => by ring

/-- **F18b.** Finite energy and `E_{f^{⊗N}} |H_N - H(f)| → 0`. -/
theorem tendsto_energy_prodLaw {s : ℝ} (hs : (0 < s ∧ s < d) ∨ (s = 0 ∧ 2 ≤ d))
    {f : Phase d → ℝ} (hf : IsProbDensity f) (hfm : Measurable f) {Mρ : ℝ≥0∞} (hMρ : Mρ ≠ ⊤)
    (hρ : ∀ᵐ x : Pos d, spatialDensityL f x ≤ Mρ) (hkin : kineticPart f ≠ ⊤)
    (hlog : ∫⁻ z, ENNReal.ofReal (Real.log (1 + ‖z.1‖)) ∂(densMeas f) ≠ ⊤) :
    VlasovEnergyFinite s f ∧
      Tendsto (fun N => ∫⁻ Z, ENNReal.ofReal |particleEnergy s Z - vlasovEnergy s f|
        ∂(prodLaw f N)) atTop (𝓝 0) := by
  have := restore_densMeas_isProb hf
  have hs0 : 0 ≤ s := by rcases hs with ⟨h, _⟩ | ⟨h, _⟩ <;> [exact h.le; exact h.ge]
  set ν := densMeas f
  have hWm := restore_measurable_rieszPotential (d := d) s
  set F : Phase d × Phase d → ℝ := fun p => rieszPotential s (p.1.1 - p.2.1)
  have hFm : Measurable F := hWm.comp (by fun_prop)
  -- positive and negative parts
  obtain ⟨C, hC⟩ := restore_rieszPotential_far (d := d) hs0 one_pos
  have hle : ENNReal.ofReal 1 • ν ≤ ν := by simp
  have hpos_le := restore_pair_pos hf hMρ hρ hWm hC (γ := 1) ν hle
  rw [ENNReal.ofReal_one, one_mul, one_mul] at hpos_le
  have hpos : ∫⁻ p, ENNReal.ofReal (F p) ∂(ν.prod ν) ≠ ⊤ :=
    ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨ENNReal.mul_ne_top hMρ
      (rieszPotential_ball_ne_top hs), ENNReal.ofReal_ne_top⟩) hpos_le
  have hneg : ∫⁻ p, ENNReal.ofReal (-F p) ∂(ν.prod ν) ≠ ⊤ := by
    rcases hs with ⟨hsp, _⟩ | ⟨rfl, _⟩
    · have := restore_pair_neg ν (G := fun _ => 0) measurable_const (W := rieszPotential s)
        (fun z w => restore_rieszPotential_neg_pos hsp z w)
      simp only [mul_zero, lintegral_zero] at this
      exact ne_top_of_le_ne_top ENNReal.zero_ne_top this
    · have := restore_pair_neg ν
        (G := fun z : Phase d => ENNReal.ofReal (Real.log (1 + ‖z.1‖)))
        (ENNReal.measurable_ofReal.comp (Real.measurable_log.comp
          (measurable_const.add (measurable_norm.comp measurable_fst))))
        (W := rieszPotential 0) (fun z w => restore_rieszPotential_neg_zero z w)
      refine ne_top_of_le_ne_top ?_ this
      rw [lintegral_const_mul _ (show Measurable fun z : Phase d =>
          ENNReal.ofReal (Real.log (1 + ‖z.1‖)) from ENNReal.measurable_ofReal.comp
            (Real.measurable_log.comp (measurable_const.add (measurable_norm.comp measurable_fst))))]
      exact ENNReal.mul_ne_top ENNReal.ofNat_ne_top hlog
  have hFi : Integrable F (ν.prod ν) := by
    refine ⟨hFm.aestronglyMeasurable, ?_⟩
    unfold HasFiniteIntegral
    calc ∫⁻ p, ‖F p‖ₑ ∂(ν.prod ν) ≤ ∫⁻ p, (ENNReal.ofReal (F p) + ENNReal.ofReal (-F p))
          ∂(ν.prod ν) := lintegral_mono fun p => by
            rw [Real.enorm_eq_ofReal_abs]; exact restore_ofReal_abs_le _
      _ < ⊤ := by
          rw [lintegral_add_left (show Measurable fun p => ENNReal.ofReal (F p) from
            ENNReal.measurable_ofReal.comp hFm)]
          exact ENNReal.add_lt_top.2 ⟨hpos.lt_top, hneg.lt_top⟩
  -- identification with the interaction parts
  have hIpos : interactionPos s f = ∫⁻ p, ENNReal.ofReal (F p) ∂(ν.prod ν) := by
    rw [lintegral_pair_densMeas hfm (G := fun q : Pos d × Pos d =>
      ENNReal.ofReal (rieszPotential s (q.1 - q.2)))
      (ENNReal.measurable_ofReal.comp (hWm.comp (by fun_prop)))]
    rfl
  have hIneg : interactionNeg s f = ∫⁻ p, ENNReal.ofReal (-F p) ∂(ν.prod ν) := by
    rw [lintegral_pair_densMeas hfm (G := fun q : Pos d × Pos d =>
      ENNReal.ofReal (-rieszPotential s (q.1 - q.2)))
      (ENNReal.measurable_ofReal.comp (hWm.comp (by fun_prop)).neg)]
    rfl
  have hI : ∫ p, F p ∂(ν.prod ν) = (interactionPos s f).toReal - (interactionNeg s f).toReal := by
    rw [integral_eq_lintegral_pos_part_sub_lintegral_neg_part hFi, hIpos, hIneg]
  -- kinetic part
  set g : Phase d → ℝ := fun z => ‖z.2‖ ^ 2
  have hgm : Measurable g := (measurable_norm.comp measurable_snd).pow_const 2
  have hglin : ∫⁻ z, ENNReal.ofReal (g z) ∂ν = kineticPart f := restore_kinetic_eq hf
  have hgi : Integrable g ν := by
    refine ⟨hgm.aestronglyMeasurable, ?_⟩
    unfold HasFiniteIntegral
    calc ∫⁻ z, ‖g z‖ₑ ∂ν = ∫⁻ z, ENNReal.ofReal (g z) ∂ν :=
          lintegral_congr fun z => by rw [Real.enorm_eq_ofReal_abs, abs_of_nonneg (by positivity)]
      _ < ⊤ := by rw [hglin]; exact hkin.lt_top
  have hK : ∫ z, g z ∂ν = (kineticPart f).toReal := by
    rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun z => by positivity)
      hgm.aestronglyMeasurable, hglin]
  have hfin : VlasovEnergyFinite s f :=
    ⟨hkin.lt_top, hIpos ▸ hpos.lt_top, hIneg ▸ hneg.lt_top⟩
  refine ⟨hfin, ?_⟩
  have hH : vlasovEnergy s f = (∫ z, g z ∂ν) / 2 + (∫ p, F p ∂(ν.prod ν)) / 2 := by
    rw [hK, hI, vlasovEnergy]; ring
  have h1 := tendsto_mean_L1 ν hgm hgi
  have h2 := tendsto_pairSum_L1 ν hFm hFi
  have hsum := (ENNReal.tendsto_ofReal h1).add (ENNReal.tendsto_ofReal h2)
  rw [ENNReal.ofReal_zero, add_zero] at hsum
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum
    (fun _ => bot_le) fun N => ?_
  set P := Measure.pi fun _ : Fin N => ν
  have hprod : prodLaw f N = P := rfl
  rw [hprod]
  set A : (Fin N → Phase d) → ℝ := fun Z => (2 * (N : ℝ))⁻¹ * ∑ i, g (Z i) - (∫ z, g z ∂ν) / 2
  set B : (Fin N → Phase d) → ℝ := fun Z => ((N : ℝ) ^ 2)⁻¹ *
    ∑ p ∈ (Finset.univ : Finset (Fin N × Fin N)).filter (fun p => p.1 < p.2), F (Z p.1, Z p.2) -
      (∫ p, F p ∂(ν.prod ν)) / 2
  have hAi : Integrable A P := ((integrable_finsetSum _ fun i _ =>
    (measurePreserving_eval (μ := fun _ : Fin N => ν) i).integrable_comp_of_integrable hgi).const_mul
      _).sub (integrable_const _)
  have hBi : Integrable B P := ((integrable_finsetSum _ fun p hp =>
    integrable_pair_pi ν (Finset.mem_filter.1 hp).2.ne hFi).const_mul _).sub (integrable_const _)
  have hpt : ∀ Z : Fin N → Phase d, particleEnergy s Z - vlasovEnergy s f = A Z + B Z := by
    intro Z
    simp only [A, B, particleEnergy, hH, g, F]
    ring
  calc ∫⁻ Z, ENNReal.ofReal |particleEnergy s Z - vlasovEnergy s f| ∂P
      ≤ ∫⁻ Z, (ENNReal.ofReal |A Z| + ENNReal.ofReal |B Z|) ∂P := lintegral_mono fun Z => by
        rw [hpt, ← ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _)]
        exact ENNReal.ofReal_le_ofReal (abs_add_le _ _)
    _ = ENNReal.ofReal (∫ Z, |A Z| ∂P) + ENNReal.ofReal (∫ Z, |B Z| ∂P) := by
        rw [lintegral_add_left (show Measurable fun Z => ENNReal.ofReal |A Z| from
            ENNReal.measurable_ofReal.comp ?_),
          ofReal_integral_eq_lintegral_ofReal hAi.abs (Eventually.of_forall fun _ => abs_nonneg _),
          ofReal_integral_eq_lintegral_ofReal hBi.abs (Eventually.of_forall fun _ => abs_nonneg _)]
        exact continuous_abs.measurable.comp ((measurable_const.mul (Finset.measurable_sum _
          fun i _ => hgm.comp (measurable_pi_apply i))).sub measurable_const)
