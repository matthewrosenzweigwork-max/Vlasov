module

public import KineticRiesz.Impl.LaneH.GavgPotSample
public import KineticRiesz.Impl.LaneH.GavgEnergy
public import KineticRiesz.Impl.LaneH.GavgMeanFin

/-! # Lane H checked helpers: lem:gavg chain, node G10 (potential energy), the limit objects
Author: worker-H (Claude Opus 5.5), 2026-12-14. Checked-helper candidates, not anchors.
* `potJ s q = ∬ g_s(x-y) q(x) q(y)`; `interactionPos_fCirc_eq`: `H₊(f°) = potJ s c` (`ρ_{f°} = c`);
* `integral_densLaw_prod_eq`: eq:centE's limit `∫ g_s d(c_η ⊗ c_η) = (potJ s c_η).toReal`;
* `tendsto_potJ_restrict`: `potJ s c_η → potJ s c` as `η ↓ 0` (domination `c_η ≤ 2c`, l.7905-7907). -/

set_option autoImplicit false

public section

namespace KineticRiesz.Impl.LaneH

open Set MeasureTheory Filter Topology
open scoped ENNReal NNReal
open KineticRiesz KineticRiesz.LaneH

variable {d : ℕ}

/-- The Riesz self-interaction of a spatial density. -/
@[expose] noncomputable def potJ (s : ℝ) (q : Pos d → ℝ) : ℝ≥0∞ :=
  ∫⁻ z : Pos d × Pos d, ENNReal.ofReal (rieszPotential s (z.1 - z.2)) * ENNReal.ofReal (q z.1) *
    ENNReal.ofReal (q z.2)

variable {c p : Pos d → ℝ} {G0 : Phase d → ℝ} {Um : Phase d → Pos d}

theorem spatialDensityL_fCirc (hc0 : ∀ x, 0 ≤ c x) (hG0m : Measurable G0) (hG0nn : ∀ z, 0 ≤ G0 z)
    (hU : AEMeasurable Um (densMeas G0)) [IsProbabilityMeasure ((densMeas G0).map Um)]
    (hp : IsProbDens p) (hpc : Continuous p) (x : Pos d) :
    spatialDensityL (fCirc c p G0 Um) x = ENNReal.ofReal (c x) := by
  unfold spatialDensityL
  simp only [fCirc_eq hG0m hG0nn hU hpc]
  have hI := (integrable_conv_prod ((densMeas G0).map Um) hp hpc)
  rw [← ofReal_integral_eq_lintegral_ofReal (hI.1.integral_prod_left.const_mul _)
    (ae_of_all _ fun v => mul_nonneg (hc0 x) (integral_nonneg fun u => hp.1 _)),
    integral_const_mul, hI.2, mul_one]

theorem interactionPos_fCirc_eq {s : ℝ} (hc0 : ∀ x, 0 ≤ c x) (hG0m : Measurable G0)
    (hG0nn : ∀ z, 0 ≤ G0 z) (hU : AEMeasurable Um (densMeas G0))
    [IsProbabilityMeasure ((densMeas G0).map Um)] (hp : IsProbDens p) (hpc : Continuous p) :
    interactionPos s (fCirc c p G0 Um) = potJ s c := by
  unfold interactionPos potJ
  simp_rw [spatialDensityL_fCirc hc0 hG0m hG0nn hU hp hpc]

theorem integral_densLaw_prod_eq {s : ℝ} (hs : 0 < s) {q : Pos d → ℝ} (hqm : Measurable q) :
    ∫ z, rieszPotential s (z.1 - z.2) ∂((KineticRiesz.LaneG.densLaw q).prod
      (KineticRiesz.LaneG.densLaw q)) = (potJ s q).toReal := by
  have hWm : Measurable fun z : Pos d × Pos d => rieszPotential s (z.1 - z.2) :=
    (measurable_rieszPotential s).comp (measurable_fst.sub measurable_snd)
  have hWnn : ∀ z : Pos d × Pos d, 0 ≤ rieszPotential s (z.1 - z.2) := fun z => by
    simp only [rieszPotential, hs.ne', ite_false]; positivity
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hWnn) hWm.aestronglyMeasurable]
  congr 1
  unfold KineticRiesz.LaneG.densLaw potJ
  rw [prod_withDensity hqm.ennreal_ofReal hqm.ennreal_ofReal,
    lintegral_withDensity_eq_lintegral_mul _
      (f := fun z : Pos d × Pos d => ENNReal.ofReal (q z.1) * ENNReal.ofReal (q z.2))
      ((hqm.comp measurable_fst).ennreal_ofReal.mul (hqm.comp measurable_snd).ennreal_ofReal)
      hWm.ennreal_ofReal]
  refine lintegral_congr fun z => ?_
  simp only [Pi.mul_apply]
  ring

theorem tendsto_potJ_restrict {s : ℝ} (hs : 0 < s) {positiveKind : Bool}
    (hc : RadialKind positiveKind c) (hfin : potJ s c ≠ ⊤) :
    Tendsto (fun η => potJ s (restrictDensity (restrictRadius positiveKind η) c)) (𝓝[>] 0)
      (𝓝 (potJ s c)) := by
  have hWnn : ∀ z : Pos d, 0 ≤ rieszPotential s z := fun z => by
    simp only [rieszPotential, hs.ne', ite_false]; positivity
  have hWm : Measurable fun z : Pos d × Pos d => rieszPotential s (z.1 - z.2) :=
    (measurable_rieszPotential s).comp (measurable_fst.sub measurable_snd)
  have e : ∀ q : Pos d → ℝ, (∀ x, 0 ≤ q x) → ∀ z : Pos d × Pos d,
      ENNReal.ofReal (rieszPotential s (z.1 - z.2)) * ENNReal.ofReal (q z.1) * ENNReal.ofReal (q z.2) =
        ENNReal.ofReal (rieszPotential s (z.1 - z.2) * q z.1 * q z.2) := fun q hq z => by
    rw [ENNReal.ofReal_mul (mul_nonneg (hWnn _) (hq _)), ENNReal.ofReal_mul (hWnn _)]
  have hrnn : ∀ η, 0 < η → η < 1 → ∀ x,
      0 ≤ restrictDensity (restrictRadius positiveKind η) c x := fun η h0 h1 x =>
    (hc.isProbDens_restrict h0 h1).1 x
  set bound : Pos d × Pos d → ℝ≥0∞ := fun z => 4 * (ENNReal.ofReal (rieszPotential s (z.1 - z.2)) *
    ENNReal.ofReal (c z.1) * ENNReal.ofReal (c z.2))
  have hlt : ∀ᶠ η in 𝓝[>] (0 : ℝ), 0 < η ∧ η < 1 := by
    filter_upwards [self_mem_nhdsWithin, Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)]
      with η h0 h1 using ⟨h0, h1.2⟩
  have := tendsto_lintegral_filter_of_dominated_convergence (μ := (volume : Measure (Pos d × Pos d)))
    (F := fun η z => ENNReal.ofReal (rieszPotential s (z.1 - z.2)) *
      ENNReal.ofReal (restrictDensity (restrictRadius positiveKind η) c z.1) *
      ENNReal.ofReal (restrictDensity (restrictRadius positiveKind η) c z.2))
    (f := fun z => ENNReal.ofReal (rieszPotential s (z.1 - z.2)) * ENNReal.ofReal (c z.1) *
      ENNReal.ofReal (c z.2)) bound
    (Eventually.of_forall fun η =>
      (hWm.ennreal_ofReal.mul ((measurable_restrictDensity hc.continuous _).comp
        measurable_fst).ennreal_ofReal).mul
        ((measurable_restrictDensity hc.continuous _).comp measurable_snd).ennreal_ofReal)
    (by
      filter_upwards [hc.eventually_restrict_le, hlt] with η hη hη01
      refine ae_of_all _ fun z => ?_
      simp only [bound]
      rw [e _ (hrnn η hη01.1 hη01.2) z, e c hc.1.1 z, ← ENNReal.ofReal_ofNat 4,
        ← ENNReal.ofReal_mul (by norm_num)]
      refine ENNReal.ofReal_le_ofReal ?_
      have h1 := hη z.1
      have h2 := hη z.2
      have h0 := hrnn η hη01.1 hη01.2 z.1
      have h0' := hrnn η hη01.1 hη01.2 z.2
      have hW := hWnn (z.1 - z.2)
      have : restrictDensity (restrictRadius positiveKind η) c z.1 *
          restrictDensity (restrictRadius positiveKind η) c z.2 ≤ (2 * c z.1) * (2 * c z.2) :=
        mul_le_mul h1 h2 h0' (by linarith)
      nlinarith [mul_le_mul_of_nonneg_left this hW])
    (by
      simp only [bound]
      rw [lintegral_const_mul' _ _ (by norm_num : (4 : ℝ≥0∞) ≠ ⊤)]
      exact ENNReal.mul_ne_top (by norm_num) hfin)
    (ae_of_all _ fun z => by
      rw [e c hc.1.1 z]
      have hlim : Tendsto (fun η => rieszPotential s (z.1 - z.2) *
          restrictDensity (restrictRadius positiveKind η) c z.1 *
          restrictDensity (restrictRadius positiveKind η) c z.2) (𝓝[>] 0)
          (𝓝 (rieszPotential s (z.1 - z.2) * c z.1 * c z.2)) :=
        (tendsto_const_nhds.mul (hc.tendsto_restrict z.1)).mul (hc.tendsto_restrict z.2)
      refine (ENNReal.tendsto_ofReal hlim).congr' ?_
      filter_upwards [hlt] with η hη
      exact (e _ (hrnn η hη.1 hη.2) z).symm)
  exact this

end KineticRiesz.Impl.LaneH
