module
public import KineticRiesz.Ext.KRTight.Wave

/-! Fourier transform of the Bochner mean. Test against arbitrary L² functions and
justify Fubini by the square-integrable Fourier weight. -/
set_option autoImplicit false
@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set Metric
open FourierTransform BesselPotentialSpace
open scoped ENNReal NNReal
namespace KineticRiesz.Pro.Fluct
open KineticRiesz.Fluct
variable {d N : ℕ} {q : ℝ} {T : ℝ≥0}

def hqFourier (d : ℕ) (q : ℝ) : Hq d q →L[ℂ] Lp ℂ 2 (volume : Measure (PhaseE d)) :=
  (fourierCLM ℂ _).comp (toLpₗᵢ (PhaseE d) ℂ (-q) 2).toContinuousLinearEquiv.toContinuousLinearMap

theorem hqFourier_apply (u : Hq d q) : hqFourier d q u = 𝓕 u.toLp := by
  change 𝓕 (toLpₗᵢ (PhaseE d) ℂ (-q) 2 u) = _
  rw [toLpₗᵢ_apply]

theorem hqFourier_atom (hq : (d:ℝ) < q) (y : Phase d) :
    hqFourier d q (atom hq y) =ᵐ[volume] fun ξ => wave q (toE d y) ξ := by
  rw [hqFourier_apply,atom,point_fourier]
  exact (wave_memLp hq _).coeFn_toLp

theorem hqFourier_mean (hq : (d:ℝ) < q) (ρ : Phase d → ℝ)
    [IsProbabilityMeasure (densMeas ρ)] :
    hqFourier d q (mean hq ρ) =ᵐ[volume]
      fun ξ => (∫ y, plane ξ y ∂densMeas ρ) * (decay q ξ : ℂ) := by
  let μ := densMeas ρ
  let W := fun y : Phase d => wave q (toE d y)
  let g := fun ξ => ∫ y, W y ξ ∂μ
  have hc : Continuous (Function.uncurry W) := by
    have hf : Continuous fun p : Phase d × PhaseE d => (toE d p.1, p.2) :=
      ((toE d).continuous.comp continuous_fst).prodMk continuous_snd
    have hcomp := (wave_cont q).comp hf
    exact hcomp
  have hi (ξ : PhaseE d) : Integrable (fun y => W y ξ) μ :=
    Integrable.of_bound (hc.comp (continuous_id.prodMk continuous_const)).aestronglyMeasurable
      (decay q ξ) (Eventually.of_forall fun _ => (wave_norm _ _).le)
  have hw (ξ : PhaseE d) : ‖g ξ‖ ≤ decay q ξ := by
    have hm := norm_integral_le_of_norm_le_const (μ := μ) (f := fun y => W y ξ)
      (C := decay q ξ) (Eventually.of_forall fun _ => (wave_norm _ _).le)
    rwa [probReal_univ,mul_one] at hm
  have hD : MemLp (decay q : PhaseE d → ℝ) 2 :=
    by simpa only [wave_norm] using (wave_memLp hq (0 : PhaseE d)).norm
  have hg : MemLp g 2 :=
    hD.mono' hc.stronglyMeasurable.integral_prod_left.aestronglyMeasurable
      (Eventually.of_forall hw)
  have he : hqFourier d q (mean hq ρ) = hg.toLp := by
    let L := hqFourier d q
    have ha := integrable_atom hq μ
    have hL := L.integrable_comp ha
    change L (∫ y, atom hq y ∂μ) = _
    rw [← L.integral_comp_comm ha]
    refine ext_inner_left ℂ fun v => ?_
    let H := fun y ξ => inner ℂ (v ξ) (W y ξ)
    have hH : Integrable (Function.uncurry H) (μ.prod volume) := by
      refine (((Lp.memLp v).norm.integrable_mul hD).comp_snd μ).mono' ?_ ?_
      · exact (((Lp.stronglyMeasurable v).comp_measurable measurable_snd).inner
          hc.stronglyMeasurable).aestronglyMeasurable
      · refine Eventually.of_forall fun p => ?_
        change ‖inner ℂ (v p.2) (W p.1 p.2)‖ ≤ ‖v p.2‖ * decay q p.2
        exact (norm_inner_le_norm _ _).trans_eq (by rw [show ‖W p.1 p.2‖ = _ from wave_norm _ _])
    rw [← integral_inner hL,L2.inner_def]
    calc
      _ = ∫ y, ∫ ξ, H y ξ ∂volume ∂μ := by
        refine integral_congr_ae (Eventually.of_forall fun y => ?_)
        dsimp only
        rw [L2.inner_def]
        refine integral_congr_ae ?_
        filter_upwards [hqFourier_atom hq y] with ξ hξ
        change inner ℂ (v ξ) (hqFourier d q (atom hq y) ξ) = _
        rw [hξ]
      _ = ∫ ξ, ∫ y, H y ξ ∂μ := integral_integral_swap hH
      _ = _ := by
        refine integral_congr_ae ?_
        filter_upwards [hg.coeFn_toLp] with ξ hξ
        rw [hξ]
        exact integral_inner (hi ξ) _
  rw [he]
  filter_upwards [hg.coeFn_toLp] with ξ hξ
  rw [hξ]
  exact integral_mul_const _ (fun y => plane ξ y)

#print axioms hqFourier_mean
end KineticRiesz.Pro.Fluct
