module

public import KineticRiesz.Impl.LaneH.Clouds
public import KineticRiesz.LaneG.FailureProduct
public import KineticRiesz.Frozen.Shared.vlasovEnergy
public import KineticRiesz.Frozen.Shared.spatialDensityL
public import KineticRiesz.Frozen.Shared.rieszPotential
public import KineticRiesz.Frozen.LaneH.SwapPhase
public import Mathlib.Probability.Kernel.WithDensity

/-! # Lane H checked helpers: lem:gavg chain, node G11 (measurability of the random initial data)
Author: worker-H (Claude Opus 5.5), 2026-12-14. Checked-helper candidates, not anchors.
For a jointly measurable random density `F : X → Phase d → ℝ` (here `X = (Fin L → Pos d × Pos d) × Bool` and
`F = g` built from the jointly measurable `sol`, l.7765-7766):
* `measurable_g_joint`: `(ϖ, z) ↦ g ϖ z` is jointly measurable;
* `pi_densMeas_eq`: `(densMeas f)^{⊗k} = Leb.withDensity (∏ f(z_i)⁺)` (reuses G's staged `lintegral_pi_prod`);
* `measurable_pi_densMeas`: `ϖ ↦ (densMeas (F ϖ))^{⊗k}` is measurable (as a kernel with density);
* `measurable_vlasovEnergy`: `ϖ ↦ H(F ϖ)` is measurable. -/

set_option autoImplicit false

public section

namespace KineticRiesz.Impl.LaneH

open Set MeasureTheory Filter Topology
open scoped ENNReal
open KineticRiesz KineticRiesz.LaneH

variable {d : ℕ}

theorem measurable_g_joint {Ω : Type*} [MeasurableSpace Ω] (hd : 2 ≤ d)
    {sol : Ω → ℝ → Phase d → ℝ} {h : ℝ} (hh : 0 ≤ h)
    (hmeas : Measurable (fun q : Ω × Set.Icc (-h) h × Phase d => sol q.1 q.2.1 q.2.2)) :
    Measurable (fun q : (Ω × Bool) × Phase d =>
      (if q.1.2 then (fun z => sol q.1.1 h (swapPhase hd z)) else sol q.1.1 (-h)) q.2) := by
  have hS := swapFirstTwo_isometry hd
  have hSc : Continuous (swapPhase hd) :=
    (hS.2.2.2.comp continuous_fst).prodMk (hS.2.2.2.comp continuous_snd)
  have ht : ∀ t (ht : t ∈ Set.Icc (-h) h), Measurable fun q : Ω × Phase d => sol q.1 t q.2 :=
    fun t ht => hmeas.comp (f := fun q : Ω × Phase d => (q.1, ((⟨t, ht⟩ : Set.Icc (-h) h), q.2)))
      (measurable_fst.prodMk (measurable_const.prodMk measurable_snd))
  have h1 : Measurable fun q : (Ω × Bool) × Phase d => sol q.1.1 h (swapPhase hd q.2) :=
    (ht h ⟨by linarith, le_rfl⟩).comp ((measurable_fst.comp measurable_fst).prodMk
      (hSc.measurable.comp measurable_snd))
  have h2 : Measurable fun q : (Ω × Bool) × Phase d => sol q.1.1 (-h) q.2 :=
    (ht (-h) ⟨le_rfl, by linarith⟩).comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)
  have e : (fun q : (Ω × Bool) × Phase d =>
      (if q.1.2 then (fun z => sol q.1.1 h (swapPhase hd z)) else sol q.1.1 (-h)) q.2) =
      fun q => if q.1.2 = true then sol q.1.1 h (swapPhase hd q.2) else sol q.1.1 (-h) q.2 := by
    funext q; split <;> rfl
  rw [e]
  exact Measurable.ite ((measurableSet_singleton true).preimage (measurable_snd.comp measurable_fst))
    h1 h2

theorem pi_densMeas_eq {f : Phase d → ℝ} (hf : Measurable f) (k : ℕ) :
    Measure.pi (fun _ : Fin k => densMeas f) =
      (volume : Measure (Fin k → Phase d)).withDensity
        (fun Z => ∏ i, ENNReal.ofReal (f (Z i))) := by
  have : SigmaFinite (densMeas f) := by unfold densMeas; infer_instance
  refine Measure.pi_eq (μ := fun _ => densMeas f) fun s hs => ?_
  rw [withDensity_apply _ (MeasurableSet.univ_pi hs), volume_pi, Measure.restrict_pi_pi,
    KineticRiesz.Impl.LaneG.Failure.lintegral_pi_prod k _ (fun _ z => ENNReal.ofReal (f z))
      (fun _ => ENNReal.measurable_ofReal.comp hf)]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [densMeas, withDensity_apply _ (hs i)]

theorem measurable_pi_densMeas {X : Type*} [MeasurableSpace X] {F : X → Phase d → ℝ}
    (hF : Measurable (Function.uncurry F)) (k : ℕ) :
    Measurable (fun x => Measure.pi fun _ : Fin k => densMeas (F x)) := by
  have : SigmaFinite (volume : Measure (Phase d)) := by
    show SigmaFinite ((volume : Measure (Pos d)).prod volume); infer_instance
  have hv : SigmaFinite (volume : Measure (Fin k → Phase d)) := by
    rw [volume_pi]; infer_instance
  set κ := ProbabilityTheory.Kernel.const X (volume : Measure (Fin k → Phase d))
  have : ProbabilityTheory.IsSFiniteKernel κ := by simp only [κ]; infer_instance
  set ρ : X → (Fin k → Phase d) → ℝ≥0∞ := fun x Z => ∏ i, ENNReal.ofReal (F x (Z i))
  have hρ : Measurable (Function.uncurry ρ) :=
    Finset.measurable_prod _ fun i _ => ENNReal.measurable_ofReal.comp
      (hF.comp (measurable_fst.prodMk ((measurable_pi_apply i).comp measurable_snd)))
  have e : (fun x => Measure.pi fun _ : Fin k => densMeas (F x)) = fun x => κ.withDensity ρ x := by
    funext x
    rw [ProbabilityTheory.Kernel.withDensity_apply κ hρ,
      pi_densMeas_eq (show Measurable (F x) from hF.comp (measurable_const.prodMk measurable_id)) k]
    rfl
  rw [e]
  exact (κ.withDensity ρ).measurable

theorem measurable_rieszPotential (s : ℝ) : Measurable (rieszPotential s : Pos d → ℝ) := by
  unfold rieszPotential
  split_ifs
  · exact (Real.measurable_log.comp measurable_norm).neg
  · exact (measurable_norm.pow_const _).div_const _

theorem measurable_spatialDensityL {X : Type*} [MeasurableSpace X] {F : X → Phase d → ℝ}
    (hF : Measurable (Function.uncurry F)) :
    Measurable (fun q : X × Pos d => spatialDensityL (F q.1) q.2) := by
  unfold spatialDensityL
  exact Measurable.lintegral_prod_right' (f := fun r : (X × Pos d) × Pos d =>
    ENNReal.ofReal (F r.1.1 (r.1.2, r.2)))
    (ENNReal.measurable_ofReal.comp (hF.comp ((measurable_fst.comp measurable_fst).prodMk
      ((measurable_snd.comp measurable_fst).prodMk measurable_snd))))

theorem measurable_vlasovEnergy {X : Type*} [MeasurableSpace X] {F : X → Phase d → ℝ}
    (hF : Measurable (Function.uncurry F)) (s : ℝ) :
    Measurable (fun x => vlasovEnergy s (F x)) := by
  have hρ := measurable_spatialDensityL hF
  have hkin : Measurable fun x => kineticPart (F x) := by
    unfold kineticPart
    exact Measurable.lintegral_prod_right' (f := fun r : X × Phase d =>
      ENNReal.ofReal (‖r.2.2‖ ^ 2 * F r.1 r.2))
      (ENNReal.measurable_ofReal.comp (((measurable_norm.comp (measurable_snd.comp
        measurable_snd)).pow_const 2).mul hF))
  have hR := measurable_rieszPotential (d := d) s
  have hint : ∀ σ : ℝ, Measurable fun x => ∫⁻ p : Pos d × Pos d,
      ENNReal.ofReal (σ * rieszPotential s (p.1 - p.2)) *
        spatialDensityL (F x) p.1 * spatialDensityL (F x) p.2 := fun σ =>
    Measurable.lintegral_prod_right' (f := fun r : X × (Pos d × Pos d) =>
      ENNReal.ofReal (σ * rieszPotential s (r.2.1 - r.2.2)) *
        spatialDensityL (F r.1) r.2.1 * spatialDensityL (F r.1) r.2.2)
      (((ENNReal.measurable_ofReal.comp (measurable_const.mul (hR.comp
        ((measurable_fst.comp measurable_snd).sub (measurable_snd.comp measurable_snd))))).mul
        (hρ.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd)))).mul
        (hρ.comp (measurable_fst.prodMk (measurable_snd.comp measurable_snd))))
  have hpos : Measurable fun x => interactionPos s (F x) := by
    have := hint 1
    simp only [one_mul] at this
    unfold interactionPos; exact this
  have hneg : Measurable fun x => interactionNeg s (F x) := by
    have := hint (-1)
    simp only [neg_one_mul] at this
    unfold interactionNeg; exact this
  unfold vlasovEnergy
  exact ((hkin.ennreal_toReal.add (hpos.ennreal_toReal.sub hneg.ennreal_toReal))).div_const _

end KineticRiesz.Impl.LaneH
