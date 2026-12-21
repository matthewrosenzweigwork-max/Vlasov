module

public import KineticRiesz.Impl.LaneE.CriterionHellinger
public import Mathlib.MeasureTheory.Function.ContinuousMapDense
public import Mathlib.Topology.UniformSpace.HeineCantor

/-!
# th:main approximation chain, X5c.3 part c: the TV estimate of eq:applimit (generic core)

Source l.9353-9365: `‖F_t^i - f_t‖₁ ≤ ‖F_0^i - f_0‖₁ + 2 ‖f_0 - g‖₁ + |K_g| ω_g(‖Ψ_t^i - Ψ_t‖_∞)` for `g ∈ C_c`.
* `etvDist_le_L1`: the TV distance of two probability densities is at most their `L¹` distance.
* `l1_comp_unif`: if measure-preserving maps `Ψ^j_t` converge to measure-preserving `Ψ_t` uniformly in `(t, z)`,
  with a common compact control, then `‖g ∘ Ψ^j_t - g ∘ Ψ_t‖₁ → 0` uniformly in `t`, for every integrable `g`.
-/

set_option autoImplicit false

@[expose] public section

namespace KineticRiesz.Impl.LaneE.X5c

open MeasureTheory Set Filter Metric Topology
open scoped ENNReal NNReal
open KineticRiesz

variable {d : ℕ}

/-- TV distance of probability densities is at most the `L¹` distance. -/
theorem etvDist_le_L1 {G H : Phase d → ℝ} (hG : IsProbDensity G) (hH : IsProbDensity H) :
    etvDist (volume.withDensity fun z => ENNReal.ofReal (G z))
        (volume.withDensity fun z => ENNReal.ofReal (H z)) ≤
      ENNReal.ofReal (∫ z, |H z - G z|) := by
  obtain ⟨hG0, hGi, hG1⟩ := hG
  obtain ⟨hH0, hHi, hH1⟩ := hH
  have := Criterion.hell_isProb_withDensity volume hG0 hGi hG1
  have := Criterion.hell_isProb_withDensity volume hH0 hHi hH1
  set I := ∫ z, |H z - G z| with hI
  have hmaxeq : ∀ x, max (H x - G x) 0 = (|H x - G x| + (H x - G x)) / 2 := by
    intro x
    rcases le_total 0 (H x - G x) with h | h
    · rw [abs_of_nonneg h, max_eq_left h]; ring
    · rw [abs_of_nonpos h, max_eq_right h]; ring
  have hpos_int : Integrable (fun x => max (H x - G x) 0) := (hHi.sub hGi).pos_part
  have hposI : ∫⁻ x, ENNReal.ofReal (max (H x - G x) 0) = ENNReal.ofReal (I / 2) := by
    rw [← ofReal_integral_eq_lintegral_ofReal hpos_int
      (Filter.Eventually.of_forall fun x => le_max_right _ _)]
    congr 1
    have ea := integral_add (μ := volume) (f := fun x => |H x - G x|) (g := fun x => H x - G x)
      (hHi.sub hGi).abs (hHi.sub hGi)
    have es := integral_sub (μ := volume) (f := H) (g := G) hHi hGi
    rw [integral_congr_ae (Filter.Eventually.of_forall hmaxeq), integral_div, ea, es, hG1, hH1]
    ring
  have hGm : AEMeasurable (fun x => ENNReal.ofReal (G x)) volume :=
    ENNReal.measurable_ofReal.comp_aemeasurable hGi.1.aemeasurable
  have hI0 : 0 ≤ I := integral_nonneg fun _ => abs_nonneg _
  refine (Criterion.etvDist_le_two_mul (δ := ENNReal.ofReal (I / 2)) fun A hA => ?_).trans ?_
  · rw [withDensity_apply _ hA, withDensity_apply _ hA]
    calc ∫⁻ x in A, ENNReal.ofReal (H x)
        ≤ ∫⁻ x in A, (ENNReal.ofReal (G x) + ENNReal.ofReal (max (H x - G x) 0)) := by
          refine lintegral_mono fun x => ?_
          rw [← ENNReal.ofReal_add (hG0 x) (le_max_right _ _)]
          exact ENNReal.ofReal_le_ofReal (by linarith [le_max_left (H x - G x) 0])
      _ = (∫⁻ x in A, ENNReal.ofReal (G x)) +
            ∫⁻ x in A, ENNReal.ofReal (max (H x - G x) 0) := lintegral_add_left' hGm.restrict _
      _ ≤ (∫⁻ x in A, ENNReal.ofReal (G x)) + ENNReal.ofReal (I / 2) := by
          rw [← hposI]; gcongr; exact Measure.restrict_le_self
  · rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by norm_num)]
    exact ENNReal.ofReal_le_ofReal (by linarith)

/-- Integrals are invariant under a measure-preserving map. -/
theorem integral_comp_mp {Ψ : Phase d → Phase d} (hm : MeasurePreserving Ψ volume volume)
    {F : Phase d → ℝ} (hF : Integrable F) : ∫ z, F (Ψ z) = ∫ y, F y := by
  have := integral_map (μ := volume) hm.measurable.aemeasurable (f := F)
    (by rw [hm.map_eq]; exact hF.aestronglyMeasurable)
  rw [hm.map_eq] at this
  exact this.symm

/-- X5c.3c core: `L¹` continuity of composition under uniform convergence of measure-preserving maps. -/
theorem l1_comp_unif {g : Phase d → ℝ} (hg : Integrable g) {T : ℝ}
    {Ψj : ℕ → ℝ → Phase d → Phase d} {Ψ : ℝ → Phase d → Phase d}
    (hmpj : ∀ j, ∀ t ∈ Icc (0 : ℝ) T, MeasurePreserving (Ψj j t) volume volume)
    (hmp : ∀ t ∈ Icc (0 : ℝ) T, MeasurePreserving (Ψ t) volume volume)
    (hconv : ∀ e : ℝ, 0 < e → ∀ᶠ j in atTop, ∀ t ∈ Icc (0 : ℝ) T, ∀ z, ‖Ψj j t z - Ψ t z‖ ≤ e)
    (hbd : ∀ r : ℝ, ∃ r' : ℝ, ∀ j, ∀ t ∈ Icc (0 : ℝ) T, ∀ z,
      (‖Ψj j t z‖ ≤ r → ‖z‖ ≤ r') ∧ (‖Ψ t z‖ ≤ r → ‖z‖ ≤ r')) :
    ∀ η : ℝ, 0 < η → ∀ᶠ j in atTop, ∀ t ∈ Icc (0 : ℝ) T,
      ∫ z, |g (Ψj j t z) - g (Ψ t z)| ≤ η := by
  intro η hη
  obtain ⟨h, hhc, hgh, hcont, hhi⟩ := hg.exists_hasCompactSupport_integral_sub_le
    (by positivity : (0 : ℝ) < η / 3)
  obtain ⟨r, hr⟩ := hhc.isCompact.isBounded.subset_closedBall 0
  have hzero : ∀ y : Phase d, r < ‖y‖ → h y = 0 := fun y hy => by
    have : y ∉ tsupport h := fun hm => by
      have := hr hm
      rw [mem_closedBall, dist_zero_right] at this
      linarith
    exact image_eq_zero_of_notMem_tsupport this
  obtain ⟨r', hr'⟩ := hbd r
  set V := volume.real (closedBall (0 : Phase d) r') with hVdef
  have hV : 0 ≤ V := measureReal_nonneg
  set c := η / (3 * (V + 1)) with hcdef
  have hc : 0 < c := by positivity
  obtain ⟨δ, hδ, hδh⟩ := Metric.uniformContinuous_iff.1
    (hhc.uniformContinuous_of_continuous hcont) c hc
  filter_upwards [hconv (δ / 2) (half_pos hδ)] with j hj t ht
  have hgh' : ∫ y, |g y - h y| ≤ η / 3 := by simpa only [Real.norm_eq_abs] using hgh
  have hA : Integrable (fun y => |g y - h y|) := (hg.sub hhi).abs
  have e1 : ∫ z, |g (Ψj j t z) - h (Ψj j t z)| = ∫ y, |g y - h y| :=
    integral_comp_mp (hmpj j t ht) (F := fun y => |g y - h y|) hA
  have e2 : ∫ z, |h (Ψ t z) - g (Ψ t z)| = ∫ y, |g y - h y| := by
    rw [← integral_comp_mp (hmp t ht) (F := fun y => |g y - h y|) hA]
    exact integral_congr_ae (Eventually.of_forall fun z => abs_sub_comm _ _)
  have i1 : Integrable (fun z => |g (Ψj j t z) - h (Ψj j t z)|) :=
    (hmpj j t ht).integrable_comp_of_integrable hA
  have i3 : Integrable (fun z => |h (Ψ t z) - g (Ψ t z)|) := by
    have := (hmp t ht).integrable_comp_of_integrable hA
    exact this.congr (Eventually.of_forall fun z => abs_sub_comm _ _)
  have hind : Integrable ((closedBall (0 : Phase d) r').indicator (fun _ => c)) :=
    (integrableOn_const measure_closedBall_lt_top.ne).integrable_indicator measurableSet_closedBall
  have hmid : ∀ z, |h (Ψj j t z) - h (Ψ t z)| ≤ (closedBall (0 : Phase d) r').indicator (fun _ => c) z := by
    intro z
    by_cases hz : z ∈ closedBall (0 : Phase d) r'
    · rw [indicator_of_mem hz]
      have hd : dist (Ψj j t z) (Ψ t z) < δ := by
        rw [dist_eq_norm]; linarith [hj t ht z]
      have := hδh hd
      rw [Real.dist_eq] at this
      exact this.le
    · rw [indicator_of_notMem hz]
      have hz' : r' < ‖z‖ := by simpa using hz
      have h1 : r < ‖Ψj j t z‖ := lt_of_not_ge fun hh => by linarith [(hr' j t ht z).1 hh]
      have h2 : r < ‖Ψ t z‖ := lt_of_not_ge fun hh => by linarith [(hr' j t ht z).2 hh]
      rw [hzero _ h1, hzero _ h2, sub_self, abs_zero]
  have i2 : Integrable (fun z => |h (Ψj j t z) - h (Ψ t z)|) :=
    hind.mono' ((((hcont.comp_aestronglyMeasurable
      ((hmpj j t ht).measurable.aestronglyMeasurable)).sub
      (hcont.comp_aestronglyMeasurable (hmp t ht).measurable.aestronglyMeasurable)).norm))
      (Eventually.of_forall fun z => by rw [Real.norm_eq_abs, abs_abs]; exact hmid z)
  have hM : ∫ z, |h (Ψj j t z) - h (Ψ t z)| ≤ c * V := by
    calc ∫ z, |h (Ψj j t z) - h (Ψ t z)|
        ≤ ∫ z, (closedBall (0 : Phase d) r').indicator (fun _ => c) z :=
          integral_mono_of_nonneg (Eventually.of_forall fun _ => abs_nonneg _) hind
            (Eventually.of_forall hmid)
      _ = V * c := by rw [integral_indicator_const _ measurableSet_closedBall, smul_eq_mul]
      _ = c * V := mul_comm _ _
  have hcV : c * V ≤ η / 3 := by
    rw [hcdef, div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  have hpt : ∀ z, |g (Ψj j t z) - g (Ψ t z)| ≤ |g (Ψj j t z) - h (Ψj j t z)| +
      |h (Ψj j t z) - h (Ψ t z)| + |h (Ψ t z) - g (Ψ t z)| := fun z => by
    have e : g (Ψj j t z) - g (Ψ t z) = (g (Ψj j t z) - h (Ψj j t z)) +
        (h (Ψj j t z) - h (Ψ t z)) + (h (Ψ t z) - g (Ψ t z)) := by ring
    rw [e]
    exact abs_add_three _ _ _
  have i12 : Integrable (fun z => |g (Ψj j t z) - h (Ψj j t z)| + |h (Ψj j t z) - h (Ψ t z)|) :=
    i1.add i2
  calc ∫ z, |g (Ψj j t z) - g (Ψ t z)|
      ≤ ∫ z, (|g (Ψj j t z) - h (Ψj j t z)| + |h (Ψj j t z) - h (Ψ t z)| +
          |h (Ψ t z) - g (Ψ t z)|) :=
        integral_mono_of_nonneg (Eventually.of_forall fun _ => abs_nonneg _)
          (i12.add i3) (Eventually.of_forall hpt)
    _ = (∫ z, |g (Ψj j t z) - h (Ψj j t z)|) + (∫ z, |h (Ψj j t z) - h (Ψ t z)|) +
          ∫ z, |h (Ψ t z) - g (Ψ t z)| := by
        rw [integral_add i12 i3, integral_add i1 i2]
    _ ≤ η := by rw [e1, e2]; linarith

end KineticRiesz.Impl.LaneE.X5c
