import Mathlib
import TerminalFieldCoulomb.Cube.SignedEstimate
import TerminalFieldCoulomb.Glassey.Analytic.FieldC1

/-!
# Time measurability of `‖D_s‖_p` along a path (A118 item (2), first half)

For the Volterra step (the corresponding source passage) the time integrand `s ↦ ‖D_s‖_p` must be measurable, with
`D_s = cubeSignedD φ a N (X s) ρ_s` (the corresponding source passage), `X` the particle positions (a measurable path, e.g.
`s ↦ (Y s ω).1`) and `ρ_s = spatialDensity f s` for the VP solution `f`.  The solution is only
`C¹` on `[0, ∞) × Phase`, so the density is read at `max s 0`; on `[0, ∞)` this is `ρ_s`.

* `stronglyMeasurable_spatialDensity_max`: `(s, x) ↦ ρ_{max s 0}(x)` is strongly measurable;
* `stronglyMeasurable_cubeSignedD_path`: `(s, y) ↦ D_s(y)` (density at `max s 0`) is strongly
  measurable;
* `measurable_eLpNorm_cubeSignedD_max`: `s ↦ ‖D_s‖_p` (density at `max s 0`) is measurable;
* `aemeasurable_eLpNorm_cubeSignedD`: `s ↦ ‖D_s‖_p` (density at `s`) is a.e.-measurable for
  `volume` restricted to `[0, ∞)`.
-/

namespace TerminalFieldCoulomb.Cube

open MeasureTheory Set
open scoped ENNReal
open TerminalFieldCoulomb TerminalFieldCoulomb.Potential TerminalFieldCoulomb.Hierarchy
  TerminalFieldCoulomb.Glassey.Analytic

variable {f₀ : Phase → ℝ} {f : ℝ → Phase → ℝ} {φ : Space → ℝ}

/-- `(s, x) ↦ ρ_{max s 0}(x)` is strongly measurable for a `C¹` VP solution. -/
theorem stronglyMeasurable_spatialDensity_max (hf : IsC1VlasovPoissonSolution 1 f₀ f) :
    StronglyMeasurable (fun q : ℝ × Space => spatialDensity f (max q.1 0) q.2) := by
  have hm : Continuous (fun z : (ℝ × Space) × Space => ((max z.1.1 0, phase z.1.2 z.2) : ℝ × Phase)) :=
    (continuous_fst.fst.max continuous_const).prodMk
      (phaseEquiv.continuous.comp (continuous_fst.snd.prodMk continuous_snd))
  have hc : Continuous (fun z : (ℝ × Space) × Space => f (max z.1.1 0) (phase z.1.2 z.2)) :=
    hf.1.continuousOn.comp_continuous hm fun z => Set.mk_mem_prod (mem_Ici.2 (le_max_right _ _)) (mem_univ _)
  exact hc.stronglyMeasurable.integral_prod_right'

/-- `(s, y) ↦ D_s(y)` along a measurable path `X`, with the density at `max s 0`. -/
theorem stronglyMeasurable_cubeSignedD_path (hf : IsC1VlasovPoissonSolution 1 f₀ f)
    (hφ : IsRadialMollifier φ) {a : ℝ} (ha : 0 < a) {N : ℕ} {X : ℝ → Existence.Cfg N}
    (hX : Measurable X) :
    StronglyMeasurable (fun q : ℝ × Space =>
      cubeSignedD φ a N (X q.1) (spatialDensity f (max q.1 0)) q.2) := by
  have hK : Continuous (kernelSmooth φ a) := (hφ.contDiff_kernelSmooth ha).continuous
  have hρ := (stronglyMeasurable_spatialDensity_max hf).measurable
  have h1 : Measurable (fun q : ℝ × Space =>
      (N : ℝ)⁻¹ • ∑ j, kernelSmooth φ a (q.2 - X q.1 j)) := by
    have hj : ∀ j, Measurable fun q : ℝ × Space => kernelSmooth φ a (q.2 - X q.1 j) := fun j => by
      have hXj : Measurable fun q : ℝ × Space => X q.1 j :=
        (measurable_pi_apply j).comp (hX.comp measurable_fst)
      exact hK.measurable.comp (measurable_snd.sub hXj)
    have hs : Measurable fun q : ℝ × Space => ∑ j, kernelSmooth φ a (q.2 - X q.1 j) := by
      have := Finset.measurable_sum (f := fun j (q : ℝ × Space) => kernelSmooth φ a (q.2 - X q.1 j))
        Finset.univ fun j _ => hj j
      convert this using 1
    exact (measurable_const : Measurable fun _ : ℝ × Space => ((N : ℝ)⁻¹)).smul hs
  have h3m : Measurable (fun z : (ℝ × Space) × Space =>
      spatialDensity f (max z.1.1 0) z.2 • kernelSmooth φ a (z.1.2 - z.2)) :=
    (hρ.comp (measurable_fst.fst.prodMk measurable_snd)).smul
      (hK.measurable.comp (measurable_fst.snd.sub measurable_snd))
  have h2 : Measurable (fun q : ℝ × Space =>
      ∫ w, spatialDensity f (max q.1 0) w • kernelSmooth φ a (q.2 - w)) :=
    h3m.stronglyMeasurable.integral_prod_right'.measurable
  exact (h1.sub h2).stronglyMeasurable

/-- `s ↦ ‖D_s‖_p` along a measurable path (density at `max s 0`) is measurable, `0 < p`. -/
theorem measurable_eLpNorm_cubeSignedD_max (hf : IsC1VlasovPoissonSolution 1 f₀ f)
    (hfs : HasLocallyBoundedSupport f) (hφ : IsRadialMollifier φ) {a : ℝ} (ha : 0 < a)
    {N : ℕ} {X : ℝ → Existence.Cfg N} (hX : Measurable X) {p : ℝ} (hp : 0 < p) :
    Measurable (fun s => eLpNorm (cubeSignedD φ a N (X s) (spatialDensity f (max s 0)))
      (ENNReal.ofReal p) volume) := by
  have hp0 : ENNReal.ofReal p ≠ 0 := by simp [hp]
  have e : (fun s => eLpNorm (cubeSignedD φ a N (X s) (spatialDensity f (max s 0)))
      (ENNReal.ofReal p) volume) = fun s => (∫⁻ y, ‖cubeSignedD φ a N (X s)
        (spatialDensity f (max s 0)) y‖ₑ ^ p) ^ (1 / p) := by
    funext s
    have hs : max s 0 ∈ Icc 0 (max s 0) := ⟨le_max_right _ _, le_rfl⟩
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hp0 ENNReal.ofReal_ne_top
      (continuous_cubeSignedD hφ ha N (X s) (integrable_spatialDensity_of_vp hf hfs hs)).aestronglyMeasurable,
      ENNReal.toReal_ofReal hp.le]
  rw [e]
  exact (((stronglyMeasurable_cubeSignedD_path hf hφ ha hX).measurable.enorm.pow_const
    p).lintegral_prod_right').pow_const _

/-- **`s ↦ ‖D_s‖_p` is a.e.-measurable on `[0, ∞)`** along a measurable path of positions,
with `ρ_s = spatialDensity f s`, `0 < p`. -/
theorem aemeasurable_eLpNorm_cubeSignedD (hf : IsC1VlasovPoissonSolution 1 f₀ f)
    (hfs : HasLocallyBoundedSupport f) (hφ : IsRadialMollifier φ) {a : ℝ} (ha : 0 < a)
    {N : ℕ} {X : ℝ → Existence.Cfg N} (hX : Measurable X) {p : ℝ} (hp : 0 < p) :
    AEMeasurable (fun s => eLpNorm (cubeSignedD φ a N (X s) (spatialDensity f s))
      (ENNReal.ofReal p) volume) (volume.restrict (Ici 0)) := by
  refine (measurable_eLpNorm_cubeSignedD_max hf hfs hφ ha hX hp).aemeasurable.congr ?_
  refine ae_restrict_of_forall_mem measurableSet_Ici fun s hs => ?_
  simp only [max_eq_left (show (0 : ℝ) ≤ s from hs)]

end TerminalFieldCoulomb.Cube
