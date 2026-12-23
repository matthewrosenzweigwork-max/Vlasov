module

public import KineticRiesz.Frozen.LaneH.ObservedEntropy
public import KineticRiesz.Frozen.LaneF.RestoreQ
public import KineticRiesz.Impl.LaneF.RestoreBasic
public import KineticRiesz.Impl.LaneF.RestoreEntropy

/-!
# th:round, node TR2: observed entropy after the correction of sec:correct (source l.7272-7274)

"The procedures of Sections sec:correct and sec:smoothing preserve these finitely many estimates.
Indeed, the correction costs at most `γ log(1/γ)` per particle by data processing." For the restored
law `Q = (1-γ) P₀ + γ r^{⊗N}` of eq:restore and any measurable observation `D`, the observed entropy
is at most `(1-γ)` times that of `P₀` plus `N γ log(1/γ)`: observation commutes with the mixture,
`(r^{⊗N})` observes to `(D_# r)^{⊗N} ≤ γ^{-N} (D_# f)^{⊗N}`, and F's R4 (`restore_klDiv_mix_upper`).
Consumer: TR4a.
-/

set_option autoImplicit false

public section
noncomputable section

namespace KineticRiesz.Impl.LaneG.Round

open MeasureTheory Set KineticRiesz KineticRiesz.LaneF KineticRiesz.LaneH KineticRiesz.Impl.LaneF
open scoped ENNReal

variable {d : ℕ}

/-- TR2: the correction step costs at most `N γ log(1/γ)` in observed entropy. -/
theorem observedEntropy_restoreQ_le {N : ℕ} (h1 : 1 ≤ N) {f : Phase d → ℝ} (hf : IsProbDensity f)
    {D : Phase d → Phase d} (hD : Measurable D)
    (P₀ : Measure (Config d N)) [IsProbabilityMeasure P₀] {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (hdom : (ENNReal.ofReal (1 - γ) • P₀).map (fun Z => Z ⟨0, h1⟩) ≤ densMeas f) :
    observedEntropy D (restoreQ h1 f (ENNReal.ofReal (1 - γ) • P₀) γ) f ≤
      ENNReal.ofReal (1 - γ) * observedEntropy D P₀ f +
        ENNReal.ofReal (N * γ * Real.log (1 / γ)) := by
  set a : ℝ≥0∞ := ENNReal.ofReal (1 - γ) with ha
  have ha0 : a ≠ 0 := by rw [ha]; simpa using hγ1
  set P := a • P₀ with hPdef
  have hPu : P univ = a := by
    rw [hPdef, Measure.smul_apply, measure_univ, smul_eq_mul, mul_one]
  set r := restoreR h1 f P γ with hrdef
  have hr : IsProbabilityMeasure r := restore_restoreR_isProb h1 hf hγ0 hγ1 hPu hdom
  have hμf : IsProbabilityMeasure (densMeas f) := restore_densMeas_isProb hf
  set ν₁ := (densMeas f).map D with hν₁
  have hν₁p : IsProbabilityMeasure ν₁ := inferInstance
  set ν := Measure.pi fun _ : Fin N => ν₁ with hν
  have hνp : IsProbabilityMeasure ν := inferInstance
  set g : Config d N → Config d N := fun Z i => D (Z i) with hg
  have hgm : Measurable g := measurable_pi_iff.2 fun i => hD.comp (measurable_pi_apply i)
  have hrD : IsProbabilityMeasure (r.map D) := inferInstance
  set c : ℝ≥0∞ := (ENNReal.ofReal γ)⁻¹ with hc
  have hc0 : c ≠ 0 := ENNReal.inv_ne_zero.2 ENNReal.ofReal_ne_top
  have hct : c ≠ ⊤ := ENNReal.inv_ne_top.2 (by simpa using hγ0)
  -- observation of the restoring product
  have hpi : (Measure.pi fun _ : Fin N => r).map g = Measure.pi fun _ : Fin N => r.map D :=
    Measure.pi_map_pi fun _ => hD.aemeasurable
  have hQ : (restoreQ h1 f P γ).map g =
      a • P₀.map g + ENNReal.ofReal γ • Measure.pi (fun _ : Fin N => r.map D) := by
    rw [restoreQ, Measure.map_add _ _ hgm, Measure.map_smul, Measure.map_smul, hpi]
    all_goals exact hgm.aemeasurable
  have hrle : r.map D ≤ c • ν₁ := by
    have h := Measure.map_mono (restore_restoreR_le h1 f P γ) hD
    rw [Measure.map_smul] at h
    · exact h
    · exact hD.aemeasurable
  have hcν : IsFiniteMeasure (c • ν₁) := by
    constructor
    rw [Measure.smul_apply, smul_eq_mul]
    exact ENNReal.mul_lt_top hct.lt_top (measure_lt_top _ _)
  have hB : Measure.pi (fun _ : Fin N => r.map D) ≤ c ^ N • ν := by
    have h := restore_pi_mono hrle N
    rwa [restore_pi_smul ν₁ hct N] at h
  have hlog : γ * Real.log (c ^ N).toReal = N * γ * Real.log (1 / γ) := by
    rw [ENNReal.toReal_pow, hc, ENNReal.toReal_inv, ENNReal.toReal_ofReal hγ0.le, Real.log_pow,
      one_div]
    ring
  unfold observedEntropy
  rw [hQ]
  have hA : IsProbabilityMeasure (P₀.map g) := inferInstance
  by_cases hac : P₀.map g ≪ ν
  · have := restore_klDiv_mix_upper (P₀.map g) (Measure.pi fun _ : Fin N => r.map D) ν hac
      (pow_ne_zero N hc0) (ENNReal.pow_ne_top hct) hB hγ0 hγ1
    rwa [hlog] at this
  · rw [InformationTheory.klDiv_of_not_ac hac, ENNReal.mul_top ha0, top_add]
    exact le_top

end KineticRiesz.Impl.LaneG.Round
