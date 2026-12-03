import Mathlib
import TerminalFieldCoulomb.Cube.PathWeightRegular
import TerminalFieldCoulomb.Hierarchy.FlowMeasurable
import TerminalFieldCoulomb.Hierarchy.FluxForm

/-!
# Joint `(s, ω, y)` measurability of the clamped inverse flow, path action and path-weighted
density (A75 item 2)
-/

set_option linter.unusedSectionVars false

namespace TerminalFieldCoulomb.Cube

open Set Function Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal
open TerminalFieldCoulomb.Hierarchy TerminalFieldCoulomb.Existence

section Joint

variable {Ω : Type*} [MeasurableSpace Ω] {N : ℕ}

/-- Joint measurability of the forward flow at the clamped time. -/
theorem measurable_flow_clamped {b : ℝ → PS N → PS N} (hb : HRS.IsLipschitzDrift b)
    {σn : Fin N × Fin 3 → PS N} {w : Ω → ℝ≥0 → Fin N × Fin 3 → ℝ}
    (hwc : ∀ ω, Continuous (w ω)) (hwm : ∀ t, Measurable fun ω => w ω t) (T : ℝ) :
    Measurable fun q : ℝ × Ω × PS N => HRS.picardLim b σn (w q.2.1) q.2.2 (tclamp T q.1) := by
  have hc : ∀ q : Ω × PS N, Continuous fun t => HRS.picardLim b σn (w q.1) q.2 t := fun q =>
    HRS.continuous_picardLim _ hb _ (hwc q.1) q.2
  have hm : ∀ t, Measurable fun q : Ω × PS N => HRS.picardLim b σn (w q.1) q.2 t := fun t =>
    measurable_picardLim_uncurry (Θ := Ω) b hb σn hwc hwm t
  have hj := measurable_uncurry_of_continuous_of_measurable
    (u := fun t (q : Ω × PS N) => HRS.picardLim b σn (w q.1) q.2 t) hc hm
  exact hj.comp (((continuous_tclamp T).measurable.comp measurable_fst).prodMk measurable_snd)

/-- **Joint measurability of the clamped inverse flow** (`measurable_uncurry_inverse` on
`Θ = ℝ × Ω`). -/
theorem measurable_inverse_flow_clamped {b : ℝ → PS N → PS N} (hb : HRS.IsLipschitzDrift b)
    {σn : Fin N × Fin 3 → PS N} {w : Ω → ℝ≥0 → Fin N × Fin 3 → ℝ}
    (hwc : ∀ ω, Continuous (w ω)) (hwm : ∀ t, Measurable fun ω => w ω t) {T : ℝ} (hT : 0 ≤ T)
    (Ψ : ℝ → Ω → PS N ≃ₜ PS N)
    (hΨ : ∀ s, 0 ≤ s → ∀ ω y, Ψ s ω (HRS.picardLim b σn (w ω) y s) = y) :
    Measurable fun q : ℝ × Ω × PS N => Ψ (tclamp T q.1) q.2.1 q.2.2 := by
  have hnn : ∀ r, 0 ≤ tclamp T r := fun r => (tclamp_mem hT r).1
  set Φ : ℝ × Ω → PS N → PS N := fun θ y =>
    HRS.picardLim b σn (w θ.2) y (tclamp T θ.1) with hΦ
  set Ψ' : ℝ × Ω → PS N → PS N := fun θ z => Ψ (tclamp T θ.1) θ.2 z with hΨ'
  have hΨΦ : ∀ θ y, Ψ' θ (Φ θ y) = y := fun θ y => hΨ _ (hnn θ.1) θ.2 y
  have hΦΨ : ∀ θ z, Φ θ (Ψ' θ z) = z := fun θ z =>
    (Ψ (tclamp T θ.1) θ.2).injective (by
      have := hΨΦ θ (Ψ' θ z)
      simpa [hΨ'] using this)
  have hΦm : Measurable (uncurry Φ) := by
    have := measurable_flow_clamped hb (σn := σn) hwc hwm T
    exact this.comp (show Measurable fun p : (ℝ × Ω) × PS N => (p.1.1, p.1.2, p.2) from
      (measurable_fst.comp measurable_fst).prodMk
        ((measurable_snd.comp measurable_fst).prodMk measurable_snd))
  have hΦc : ∀ θ, Continuous (Φ θ) := fun θ => by
    have : Φ θ = (Ψ (tclamp T θ.1) θ.2).symm := by
      funext z
      exact ((Ψ (tclamp T θ.1) θ.2).symm_apply_eq.2 (hΨΦ θ z).symm).symm
    rw [this]; exact (Ψ (tclamp T θ.1) θ.2).symm.continuous
  have hΨc : ∀ θ, Continuous (Ψ' θ) := fun θ => (Ψ (tclamp T θ.1) θ.2).continuous
  have h := measurable_uncurry_inverse hΦm hΦc hΨc hΦΨ hΨΦ
  exact h.comp (show Measurable fun q : ℝ × Ω × PS N => ((q.1, q.2.1), q.2.2) from
    (measurable_fst.prodMk (measurable_fst.comp measurable_snd)).prodMk
      (measurable_snd.comp measurable_snd))

/-- **Joint measurability of the clamped path action** in `(s, ω, y)`. -/
theorem measurable_pathAction_clamped {b : ℝ → PS N → PS N} (hb : HRS.IsLipschitzDrift b)
    {σn : Fin N × Fin 3 → PS N} {W : ℝ≥0 → Ω → Fin N × Fin 3 → ℝ}
    (hwc : ∀ ω, Continuous fun t => W t ω) (hwm : ∀ t, Measurable fun ω => W t ω)
    {V : ℝ → PS N → ℝ} (hVm : Measurable (uncurry V)) {T : ℝ} (hT : 0 ≤ T) :
    Measurable fun q : ℝ × Ω × PS N =>
      pathAction b σn V (fun t => W t q.2.1) (tclamp T q.1) q.2.2 := by
  set Φ : ℝ → (Ω × PS N) → PS N := fun σ q =>
    HRS.picardLim b σn (fun t => W t q.1) q.2 σ with hΦ
  have hΦc : ∀ q, Continuous fun σ => Φ σ q := fun q =>
    HRS.continuous_picardLim _ hb _ (hwc q.1) q.2
  have hΦm : ∀ σ, Measurable (Φ σ) := fun σ =>
    measurable_picardLim_uncurry (Θ := Ω) b hb σn (w := fun ω t => W t ω) hwc hwm σ
  have hΦj : Measurable (uncurry Φ) := measurable_uncurry_of_continuous_of_measurable hΦc hΦm
  set F : (ℝ × Ω × PS N) × ℝ → ℝ := fun p =>
    if p.2 ≤ tclamp T p.1.1 then V p.2 (Φ p.2 p.1.2) else 0 with hF
  have hFm : Measurable F := by
    refine Measurable.ite (measurableSet_le measurable_snd
      ((continuous_tclamp T).measurable.comp (measurable_fst.comp measurable_fst))) ?_
      measurable_const
    exact hVm.comp (measurable_snd.prodMk (hΦj.comp (measurable_snd.prodMk
      (measurable_snd.comp measurable_fst))))
  have hint := hFm.stronglyMeasurable.integral_prod_right'
    (ν := volume.restrict (Ioc (0 : ℝ) T))
  have hfun : (fun q : ℝ × Ω × PS N =>
      pathAction b σn V (fun t => W t q.2.1) (tclamp T q.1) q.2.2) =
      fun x => ∫ y in Ioc (0 : ℝ) T, F (x, y) := by
    funext q
    have hs := tclamp_mem hT q.1
    have hind : ∀ y, F (q, y) = (Iic (tclamp T q.1)).indicator
        (fun σ => V σ (Φ σ q.2)) y := fun y => by
      simp only [hF, indicator, mem_Iic]
    have e2 : (∫ y in Ioc (0 : ℝ) T, F (q, y)) =
        ∫ y in Ioc (0 : ℝ) (tclamp T q.1), V y (Φ y q.2) := by
      rw [show (fun y => F (q, y)) = (Iic (tclamp T q.1)).indicator
        (fun σ => V σ (Φ σ q.2)) from funext hind, setIntegral_indicator measurableSet_Iic]
      have hset : Ioc (0 : ℝ) T ∩ Iic (tclamp T q.1) = Ioc (0 : ℝ) (tclamp T q.1) := by
        ext σ
        simp only [mem_Ioc, mem_inter_iff, mem_Iic]
        constructor
        · exact fun h => ⟨h.1.1, h.2⟩
        · exact fun h => ⟨⟨h.1, h.2.trans hs.2⟩, h.2⟩
      rw [hset]
    show _ = ∫ y in Ioc (0 : ℝ) T, F (q, y)
    rw [e2]
    unfold pathAction
    rw [intervalIntegral.integral_of_le hs.1]
  rw [hfun]
  exact hint.measurable

/-- **Joint measurability of the clamped path-weighted density** in `(s, y)`. -/
theorem measurable_pathWeightedDens_clamped {P : Measure Ω} [SFinite P] {b : ℝ → PS N → PS N}
    (hb : HRS.IsLipschitzDrift b)
    {σn : Fin N × Fin 3 → PS N} {W : ℝ≥0 → Ω → Fin N × Fin 3 → ℝ}
    (hwc : ∀ ω, Continuous fun t => W t ω) (hwm : ∀ t, Measurable fun ω => W t ω)
    {V : ℝ → PS N → ℝ} (hVm : Measurable (uncurry V)) {T : ℝ} (hT : 0 ≤ T)
    {G₀ : PS N → ℝ} (hG₀m : Measurable G₀) (d : ℝ) (Ψ : ℝ → Ω → PS N ≃ₜ PS N)
    (hΨ : ∀ s, 0 ≤ s → ∀ ω y, Ψ s ω (HRS.picardLim b σn (fun t => W t ω) y s) = y) :
    Measurable fun q : ℝ × PS N =>
      pathWeightedDens P G₀ (Ψ (tclamp T q.1)) b σn V W d (tclamp T q.1) q.2 := by
  have hΨj := measurable_inverse_flow_clamped hb (σn := σn) (w := fun ω t => W t ω) hwc hwm hT
    Ψ hΨ
  have hpa := measurable_pathAction_clamped hb (σn := σn) hwc hwm hVm hT
  have hq : Measurable fun p : (ℝ × PS N) × Ω => (p.1.1, p.2, p.1.2) :=
    (measurable_fst.comp measurable_fst).prodMk (measurable_snd.prodMk
      (measurable_snd.comp measurable_fst))
  have hy : Measurable fun p : (ℝ × PS N) × Ω => Ψ (tclamp T p.1.1) p.2 p.1.2 := hΨj.comp hq
  have hF : Measurable fun p : (ℝ × PS N) × Ω =>
      G₀ (Ψ (tclamp T p.1.1) p.2 p.1.2) * Real.exp (-d * pathAction b σn V (fun t => W t p.2)
        (tclamp T p.1.1) (Ψ (tclamp T p.1.1) p.2 p.1.2)) :=
    (hG₀m.comp hy).mul (Real.measurable_exp.comp (measurable_const.mul
      (hpa.comp ((measurable_fst.comp measurable_fst).prodMk
        ((measurable_snd).prodMk hy)))))
  exact hF.stronglyMeasurable.integral_prod_right'.measurable

end Joint

end TerminalFieldCoulomb.Cube
