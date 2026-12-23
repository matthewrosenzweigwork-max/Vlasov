module

public import KineticRiesz.Pro.ClassOrbitAverage
public import KineticRiesz.Pro.ClassOrbitBounds

set_option autoImplicit false
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
namespace KineticRiesz.Pro.Class

open KineticRiesz KineticRiesz.LaneF KineticRiesz.Impl.LaneF KineticRiesz.Impl.LaneP.LemEst

variable {d n q : ℕ} {hq : 2*q ≤ d} {Tst s c₀ : ℝ} {h f₀ : Phase d → ℝ} {ζ : Pos d → ℝ}
  {N : ℕ} {side : Fin n → Fin q → ℕ} {Ψ : Fin n → ℝ → ℝ → Phase d → Phase d}


open KineticRiesz.Impl.LaneA.LemEstPicClass

theorem orbit_center (hd : 1 ≤ d) (hs : 0 ≤ s) (hsd : s+1 < d)
    (hb : BumpWith q hq c₀ h f₀) (hζ : IsCompCutoff s q hq f₀ Tst ζ)
    (hΨ : IsCompFlow s q hq f₀ ζ N side Tst Ψ) (i j : Fin n)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) Tst)
    {F : ℝ × Phase d × Phase d → ℝ} (hF : Continuous F)
    (hzero : ∀ u ∈ Icc (0 : ℝ) Tst, ∀ z, ∫ y, F (u,z,y) ∂densMeas (compDens f₀ Ψ j u) = 0)
    {w : ℝ → ℝ} (hw : Continuous w) (τ : ℝ) :
    let U := orbitAverage τ (fun x => w x.1 * F (movePair Tst t Ψ i j x))
    let μ := fun k => densMeas (compDens f₀ Ψ k t)
    Measurable (Function.uncurry U) ∧ Integrable (Function.uncurry U) ((μ i).prod (μ j)) ∧
      ∀ z, compDens f₀ Ψ i t z ≠ 0 → Integrable (U z) (μ j) ∧ ∫ y, U z y ∂μ j = 0 := by
  let μ := fun k => densMeas (compDens f₀ Ψ k t)
  haveI hm (k) : IsProbabilityMeasure (μ k) :=
    (Impl.LaneA.LemEstFlowMP.compFlow_measurePreserving hd hs hsd hb hζ hΨ k t ht).2.2
  haveI hm1 := hm i
  haveI hm2 := hm j
  let G := fun x => w x.1 * F (movePair Tst t Ψ i j x)
  have hG : Measurable G := (hw.measurable.comp measurable_fst).mul
    (hF.measurable.comp (movePair_meas hΨ i j ht))
  obtain ⟨C,hC⟩ := movePair_bound hΨ i j ht hF hw τ
  refine ⟨orbitAverage_meas hG τ, orbitAverage_int hG (C := C) ?_, ?_⟩
  · filter_upwards [Measure.quasiMeasurePreserving_fst.ae (comp_aene hΨ i ht),
      Measure.quasiMeasurePreserving_snd.ae (comp_aene hΨ j ht)] with p hp hq
    exact hC _ hp _ hq
  intro z hz
  refine orbitAverage_zero hG z (C := C) ((comp_aene hΨ j ht).mono (hC z hz)) ?_
  intro u _
  let v := clampT Tst (t+u)
  have hv : v ∈ Icc 0 Tst := clampT_mem (ht.1.trans ht.2) (t+u)
  have hmp := flow_move_law hd hs hsd hb hζ hΨ j ht hv
  let g := fun y => F (v, Ψ i t v z, y)
  have hg : Continuous g := hF.comp (by fun_prop : Continuous (fun y => (v, Ψ i t v z, y)))
  change ∫ y, w u * g (Ψ j t v y) ∂μ j = 0
  rw [integral_const_mul, ← integral_map hmp.measurable.aemeasurable
      hg.measurable.aestronglyMeasurable, hmp.map_eq]
  exact (congrArg (w u * ·) (hzero v hv _)).trans (mul_zero _)

end KineticRiesz.Pro.Class
