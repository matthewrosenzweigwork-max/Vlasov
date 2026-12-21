module

public import KineticRiesz.Pro.ClassGradCenter
public import KineticRiesz.Pro.ClassRetainedData
public import KineticRiesz.Pro.ClassVBound

set_option autoImplicit false
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
namespace KineticRiesz.Pro.Class

open KineticRiesz KineticRiesz.LaneF KineticRiesz.Impl.LaneF KineticRiesz.Impl.LaneP.LemEst

variable {d n q : ℕ} {hq : 2*q ≤ d} {Tst s c₀ : ℝ} {h f₀ : Phase d → ℝ} {ζ : Pos d → ℝ}
  {N : ℕ} {side : Fin n → Fin q → ℕ} {Ψ : Fin n → ℝ → ℝ → Phase d → Phase d}


theorem dyadData_of_est (hΨ : IsCompFlow s q hq f₀ ζ N side Tst Ψ)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) Tst)
    (hm : ∀ i, IsProbabilityMeasure (densMeas (compDens f₀ Ψ i t)))
    (U : ℕ → Fin n → Fin n → Phase d → Phase d → ℝ)
    {bst p a C D : ℝ} (hb : 0 < bst) (hD : 0 ≤ D) (hCD : C ≤ D)
    (hc : ∀ k i j, i < j → Measurable (Function.uncurry (U k i j)) ∧
      IsCentered (densMeas (compDens f₀ Ψ i t)) (densMeas (compDens f₀ Ψ j t)) (U k i j))
    (h : ∀ k i j, i < j →
      let μ := fun l => densMeas (compDens f₀ Ψ l t)
      let L := C * (1 + Real.log n)^C * (bst/2^k)^p
      eLpNorm (Function.uncurry (U k i j)) 2 ((μ i).prod (μ j)) ≤
        ENNReal.ofReal (C * (bst/2^k)^p) ∧
      (∀ z, 0 < compDens f₀ Ψ i t z → eLpNorm (U k i j z) 2 (μ j) ≤ ENNReal.ofReal L) ∧
      (∀ y, 0 < compDens f₀ Ψ j t y →
        eLpNorm (fun z => U k i j z y) 2 (μ i) ≤ ENNReal.ofReal L) ∧
      (∀ z y, 0 < compDens f₀ Ψ i t z → 0 < compDens f₀ Ψ j t y →
        |U k i j z y| ≤ D * (1 + Real.log n)^D * (bst/2^k)^(-a))) :
    DyadData (fun i => densMeas (compDens f₀ Ψ i t)) U bst p a D := by
  have : ∀ i, IsProbabilityMeasure (densMeas (compDens f₀ Ψ i t)) := hm
  intro k
  refine PairData.of_pointwise ?_
  intro i j hij
  obtain ⟨hm',hc'⟩ := hc k i j hij
  obtain ⟨hB,hi,hj,hM⟩ := h k i j hij
  have haei := KineticRiesz.Pro.Est.ae_compDens_pos hΨ ht i
  have haej := KineticRiesz.Pro.Est.ae_compDens_pos hΨ ht j
  have hl := ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (log_mono hD hCD n)
    (by positivity : 0 ≤ (bst/2^k)^p))
  refine ⟨hc',hm',hB.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hCD (by positivity))),
    haei.mono fun z hz => (hi z hz).trans hl,
    haej.mono fun y hy => (hj y hy).trans hl, ?_⟩
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae haei, Measure.quasiMeasurePreserving_snd.ae haej]
    with x hx hy
  exact hM x.1 x.2 hx hy

theorem clamp_hflow_of_D (hT : 0 ≤ Tst) (i : Fin n)
    (hD : ∀ t ∈ Icc (0 : ℝ) Tst, ∀ z : Phase d, ∃ L : ℝ × Phase d →L[ℝ] ℝ,
      HasFDerivWithinAt (fun p : ℝ × Phase d => h (Ψ i p.1 0 p.2)) L (Icc (0 : ℝ) Tst ×ˢ univ) (t,z)) :
    Continuous (fun p : ℝ × Phase d => h (Ψ i (KineticRiesz.Impl.LaneA.LemEstPicClass.clampT Tst p.1) 0 p.2)) := by
  open KineticRiesz.Impl.LaneA.LemEstPicClass in
  exact (continuousOn_hflow i hD).comp_continuous
    (((continuous_clampT Tst).comp continuous_fst).prodMk continuous_snd)
    (fun p => ⟨clampT_mem hT _, mem_univ _⟩)

end KineticRiesz.Pro.Class
