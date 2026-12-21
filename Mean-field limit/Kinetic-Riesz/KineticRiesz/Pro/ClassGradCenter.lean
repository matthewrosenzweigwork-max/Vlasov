module

public import KineticRiesz.Pro.ClassAvgCenter
public import KineticRiesz.Pro.ClassCenterDerivative

set_option autoImplicit false
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
namespace KineticRiesz.Pro.Class

open KineticRiesz KineticRiesz.LaneF KineticRiesz.Impl.LaneF KineticRiesz.Impl.LaneP.LemEst

variable {d n q : ℕ} {hq : 2*q ≤ d} {Tst s c₀ : ℝ} {h f₀ : Phase d → ℝ} {ζ : Pos d → ℝ}
  {N : ℕ} {side : Fin n → Fin q → ℕ} {Ψ : Fin n → ℝ → ℝ → Phase d → Phase d}

variable {χ : ℝ → ℝ} {H : ℝ} {b : ℝ} {φ : ℝ → ℝ} {t : ℝ}

open KineticRiesz.Impl.LaneA.LemEstPicClass

/-- Centering in the second argument of the velocity derivative.
The differentiation and uniform bound are exactly the positive-density
assertions from lem:est. -/
theorem gradL_center (hd : 1 ≤ d) (hs : 0 ≤ s) (hsd : s+1 < d)
    (hb : BumpWith q hq c₀ h f₀) (hζ : IsCompCutoff s q hq f₀ Tst ζ)
    (hΨ : IsCompFlow s q hq f₀ ζ N side Tst Ψ) (i j : Fin n)
    (hg : ∀ l, Continuous (fun p : ℝ × Phase d => h (Ψ l (clampT Tst p.1) 0 p.2)))
    (hdif : ∀ l, ∀ u ∈ Icc (0 : ℝ) Tst,
      ContDiffOn ℝ 2 (fun z => h (Ψ l u 0 z)) {z | 0 < h (Ψ l u 0 z)})
    (hχ : Continuous χ) (hχ0 : ∀ u : ℝ, u ≤ 1/2 → χ u = 0)
    (hH : 0 ≤ H) (hb' : 0 < b)
    (hφ : Continuous φ) (hsupp : ∀ r, φ r ≠ 0 → r ∈ Icc (1/2 : ℝ) 2)
    (ht : t ∈ Icc (0 : ℝ) (Tst - Real.sqrt b))
    (hU : ∀ z y, 0 < compDens f₀ Ψ i t z → 0 < compDens f₀ Ψ j t y →
      DifferentiableAt ℝ (fun v => avgU s hq f₀ h χ H φ N side Ψ b i j t (z.1,v) y) z.2)
    {C : ℝ} (hL : ∀ z y, 0 < compDens f₀ Ψ i t z → 0 < compDens f₀ Ψ j t y →
      ‖gradL s hq f₀ h χ H φ N side Ψ b i j t z y‖ ≤ C) (z : Phase d) (hz : 0 < compDens f₀ Ψ i t z) :
    let μ := densMeas (compDens f₀ Ψ j t)
    let L := gradL s hq f₀ h χ H φ N side Ψ b i j t z
    Integrable L μ ∧ ∫ y, L y ∂μ = 0 := by
  have ht' : t ∈ Icc (0 : ℝ) Tst := Icc_subset_Icc_right (sub_le_self _ (Real.sqrt_nonneg b)) ht
  have : IsProbabilityMeasure (densMeas (compDens f₀ Ψ j t)) :=
    (Impl.LaneA.LemEstFlowMP.compFlow_measurePreserving hd hs hsd hb hζ hΨ j t ht').2.2
  have hA := avgU_center hd hs hsd hb hζ hΨ i j hg hdif hχ hχ0 hH hb' hφ hsupp ht
  let S := {v | 0 < compDens f₀ Ψ i t (z.1,v)}
  have hS : S ∈ 𝓝 z.2 := by
    obtain ⟨_,_,hr⟩ := hΨ.regular
    exact (isOpen_lt continuous_const ((hr i t ht').1.continuous.comp
      (continuous_const.prodMk continuous_id))).mem_nhds hz
  refine integral_fderiv_zero (densMeas (compDens f₀ Ψ j t))
    (fun y v => avgU s hq f₀ h χ H φ N side Ψ b i j t (z.1,v) y) hS
    (fun v => hA.1.comp (measurable_const.prodMk measurable_id)) ?_ (C := C) ?_
  · intro v hv
    exact hA.2.2 (z.1,v) (ne_of_gt hv)
  · filter_upwards [KineticRiesz.Pro.Est.ae_compDens_pos hΨ ht' j] with y hy
    exact fun v hv => ⟨hU (z.1,v) y hv hy, hL (z.1,v) y hv hy⟩

end KineticRiesz.Pro.Class
