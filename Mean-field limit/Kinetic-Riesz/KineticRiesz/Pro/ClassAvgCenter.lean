module

public import KineticRiesz.Pro.ClassWeightedAvg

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

theorem weightedAvg_center (hd : 1 ≤ d) (hs : 0 ≤ s) (hsd : s+1 < d)
    (hb : BumpWith q hq c₀ h f₀) (hζ : IsCompCutoff s q hq f₀ Tst ζ)
    (hΨ : IsCompFlow s q hq f₀ ζ N side Tst Ψ) (i j : Fin n)
    (hg : ∀ l, Continuous (fun p : ℝ × Phase d => h (Ψ l (clampT Tst p.1) 0 p.2)))
    (hdif : ∀ l, ∀ u ∈ Icc (0 : ℝ) Tst,
      ContDiffOn ℝ 2 (fun z => h (Ψ l u 0 z)) {z | 0 < h (Ψ l u 0 z)})
    (hχ : Continuous χ) (hχ0 : ∀ u : ℝ, u ≤ 1/2 → χ u = 0)
    (hH : 0 ≤ H) (hb' : 0 < b)
    (hφ : Continuous φ) (hsupp : ∀ r, φ r ≠ 0 → r ∈ Icc (1/2 : ℝ) 2)
    (ht : t ∈ Icc (0 : ℝ) (Tst - Real.sqrt b)) {w : ℝ → ℝ} (hw : Continuous w) :
    let U := weightedAvg s hq f₀ h χ H φ N side Ψ b i j t w
    let μ := fun k => densMeas (compDens f₀ Ψ k t)
    Measurable (Function.uncurry U) ∧ IsCentered (μ i) (μ j) U ∧
      ∀ z, compDens f₀ Ψ i t z ≠ 0 → Integrable (U z) (μ j) ∧ ∫ y, U z y ∂μ j = 0 := by
  have ht' : t ∈ Icc (0 : ℝ) Tst := Icc_subset_Icc_right (sub_le_self _ (Real.sqrt_nonneg b)) ht
  obtain ⟨hm,hi,hc⟩ := weightedAvg_center_row hd hs hsd hb hζ hΨ i j hg hdif hχ hχ0 hH hb' hφ hsupp ht hw
  have hc' := (weightedAvg_center_row hd hs hsd hb hζ hΨ j i hg hdif hχ hχ0 hH hb' hφ hsupp ht hw).2.2
  refine ⟨hm, ⟨hi, (comp_aene hΨ i ht').mono fun z hz => (hc z hz).2, ?_⟩, hc⟩
  filter_upwards [comp_aene hΨ j ht'] with y hy
  simp only [weightedAvg_symm i j w]
  exact (hc' y hy).2

theorem avgU_center (hd : 1 ≤ d) (hs : 0 ≤ s) (hsd : s+1 < d)
    (hb : BumpWith q hq c₀ h f₀) (hζ : IsCompCutoff s q hq f₀ Tst ζ)
    (hΨ : IsCompFlow s q hq f₀ ζ N side Tst Ψ) (i j : Fin n)
    (hg : ∀ l, Continuous (fun p : ℝ × Phase d => h (Ψ l (clampT Tst p.1) 0 p.2)))
    (hdif : ∀ l, ∀ u ∈ Icc (0 : ℝ) Tst,
      ContDiffOn ℝ 2 (fun z => h (Ψ l u 0 z)) {z | 0 < h (Ψ l u 0 z)})
    (hχ : Continuous χ) (hχ0 : ∀ u : ℝ, u ≤ 1/2 → χ u = 0)
    (hH : 0 ≤ H) (hb' : 0 < b)
    (hφ : Continuous φ) (hsupp : ∀ r, φ r ≠ 0 → r ∈ Icc (1/2 : ℝ) 2)
    (ht : t ∈ Icc (0 : ℝ) (Tst - Real.sqrt b)) :
    let U := avgU s hq f₀ h χ H φ N side Ψ b i j t
    let μ := fun k => densMeas (compDens f₀ Ψ k t)
    Measurable (Function.uncurry U) ∧ IsCentered (μ i) (μ j) U ∧
      ∀ z, compDens f₀ Ψ i t z ≠ 0 → Integrable (U z) (μ j) ∧ ∫ y, U z y ∂μ j = 0 :=
  weightedAvg_center hd hs hsd hb hζ hΨ i j hg hdif hχ hχ0 hH hb' hφ hsupp ht
    (w := fun u => 1 - u / Real.sqrt b) (by fun_prop)

theorem avgV_eq (i j : Fin n) :
    avgV s hq f₀ h χ H φ N side Ψ b i j t =
      weightedAvg s hq f₀ h χ H φ N side Ψ b i j t (fun _ => (Real.sqrt b)⁻¹) := by
  funext z y
  unfold avgV weightedAvg
  rw [intervalIntegral.integral_const_mul]

theorem avgV_center (hd : 1 ≤ d) (hs : 0 ≤ s) (hsd : s+1 < d)
    (hb : BumpWith q hq c₀ h f₀) (hζ : IsCompCutoff s q hq f₀ Tst ζ)
    (hΨ : IsCompFlow s q hq f₀ ζ N side Tst Ψ) (i j : Fin n)
    (hg : ∀ l, Continuous (fun p : ℝ × Phase d => h (Ψ l (clampT Tst p.1) 0 p.2)))
    (hdif : ∀ l, ∀ u ∈ Icc (0 : ℝ) Tst,
      ContDiffOn ℝ 2 (fun z => h (Ψ l u 0 z)) {z | 0 < h (Ψ l u 0 z)})
    (hχ : Continuous χ) (hχ0 : ∀ u : ℝ, u ≤ 1/2 → χ u = 0)
    (hH : 0 ≤ H) (hb' : 0 < b)
    (hφ : Continuous φ) (hsupp : ∀ r, φ r ≠ 0 → r ∈ Icc (1/2 : ℝ) 2)
    (ht : t ∈ Icc (0 : ℝ) (Tst - Real.sqrt b)) :
    let U := avgV s hq f₀ h χ H φ N side Ψ b i j t
    let μ := fun k => densMeas (compDens f₀ Ψ k t)
    Measurable (Function.uncurry U) ∧ IsCentered (μ i) (μ j) U ∧
      ∀ z, compDens f₀ Ψ i t z ≠ 0 → Integrable (U z) (μ j) ∧ ∫ y, U z y ∂μ j = 0 := by
  rw [avgV_eq i j]
  exact weightedAvg_center hd hs hsd hb hζ hΨ i j hg hdif hχ hχ0 hH hb' hφ hsupp ht continuous_const

end KineticRiesz.Pro.Class
