module

public import KineticRiesz.Pro.ClassOrbitCenter
public import KineticRiesz.Pro.ClassPairCenter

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

def weightedAvg (s : ℝ) (hq : 2*q ≤ d) (f₀ h : Phase d → ℝ) (χ : ℝ → ℝ) (H : ℝ)
    (φ : ℝ → ℝ) (N : ℕ) (side : Fin n → Fin q → ℕ) (Ψ : Fin n → ℝ → ℝ → Phase d → Phase d)
    (b : ℝ) (i j : Fin n) (t : ℝ) (w : ℝ → ℝ) (z y : Phase d) : ℝ :=
  ∫ u in (0 : ℝ)..Real.sqrt b, w u * transKernel s hq f₀ h χ H φ N side Ψ b i j t u z y

theorem weightedAvg_symm (i j : Fin n) (w : ℝ → ℝ) (z y : Phase d) :
    weightedAvg s hq f₀ h χ H φ N side Ψ b i j t w z y =
    weightedAvg s hq f₀ h χ H φ N side Ψ b j i t w y z := by
  apply intervalIntegral.integral_congr
  intro u _
  exact congrArg (w u * ·) (pair_symm _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _)

theorem weightedAvg_eq (i j : Fin n) (w : ℝ → ℝ)
    (ht : t ∈ Icc (0 : ℝ) (Tst - Real.sqrt b)) :
    weightedAvg s hq f₀ h χ H φ N side Ψ b i j t w =
    orbitAverage (Real.sqrt b) (fun x => w x.1 *
      (fun p : ℝ × Phase d × Phase d =>
        pairKernel s hq f₀ h χ H φ N side Ψ b i j (clampT Tst p.1) p.2.1 p.2.2)
      (movePair Tst t Ψ i j x)) := by
  funext z y
  unfold weightedAvg orbitAverage
  rw [intervalIntegral.integral_of_le (Real.sqrt_nonneg b)]
  refine setIntegral_congr_fun measurableSet_Ioc fun u hu => ?_
  have hv : t+u ∈ Icc (0 : ℝ) Tst := ⟨add_nonneg ht.1 hu.1.le, by linarith [ht.2,hu.2]⟩
  simp only [movePair, clampT_of_mem hv, transKernel]

theorem weightedAvg_center_row (hd : 1 ≤ d) (hs : 0 ≤ s) (hsd : s+1 < d)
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
    Measurable (Function.uncurry U) ∧ Integrable (Function.uncurry U) ((μ i).prod (μ j)) ∧
      ∀ z, compDens f₀ Ψ i t z ≠ 0 → Integrable (U z) (μ j) ∧ ∫ y, U z y ∂μ j = 0 := by
  have ht' : t ∈ Icc (0 : ℝ) Tst := Icc_subset_Icc_right (sub_le_self _ (Real.sqrt_nonneg b)) ht
  rw [weightedAvg_eq i j w ht]
  have hF := pair_continuous hΨ hb (ht'.1.trans ht'.2) i j hg hχ hχ0 hH hb' hφ hsupp
  refine orbit_center hd hs hsd hb hζ hΨ i j ht' hF ?_ hw (Real.sqrt b)
  intro u hu z
  simp only [clampT_of_mem hu]
  have : IsProbabilityMeasure (densMeas (compDens f₀ Ψ j u)) :=
    (Impl.LaneA.LemEstFlowMP.compFlow_measurePreserving hd hs hsd hb hζ hΨ j u hu).2.2
  exact (pair_integral_zero hΨ hb i j hg hχ hχ0 hH hb' hφ hsupp hu (hdif j u hu) z).2

end KineticRiesz.Pro.Class
