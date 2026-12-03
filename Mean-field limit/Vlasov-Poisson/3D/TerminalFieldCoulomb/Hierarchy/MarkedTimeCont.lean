import Mathlib
import TerminalFieldCoulomb.Hierarchy.MarginalC2
import TerminalFieldCoulomb.Hierarchy.LipWeak

/-!
# Time continuity of `H_k` and `D H_k` via the weak equation route (`hier_smooth_regularity`,
the corresponding source passage; A37 (1c))

The time regularity of `H_k` is obtained without differentiating in `s`: the pairings
`s ↦ ∫ φ H_k(s)` are continuous (the auxiliary process has continuous paths and the mark is jointly
continuous), and `H_k(s, ·)`, `DH_k(s, ·)` are uniformly Lipschitz (uniform `C²` bounds,
`zetaAux_markedMarginal_C2`).  Hence `H_k` and `DH_k` are jointly continuous in `(s, Z_k)`
(`LipWeak.continuousOn_uncurry_of_lipschitz_weak`).
-/

set_option linter.unusedSectionVars false

namespace TerminalFieldCoulomb.Hierarchy

open Set Function Filter Topology MeasureTheory
open scoped ENNReal NNReal
open TerminalFieldCoulomb TerminalFieldCoulomb.Existence

/-- The product volume on the retained carrier `Fin k → Phase1` is an additive Haar measure. -/
theorem isAddHaar_volume_markCarrier (k : ℕ) : (volume : Measure (Fin k → Phase1)).IsAddHaarMeasure := by
  have h1 : (volume : Measure Phase1).IsAddHaarMeasure := by
    show (volume.prod volume : Measure (Space × Space)).IsAddHaarMeasure
    exact Measure.prod.instIsAddHaarMeasure _ _
  show (Measure.pi fun _ : Fin k => (volume : Measure Phase1)).IsAddHaarMeasure
  exact Measure.pi.isAddHaarMeasure (μ := fun _ : Fin k => (volume : Measure Phase1))

section Weak

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {k m : ℕ}

/-- **Weak time continuity of the marked marginals.** -/
theorem continuousOn_integral_mul_markedMarginal [IsProbabilityMeasure P] {T B : ℝ}
    {Y : ℝ → Ω → PS (k + m)} (hYm : ∀ s, 0 ≤ s → Measurable (Y s))
    (hYc : ∀ ω, ContinuousOn (fun s => Y s ω) (Icc 0 T))
    {G : ℝ → PS (k + m) → ℝ} (hGm : ∀ s, 0 ≤ s → Measurable (G s))
    (hGi : ∀ s, 0 ≤ s → Integrable (G s))
    (hdens : ∀ s, 0 ≤ s → ∀ h : PS (k + m) → ℝ, Measurable h → (∃ c, ∀ y, |h y| ≤ c) →
      ∫ ω, h (Y s ω) ∂P = ∫ z, G s z * h z)
    {w : ℝ → Phase1 → ℝ} (hwm : ∀ s, Measurable (w s)) (hwB : ∀ s ∈ Icc 0 T, ∀ z, |w s z| ≤ B)
    (hwc : ContinuousOn (uncurry w) (Icc 0 T ×ˢ univ)) (hT : 0 ≤ T)
    {φ : (Fin k → Phase1) → ℝ} (hφ : Continuous φ) {c : ℝ} (hφc : ∀ Z, |φ Z| ≤ c) :
    ContinuousOn (fun s => ∫ Zk, φ Zk * markedMarginal k m (G s) (w s) Zk) (Icc 0 T) := by
  set hf : ℝ → PS (k + m) → ℝ := fun s z =>
    φ (markSplit k m z).1 * ∏ j, w s ((markSplit k m z).2 j) with hhf
  have hfm : ∀ s, Measurable (hf s) := fun s =>
    (hφ.measurable.comp ((markSplit k m).measurable.fst)).mul
      ((measurable_prod_mark (hwm s)).comp (markSplit k m).measurable.snd)
  have hid : ∀ s ∈ Icc (0 : ℝ) T, ∫ Zk, φ Zk * markedMarginal k m (G s) (w s) Zk =
      ∫ ω, hf s (Y s ω) ∂P := by
    intro s hs
    rw [integral_mul_markedMarginal k m (hGm s hs.1) (hGi s hs.1) (hwm s) (hwB s hs) hφ.measurable
      hφc, hdens s hs.1 (hf s) (hfm s)]
    exact ⟨c * B ^ m, fun z => by
      simp only [hhf, abs_mul]
      exact mul_le_mul (hφc _) (abs_prod_mark_le (hwB s hs) _) (abs_nonneg _)
        ((abs_nonneg _).trans (hφc 0))⟩
  refine ContinuousOn.congr ?_ hid
  refine continuousOn_of_dominated (bound := fun _ => c * B ^ m) (fun s hs => ?_) (fun s hs => ?_)
    (integrable_const _) (Eventually.of_forall fun ω => ?_)
  · exact ((hfm s).comp (hYm s hs.1)).aestronglyMeasurable
  · refine Eventually.of_forall fun ω => ?_
    simp only [hhf, Real.norm_eq_abs, abs_mul]
    exact mul_le_mul (hφc _) (abs_prod_mark_le (hwB s hs) _) (abs_nonneg _)
      ((abs_nonneg _).trans (hφc 0))
  · -- continuity in `s` along the path
    have hmk : Continuous fun z : PS (k + m) => markSplit k m z :=
      (markSplitL k m).continuous
    have hY := hYc ω
    have h1 : ContinuousOn (fun s => (markSplit k m (Y s ω)).1) (Icc 0 T) :=
      (continuous_fst.comp hmk).comp_continuousOn hY
    have h2 : ContinuousOn (fun s => (markSplit k m (Y s ω)).2) (Icc 0 T) :=
      (continuous_snd.comp hmk).comp_continuousOn hY
    have h3 : ∀ j : Fin m, ContinuousOn (fun s => w s ((markSplit k m (Y s ω)).2 j)) (Icc 0 T) :=
      fun j => by
        have : ContinuousOn (fun s => (s, (markSplit k m (Y s ω)).2 j)) (Icc 0 T) :=
          continuousOn_id.prodMk ((continuous_apply j).comp_continuousOn h2)
        exact hwc.comp this (fun s hs => ⟨hs, mem_univ _⟩)
    simp only [hhf]
    exact (hφ.comp_continuousOn h1).mul (continuousOn_finset_prod _ fun j _ => h3 j)


/-- **Joint continuity of `H_k` and `D H_k` in `(s, Z_k)`** (the corresponding source passage, time regularity of the weak
solution; A37 (1c)): uniform Lipschitz bounds in `Z_k` plus weak time continuity. -/
theorem markedMarginal_continuousOn_time [IsProbabilityMeasure P] {T B : ℝ}
    {Y : ℝ → Ω → PS (k + m)} (hYm : ∀ s, 0 ≤ s → Measurable (Y s))
    (hYc : ∀ ω, ContinuousOn (fun s => Y s ω) (Icc 0 T))
    {G : ℝ → PS (k + m) → ℝ} (hGm : ∀ s, 0 ≤ s → Measurable (G s))
    (hGi : ∀ s, 0 ≤ s → Integrable (G s))
    (hdens : ∀ s, 0 ≤ s → ∀ h : PS (k + m) → ℝ, Measurable h → (∃ c, ∀ y, |h y| ≤ c) →
      ∫ ω, h (Y s ω) ∂P = ∫ z, G s z * h z)
    {w : ℝ → Phase1 → ℝ} (hwm : ∀ s, Measurable (w s)) (hwB : ∀ s ∈ Icc 0 T, ∀ z, |w s z| ≤ B)
    (hwc : ContinuousOn (uncurry w) (Icc 0 T ×ˢ univ)) (hT : 0 ≤ T) {c₁ c₂ : ℝ}
    (hH2 : ∀ s ∈ Icc (0 : ℝ) T, ContDiff ℝ 2 (markedMarginal k m (G s) (w s)))
    (h1 : ∀ s ∈ Icc (0 : ℝ) T, ∀ Zk, ‖fderiv ℝ (markedMarginal k m (G s) (w s)) Zk‖ ≤ c₁)
    (h2 : ∀ s ∈ Icc (0 : ℝ) T, ∀ Zk,
      ‖fderiv ℝ (fderiv ℝ (markedMarginal k m (G s) (w s))) Zk‖ ≤ c₂) :
    ContinuousOn (uncurry fun s => markedMarginal k m (G s) (w s)) (Icc 0 T ×ˢ univ) ∧
    ContinuousOn (fun p : ℝ × (Fin k → Phase1) =>
      fderiv ℝ (markedMarginal k m (G p.1) (w p.1)) p.2) (Icc 0 T ×ˢ univ) := by
  haveI := isAddHaar_volume_markCarrier k
  set H : ℝ → (Fin k → Phase1) → ℝ := fun s => markedMarginal k m (G s) (w s) with hH
  have hweakH : ∀ {φ : (Fin k → Phase1) → ℝ}, Continuous φ → HasCompactSupport φ →
      ContinuousOn (fun s => ∫ Zk, φ Zk * H s Zk) (Icc 0 T) := by
    intro φ hφ hφs
    obtain ⟨c, hc⟩ := hφ.bounded_above_of_compact_support hφs
    exact continuousOn_integral_mul_markedMarginal (B := B) hYm hYc hGm hGi hdens hwm hwB hwc hT
      hφ (c := c) (fun Z => by simpa [Real.norm_eq_abs] using hc Z)
  have hlip : ∀ s ∈ Icc (0 : ℝ) T, ∀ z z', |H s z - H s z'| ≤ c₁ * ‖z - z'‖ := by
    intro s hs z z'
    have := Convex.norm_image_sub_le_of_norm_fderiv_le (f := H s) (s := univ) (C := c₁)
      (fun x _ => ((hH2 s hs).differentiable (by norm_num)) x) (fun x _ => h1 s hs x) convex_univ
      (mem_univ z') (mem_univ z)
    rw [Real.norm_eq_abs] at this
    exact this
  have hA : ContinuousOn (uncurry H) (Icc 0 T ×ˢ univ) :=
    continuousOn_uncurry_of_lipschitz_weak (volume : Measure (Fin k → Phase1)) hlip
      (fun ψ hψ hψs => hweakH hψ.continuous hψs)
  refine ⟨hA, ?_⟩
  rw [continuousOn_clm_apply]
  intro u
  have hlip2 : ∀ s ∈ Icc (0 : ℝ) T, ∀ z z',
      |fderiv ℝ (H s) z u - fderiv ℝ (H s) z' u| ≤ (c₂ * ‖u‖) * ‖z - z'‖ := by
    intro s hs z z'
    have hd : Differentiable ℝ (fderiv ℝ (H s)) :=
      ((hH2 s hs).fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)
    have := Convex.norm_image_sub_le_of_norm_fderiv_le (f := fderiv ℝ (H s)) (s := univ) (C := c₂)
      (fun x _ => hd x) (fun x _ => h2 s hs x) convex_univ (mem_univ z') (mem_univ z)
    calc |fderiv ℝ (H s) z u - fderiv ℝ (H s) z' u|
        = ‖(fderiv ℝ (H s) z - fderiv ℝ (H s) z') u‖ := by
          rw [← Real.norm_eq_abs]; simp
      _ ≤ ‖fderiv ℝ (H s) z - fderiv ℝ (H s) z'‖ * ‖u‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ (c₂ * ‖z - z'‖) * ‖u‖ := mul_le_mul_of_nonneg_right this (norm_nonneg _)
      _ = (c₂ * ‖u‖) * ‖z - z'‖ := by ring
  have hweak2 : ∀ ψ : (Fin k → Phase1) → ℝ, ContDiff ℝ (⊤ : ℕ∞) ψ → HasCompactSupport ψ →
      ContinuousOn (fun s => ∫ z, ψ z * fderiv ℝ (H s) z u) (Icc 0 T) := by
    intro ψ hψ hψs
    have hψ1 : ContDiff ℝ 1 ψ := hψ.of_le (by exact_mod_cast le_top)
    have hDψ : Continuous fun z => fderiv ℝ ψ z u :=
      ((hψ1.continuous_fderiv (by norm_num)).clm_apply continuous_const)
    have hDψs : HasCompactSupport fun z => fderiv ℝ ψ z u :=
      (hψs.fderiv ℝ).comp_left (g := fun L : (Fin k → Phase1) →L[ℝ] ℝ => L u) (by simp)
    have hcon := (hweakH hDψ hDψs).neg
    refine hcon.congr fun s hs => ?_
    have hHc : Continuous (H s) := (hH2 s hs).continuous
    have hHd : Continuous (fun z => fderiv ℝ (H s) z u) :=
      (((hH2 s hs).continuous_fderiv (by norm_num)).clm_apply continuous_const)
    have hI1 : Integrable (fun z => fderiv ℝ ψ z u * H s z) volume :=
      (hDψ.mul hHc).integrable_of_hasCompactSupport hDψs.mul_right
    have hI2 : Integrable (fun z => ψ z * fderiv ℝ (H s) z u) volume :=
      (hψ.continuous.mul hHd).integrable_of_hasCompactSupport hψs.mul_right
    have hI3 : Integrable (fun z => ψ z * H s z) volume :=
      (hψ.continuous.mul hHc).integrable_of_hasCompactSupport hψs.mul_right
    have := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := volume) (f := ψ) (g := H s)
      (v := u) hI1 hI2 hI3 (fun x _ => (hψ1.differentiable (by norm_num)) x)
      (fun x _ => ((hH2 s hs).differentiable (by norm_num)) x)
    simp only [this]
    simp [hH]
  exact continuousOn_uncurry_of_lipschitz_weak (g := fun s z => fderiv ℝ (H s) z u)
    (volume : Measure (Fin k → Phase1)) hlip2 hweak2

end Weak

end TerminalFieldCoulomb.Hierarchy
