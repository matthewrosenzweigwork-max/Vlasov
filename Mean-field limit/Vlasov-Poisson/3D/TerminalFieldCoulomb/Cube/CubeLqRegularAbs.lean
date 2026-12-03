import Mathlib
import TerminalFieldCoulomb.Cube.CubeLqTimeCont
import TerminalFieldCoulomb.Cube.CubeLqFamily

/-!
# Regularity of the clamped marked marginals (A75 item 1; B1), abstract form
-/

set_option linter.unusedSectionVars false

namespace TerminalFieldCoulomb.Cube

open Set Function Filter Topology MeasureTheory ProbabilityTheory
open TerminalFieldCoulomb.Hierarchy TerminalFieldCoulomb.Existence

set_option maxHeartbeats 1600000 in
/-- **Abstract regularity of `cubeHc`**: from weighted weak continuity data and uniform `C²`
slice bounds on `[0,T]`, the clamped family satisfies `hHc`, `hHd`, `hH2`. -/
theorem cubeHc_regular_of {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] (k m : ℕ) {T B c₀ d : ℝ} (hT : 0 ≤ T)
    {Y : ℝ → Ω → PS (k + m)} (hYm : ∀ s, 0 ≤ s → Measurable (Y s))
    (hYc : ∀ ω, ContinuousOn (fun s => Y s ω) (Icc 0 T))
    {V : ℝ → PS (k + m) → ℝ} (hVm : Measurable (uncurry V))
    (hV0 : ∀ σ ∈ Icc 0 T, ∀ y, |V σ y| ≤ c₀)
    {G : ℝ → PS (k + m) → ℝ} (hGm : ∀ s ∈ Icc 0 T, Measurable (G s))
    (hGi : ∀ s ∈ Icc 0 T, Integrable (G s))
    (hdens : ∀ s ∈ Icc 0 T, ∀ h : PS (k + m) → ℝ, Measurable h → (∃ c, ∀ y, |h y| ≤ c) →
      ∫ ω, h (Y s ω) * Real.exp (-d * ∫ σ in (0 : ℝ)..s, V σ (Y σ ω)) ∂P =
        ∫ z, G s z * h z)
    {w : ℝ → Phase1 → ℝ} (hwg : HRS.IsC12On T univ w)
    (hwB : ∀ s ∈ Icc 0 T, ∀ z, |w s z| ≤ B) {c₁ c₂ : ℝ}
    (hH2 : ∀ s ∈ Icc (0 : ℝ) T, ContDiff ℝ 2 (markedMarginal k m (G s) (w s)))
    (h1 : ∀ s ∈ Icc (0 : ℝ) T, ∀ Zk, ‖fderiv ℝ (markedMarginal k m (G s) (w s)) Zk‖ ≤ c₁)
    (h2 : ∀ s ∈ Icc (0 : ℝ) T,
      ∀ Zk, ‖fderiv ℝ (fderiv ℝ (markedMarginal k m (G s) (w s))) Zk‖ ≤ c₂) :
    (∀ s, ContDiff ℝ 2 (cubeHc k m T G w s)) ∧
    Continuous (uncurry (cubeHc k m T G w)) ∧
    Continuous (fun q : ℝ × (Fin k → Phase1) => fderiv ℝ (cubeHc k m T G w q.1) q.2) := by
  have hclm : ∀ r, tclamp T r ∈ Icc 0 T := tclamp_mem hT
  have hclc : Continuous (tclamp T) := continuous_tclamp T
  set wc : ℝ → Phase1 → ℝ := fun r => w (tclamp T r) with hwcdef
  have hwcs : ∀ s ∈ Icc 0 T, wc s = w s := fun s hs => by simp only [hwcdef, tclamp_eq hs]
  have hwslice : ∀ s ∈ Icc 0 T, Continuous (w s) := fun s hs => isC12On_continuous_slice hwg hs
  have hwcm : ∀ r, Measurable (wc r) := fun r => (hwslice _ (hclm r)).measurable
  have hwB' : ∀ s ∈ Icc 0 T, ∀ z, |wc s z| ≤ B := fun s hs z => by
    rw [hwcs s hs]; exact hwB s hs z
  have hcm : Continuous fun p : ℝ × Phase1 => (tclamp T p.1, p.2) :=
    (hclc.comp continuous_fst).prodMk continuous_snd
  have hwcc : Continuous fun p : ℝ × Phase1 => wc p.1 p.2 :=
    hwg.cont.comp_continuous hcm fun p => ⟨hclm _, mem_univ _⟩
  set H : ℝ → (Fin k → Phase1) → ℝ := fun s => markedMarginal k m (G s) (w s) with hHdef
  have hweakH : ∀ {φ : (Fin k → Phase1) → ℝ}, Continuous φ → HasCompactSupport φ →
      ContinuousOn (fun s => ∫ Zk, φ Zk * H s Zk) (Icc 0 T) := by
    intro φ hφ hφs
    obtain ⟨c, hc⟩ := hφ.bounded_above_of_compact_support hφs
    have := continuousOn_integral_mul_markedMarginal_weighted (P := P) (k := k) (m := m)
      (B := B) (c₀ := c₀) (d := d) hYm hYc hVm hV0 hGm hGi hdens (w := wc) hwcm hwB'
      hwcc.continuousOn hT hφ (c := c) (fun Z => by simpa [Real.norm_eq_abs] using hc Z)
    refine this.congr fun s hs => ?_
    simp only [hHdef, hwcs s hs]
  obtain ⟨hA, hD⟩ := continuousOn_time_of_weak k (H := H) hweakH hH2 h1 h2
  have hcm2 : Continuous fun q : ℝ × (Fin k → Phase1) => (tclamp T q.1, q.2) :=
    (hclc.comp continuous_fst).prodMk continuous_snd
  have hmem : ∀ q : ℝ × (Fin k → Phase1), (tclamp T q.1, q.2) ∈ Icc 0 T ×ˢ (univ : Set _) :=
    fun q => ⟨hclm _, mem_univ _⟩
  refine ⟨fun s => hH2 _ (hclm s), ?_, ?_⟩
  · exact hA.comp_continuous hcm2 hmem
  · exact hD.comp_continuous hcm2 hmem

end TerminalFieldCoulomb.Cube
