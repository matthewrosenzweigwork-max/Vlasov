import Mathlib
import TerminalFieldCoulomb.Cube.CubeS3Merge
import TerminalFieldCoulomb.Hierarchy.LqFluxMeas

/-!
# Joint measurability of the cube sources `cubeCompSrc`, `cubeDiffSrcSym`, `cubeS3` (A75 item 2)
-/

set_option linter.unusedSectionVars false

namespace TerminalFieldCoulomb.Cube

open Set Function Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal
open TerminalFieldCoulomb.Hierarchy TerminalFieldCoulomb.Existence TerminalFieldCoulomb.Glassey
  TerminalFieldCoulomb.Potential

variable {k m : ℕ} {ψ : Space → ℝ} {ξ : ℝ → ℝ} {a : ℝ} {b : ℝ → ℝ} {E : ℝ → Space → Space}
  {Gc : ℝ → PS (k + m) → ℝ} {wc : ℝ → Phase1 → ℝ} {sc : ℝ → ℝ}

set_option maxHeartbeats 1600000 in
/-- Joint measurability of the compensator source `cubeCompSrc`. -/
theorem measurable_cubeCompSrc_joint (hξ : IsClipProfile ξ) (hψ : IsRadialMollifier ψ)
    (ha : 0 < a) (hb : Continuous b) (hbpos : ∀ s, 0 < b s) (hE : Continuous (uncurry E))
    (hsc : Continuous sc) (hG : Measurable fun p : ℝ × PS (k + m) => Gc p.1 p.2)
    (hw : Measurable fun p : ℝ × Phase1 => wc p.1 p.2) {g : ℝ → Phase1 → ℝ}
    (hDg : Continuous fun p : ℝ × Phase1 => fderiv ℝ (g (sc p.1)) p.2) (d : ℝ) :
    Measurable fun p : ℝ × (Fin k → Phase1) =>
      cubeCompSrc ψ ξ a b E d g (sc p.1) (Gc p.1) (wc p.1) p.2 := by
  have := sigmaFinite_volume_pi m
  have hy : Measurable fun q : (ℝ × (Fin k → Phase1)) × (Fin m → Phase1) =>
      ((markSplit k m).symm (q.1.2, q.2)) :=
    (markSplit k m).symm.measurable.comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd)
  have hr : Measurable fun q : (ℝ × (Fin k → Phase1)) × (Fin m → Phase1) => q.1.1 :=
    measurable_fst.comp measurable_fst
  have h1 := Measurable.comp hG (hr.prodMk hy)
  have h2 : Measurable fun q : (ℝ × (Fin k → Phase1)) × (Fin m → Phase1) =>
      ∏ j, wc q.1.1 (omProj k m j ((markSplit k m).symm (q.1.2, q.2))) :=
    Finset.measurable_prod _ fun j _ => hw.comp (hr.prodMk
      ((omProj k m j).continuous.measurable.comp hy))
  have h3 : Measurable fun q : (ℝ × (Fin k → Phase1)) × (Fin m → Phase1) =>
      ∑ i : Fin k, fderiv ℝ (g (sc q.1.1)) (retProj k m ((markSplit k m).symm (q.1.2, q.2)) i)
        ((0 : Space), clipTerm ψ ξ a b E (k + m) (sc q.1.1)
          ((markSplit k m).symm (q.1.2, q.2)).1 (Fin.castAdd m i)) := by
    refine Finset.measurable_sum _ fun i _ => ?_
    have hcj := continuous_clipTerm_joint (E := E) hξ hψ ha hb hbpos hE hsc (N := k + m)
      (Fin.castAdd m i)
    have hc2 : Continuous fun p : ℝ × PS (k + m) =>
        fderiv ℝ (g (sc p.1)) (retProj k m p.2 i) :=
      hDg.comp (continuous_fst.prodMk ((continuous_apply i).comp
        ((retProj k m).continuous.comp continuous_snd)))
    have hc4 : Continuous fun p : ℝ × PS (k + m) =>
        fderiv ℝ (g (sc p.1)) (retProj k m p.2 i)
          ((0 : Space), clipTerm ψ ξ a b E (k + m) (sc p.1) p.2.1 (Fin.castAdd m i)) :=
      hc2.clm_apply (continuous_const.prodMk hcj)
    exact Measurable.comp hc4.measurable (hr.prodMk hy)
  have h5 := measurable_param_integral (ν := (volume : Measure (Fin m → Phase1)))
    (f := fun q : (ℝ × (Fin k → Phase1)) × (Fin m → Phase1) =>
      Gc q.1.1 ((markSplit k m).symm (q.1.2, q.2)) *
        ((-d * ∏ j, wc q.1.1 (omProj k m j ((markSplit k m).symm (q.1.2, q.2)))) *
        ∑ i : Fin k, fderiv ℝ (g (sc q.1.1)) (retProj k m ((markSplit k m).symm (q.1.2, q.2)) i)
          ((0 : Space), clipTerm ψ ξ a b E (k + m) (sc q.1.1)
            ((markSplit k m).symm (q.1.2, q.2)).1 (Fin.castAdd m i))))
    (Measurable.mul h1 ((measurable_const.mul h2).mul h3))
  unfold cubeCompSrc omInt
  exact h5

set_option maxHeartbeats 1600000 in
/-- Joint measurability of the symmetrized diffusion source. -/
theorem measurable_cubeDiffSrcSym_joint {Sc : ℝ → Phase1 → ℝ}
    (hG : Measurable fun p : ℝ × PS (k + m) => Gc p.1 p.2)
    (hw : Measurable fun p : ℝ × Phase1 => wc p.1 p.2)
    (hS : Measurable fun p : ℝ × Phase1 => Sc p.1 p.2) :
    Measurable fun p : ℝ × (Fin k → Phase1) =>
      cubeDiffSrcSym k m (Gc p.1) (wc p.1) (Sc p.1) p.2 := by
  cases m with
  | zero => simp only [cubeDiffSrcSym]; exact (measurable_const : Measurable fun _ : ℝ × (Fin k → Phase1) => (0 : ℝ))
  | succ m =>
    simp only [cubeDiffSrcSym]
    refine Measurable.const_mul ?_ _
    refine measurable_param_integral (ν := (volume : Measure Phase1))
      (f := fun q : (ℝ × (Fin k → Phase1)) × Phase1 =>
        markedMarginal1 k m (Gc q.1.1) (wc q.1.1) q.1.2 q.2 * Sc q.1.1 q.2) ?_
    exact (measurable_markedMarginal1_joint hG hw).mul
      (hS.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd))

/-- Joint measurability of the merged source `cubeS3`. -/
theorem measurable_cubeS3_joint (hξ : IsClipProfile ξ) (hψ : IsRadialMollifier ψ)
    (ha : 0 < a) (hb : Continuous b) (hbpos : ∀ s, 0 < b s) (hE : Continuous (uncurry E))
    (hsc : Continuous sc) (hG : Measurable fun p : ℝ × PS (k + m) => Gc p.1 p.2)
    (hw : Measurable fun p : ℝ × Phase1 => wc p.1 p.2) {g : ℝ → Phase1 → ℝ}
    (hDg : Continuous fun p : ℝ × Phase1 => fderiv ℝ (g (sc p.1)) p.2) (d : ℝ)
    {Sc : ℝ → Phase1 → ℝ} (hS : Measurable fun p : ℝ × Phase1 => Sc p.1 p.2) :
    Measurable fun p : ℝ × (Fin k → Phase1) =>
      cubeS3 ψ ξ a b E d g (sc p.1) k m (Gc p.1) (wc p.1) (Sc p.1) p.2 :=
  (measurable_cubeCompSrc_joint hξ hψ ha hb hbpos hE hsc hG hw hDg d).add
    (measurable_cubeDiffSrcSym_joint hG hw hS)

end TerminalFieldCoulomb.Cube
