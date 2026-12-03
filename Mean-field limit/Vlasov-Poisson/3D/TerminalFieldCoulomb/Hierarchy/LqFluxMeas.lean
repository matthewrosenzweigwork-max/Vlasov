import Mathlib
import TerminalFieldCoulomb.Hierarchy.FluxForm
import TerminalFieldCoulomb.Hierarchy.MarkedEqExists
import TerminalFieldCoulomb.Hierarchy.MarkedS3
import TerminalFieldCoulomb.Hierarchy.MarkedCast

/-!
# Joint measurability of the fluxes and sources (node `hier_smooth_regularity`; A42 (c))
-/

set_option linter.unusedSectionVars false

namespace TerminalFieldCoulomb.Hierarchy

open Set Function Filter Topology MeasureTheory
open TerminalFieldCoulomb.Potential TerminalFieldCoulomb.Existence TerminalFieldCoulomb.Glassey

section Param

variable {α β E : Type*} [MeasurableSpace α] [MeasurableSpace β] [NormedAddCommGroup E]
  [NormedSpace ℝ E] [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]
  {ν : Measure β} [SFinite ν]

theorem measurable_param_integral {f : α × β → E} (hf : Measurable f) :
    Measurable fun x => ∫ y, f (x, y) ∂ν :=
  hf.stronglyMeasurable.integral_prod_right'.measurable

end Param

variable {k m : ℕ} {ψ : Space → ℝ} {ξ : ℝ → ℝ} {ζ a : ℝ} {b : ℝ → ℝ} {E : ℝ → Space → Space}

variable {Gc : ℝ → PS (k + m) → ℝ} {wc : ℝ → Phase1 → ℝ}

theorem measurable_markedMarginal_joint
    (hG : Measurable fun p : ℝ × PS (k + m) => Gc p.1 p.2)
    (hw : Measurable fun p : ℝ × Phase1 => wc p.1 p.2) :
    Measurable fun p : ℝ × (Fin k → Phase1) => markedMarginal k m (Gc p.1) (wc p.1) p.2 := by
  have := sigmaFinite_volume_pi m
  unfold markedMarginal
  refine measurable_param_integral (ν := (volume : Measure (Fin m → Phase1)))
    (f := fun q : (ℝ × (Fin k → Phase1)) × (Fin m → Phase1) =>
      Gc q.1.1 ((markSplit k m).symm (q.1.2, q.2)) * ∏ j, wc q.1.1 (q.2 j)) ?_
  refine Measurable.mul ?_ ?_
  · exact hG.comp (measurable_fst.comp measurable_fst |>.prodMk
      ((markSplit k m).symm.measurable.comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd)))
  · exact Finset.measurable_prod _ fun j _ =>
      hw.comp ((measurable_fst.comp measurable_fst).prodMk ((measurable_pi_apply j).comp measurable_snd))


theorem measurable_fin_cons_pair {γ : Type*} [MeasurableSpace γ] {n : ℕ} :
    Measurable fun q : γ × (Fin n → γ) => (Fin.cons q.1 q.2 : Fin (n + 1) → γ) := by
  refine Measurable.of_eval fun j => ?_
  refine Fin.cases ?_ (fun i => ?_) j
  · simpa using measurable_fst
  · simp only [Fin.cons_succ]; exact (measurable_pi_apply i).comp measurable_snd

section Succ

variable {Gc1 : ℝ → PS (k + (m + 1)) → ℝ}

theorem measurable_markedMarginal1_joint
    (hG : Measurable fun p : ℝ × PS (k + (m + 1)) => Gc1 p.1 p.2)
    (hw : Measurable fun p : ℝ × Phase1 => wc p.1 p.2) :
    Measurable fun p : (ℝ × (Fin k → Phase1)) × Phase1 =>
      markedMarginal1 k m (Gc1 p.1.1) (wc p.1.1) p.1.2 p.2 := by
  have := sigmaFinite_volume_pi m
  unfold markedMarginal1
  refine measurable_param_integral (ν := (volume : Measure (Fin m → Phase1)))
    (f := fun q : ((ℝ × (Fin k → Phase1)) × Phase1) × (Fin m → Phase1) =>
      Gc1 q.1.1.1 ((markSplit k (m + 1)).symm (q.1.1.2, Fin.cons q.1.2 q.2)) *
        ∏ j, wc q.1.1.1 (q.2 j)) ?_
  refine Measurable.mul ?_ ?_
  · refine hG.comp ((measurable_fst.comp (measurable_fst.comp measurable_fst)).prodMk
      ((markSplit k (m + 1)).symm.measurable.comp
        ((measurable_snd.comp (measurable_fst.comp measurable_fst)).prodMk ?_)))
    exact measurable_fin_cons_pair.comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd)
  · exact Finset.measurable_prod _ fun j _ =>
      hw.comp ((measurable_fst.comp (measurable_fst.comp measurable_fst)).prodMk
        ((measurable_pi_apply j).comp measurable_snd))


variable (ψ ζ a) in
theorem measurable_fluxJ_joint (hψ : IsRadialMollifier ψ) (hζ : 0 < ζ) (ha : 0 < a)
    (hG : Measurable fun p : ℝ × PS (k + (m + 1)) => Gc1 p.1 p.2)
    (hw : Measurable fun p : ℝ × Phase1 => wc p.1 p.2) (i : Fin k) :
    Measurable fun p : ℝ × (Fin k → Phase1) => fluxJ ψ ζ a k (m + 1) (Gc1 p.1) (wc p.1) p.2 i := by
  simp only [fluxJ]
  have h : Measurable fun p : ℝ × (Fin k → Phase1) => ∫ z : Phase1,
      markedMarginal1 k m (Gc1 p.1) (wc p.1) p.2 z •
        (wc p.1 z • kLoc ψ ζ a ((p.2 i).1 - z.1)) := by
    refine measurable_param_integral (ν := (volume : Measure Phase1))
      (f := fun q : (ℝ × (Fin k → Phase1)) × Phase1 =>
        markedMarginal1 k m (Gc1 q.1.1) (wc q.1.1) q.1.2 q.2 •
          (wc q.1.1 q.2 • kLoc ψ ζ a ((q.1.2 i).1 - q.2.1))) ?_
    have hk := (continuous_kLoc hψ hζ ha).measurable
    refine (measurable_markedMarginal1_joint hG hw).smul ?_
    refine (hw.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)).smul ?_
    exact hk.comp (((measurable_fst.comp ((measurable_pi_apply i).comp
      (measurable_snd.comp measurable_fst)))).sub (measurable_fst.comp measurable_snd))
  exact Measurable.const_smul (M := ℝ) h _


variable (ψ ζ a) in
theorem measurable_srcS1_joint (hψ : IsRadialMollifier ψ) (hζ : 0 < ζ) (ha : 0 < a)
    (hG : Measurable fun p : ℝ × PS (k + (m + 1)) => Gc1 p.1 p.2)
    (hw : Measurable fun p : ℝ × Phase1 => wc p.1 p.2)
    (hDw : Continuous fun p : ℝ × Phase1 => fderiv ℝ (wc p.1) p.2) :
    Measurable fun p : ℝ × (Fin k → Phase1) => srcS1 ψ ζ a k (m + 1) (Gc1 p.1) (wc p.1) p.2 := by
  simp only [srcS1]
  have h : Measurable fun p : ℝ × (Fin k → Phase1) => ∫ z : Phase1,
      markedMarginal1 k m (Gc1 p.1) (wc p.1) p.2 z *
        ∑ i, fderiv ℝ (wc p.1) z ((0 : Space), kLoc ψ ζ a (z.1 - (p.2 i).1)) := by
    refine measurable_param_integral (ν := (volume : Measure Phase1))
      (f := fun q : (ℝ × (Fin k → Phase1)) × Phase1 =>
        markedMarginal1 k m (Gc1 q.1.1) (wc q.1.1) q.1.2 q.2 *
          ∑ i, fderiv ℝ (wc q.1.1) q.2 ((0 : Space), kLoc ψ ζ a (q.2.1 - (q.1.2 i).1))) ?_
    refine (measurable_markedMarginal1_joint hG hw).mul ?_
    refine Finset.measurable_sum _ fun i _ => ?_
    have hk := (continuous_kLoc hψ hζ ha)
    have hc : Continuous fun q : (ℝ × (Fin k → Phase1)) × Phase1 =>
        fderiv ℝ (wc q.1.1) q.2 := hDw.comp
      ((continuous_fst.comp continuous_fst).prodMk continuous_snd)
    exact (hc.clm_apply (continuous_const.prodMk (hk.comp
      ((continuous_fst.comp continuous_snd).sub (continuous_fst.comp
        ((continuous_apply i).comp (continuous_snd.comp continuous_fst))))))).measurable
  exact Measurable.const_mul h _

theorem measurable_markedMarginal2_joint {Gc2 : ℝ → PS (k + (m + 2)) → ℝ}
    (hG : Measurable fun p : ℝ × PS (k + (m + 2)) => Gc2 p.1 p.2)
    (hw : Measurable fun p : ℝ × Phase1 => wc p.1 p.2) :
    Measurable fun p : ((ℝ × (Fin k → Phase1)) × Phase1) × Phase1 =>
      markedMarginal2 k m (Gc2 p.1.1.1) (wc p.1.1.1) p.1.1.2 p.1.2 p.2 := by
  have := sigmaFinite_volume_pi m
  unfold markedMarginal2
  refine measurable_param_integral (ν := (volume : Measure (Fin m → Phase1)))
    (f := fun q : (((ℝ × (Fin k → Phase1)) × Phase1) × Phase1) × (Fin m → Phase1) =>
      Gc2 q.1.1.1.1 ((markSplit k (m + 2)).symm (q.1.1.1.2, Fin.cons q.1.1.2 (Fin.cons q.1.2 q.2))) *
        ∏ j, wc q.1.1.1.1 (q.2 j)) ?_
  refine Measurable.mul ?_ ?_
  · refine hG.comp ((measurable_fst.comp (measurable_fst.comp (measurable_fst.comp measurable_fst))).prodMk
      ((markSplit k (m + 2)).symm.measurable.comp
        ((measurable_snd.comp (measurable_fst.comp (measurable_fst.comp measurable_fst))).prodMk ?_)))
    exact measurable_fin_cons_pair.comp ((measurable_snd.comp (measurable_fst.comp measurable_fst)).prodMk
      (measurable_fin_cons_pair.comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd)))
  · exact Finset.measurable_prod _ fun j _ =>
      hw.comp ((measurable_fst.comp (measurable_fst.comp (measurable_fst.comp measurable_fst))).prodMk
        ((measurable_pi_apply j).comp measurable_snd))


variable (ψ ζ a) in
theorem measurable_srcS2_joint (hψ : IsRadialMollifier ψ) (hζ : 0 < ζ) (ha : 0 < a)
    {Gc2 : ℝ → PS (k + (m + 2)) → ℝ}
    (hG : Measurable fun p : ℝ × PS (k + (m + 2)) => Gc2 p.1 p.2)
    (hw : Measurable fun p : ℝ × Phase1 => wc p.1 p.2)
    (hDw : Continuous fun p : ℝ × Phase1 => fderiv ℝ (wc p.1) p.2) :
    Measurable fun p : ℝ × (Fin k → Phase1) => srcS2 ψ ζ a k (m + 2) (Gc2 p.1) (wc p.1) p.2 := by
  simp only [srcS2]
  have h : Measurable fun p : ℝ × (Fin k → Phase1) => ∫ z : Phase1, ∫ z' : Phase1,
      markedMarginal2 k m (Gc2 p.1) (wc p.1) p.2 z z' *
        (fderiv ℝ (wc p.1) z ((0 : Space), kLoc ψ ζ a (z.1 - z'.1)) * wc p.1 z') := by
    refine measurable_param_integral (ν := (volume : Measure Phase1))
      (f := fun q : (ℝ × (Fin k → Phase1)) × Phase1 => ∫ z' : Phase1,
        markedMarginal2 k m (Gc2 q.1.1) (wc q.1.1) q.1.2 q.2 z' *
          (fderiv ℝ (wc q.1.1) q.2 ((0 : Space), kLoc ψ ζ a (q.2.1 - z'.1)) * wc q.1.1 z')) ?_
    refine measurable_param_integral (ν := (volume : Measure Phase1))
      (f := fun q : ((ℝ × (Fin k → Phase1)) × Phase1) × Phase1 =>
        markedMarginal2 k m (Gc2 q.1.1.1) (wc q.1.1.1) q.1.1.2 q.1.2 q.2 *
          (fderiv ℝ (wc q.1.1.1) q.1.2 ((0 : Space), kLoc ψ ζ a (q.1.2.1 - q.2.1)) *
            wc q.1.1.1 q.2)) ?_
    refine (measurable_markedMarginal2_joint hG hw).mul ?_
    have hk := (continuous_kLoc hψ hζ ha)
    have hc : Continuous fun q : ((ℝ × (Fin k → Phase1)) × Phase1) × Phase1 =>
        fderiv ℝ (wc q.1.1.1) q.1.2 := hDw.comp
      ((continuous_fst.comp (continuous_fst.comp continuous_fst)).prodMk
        (continuous_snd.comp continuous_fst))
    refine Measurable.mul ?_ ?_
    · exact (hc.clm_apply (continuous_const.prodMk (hk.comp
        ((continuous_fst.comp (continuous_snd.comp continuous_fst)).sub
          (continuous_fst.comp continuous_snd))))).measurable
    · exact hw.comp ((measurable_fst.comp (measurable_fst.comp measurable_fst)).prodMk measurable_snd)
  exact Measurable.const_mul h _

end Succ

section Clip

variable {sc : ℝ → ℝ}

theorem continuous_clipTerm_joint (hξ : IsClipProfile ξ) (hψ : IsRadialMollifier ψ) (ha : 0 < a)
    (hb : Continuous b) (hbpos : ∀ s, 0 < b s) (hE : Continuous (uncurry E)) (hsc : Continuous sc)
    {N : ℕ} (i : Fin N) :
    Continuous fun p : ℝ × PS N => clipTerm ψ ξ a b E N (sc p.1) p.2.1 i := by
  have hAc : Continuous fun p : ℝ × PS N => empSmoothField ψ a N p.2.1 (p.2.1 i) :=
    (continuous_apply i).comp ((contDiff_empSmoothField hψ ha (n := 0) N).continuous.comp
      (continuous_fst.comp continuous_snd))
  have hEc : Continuous fun p : ℝ × PS N => E (sc p.1) (p.2.1 i) :=
    hE.comp ((hsc.comp continuous_fst).prodMk ((continuous_apply i).comp
      (continuous_fst.comp continuous_snd)))
  exact continuous_clip hξ hb hbpos (t := fun p : ℝ × PS N => sc p.1) (hsc.comp continuous_fst)
    (hAc.sub hEc)

theorem measurable_clipTerm_joint (hξ : IsClipProfile ξ) (hψ : IsRadialMollifier ψ) (ha : 0 < a)
    (hb : Continuous b) (hbpos : ∀ s, 0 < b s) (hE : Continuous (uncurry E)) (hsc : Continuous sc)
    {N : ℕ} (i : Fin N) :
    Measurable fun p : ℝ × PS N => clipTerm ψ ξ a b E N (sc p.1) p.2.1 i :=
  (continuous_clipTerm_joint hξ hψ ha hb hbpos hE hsc i).measurable

theorem measurable_fluxC_joint (hξ : IsClipProfile ξ) (hψ : IsRadialMollifier ψ) (ha : 0 < a)
    (hb : Continuous b) (hbpos : ∀ s, 0 < b s) (hE : Continuous (uncurry E)) (hsc : Continuous sc)
    (hG : Measurable fun p : ℝ × PS (k + m) => Gc p.1 p.2)
    (hw : Measurable fun p : ℝ × Phase1 => wc p.1 p.2) (i : Fin k) :
    Measurable fun p : ℝ × (Fin k → Phase1) =>
      fluxC ψ ξ a b E (sc p.1) (Gc p.1) (wc p.1) p.2 i := by
  have := sigmaFinite_volume_pi m
  have hcl := measurable_clipTerm_joint (E := E) hξ hψ ha hb hbpos hE hsc (N := k + m)
    (Fin.castAdd m i)
  have hy : Measurable fun q : (ℝ × (Fin k → Phase1)) × (Fin m → Phase1) =>
      ((markSplit k m).symm (q.1.2, q.2)) :=
    (markSplit k m).symm.measurable.comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd)
  have hr : Measurable fun q : (ℝ × (Fin k → Phase1)) × (Fin m → Phase1) => q.1.1 :=
    measurable_fst.comp measurable_fst
  have h1 : Measurable fun q : (ℝ × (Fin k → Phase1)) × (Fin m → Phase1) =>
      Gc q.1.1 ((markSplit k m).symm (q.1.2, q.2)) :=
    hG.comp (hr.prodMk hy)
  have h2 : Measurable fun q : (ℝ × (Fin k → Phase1)) × (Fin m → Phase1) =>
      ∏ j, wc q.1.1 (omProj k m j ((markSplit k m).symm (q.1.2, q.2))) :=
    Finset.measurable_prod _ fun j _ => hw.comp (hr.prodMk
      ((omProj k m j).continuous.measurable.comp hy))
  have h3 := Measurable.comp hcl (hr.prodMk hy)
  have h4 := Measurable.smul (h1.mul h2) h3
  have h5 := measurable_param_integral (ν := (volume : Measure (Fin m → Phase1))) h4
  exact h5


theorem measurable_omSource_joint (hξ : IsClipProfile ξ) (hψ : IsRadialMollifier ψ) (ha : 0 < a)
    (hb : Continuous b) (hbpos : ∀ s, 0 < b s) (hE : Continuous (uncurry E)) (hsc : Continuous sc)
    (hG : Measurable fun p : ℝ × PS (k + m) => Gc p.1 p.2)
    (hw : Measurable fun p : ℝ × Phase1 => wc p.1 p.2)
    (hDw : Continuous fun p : ℝ × Phase1 => fderiv ℝ (wc p.1) p.2) :
    Measurable fun p : ℝ × (Fin k → Phase1) =>
      omSource (Gc p.1) (wc p.1)
        (fun j y => clipTerm ψ ξ a b E (k + m) (sc p.1) y.1 (Fin.natAdd k j)) p.2 := by
  have := sigmaFinite_volume_pi m
  have hy : Measurable fun q : (ℝ × (Fin k → Phase1)) × (Fin m → Phase1) =>
      ((markSplit k m).symm (q.1.2, q.2)) :=
    (markSplit k m).symm.measurable.comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd)
  have hr : Measurable fun q : (ℝ × (Fin k → Phase1)) × (Fin m → Phase1) => q.1.1 :=
    measurable_fst.comp measurable_fst
  have h1 := Measurable.comp (hG : Measurable fun p : ℝ × PS (k + m) => Gc p.1 p.2) (hr.prodMk hy)
  have hom : ∀ j : Fin m, Measurable fun q : (ℝ × (Fin k → Phase1)) × (Fin m → Phase1) =>
      omProj k m j ((markSplit k m).symm (q.1.2, q.2)) := fun j =>
    (omProj k m j).continuous.measurable.comp hy
  have hS : Measurable fun q : (ℝ × (Fin k → Phase1)) × (Fin m → Phase1) =>
      ∑ j, fderiv ℝ (wc q.1.1) (omProj k m j ((markSplit k m).symm (q.1.2, q.2)))
        ((0 : Space), clipTerm ψ ξ a b E (k + m) (sc q.1.1) ((markSplit k m).symm (q.1.2, q.2)).1
          (Fin.natAdd k j)) *
        ∏ l ∈ Finset.univ.erase j, wc q.1.1 (omProj k m l ((markSplit k m).symm (q.1.2, q.2))) := by
    refine Finset.measurable_sum _ fun j _ => Measurable.mul ?_ ?_
    · have hcj := continuous_clipTerm_joint (E := E) hξ hψ ha hb hbpos hE hsc (N := k + m)
        (Fin.natAdd k j)
      have hc2 : Continuous fun p : ℝ × PS (k + m) =>
          fderiv ℝ (wc p.1) (omProj k m j p.2) :=
        hDw.comp (continuous_fst.prodMk ((omProj k m j).continuous.comp continuous_snd))
      have hc4 : Continuous fun p : ℝ × PS (k + m) =>
          fderiv ℝ (wc p.1) (omProj k m j p.2)
            ((0 : Space), clipTerm ψ ξ a b E (k + m) (sc p.1) p.2.1 (Fin.natAdd k j)) :=
        hc2.clm_apply (continuous_const.prodMk hcj)
      exact Measurable.comp hc4.measurable (hr.prodMk hy)
    · exact Finset.measurable_prod _ fun l _ => Measurable.comp hw (hr.prodMk (hom l))
  have h5 := measurable_param_integral (ν := (volume : Measure (Fin m → Phase1)))
    (Measurable.mul h1 hS)
  exact h5

end Clip

end TerminalFieldCoulomb.Hierarchy
