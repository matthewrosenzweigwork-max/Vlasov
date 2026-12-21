module
public import Mathlib.Analysis.Calculus.ContDiff.WithLp
public import KineticRiesz.Ext.KRObs.Inverse
public import KineticRiesz.Ext.KRObs.Variation
set_option autoImplicit false
@[expose] public section
noncomputable section
open MeasureTheory Set Metric Filter Topology Module
open scoped ENNReal NNReal
namespace KRObs
open KineticRiesz KineticRiesz.LaneH
variable {d : ℕ}

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem contDiff_last {f : E → Pos d} {x : E} (hf : ContDiffAt ℝ 2 f x) :
    ContDiffAt ℝ 2 (fun y => lastCoord (f y)) x := by
  unfold lastCoord
  apply ContDiffAt.sum
  intro i _
  by_cases hi : i.val = d-1
  · simpa [hi] using (contDiffAt_piLp 2).mp hf i
  · simp only [hi,↓reduceIte]; exact contDiffAt_const

theorem contDiff_mix {f g : E → Pos d} {x : E} (I : Finset (Fin d))
    (hf : ContDiffAt ℝ 2 f x) (hg : ContDiffAt ℝ 2 g x) :
    ContDiffAt ℝ 2 (fun y => mix I (f y) (g y)) x := by
  rw [contDiffAt_piLp]
  intro i
  by_cases hi : i ∈ I
  · simpa [mix,hi] using (contDiffAt_piLp 2).mp hg i
  · simpa [mix,hi] using (contDiffAt_piLp 2).mp hf i

theorem contDiff_tau {z : Duo d} (hv : lastCoord z.1.2 - lastCoord z.2.2 ≠ 0) :
    ContDiffAt ℝ 2 tau z :=
  ((contDiff_last (contDiffAt_fst.fst)).sub (contDiff_last (contDiffAt_snd.fst))).div
    ((contDiff_last contDiffAt_fst.snd).sub (contDiff_last contDiffAt_snd.snd)) hv

theorem contDiff_recover (V : Bool) (I : Finset (Fin d)) {z : Duo d}
    (hv : lastCoord z.1.2 - lastCoord z.2.2 ≠ 0) (ht : tau z ≠ 0) :
    ContDiffAt ℝ 2 (recover V I) z := by
  have hs := contDiff_tau hv
  unfold recover
  cases V
  · simp only [ Bool.false_eq_true,↓reduceIte]
    refine (contDiff_mix I (by fun_prop) (by fun_prop)).prodMk ?_
    unfold half diff; fun_prop
  simp only [↓reduceIte]
  have hw : ContDiffAt ℝ 2 (fun y : Duo d => (tau y)⁻¹ • diff y.1.1 y.2.1) z :=
    (hs.inv ht).smul (by unfold diff; fun_prop)
  have hp := contDiff_mix I (contDiffAt_fst.snd.sub hw) (contDiffAt_snd.snd.add hw)
  exact ((show ContDiffAt ℝ 2 (fun y : Duo d => half y.1.1 y.2.1) z by
      unfold half; fun_prop).sub (hs.smul hp)).prodMk (hp.prodMk (hw.prodMk hs))

abbrev Faces (d : ℕ) := Pos d × Pos d × ℝ

def delta (V : Bool) (I : Finset (Fin d)) (z : Faces d × Duo d) : Active d :=
  recover V I (broken 1 (0,z.1) + z.2) - (0,z.1)

def axial (p : Faces d) : Prop := lastCoord p.2.1 ≠ 0 ∧ p.2.2 ≠ 0

theorem separation {p : Active d} (hp : axial p.2) :
    lastCoord (broken 1 p).1.2 - lastCoord (broken 1 p).2.2 ≠ 0 ∧ tau (broken 1 p) ≠ 0 := by
  refine ⟨?_,by rw [tau_broken p hp.1]; exact hp.2⟩
  intro h
  have ht := tau_broken p hp.1
  rw [tau,h,div_zero] at ht
  exact hp.2 ht.symm

theorem delta_reg (V : Bool) (I : Finset (Fin d)) {p : Faces d} (hp : axial p) :
    ContDiffAt ℝ 2 (delta V I) (p,0) := by
  have h := separation (p := (0,p)) hp
  apply ContDiffAt.sub _ (by fun_prop)
  let g := fun z : Faces d × Duo d => broken 1 (0,z.1) + z.2
  have hc : ContDiffAt ℝ 2 g (p,0) := by unfold g broken; fun_prop
  have hr : ContDiffAt ℝ 2 (recover V I) (g (p,0)) := by
    simpa [g] using contDiff_recover V I h.1 h.2
  exact hr.comp _ hc

theorem delta_zero (V : Bool) (I : Finset (Fin d)) {p : Faces d} (hp : axial p) :
    delta V I (p,0) = 0 := by
  simp only [delta, add_zero, recover_broken V I (0,p) hp.1 hp.2, sub_self]

end KRObs
