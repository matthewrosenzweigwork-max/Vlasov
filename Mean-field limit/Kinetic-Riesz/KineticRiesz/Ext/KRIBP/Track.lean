module
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import KineticRiesz.Ext.KRIBP.Integrate
public import KineticRiesz.Ext.KRIBP.Compensate
set_option autoImplicit false
@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped Interval
namespace KineticRiesz.Pro.Fluct

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]

theorem duhamel_track {t : ℝ} (ht0 : 0 ≤ t) (U S : ℝ → E → ℝ) (g : E → ℝ)
    (x e : ℝ → E) (Y : ℝ → ℝ → E)
    (hx : ContinuousOn x (Icc 0 t)) (he : ContinuousOn e (Icc 0 t))
    (hY : ContinuousOn (Function.uncurry Y) ((Icc 0 t) ×ˢ (Icc 0 t)))
    (hdiag : ∀ a ∈ Icc 0 t, Y a a = x a)
    (hdY : ∀ a ∈ Icc 0 t, HasDerivWithinAt (fun b => Y a b) (e a) (Icc 0 t) a)
    (hSm : Measurable (Function.uncurry S))
    (hU : ∀ r, Differentiable ℝ (U r)) {C D : ℝ}
    (hC : ∀ r z, ‖fderiv ℝ (U r) z‖ ≤ C)
    (hS : ∀ r, ContDiff ℝ 1 (S r) ∧ ∀ z, |S r z| ≤ D ∧ ‖fderiv ℝ (S r) z‖ ≤ D)
    (htr : ∀ b a, a ∈ Icc 0 t →
      IntervalIntegrable (fun u => S u (Y u b)) volume a t ∧
      U a (Y a b) = g (Y t b) + ∫ u in a..t, S u (Y u b)) :
    IntervalIntegrable (fun a => fderiv ℝ (U a) (x a) (e a) - S a (x a)) volume 0 t ∧
    g (x t) - U 0 (x 0) = ∫ a in (0:ℝ)..t, fderiv ℝ (U a) (x a) (e a) - S a (x a) := by
  have h₀ : (0:ℝ) ∈ Icc 0 t := ⟨le_rfl,ht0⟩
  have ht : t ∈ Icc 0 t := ⟨ht0,le_rfl⟩
  have hSL (r : ℝ) (_ : r ∈ Icc 0 t) (y z : E) : ‖S r y - S r z‖ ≤ D * ‖y-z‖ :=
    (convex_univ : Convex ℝ (univ : Set E)).norm_image_sub_le_of_norm_fderiv_le
      (fun u _ => (hS r).1.differentiable one_ne_zero u) (fun u _ => ((hS r).2 u).2)
      (mem_univ z) (mem_univ y)
  have hi : IntervalIntegrable (fun u => S u (x u)) volume 0 t := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le ht0]
    have hm : AEMeasurable (fun a => (a,x a)) (volume.restrict (Icc 0 t)) :=
      (continuousOn_id.prodMk hx).aemeasurable measurableSet_Icc
    refine (integrableOn_const (C := D) (measure_Icc_lt_top.ne)).mono'
      (hSm.comp_aemeasurable hm).aestronglyMeasurable ?_
    exact Eventually.of_forall fun a => by simpa [Real.norm_eq_abs] using ((hS a).2 (x a)).1
  have hj (b : ℝ) (_ : b ∈ Icc 0 t) : IntervalIntegrable (fun u => S u (Y u b)) volume 0 t :=
    (htr b 0 h₀).1
  have hrep (a : ℝ) (ha : a ∈ Icc 0 t) (b : ℝ) (hb : b ∈ Icc 0 t) :
      U a (Y a b) = U b (x b) + ∫ u in a..b, S u (Y u b) := by
    have hb' := (htr b b hb).2
    rw [hdiag b hb] at hb'
    rw [(htr b a ha).2,hb',← intervalIntegral.integral_add_adjacent_intervals
      (subinterval_integrable (hj b hb) ha hb) (subinterval_integrable (hj b hb) hb ht)]
    ring
  have hder (a : ℝ) (ha : a ∈ Icc 0 t) :
      HasDerivWithinAt (fun b => U b (x b) + ∫ u in (0:ℝ)..b, S u (x u))
        (fderiv ℝ (U a) (x a) (e a)) (Icc 0 t) a :=
    compensated_derivative (Y := Y) (x := x) (e := e) (S := S) (G := U) ha hY hx
      hdiag (hdY a ha) (hU a) hSL hi hj (hrep a ha)
  obtain ⟨M,hM⟩ := isCompact_Icc.exists_bound_of_continuousOn he
  have hb (a : ℝ) (ha : a ∈ Icc 0 t) : ‖fderiv ℝ (U a) (x a) (e a)‖ ≤ C * M :=
    ((fderiv ℝ (U a) (x a)).le_opNorm (e a)).trans
      (mul_le_mul (hC a (x a)) (hM a ha) (norm_nonneg _) ((norm_nonneg _).trans (hC a (x a))))
  have heq := compensated_ftc ht0 (fun b => U b (x b))
    (fun a => fderiv ℝ (U a) (x a) (e a)) (fun a => S a (x a)) hi hder hb
  have hp := (htr t t ht).2
  rw [hdiag t ht,intervalIntegral.integral_same,add_zero] at hp
  rw [← hp]
  exact heq

#print axioms duhamel_track
end KineticRiesz.Pro.Fluct
