module
public import KineticRiesz.Pro.MainCThreeSum

/-! Recover the removed first mean by integrating in a fresh copy of
the first label, leaving the innermost sum intact. -/
set_option autoImplicit false
@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal
namespace KineticRiesz.Pro.MainC
open KineticRiesz.Impl.LaneB.LemStats
variable {d N : ℕ} {μ : Measure (Phase d)} [IsProbabilityMeasure μ]
  {p : ℝ} {G : Phase d → Phase d → Phase d → ℝ}


theorem middle_projection (hp : 1 ≤ p) (J : Finset (Fin N))
    (hh : Measurable (fun q : Phase d × Phase d × Phase d => G q.1 q.2.1 q.2.2))
    (hI : Integrable (fun q : Phase d × Phase d × Phase d => G q.1 q.2.1 q.2.2) (μ.prod (μ.prod μ)))
    (hc : CanonicalThree μ (remainder μ G))
    (i k : Fin N) (hik : i ≠ k) (hi : i ∉ J) (hk : k ∉ J) :
    eLpNorm (fun Z => ∑ j ∈ J, remainder μ G (Z i) (Z j) (Z k)) (ENNReal.ofReal p)
      (Measure.pi fun _ : Fin N => μ) ≤
      2 * eLpNorm (fun q : Phase d × Phase d × Config d N => ∑ j ∈ J, G q.1 (q.2.2 j) q.2.1)
      (ENNReal.ofReal p) (μ.prod (μ.prod (Measure.pi fun _ : Fin N => μ))) := by
  let P := Measure.pi fun _ : Fin N => μ
  let ν := μ.prod (μ.prod P)
  let S := fun q : Phase d × Phase d × Config d N => ∑ j ∈ J, G q.1 (q.2.2 j) q.2.1
  have hs : Measurable S := Finset.measurable_fun_sum J fun j _ =>
    hh.comp (show Measurable fun q : Phase d × Phase d × Config d N => (q.1,q.2.2 j,q.2.1) by fun_prop)
  let H := fun Z : Config d N => ∑ j ∈ J, remainder μ G (Z i) (Z j) (Z k)
  have hm : AEStronglyMeasurable H P := Finset.aestronglyMeasurable_fun_sum J fun j hj =>
    hc.1.aestronglyMeasurable.comp_measurePreserving (measurePreserving_triple μ
      (show i ≠ j by rintro rfl; contradiction) hik (show j ≠ k by rintro rfl; contradiction))
  let f := fun q : Phase d × Phase d × Config d N =>
    Function.update (Function.update q.2.2 k q.2.1) i q.1
  have mp : MeasurePreserving f ν P := by
    have mup (l : Fin N) : MeasurePreserving (fun q : Phase d × Config d N =>
        Function.update q.2 l q.1) (μ.prod P) P :=
      (measurePreserving_update (fun _ : Fin N => μ) l).comp Measure.measurePreserving_swap
    exact (mup i).comp ((MeasurePreserving.id μ).prod (mup k))
  rw [← eLpNorm_comp_measurePreserving hm mp]
  refine le_trans (le_of_eq (eLpNorm_congr_ae ?_)) (eLpNorm_sub_average (ν := μ.prod P) hp hs)
  have hsec := (G_sections μ G hI).1
  have hh' : ∀ᵐ q ∂ν, ∀ j ∈ J, Integrable (fun x => G x (q.2.2 j) q.2.1) μ :=
    (eventually_all_finset J).mpr fun j hj => by
      have m : MeasurePreserving (fun w : Phase d × Config d N => (w.2 j,w.1))
          (μ.prod P) (μ.prod μ) :=
        Measure.measurePreserving_swap.comp
          ((MeasurePreserving.id μ).prod (measurePreserving_eval (fun _ : Fin N => μ) j))
      exact Measure.quasiMeasurePreserving_snd.ae (m.quasiMeasurePreserving.ae hsec)
  filter_upwards [hh'] with q hq
  change H (f q) = S q - ∫ x, S (x,q.2) ∂μ
  unfold H S
  rw [integral_finsetSum J hq,← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hji : j ≠ i := by rintro rfl; contradiction
  have hjk : j ≠ k := by rintro rfl; contradiction
  unfold f
  rw [Function.update_self,Function.update_of_ne hji, Function.update_of_ne hjk,
    Function.update_of_ne hik.symm,Function.update_self]
  rfl

#print axioms middle_projection

theorem middle_triple (N : ℕ) (hp : 1 ≤ p) (hp2 : p ≤ 2)
    (hI : Integrable (fun q : Phase d × Phase d × Phase d => G q.1 q.2.1 q.2.2) (μ.prod (μ.prod μ)))
    (hc : CanonicalThree μ (remainder μ G))
    {W : Phase d → Phase d → ℝ} {A B : Phase d × Phase d → ℝ} {C : ℝ≥0∞}
    (ha : Measurable A) (hb : Measurable B)
    (hW : ∀ x, Measurable (W x)) (hW0 : ∀ x z, 0 ≤ W x z)
    (hWb : ∀ x, eLpNorm (W x) (ENNReal.ofReal p) μ ≤ C)
    (hh : Measurable (fun q : Phase d × Phase d × Phase d => G q.1 q.2.1 q.2.2))
    (hj : ∀ᵐ x ∂μ, ∀ z, ∃ F : Phase d → ℝ, Measurable F ∧ Integrable F μ ∧
      (∀ᵐ y ∂μ, ‖F y‖ ≤ W x z * (‖A (x,y)‖ + ‖B (x,y)‖)) ∧
      ∀ᵐ y ∂μ, G x y z = F y - ∫ u, F u ∂μ) :

    eLpNorm (tripleStatistic (N := N) (remainder μ G)) (ENNReal.ofReal p) (Measure.pi fun _ : Fin N => μ) ≤
      ENNReal.ofReal (432 * (N:ℝ) ^ (2/p-2)) * (2 *
      mcost N p C (eLpNorm A (ENNReal.ofReal 2) (μ.prod μ))
        (eLpNorm B (ENNReal.ofReal p) (μ.prod μ))) := by
  let U := fun x y z => remainder μ G x z y
  have hu : tripleStatistic (N := N) (remainder μ G) = tripleStatistic U := by
    funext Z
    rw [← triple_swap12 (remainder μ G), ← triple_swap13, ← triple_swap12]
  have hU : CanonicalThree μ U :=
    ⟨((MeasurePreserving.id μ).prod (Measure.measurePreserving_swap (μ := μ) (ν := μ))).integrable_comp_of_integrable hc.1,
      ae_swap_of_ae hc.2.1, hc.2.2.2, hc.2.2.1⟩
  rw [hu]
  refine mixed_color_last hp hp2 hU ?_
  intro i k hik J hi hk
  exact (middle_projection hp J hh hI hc i k hik hi hk).trans
    (mul_le_mul_right (middle_sum hp hp2 J ha hb hW hW0 hWb hh hj) _)

#print axioms middle_triple
end KineticRiesz.Pro.MainC
