module

public import KineticRiesz.Impl.LaneC.PairPartition
public import KineticRiesz.Impl.LaneC.PairTest
public import Mathlib.Probability.Independence.Integration

/-! Mathlib-only proof of the iid normalization and a finite-sample lower bound
for conditional-positive kernels. No convergence theorem for empirical energies. -/
set_option autoImplicit false
@[expose] public section
noncomputable section
namespace KineticRiesz.Impl.LaneC.Elimination
open MeasureTheory ProbabilityTheory Set Filter

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
  {N : ℕ} {A : X → X → ℝ}

theorem eval_iid (μ : Measure X) [IsProbabilityMeasure μ] (i : Fin N) :
    MeasurePreserving (fun z : Fin N → X => z i) (iid μ N) μ :=
  measurePreserving_eval (fun _ : Fin N => μ) i

theorem iid_pair (μ : Measure X) [IsProbabilityMeasure μ] {i j : Fin N} (hij : i ≠ j) :
    MeasurePreserving (fun z : Fin N → X => (z i,z j)) (iid μ N) (μ.prod μ) := by
  have h : iIndepFun (fun i (z : Fin N → X) => z i) (iid μ N) :=
    iIndepFun_pi (μ := fun _ : Fin N => μ) (X := fun _ (x : X) => x)
      (fun _ => measurable_id.aemeasurable)
  refine ⟨by fun_prop, ?_⟩
  have H := (indepFun_iff_map_prod_eq_prod_map_map
    (show Measurable (fun z : Fin N → X => z i) from measurable_pi_apply i).aemeasurable
    (show Measurable (fun z : Fin N → X => z j) from measurable_pi_apply j).aemeasurable).mp
    (h.indepFun hij)
  rw [(eval_iid μ i).map_eq, (eval_iid μ j).map_eq] at H
  exact H

omit [IsProbabilityMeasure μ] in
theorem mp_mean {Y : Type*} [MeasurableSpace Y] {ν : Measure Y} {g : Y → X}
    (h : MeasurePreserving g ν μ) {f : X → ℝ} (hi : Integrable f μ) :
    (∫ y, f (g y) ∂ν) = ∫ x, f x ∂μ := by
  have H := integral_map h.measurable.aemeasurable (f := f)
    (by rw [h.map_eq]; exact hi.aestronglyMeasurable)
  rw [h.map_eq] at H
  exact H.symm

structure Centered (μ : Measure X) (A : X → X → ℝ) : Prop where
  symm : ∀ x y, A x y = A y x
  int : Integrable (Function.uncurry A) (μ.prod μ)
  row : ∀ x, Integrable (A x) μ
  zero : ∀ x, (∫ y, A x y ∂μ) = 0

theorem Centered.total (h : Centered μ A) :
    (∫ w, Function.uncurry A w ∂μ.prod μ) = 0 := by
  rw [integral_prod _ h.int]
  simp [Function.uncurry, h.zero]

theorem Centered.sum_mean (h : Centered μ A) (N : ℕ) :
    Integrable (pairs (m := N) A) (iid μ N) ∧
    (∫ z, pairs A z ∂iid μ N) = 0 := by
  let V (i j : Fin N) (z : Fin N → X) := if i < j then A (z i) (z j) else 0
  have hv (i j : Fin N) : Integrable (V i j) (iid μ N) ∧
      (∫ z, V i j z ∂iid μ N) = 0 := by
    by_cases hl : i < j
    · simp only [V, ite_eq_left hl]
      have hp := iid_pair μ hl.ne
      exact ⟨hp.integrable_comp_of_integrable h.int, (mp_mean hp h.int).trans h.total⟩
    · simp [V,hl]
  have hi (i : Fin N) : Integrable (fun z => ∑ j, V i j z) (iid μ N) :=
    integrable_finsetSum _ fun j _ => (hv i j).1
  change Integrable (fun z => ∑ i, ∑ j, V i j z) (iid μ N) ∧
    (∫ z, ∑ i, ∑ j, V i j z ∂iid μ N) = 0
  refine ⟨integrable_finsetSum _ fun i _ => hi i, ?_⟩
  rw [integral_finsetSum _ fun i _ => hi i]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [integral_finsetSum _ fun j _ => (hv i j).1]
  exact Finset.sum_eq_zero fun j _ => (hv i j).2

theorem sample_mean {f : X → ℝ} (hi : Integrable f μ) (N : ℕ) :
    Integrable (fun z : Fin N → X => ∑ i, f (z i)) (iid μ N) ∧
    (∫ z, ∑ i, f (z i) ∂iid μ N) = N * ∫ x, f x ∂μ := by
  have h (i : Fin N) : Integrable (fun z : Fin N → X => f (z i)) (iid μ N) :=
    (eval_iid μ i).integrable_comp_of_integrable hi
  refine ⟨integrable_finsetSum _ fun i _ => h i, ?_⟩
  rw [integral_finsetSum _ fun i _ => h i]
  have he (i : Fin N) : (∫ z, f (z i) ∂iid μ N) = ∫ x, f x ∂μ := mp_mean (eval_iid μ i) hi
  simp [he]

/-- Averaging over a second sample of exactly the SAME size is sufficient. -/
theorem Centered.pairs_lower (h : Centered μ A) (ht : pairTest A)
    {D : ℝ} (hd : ∀ x, A x x ≤ D) (z : Fin N → X) :
    -(N * D) ≤ pairs A z := by
  let u (y : Fin N → X) := ∑ i, ∑ j, A (z i) (y j)
  have hrow := fun i => sample_mean (h.row (z i)) N
  have hu : Integrable u (iid μ N) := integrable_finsetSum _ fun i _ => (hrow i).1
  have huv : (∫ y, u y ∂iid μ N) = 0 := by
    unfold u
    rw [integral_finsetSum _ fun i _ => (hrow i).1]
    exact Finset.sum_eq_zero fun i _ => by rw [(hrow i).2, h.zero, mul_zero]
  have hdiag (w : Fin N → X) : (∑ i, A (w i) (w i)) ≤ N * D := by
    simpa using Finset.sum_le_sum (s := Finset.univ) (fun i _ => hd (w i))
  have hpt (y : Fin N → X) : -((N : ℝ) * D) - pairs A z ≤ pairs A y - u y := by
    have hh := ht z y
    rw [split_pairs z h.symm, split_pairs y h.symm] at hh
    unfold u
    linarith [hdiag z,hdiag y]
  have H := integral_mono (integrable_const _) ((h.sum_mean N).1.sub hu) hpt
  change (∫ _y, -((N : ℝ) * D) - pairs A z ∂iid μ N) ≤ ∫ y, pairs A y - u y ∂iid μ N at H
  rw [integral_const, probReal_univ, one_smul, integral_sub (h.sum_mean N).1 hu,
    (h.sum_mean N).2, huv] at H
  linarith

end KineticRiesz.Impl.LaneC.Elimination
