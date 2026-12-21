module

public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.Prod

/-!
# th:failure (iv), Fiv5 node [B3] (Lane S): generic measure lemmas for the block rearrangement

Used by [B3] (ii) (REP_SPLIT c74a0b96, source l.6713-6722: bounded density of the chart variables).

* `pi_le_pi_fin`: `Measure.pi` is monotone (index `Fin n`, σ-finite factors);
* `pi_smul_nnreal`: `Measure.pi (c i • ν i) = (∏ c i) • Measure.pi ν`;
* `map_pi_le_of_map_le`: if each factor law `μ` splits under `ψ i` with a bound `c i • (λ i ⊗ ν i)`,
  then the product law splits under `(ψ i)_i` with the bound `(∏ c i) • (pi λ ⊗ pi ν)`;
* `prod_le_mul_iSup`: `(λ ⊗ ν) S ≤ ν univ * ⨆ y, λ (slice at y)`.

Generic (Mathlib only). Author S; reviewer B.
-/

set_option autoImplicit false

@[expose] public section
noncomputable section

namespace KineticRiesz.Impl.LaneS.B3

open MeasureTheory Set
open scoped ENNReal NNReal

theorem pi_le_pi_fin {α : Type*} [MeasurableSpace α] :
    ∀ (n : ℕ) (μ ν : Fin n → Measure α) [∀ i, SigmaFinite (μ i)] [∀ i, SigmaFinite (ν i)],
      (∀ i, μ i ≤ ν i) → Measure.pi μ ≤ Measure.pi ν
  | 0, μ, ν, _, _, _ => by
    rw [Measure.pi_of_empty (β := fun _ => α) μ, Measure.pi_of_empty (β := fun _ => α) ν]
  | n + 1, μ, ν, _, _, h => by
    have hμ := (measurePreserving_piFinSuccAbove (α := fun _ => α) μ 0).symm
    have hν := (measurePreserving_piFinSuccAbove (α := fun _ => α) ν 0).symm
    rw [← hμ.map_eq, ← hν.map_eq]
    refine Measure.map_mono ?_ (MeasurableEquiv.measurable _)
    exact Measure.prod_mono (h 0)
      (pi_le_pi_fin n (fun j => μ (Fin.succAbove 0 j)) (fun j => ν (Fin.succAbove 0 j)) fun j => h _)

theorem pi_smul_nnreal {ι α : Type*} [Fintype ι] [MeasurableSpace α] (ν : ι → Measure α)
    [∀ i, SigmaFinite (ν i)] (c : ι → ℝ≥0) :
    Measure.pi (fun i => c i • ν i) = (∏ i, (c i : ℝ≥0∞)) • Measure.pi ν := by
  refine Measure.pi_eq (μ := fun i => c i • ν i) fun s _ => ?_
  rw [Measure.smul_apply, Measure.pi_pi, smul_eq_mul, ← Finset.prod_mul_distrib]
  rfl

/-- The product law of a split family is bounded by the split bounds. -/
theorem map_pi_le_of_map_le {n : ℕ} {α X Y : Type*} [MeasurableSpace α] [MeasurableSpace X]
    [MeasurableSpace Y] (μ : Measure α) [IsFiniteMeasure μ] (ψ : Fin n → α → X × Y)
    (hψ : ∀ i, Measurable (ψ i)) (lam : Fin n → Measure X) (ν : Fin n → Measure Y)
    [∀ i, SigmaFinite (lam i)] [∀ i, SigmaFinite (ν i)] (c : Fin n → ℝ≥0)
    (h : ∀ i, μ.map (ψ i) ≤ c i • (lam i).prod (ν i)) :
    (Measure.pi fun _ : Fin n => μ).map
        (fun a => ((fun i => (ψ i (a i)).1), fun i => (ψ i (a i)).2)) ≤
      (∏ i, (c i : ℝ≥0∞)) • (Measure.pi lam).prod (Measure.pi ν) := by
  have e := measurePreserving_arrowProdEquivProdArrow X Y (Fin n) lam ν
  have hcomp : (fun a : Fin n → α => ((fun i => (ψ i (a i)).1), fun i => (ψ i (a i)).2)) =
      (MeasurableEquiv.arrowProdEquivProdArrow X Y (Fin n)) ∘ (fun a i => ψ i (a i)) := by
    funext a; rfl
  have hm : Measurable (fun (a : Fin n → α) i => ψ i (a i)) :=
    measurable_pi_iff.2 fun i => (hψ i).comp (measurable_pi_apply i)
  rw [hcomp, ← Measure.map_map (MeasurableEquiv.measurable _) hm,
    Measure.pi_map_pi (fun i => (hψ i).aemeasurable), ← e.map_eq, ← Measure.map_smul]
  case hf => exact (MeasurableEquiv.measurable _).aemeasurable
  refine Measure.map_mono ?_ (MeasurableEquiv.measurable _)
  rw [← pi_smul_nnreal]
  exact pi_le_pi_fin n _ _ h

/-- Slice bound for a product measure. -/
theorem prod_le_mul_iSup {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] (lam : Measure X)
    (ν : Measure Y) [SFinite lam] [SFinite ν] {S : Set (X × Y)} (hS : MeasurableSet S) :
    lam.prod ν S ≤ ν univ * ⨆ y : Y, lam {x | (x, y) ∈ S} := by
  rw [Measure.prod_apply_symm hS]
  calc ∫⁻ y, lam ((fun x => (x, y)) ⁻¹' S) ∂ν ≤ ∫⁻ _ : Y, (⨆ y : Y, lam {x | (x, y) ∈ S}) ∂ν :=
        lintegral_mono fun y => le_iSup (fun y : Y => lam {x | (x, y) ∈ S}) y
    _ = ν univ * ⨆ y : Y, lam {x | (x, y) ∈ S} := by rw [lintegral_const, mul_comm]

end KineticRiesz.Impl.LaneS.B3
