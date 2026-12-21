module

public import KineticRiesz.Impl.LaneC.PropGradientRemove
public import KineticRiesz.Impl.LaneC.PropGradientInterQEndU

/-!
# Disjoint-pair terms of the gradient estimate

This deterministic choice of one worst pair retains exactly the second
moment of the conditional mean on that pair. All inequalities hold also
when the set of disjoint pairs is empty. Lines 2505–2528 of the manuscript.
-/

set_option autoImplicit false
@[expose] public section
noncomputable section

namespace KineticRiesz.Impl.LaneC.PropGradientAux
open MeasureTheory Set Filter Topology KineticRiesz KineticRiesz.LaneC.Sec2 KineticRiesz.Exponents
open KineticRiesz.Impl.LaneC.ShiftsAux KineticRiesz.Impl.LaneB.Vacuum
open scoped ENNReal NNReal

variable {d N : ℕ}

def qasmRemoval (μ : Measure (Config d N)) (Pr : Finset (Fin N × Fin N))
    (g : Finset (Fin N) → Config d N → Fin N → Fin N → ℝ)
    (keep : Finset (Fin N)) : ℝ :=
  ∑ p ∈ Pr, ∑ q ∈ Pr.filter (fun q => Disjoint (pairSet p) (pairSet q)),
    (|∫ Y, (g keep Y p.1 p.2 - g (keep \ pairSet q) Y p.1 p.2) * g keep Y q.1 q.2 ∂μ| +
     |∫ Y, g (keep \ pairSet q) Y p.1 p.2 *
       (g keep Y q.1 q.2 - g (keep \ pairSet p) Y q.1 q.2) ∂μ|)

def qasmMax (ν : Measure (Phase d)) (Pr : Finset (Fin N × Fin N))
    (g : Finset (Fin N) → Config d N → Fin N → Fin N → ℝ)
    (keep : Finset (Fin N)) (M : ℝ) : Prop :=
  M = 0 ∨ ∃ p ∈ Pr, ∃ q ∈ Pr, Disjoint (pairSet p) (pairSet q) ∧
    M = ∫ Z, cmean (fun _ : Fin N => ν) (pairSet p)
      (fun Y => g (keep \ pairSet q) Y p.1 p.2) Z ^ 2 ∂Measure.pi (fun _ : Fin N => ν)

theorem qasm_max_exists (ν : Measure (Phase d)) [IsProbabilityMeasure ν] (Pr : Finset (Fin N × Fin N))
    (g : Finset (Fin N) → Config d N → Fin N → Fin N → ℝ) (keep : Finset (Fin N)) :
    ∃ M : ℝ, 0 ≤ M ∧ qasmMax ν Pr g keep M ∧
    ∀ p ∈ Pr, ∀ q ∈ Pr, Disjoint (pairSet p) (pairSet q) →
      ∫ Z, cmean (fun _ : Fin N => ν) (pairSet p)
        (fun Y => g (keep \ pairSet q) Y p.1 p.2) Z ^ 2 ∂Measure.pi (fun _ : Fin N => ν) ≤ M := by
  let F := fun x : (Fin N × Fin N) × Fin N × Fin N =>
    ∫ Z, cmean (fun _ : Fin N => ν) (pairSet x.1)
      (fun Y => g (keep \ pairSet x.2) Y x.1.1 x.1.2) Z ^ 2 ∂Measure.pi (fun _ : Fin N => ν)
  let P := (Pr ×ˢ Pr).filter (fun x => Disjoint (pairSet x.1) (pairSet x.2))
  by_cases hp : P.Nonempty
  · obtain ⟨x,hx,hmax⟩ := P.exists_max_image F hp
    obtain ⟨hx',hd⟩ := Finset.mem_filter.mp hx
    obtain ⟨h1,h2⟩ := Finset.mem_product.mp hx'
    exact ⟨F x,integral_nonneg (fun _ => sq_nonneg _),Or.inr ⟨x.1,h1,x.2,h2,hd,rfl⟩,
      fun p h q i j => hmax (p,q) (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨h,i⟩,j⟩)⟩
  · exact ⟨0,le_rfl,Or.inl rfl,fun p h q i j =>
      (hp ⟨(p,q),Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨h,i⟩,j⟩⟩).elim⟩

/-- A bound retaining both disjoint contributions as actual integrals. -/
theorem qasm_split (ν : Measure (Phase d)) [IsProbabilityMeasure ν] (Pr : Finset (Fin N × Fin N))
    (g : Finset (Fin N) → Config d N → Fin N → Fin N → ℝ) (keep : Finset (Fin N))
    (hm : ∀ S i j, Measurable fun Z => g S Z i j)
    {B : ℝ} (hb : ∀ S i j Z, |g S Z i j| ≤ B)
    (hres : ∀ p ∈ Pr, ∀ q ∈ Pr, Disjoint (pairSet p) (pairSet q) → ∀ Z Y,
      g (keep \ pairSet q) (resample (pairSet q) Z Y) p.1 p.2 = g (keep \ pairSet q) Z p.1 p.2)
    {A : ℝ} (hA : ∑ p ∈ Pr, ∑ q ∈ Pr.filter (fun q => ¬ Disjoint (pairSet p) (pairSet q)),
      |∫ Z, g keep Z p.1 p.2 * g keep Z q.1 q.2 ∂Measure.pi (fun _ : Fin N => ν)| ≤ A) :
    ∃ M : ℝ, 0 ≤ M ∧ qasmMax ν Pr g keep M ∧
      eLpNorm (fun Z => ∑ p ∈ Pr, g keep Z p.1 p.2) 2 (Measure.pi (fun _ : Fin N => ν)) ≤
        ENNReal.ofReal (Real.sqrt (A + (N : ℝ)^4 * M +
          qasmRemoval (Measure.pi (fun _ : Fin N => ν)) Pr g keep)) := by
  obtain ⟨M,hM,hmax,hm'⟩ := qasm_max_exists ν Pr g keep
  refine ⟨M,hM,hmax,?_⟩
  have key := integral_sq_sum_le (fun _ : Fin N => ν) Pr
    (fun p Z => g keep Z p.1 p.2) (fun p q Z => g (keep \ pairSet q) Z p.1 p.2) B
    (fun p _ => hm _ _ _) (fun p _ Z => hb _ _ _ _)
    (fun p _ q _ _ => hm _ _ _) (fun p _ q _ _ Z => hb _ _ _ _) hres A M
    (qasmRemoval (Measure.pi (fun _ : Fin N => ν)) Pr g keep) hM hA hm' le_rfl
  refine eLpNorm_two_le_of_integral_sq (B :=
    A + (N : ℝ)^4 * M + qasmRemoval (Measure.pi (fun _ : Fin N => ν)) Pr g keep)
    (C := ∑ _ ∈ Pr, B) (Finset.measurable_sum _ fun p _ => hm _ _ _) ?_ (key.trans ?_)
  · exact fun Z => (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun p _ => hb _ _ _ _)
  · have hcard : (Pr.card : ℝ) ≤ (N : ℝ)^2 := by
      have h : Pr.card ≤ N * N := by simpa using Finset.card_le_univ Pr
      rw [sq]; exact_mod_cast h
    have hcard' := pow_le_pow_left₀ (Nat.cast_nonneg _) hcard 2
    rw [← pow_mul] at hcard'
    exact add_le_add_left (add_le_add_right (mul_le_mul_of_nonneg_right hcard' hM) _) _

#print axioms qasm_split
end KineticRiesz.Impl.LaneC.PropGradientAux
end
