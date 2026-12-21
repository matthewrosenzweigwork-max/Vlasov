module
public import KineticRiesz.Pro.MainCHRemove
public import KineticRiesz.Impl.LaneB.LemStatsD2

/-! Algebra for the second range. The raw position term is subtracted
before estimating the projected velocity derivative. Keep both projections
and the repeated index term, with the exact finite-N coefficients. -/

set_option autoImplicit false
@[expose] public section
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal
namespace KineticRiesz.Pro.MainC
open KineticRiesz.Impl.LaneE.Criterion KineticRiesz.Impl.LaneB.LemStats

variable {d N : ℕ}

noncomputable def omitMid (μ : Measure (Phase d)) (G : Phase d → Phase d → Phase d → ℝ)
    (x z : Phase d) : ℝ := ∫ y, G x y z ∂μ

noncomputable def centerMid (μ : Measure (Phase d)) (G : Phase d → Phase d → Phase d → ℝ)
    (x y z : Phase d) : ℝ := G x y z - omitMid μ G x z

theorem triple_eq_of_pair (μ : Measure (Phase d)) [IsProbabilityMeasure μ] (N : ℕ)
    {F G : Phase d → Phase d → Phase d → ℝ}
    (h : ∀ᵐ q ∂μ.prod μ, ∀ z, F q.1 q.2 z = G q.1 q.2 z) :
    tripleStatistic (N := N) F =ᵐ[Measure.pi fun _ : Fin N => μ] tripleStatistic G := by
  let D := (Finset.univ : Finset (Fin N × Fin N)).filter (fun p => p.1 ≠ p.2)
  have hD : ∀ᵐ Z ∂Measure.pi (fun _ : Fin N => μ), ∀ q ∈ D, ∀ z, F (Z q.1) (Z q.2) z =
      G (Z q.1) (Z q.2) z :=
    (Filter.eventually_all_finset D).2 fun q hq =>
      ae_pair μ (Finset.mem_filter.mp hq).2 (Q := fun p => ∀ z, F p.1 p.2 z = G p.1 p.2 z) h
  filter_upwards [hD] with Z hZ
  unfold tripleStatistic
  congr 1
  exact Finset.sum_congr rfl fun q hq => Finset.sum_congr rfl fun k _ => hZ q hq (Z k)

theorem triple_sub (V W : Phase d → Phase d → Phase d → ℝ) (Z : Config d N) :
    tripleStatistic (fun x y z => V x y z - W x y z) Z = tripleStatistic V Z - tripleStatistic W Z := by
  simp only [triple_as_filter, Finset.sum_sub_distrib,mul_sub]

theorem triple_mid (hN : 2 ≤ N) (J : Phase d → Phase d → ℝ) (Z : Config d N) :
    tripleStatistic (fun x _ z => J x z) Z =
      ((N:ℝ)-2) / (N-1) * ustat J Z :=
  (triple_swap12 (fun _ y z => J y z) Z).trans (triple_pair hN J Z)

theorem triple_mid_split (μ : Measure (Phase d)) [IsProbabilityMeasure μ] (hN : 2 ≤ N)
    {G P S : Phase d → Phase d → Phase d → ℝ}
    (h : ∀ᵐ q ∂μ.prod μ, ∀ z, G q.1 q.2 z =
      P q.1 q.2 z + centerMid μ S q.1 q.2 z - omitMid μ P q.1 z) :
    ∀ᵐ Z ∂Measure.pi (fun _ : Fin N => μ),
    tripleStatistic (remainder μ G) Z -
      (((N:ℝ)-1)⁻¹ * ustat (fun x y => P x y y) Z + tripleStatistic P Z) =
    tripleStatistic (remainder μ (centerMid μ S)) Z +
      ((N:ℝ)-2)/(N-1) * (ustat (contract μ (centerMid μ S)) Z -
        ustat (contract μ G) Z - ustat (omitMid μ P) Z) -
      ((N:ℝ)-1)⁻¹ * ustat (fun x y => P x y y) Z := by
  have he := triple_eq_of_pair μ N (F := G)
    (G := fun x y z => P x y z + centerMid μ S x y z - omitMid μ P x z) h
  filter_upwards [he] with Z hZ
  rw [triple_sub (fun x y z => P x y z + centerMid μ S x y z) (fun x _ z => omitMid μ P x z),
    triple_add, triple_mid hN, triple_contract μ G hN, triple_contract μ (centerMid μ S) hN] at hZ
  linear_combination hZ

#print axioms triple_mid_split
end KineticRiesz.Pro.MainC
