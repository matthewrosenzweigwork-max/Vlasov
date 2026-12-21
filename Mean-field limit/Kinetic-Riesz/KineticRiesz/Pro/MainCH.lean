module
public import KineticRiesz.Pro.MainCTriple
public import KineticRiesz.Pro.MainCBSpatial

/-! Identity eq:third. Symmetrize which label receives the field
before extracting the contraction in the first coordinate. -/
set_option autoImplicit false
@[expose] public section
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal
namespace KineticRiesz.Pro.MainC
open KineticRiesz.Impl.LaneE.Criterion

variable {d : ℕ} {K : Pos d → Pos d} {w f₀ : Phase d → ℝ}
    {f : ℝ → Phase d → ℝ} {Φ : ℝ → Phase d → Phase d} {T : ℝ≥0}
    {U : ℝ × Phase d × Phase d → ℝ} {C : ℝ}

open KineticRiesz.Impl.LaneB.LemStats
variable {N : ℕ}

noncomputable def H (K : Pos d → Pos d) (f : ℝ → Phase d → ℝ)
    (U : ℝ × Phase d × Phase d → ℝ) (t : ℝ) (x y z : Phase d) : ℝ :=
  spatial U t (x,y) (kick K (f t) x z,0) + spatial U t (y,x) (0,kick K (f t) x z)

noncomputable def contract (μ : Measure (Phase d)) (G : Phase d → Phase d → Phase d → ℝ)
    (y z : Phase d) : ℝ := ∫ x, G x y z ∂μ

noncomputable def remainder (μ : Measure (Phase d)) (G : Phase d → Phase d → Phase d → ℝ)
    (x y z : Phase d) : ℝ := G x y z - contract μ G y z

theorem triple_to_H (K : Pos d → Pos d) (f : ℝ → Phase d → ℝ)
    (U : ℝ × Phase d × Phase d → ℝ) (t : ℝ) (Z : Config d N) :
    tripleStatistic (third K f U t) Z = tripleStatistic (H K f U t) Z := by
  let A := fun x y z => spatial U t (x,y) (kick K (f t) x z,0)
  let B := fun x y z => spatial U t (x,y) (0,kick K (f t) y z)
  have he : third K f U t = fun x y z => A x y z + B x y z := by
    funext x y z
    simp [A,B,third,spatial,← map_add,Prod.mk_add_mk]
  rw [he,triple_add,← triple_swap12 B]
  exact (triple_add A (fun x y z => B y x z) Z).symm

theorem triple_contract (μ : Measure (Phase d)) (G : Phase d → Phase d → Phase d → ℝ)
    (hN : 2 ≤ N) (Z : Config d N) :
    tripleStatistic G Z = ((N:ℝ)-2)/(N-1) * ustat (contract μ G) Z +
      tripleStatistic (remainder μ G) Z := by
  rw [← triple_pair hN, ← triple_add]
  congr 1
  funext x y z
  exact (add_sub_cancel _ _).symm

theorem pairError_eq_third (K : Pos d → Pos d) (f : ℝ → Phase d → ℝ)
    (U : ℝ × Phase d × Phase d → ℝ) (hN : 2 ≤ N) (t : ℝ) (Z : Config d N) :
    pairForceError K f U t Z =
      ((N:ℝ)-1)⁻¹ * ustat (samePair K f U t) Z +
      (((N:ℝ)-2)/(N-1) * ustat (contract (densMeas (f t)) (H K f U t)) Z +
       tripleStatistic (remainder (densMeas (f t)) (H K f U t)) Z) := by
  rw [force_split K f U hN, triple_to_H, triple_contract _ _ hN]

#print axioms pairError_eq_third
end KineticRiesz.Pro.MainC
