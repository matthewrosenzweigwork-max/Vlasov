module
public import KineticRiesz.Pro.MainCCanonRemScore

/-! Commuting the two projections and estimating the centered contraction. -/
set_option autoImplicit false
@[expose] public section
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal
namespace KineticRiesz.Pro.MainC
open KineticRiesz.LaneC.Sec2 KineticRiesz.Impl.LaneC.LemFieldderAux
variable {d N : ℕ} {K : Pos d → Pos d} {w f₀ a₀ : Phase d → ℝ}
    {f : ℝ → Phase d → ℝ} {Φ : ℝ → Phase d → Phase d}
    {χ : Pos d → ℝ} {ψ : ℝ → ℝ} {r₀ M δ α r b h u₀ t ζ : ℝ}
    {T : ℝ≥0} {Zf : Icc (0 : ℝ) T → Icc (0 : ℝ) T → Phase d → Phase d}

open KineticRiesz.Impl.LaneB.Vacuum KineticRiesz.Impl.LaneC.LemPairAux

open KineticRiesz.Exponents KineticRiesz.Impl.LaneE.Criterion KineticRiesz.Impl.LaneB.LemStats
open KineticRiesz.Impl.LaneC.ShiftsAux

variable {D : Phase d × Phase d → Pos d × Pos d →L[ℝ] ℝ}
    {μ : Measure (Phase d)} [IsProbabilityMeasure μ] {p : ℝ}

theorem centerMid_exchange {S : Phase d → Phase d → Phase d → ℝ}
    (hi : Integrable (fun r : Phase d × Phase d × Phase d => S r.1 r.2.1 r.2.2) (μ.prod (μ.prod μ))) :
    ∀ᵐ q ∂μ.prod μ, contract μ (centerMid μ S) q.1 q.2 =
      contract μ S q.1 q.2 - ∫ y, contract μ S y q.2 ∂μ := by
  have h12 : Integrable (fun p : (Phase d × Phase d) × Phase d => S p.1.1 p.1.2 p.2)
      ((μ.prod μ).prod μ) := (measurePreserving_prodAssoc μ μ μ).integrable_comp_of_integrable hi
  filter_upwards [hi.prod_left_ae,Measure.quasiMeasurePreserving_snd.ae h12.prod_left_ae] with q h1 h2
  have hs : Integrable (fun p : Phase d × Phase d => S p.1 p.2 q.2) (μ.prod μ) := h2
  have hS : Integrable (fun x => S x q.1 q.2) μ := h1
  have hJ : Integrable (fun x => omitMid μ S x q.2) μ := hs.integral_prod_left
  unfold contract centerMid
  rw [integral_sub hS hJ]
  unfold omitMid
  rw [integral_integral_swap hs]

theorem centerMid_contract_cost (hp : 1 ≤ p) {S : Phase d → Phase d → Phase d → ℝ}
    (hm : Measurable (fun r : Phase d × Phase d × Phase d => S r.1 r.2.1 r.2.2))
    (hi : Integrable (fun r : Phase d × Phase d × Phase d => S r.1 r.2.1 r.2.2) (μ.prod (μ.prod μ))) :
    eLpNorm (Function.uncurry (contract μ (centerMid μ S))) (ENNReal.ofReal p) (μ.prod μ) ≤
      2 * eLpNorm (Function.uncurry (contract μ S)) (ENNReal.ofReal p) (μ.prod μ) := by
  have hj : Measurable (Function.uncurry (contract μ S)) :=
    hm.stronglyMeasurable.integral_prod_left'.measurable
  refine le_trans (le_of_eq (eLpNorm_congr_ae ?_)) (eLpNorm_sub_average hp hj)
  exact centerMid_exchange (S:=S) hi

#print axioms centerMid_contract_cost
end KineticRiesz.Pro.MainC
