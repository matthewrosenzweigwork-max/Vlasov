module
public import KineticRiesz.Pro.MainCH
public import KineticRiesz.Frozen.LaneB.LemStats

/-! Separation of a three-point kernel centered in its second and third
variables into its centered contraction and its fully centered remainder. -/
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

variable {μ : Measure (Phase d)} [IsProbabilityMeasure μ]
    {G : Phase d → Phase d → Phase d → ℝ}

def CanonicalThree (μ : Measure (Phase d)) (G : Phase d → Phase d → Phase d → ℝ) : Prop :=
  Integrable (fun r : Phase d × Phase d × Phase d => G r.1 r.2.1 r.2.2) (μ.prod (μ.prod μ)) ∧
  (∀ᵐ q ∂μ.prod μ, ∫ z, G z q.1 q.2 ∂μ = 0) ∧
  (∀ᵐ q ∂μ.prod μ, ∫ z, G q.1 z q.2 ∂μ = 0) ∧
  ∀ᵐ q ∂μ.prod μ, ∫ z, G q.1 q.2 z ∂μ = 0

theorem contract_centered
    (hi : Integrable (fun r : Phase d × Phase d × Phase d => G r.1 r.2.1 r.2.2) (μ.prod (μ.prod μ)))
    (h2 : ∀ᵐ q ∂μ.prod μ, ∫ z, G q.1 z q.2 ∂μ = 0)
    (h3 : ∀ᵐ q ∂μ.prod μ, ∫ z, G q.1 q.2 z ∂μ = 0) :
    IsCentered μ μ (contract μ G) ∧ CanonicalThree μ (remainder μ G) := by
  have h12 : Integrable (fun p : (Phase d × Phase d) × Phase d => G p.1.1 p.1.2 p.2)
      ((μ.prod μ).prod μ) := (measurePreserving_prodAssoc μ μ μ).integrable_comp_of_integrable hi
  have h13 : Integrable (fun p : (Phase d × Phase d) × Phase d => G p.1.1 p.2 p.1.2)
      ((μ.prod μ).prod μ) := (((MeasurePreserving.id μ).prod
        (Measure.measurePreserving_swap (μ := μ) (ν := μ))).comp
          (measurePreserving_prodAssoc μ μ μ)).integrable_comp_of_integrable hi
  have hJi : Integrable (Function.uncurry (contract μ G)) (μ.prod μ) := hi.integral_prod_right
  have hJy : ∀ᵐ y ∂μ, ∫ z, contract μ G y z ∂μ = 0 := by
    have h3' : ∀ᵐ y ∂μ, ∀ᵐ x ∂μ, ∫ z, G x y z ∂μ = 0 :=
      Measure.ae_ae_of_ae_prod (p := fun q => ∫ z, G q.2 q.1 z ∂μ = 0)
        (ae_swap_of_ae (p := fun q => ∫ z, G q.1 q.2 z ∂μ = 0) h3)
    filter_upwards [h13.prod_left_ae,h3'] with y hy h
    have h' : Integrable (fun p : Phase d × Phase d => G p.1 y p.2) (μ.prod μ) := hy
    unfold contract
    rw [← integral_integral_swap h', integral_congr_ae h,integral_zero]
  have hJz : ∀ᵐ z ∂μ, ∫ y, contract μ G y z ∂μ = 0 := by
    have h2' : ∀ᵐ z ∂μ, ∀ᵐ x ∂μ, ∫ y, G x y z ∂μ = 0 :=
      Measure.ae_ae_of_ae_prod (p := fun q => ∫ y, G q.2 y q.1 ∂μ = 0)
        (ae_swap_of_ae (p := fun q => ∫ y, G q.1 y q.2 ∂μ = 0) h2)
    filter_upwards [h12.prod_left_ae,h2'] with z hz h
    have h' : Integrable (fun p : Phase d × Phase d => G p.1 p.2 z) (μ.prod μ) := hz
    unfold contract
    rw [← integral_integral_swap h', integral_congr_ae h,integral_zero]
  refine ⟨⟨hJi,hJy,hJz⟩,hi.sub (measurePreserving_snd.integrable_comp_of_integrable hJi),?_,?_,?_⟩
  · filter_upwards [hi.prod_left_ae] with q hq
    unfold remainder
    rw [integral_sub hq (integrable_const _),integral_const]
    simp [contract]
  · filter_upwards [h2,h13.prod_right_ae,Measure.quasiMeasurePreserving_snd.ae hJi.prod_left_ae,
      Measure.quasiMeasurePreserving_snd.ae hJz] with q hq hiq hjq hz
    have h' : Integrable (fun y => G q.1 y q.2) μ := hiq
    have hj : Integrable (fun y => contract μ G y q.2) μ := hjq
    unfold remainder
    rw [integral_sub h' hj,hq,hz,sub_zero]
  · filter_upwards [h3,h12.prod_right_ae,Measure.quasiMeasurePreserving_snd.ae hJi.prod_right_ae,
      Measure.quasiMeasurePreserving_snd.ae hJy] with q hq hiq hjq hy
    have h' : Integrable (fun z => G q.1 q.2 z) μ := hiq
    have hj : Integrable (fun z => contract μ G q.2 z) μ := hjq
    unfold remainder
    rw [integral_sub h' hj,hq,hy,sub_zero]

#print axioms contract_centered
end KineticRiesz.Pro.MainC
