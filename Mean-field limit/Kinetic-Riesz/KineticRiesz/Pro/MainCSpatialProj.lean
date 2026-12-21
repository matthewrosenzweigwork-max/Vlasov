module
public import KineticRiesz.Pro.MainCSpatial

/-! The spatial derivative of ΠB may be taken inside each row and
column. The exceptional sets do not depend on the directions. -/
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

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {μ : Measure E} [IsProbabilityMeasure μ] {V : ℝ × E × E → ℝ} {t : ℝ}

theorem spatial_projection {L : ℝ} (hV : ∀ p : E × E, |V (t,p)| ≤ C)
    (hL : ∀ p q, |V (t,p)-V (t,q)| ≤ L * ‖p-q‖) (hC : Continuous fun p => V (t,p))
    {ν : ℝ → Measure E}
    (hd : ∀ᵐ p ∂(ν t).prod (ν t), DifferentiableAt ℝ V (t,p))
    (hdp : ∀ᵐ p ∂(ν t).prod (ν t), DifferentiableAt ℝ (project ν V) (t,p))
    [IsProbabilityMeasure (ν t)] :
    ∀ᵐ p ∂(ν t).prod (ν t), ∀ v w : E,
      spatial (project ν V) t p (v,w) =
        spatial V t p (v,w) -
          (∫ x, spatial V t (x,p.2) (0,w) ∂ν t) -
          (∫ y, spatial V t (p.1,y) (v,0) ∂ν t) := by
  have hrow : ∀ᵐ x ∂ν t, ∀ᵐ y ∂ν t, DifferentiableAt ℝ V (t,x,y) :=
    Measure.ae_ae_of_ae_prod hd
  have hcol : ∀ᵐ y ∂ν t, ∀ᵐ x ∂ν t, DifferentiableAt ℝ V (t,x,y) :=
    Measure.ae_ae_of_ae_prod (p := fun p : E × E => DifferentiableAt ℝ V (t,p.2,p.1))
      (ae_swap_of_ae (p := fun p => DifferentiableAt ℝ V (t,p)) hd)
  filter_upwards [hd,hdp,Measure.quasiMeasurePreserving_fst.ae hrow,
    Measure.quasiMeasurePreserving_snd.ae hcol] with p hp hp' hr hc
  intro v w
  have h1 := (spatial_col hV hL hC p.2 w hc).1
  have h2 := (spatial_row hV hL hC p.1 v hr).1
  have h3 := (((spatial_line hp v w).sub h1).sub h2).add_const
    (∫ x, ∫ y, V (t,x,y) ∂ν t ∂ν t)
  exact (spatial_line hp' v w).unique h3

#print axioms spatial_projection
end KineticRiesz.Pro.MainC
