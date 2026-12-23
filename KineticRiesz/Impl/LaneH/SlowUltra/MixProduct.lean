module

public import KineticRiesz.LaneE.ProdLaw
public import Mathlib.MeasureTheory.Measure.GiryMonad
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.MeasureTheory.Measure.WithDensity

set_option autoImplicit false
@[expose] public section
noncomputable section

namespace KineticRiesz.Impl.LaneH.SlowUltra

open MeasureTheory Set Filter KineticRiesz
open scoped ENNReal

variable {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}

/-- Averages the actual product laws over the same parameter law, with the same
conditional density at every block length. -/
def mixtureProduct (π : Measure Ω) (g : Ω → Phase d → ℝ) (k : ℕ) : Measure (Config d k) :=
  π.bind (fun ω => prodLaw (g ω) k)

theorem mixtureProduct_probability (π : Measure Ω) [IsProbabilityMeasure π]
    {g : Ω → Phase d → ℝ} (hp : ∀ᵐ ω ∂π, IsProbDensity (g ω))
    (k : ℕ) (hg : Measurable (fun ω => prodLaw (g ω) k)) :
    IsProbabilityMeasure (mixtureProduct π g k) := by
  constructor
  rw [mixtureProduct, Measure.bind_apply MeasurableSet.univ hg.aemeasurable]
  have he : (fun ω => prodLaw (g ω) k univ) =ᵐ[π] (fun _ => (1 : ℝ≥0∞)) := by
    filter_upwards [hp] with ω hω
    have := LaneE.prodLaw_isProbabilityMeasure hω k
    exact measure_univ
  rw [lintegral_congr_ae he,lintegral_const,measure_univ,mul_one]

theorem mixtureProduct_marg (π : Measure Ω) {g : Ω → Phase d → ℝ}
    (hp : ∀ᵐ ω ∂π, IsProbDensity (g ω)) (k n : ℕ)
    (hg : ∀ m, Measurable (fun ω => prodLaw (g ω) m)) :
    marg k n (mixtureProduct π g (k + n)) = mixtureProduct π g k := by
  have hm : Measurable (fun (Z : Config d (k+n)) (i : Fin k) => Z (Fin.castAdd n i)) :=
    measurable_pi_iff.2 (fun _ => measurable_pi_apply _)
  unfold mixtureProduct marg
  rw [Measure.map_bind (hg (k+n)).aemeasurable hm.aemeasurable]
  ext1 A hA
  have hg' : Measurable (fun ω => (prodLaw (g ω) (k+n)).map
    (fun (Z : Config d (k+n)) (i : Fin k) => Z (Fin.castAdd n i))) :=
    (Measure.measurable_map _ hm).comp (hg (k+n))
  rw [Measure.bind_apply hA hg'.aemeasurable,Measure.bind_apply hA (hg k).aemeasurable]
  apply lintegral_congr_ae
  filter_upwards [hp] with ω hω
  exact congrArg (fun μ : Measure (Config d k) => μ A) (LaneE.marg_prodLaw hω k n)

theorem mixtureProduct_symmetric (π : Measure Ω) {g : Ω → Phase d → ℝ}
    (hp : ∀ᵐ ω ∂π, IsProbDensity (g ω)) (k : ℕ)
    (hg : Measurable (fun ω => prodLaw (g ω) k)) :
    IsSymmetric (mixtureProduct π g k) := by
  intro σ
  have hm : Measurable (fun Z : Config d k => Z ∘ σ) :=
    measurable_pi_iff.2 (fun _ => measurable_pi_apply _)
  unfold mixtureProduct
  rw [Measure.map_bind hg.aemeasurable hm.aemeasurable]
  ext1 A hA
  have hg' : Measurable (fun ω => (prodLaw (g ω) k).map (fun Z : Config d k => Z ∘ σ)) :=
    (Measure.measurable_map _ hm).comp hg
  rw [Measure.bind_apply hA hg'.aemeasurable,Measure.bind_apply hA hg.aemeasurable]
  apply lintegral_congr_ae
  filter_upwards [hp] with ω hω
  exact congrArg (fun μ : Measure (Config d k) => μ A) (LaneE.prodLaw_isSymmetric hω k σ)

/-- The one-coordinate law of a conditioned product cloud is the original
one-particle density, not the stationary or standardized replacement. -/
theorem prodLaw_eval (k : ℕ) (i : Fin k) {f : Phase d → ℝ} (hp : IsProbDensity f) :
    (prodLaw f k).map (fun Z => Z i) = densMeas f := by
  have := LaneE.densMeas_isProbabilityMeasure hp
  unfold prodLaw
  simpa only [measure_univ,Finset.prod_const_one,one_smul] using
    (Measure.pi_map_eval (fun _ : Fin k => densMeas f) i)

theorem mixtureProduct_eval (π : Measure Ω) {g : Ω → Phase d → ℝ}
    (hp : ∀ᵐ ω ∂π, IsProbDensity (g ω)) (k : ℕ) (i : Fin k)
    (hg : Measurable (fun ω => prodLaw (g ω) k))
    (hm : Measurable (fun ω => densMeas (g ω))) :
    (mixtureProduct π g k).map (fun Z => Z i) = π.bind (fun ω => densMeas (g ω)) := by
  have hi : Measurable (fun Z : Config d k => Z i) := measurable_pi_apply _
  unfold mixtureProduct
  rw [Measure.map_bind hg.aemeasurable hi.aemeasurable]
  ext1 A hA
  have hg' : Measurable (fun ω => (prodLaw (g ω) k).map (fun Z : Config d k => Z i)) :=
    (Measure.measurable_map _ hi).comp hg
  rw [Measure.bind_apply hA hg'.aemeasurable,
    Measure.bind_apply hA hm.aemeasurable]
  exact lintegral_congr_ae (hp.mono (fun ω hω => congrArg
    (fun ν : Measure (Phase d) => ν A) (prodLaw_eval k i hω)))

end KineticRiesz.Impl.LaneH.SlowUltra
