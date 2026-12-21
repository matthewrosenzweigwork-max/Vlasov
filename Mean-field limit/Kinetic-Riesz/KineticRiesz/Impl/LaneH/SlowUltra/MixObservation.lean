module
public import KineticRiesz.Impl.LaneH.SlowUltra.MixProduct
public import KineticRiesz.Impl.LaneH.GavgMeas
public import KineticRiesz.Impl.LaneE.CriterionMeas
public import KineticRiesz.LaneG.FailureKernel
public import KineticRiesz.Frozen.Shared.odeField
public import Mathlib.Probability.Kernel.Composition.IntegralCompProd
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
set_option autoImplicit false
@[expose] public section
noncomputable section
namespace KineticRiesz.Impl.LaneH.SlowUltra
open MeasureTheory Set KineticRiesz Filter ProbabilityTheory Topology
open KineticRiesz.Impl.LaneE.Criterion KineticRiesz.Impl.LaneG.Failure KineticRiesz.Impl.LaneH
open scoped ENNReal ContDiff
variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]

/-- Terminal expectation of the original physical flow, with no cutoff at
noncolliding configurations and no restriction on the observation time. -/
def particleTestAt (s : ℝ) {T : ℝ} (hT : 0 ≤ T) (φ : Phase d → ℝ)
    (N : ℕ) (Z : Config d N) : ℝ :=
  if h : 0 < N then φ (particlePath (odeField s 1) T Z ⟨T,hT,le_rfl⟩ ⟨0,h⟩) else 0

theorem particleTestAt_measurable {s T : ℝ} (hs : 0 ≤ s) (hT : 0 ≤ T)
    {φ : Phase d → ℝ} (hφ : Measurable φ) (N : ℕ) :
    Measurable (particleTestAt s hT φ N) := by
  change Measurable (fun Z : Config d N => particleTestAt s hT φ N Z)
  by_cases hN : 0 < N
  · simp only [particleTestAt,dite_eq_left hN]
    obtain ⟨C,-,hC⟩ := kernelBounds_rieszForce (d := d) hs
    have hF : ContDiffOn ℝ 2 (rieszForce (d := d) s) {0}ᶜ := contDiffOn_rieszForce s
    have hm := (measurable_particlePath (N := N) (1/(N : ℝ)) hF hC hs hT).2 ⟨T,hT,le_rfl⟩
    exact hφ.comp ((measurable_pi_apply (⟨0,hN⟩ : Fin N)).comp hm)
  · simpa only [particleTestAt,dite_eq_right hN] using
      (measurable_const : Measurable (fun _ : Config d N => (0 : ℝ)))

theorem particleTestAt_norm {s T : ℝ} (hT : 0 ≤ T)
    {φ : Phase d → ℝ} {R : ℝ} (hR : 0 ≤ R) (hφ : ∀ z, ‖φ z‖ ≤ R)
    (N : ℕ) (Z : Config d N) : ‖particleTestAt s hT φ N Z‖ ≤ R := by
  by_cases hN : 0 < N
  · simp only [particleTestAt,dite_eq_left hN]; exact hφ _
  · simpa only [particleTestAt,dite_eq_right hN,norm_zero] using hR

def productMeanAt (s : ℝ) {T : ℝ} (hT : 0 ≤ T) (φ f : Phase d → ℝ)
    (N : ℕ) : ℝ := ∫ Z, particleTestAt s hT φ N Z ∂(prodLaw f N)

theorem productMeanAt_measurable {s T : ℝ} (hs : 0 ≤ s) (hT : 0 ≤ T)
    {φ : Phase d → ℝ} (hφ : Measurable φ) {g : Ω → Phase d → ℝ}
    (hm : Measurable (Function.uncurry g)) (N : ℕ) :
    Measurable (fun w => productMeanAt s hT φ (g w) N) := by
  let K : Kernel Ω (Config d N) := ⟨fun w => prodLaw (g w) N,measurable_pi_densMeas hm N⟩
  exact ((particleTestAt_measurable hs hT hφ N).stronglyMeasurable.integral_kernel (κ := K)).measurable

theorem productMeanAt_norm {s T : ℝ} (hT : 0 ≤ T)
    {φ : Phase d → ℝ} {R : ℝ} (hR : 0 ≤ R) (hφ : ∀ z, ‖φ z‖ ≤ R)
    {f : Phase d → ℝ} (hf : IsProbDensity f) (N : ℕ) :
    ‖productMeanAt s hT φ f N‖ ≤ R := by
  have := LaneE.prodLaw_isProbabilityMeasure hf N
  simpa [productMeanAt] using (norm_integral_le_of_norm_le_const (μ := prodLaw f N)
    (ae_of_all _ (particleTestAt_norm (s := s) hT hR hφ N)))

/-- Bounded convergence over the *fixed* parameter law. The limiting
expectation does not require measurable selection of continuum solutions. -/
theorem mixtureProduct_observation_limit {s T : ℝ} (hs : 0 ≤ s) (hT : 0 ≤ T)
    {φ : Phase d → ℝ} (hφ : Measurable φ) {R : ℝ} (hR : 0 ≤ R)
    (hφR : ∀ z, ‖φ z‖ ≤ R) (π : Measure Ω) [IsProbabilityMeasure π]
    {g : Ω → Phase d → ℝ} (hm : Measurable (Function.uncurry g))
    (hp : ∀ᵐ w ∂π, IsProbDensity (g w)) {M : Ω → ℝ}
    (hM : ∀ᵐ w ∂π, Tendsto (productMeanAt s hT φ (g w)) atTop (𝓝 (M w))) :
    AEMeasurable M π ∧
      Tendsto (fun N => ∫ Z, particleTestAt s hT φ N Z ∂(mixtureProduct π g N))
        atTop (𝓝 (∫ w, M w ∂π)) := by
  have hA (N : ℕ) := productMeanAt_measurable hs hT hφ hm N
  refine ⟨aemeasurable_of_tendsto_metrizable_ae' (fun n => (hA n).aemeasurable) hM,?_⟩
  have hEq (N : ℕ) : (∫ Z, particleTestAt s hT φ N Z ∂(mixtureProduct π g N)) =
      ∫ w, productMeanAt s hT φ (g w) N ∂π := by
    let K : Kernel Ω (Config d N) := ⟨fun w => prodLaw (g w) N,measurable_pi_densMeas hm N⟩
    have := mixtureProduct_probability π hp N (measurable_pi_densMeas hm N)
    have hI : Integrable (particleTestAt s hT φ N) (mixtureProduct π g N) :=
      (integrable_const R).mono' (particleTestAt_measurable hs hT hφ N).aestronglyMeasurable
        (ae_of_all _ (particleTestAt_norm hT hR hφR N))
    have hEq' : (K ∘ₖ Kernel.const Unit π) () = mixtureProduct π g N := rfl
    exact ProbabilityTheory.Kernel.integral_comp (a := ()) (κ := Kernel.const Unit π) (η := K) (hEq'.symm ▸ hI)
  simp_rw [hEq]
  exact tendsto_integral_of_dominated_convergence (fun _ => R)
    (fun N => (hA N).aestronglyMeasurable) (integrable_const R)
    (fun N => hp.mono fun _ hw => productMeanAt_norm hT hR hφR hw N) hM

end KineticRiesz.Impl.LaneH.SlowUltra
