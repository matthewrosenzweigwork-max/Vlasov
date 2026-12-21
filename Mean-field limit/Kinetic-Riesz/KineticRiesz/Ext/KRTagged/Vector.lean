module
public import KineticRiesz.Ext.KRTagged.Joint
public import KineticRiesz.Ext.KRT8.Scalar
public import Mathlib.Probability.Distributions.Gaussian.Fernique

/-! Extend C3 to arbitrary complex Schwartz test vectors by the
fixed-time tight approximation argument, with real-valued pairings. -/
set_option autoImplicit false
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Set SchwartzMap BesselPotentialSpace
open scoped NNReal ENNReal
namespace KineticRiesz.Pro.Tagged
open KineticRiesz.Fluct KineticRiesz.Pro.Fluct KineticRiesz.Pro.T8

variable {d m : ℕ} {q : ℝ} {T : ℝ≥0}
  {μ : Measure C(Icc (0:ℝ) T,Hq d q)} [IsProbabilityMeasure μ]
  {K : Pos d → Pos d} {f : ℝ → Phase d → ℝ}
  {Q : (N : ℕ) → Measure (Config d N)} [∀ N, IsProbabilityMeasure (Q N)]
  {X : (N : ℕ) → Config d N → C(Icc (0:ℝ) T, Hq d q)}

def eucl (t : Fin m → Icc (0:ℝ) T) (φ : Fin m → 𝓢(PhaseE d,ℂ))
    (ξ : C(Icc (0:ℝ) T,Hq d q)) : EuclideanSpace ℝ (Fin m) :=
  WithLp.toLp 2 (fieldVector t φ ξ)

theorem eucl_cont (t : Fin m → Icc (0:ℝ) T) (φ : Fin m → 𝓢(PhaseE d,ℂ)) :
    Continuous (eucl (q := q) t φ) :=
  (PiLp.continuous_toLp _ _).comp (fieldVector_cont _ _)

theorem eucl_smul (t : Fin m → Icc (0:ℝ) T) (φ : Fin m → 𝓢(PhaseE d,ℂ))
    (r : ℝ) (ξ : C(Icc (0:ℝ) T,Hq d q)) : eucl t φ (r • ξ) = r • eucl t φ ξ := by
  ext i
  change (r • (((ξ (t i) : Hq d q) : 𝓢'(PhaseE d,ℂ)) (φ i))).re = _
  simp [eucl,fieldVector,KineticRiesz.Fluct.pairing]

theorem eucl_add (t : Fin m → Icc (0:ℝ) T) (φ : Fin m → 𝓢(PhaseE d,ℂ))
    (ξ η : C(Icc (0:ℝ) T,Hq d q)) : eucl t φ (ξ + η) = eucl t φ ξ + eucl t φ η := by
  ext i
  simp [eucl,fieldVector,KineticRiesz.Fluct.pairing]

theorem eucl_gaussian
    (hft : ∀ t : Icc (0:ℝ) T, IsProbDensity (f t))
    (hX : ∀ N Z t φ, ((X N Z t : Hq d q) : 𝓢'(PhaseE d, ℂ)) φ = empFluct K f T N Z t φ)
    (hat : ∀ N t, AEMeasurable (fun Z => particlePath (newtonField K) T Z t) (Q N))
    (hct : ∀ t : Icc (0:ℝ) T,
      ContiguousTo (fun N => lawAt (newtonField K) T (Q N) t) (fun N => prodLaw (f t) N))
    (h : TendstoInDistribution X atTop id Q μ)
    (t : Fin m → Icc (0:ℝ) T) (φ : Fin m → 𝓢(PhaseE d,ℂ))
    (hc : ∀ (g : Fin m → Phase d → ℝ) (hg : ∀ i, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (g i))
        (hgc : ∀ i, HasCompactSupport (g i)),
        ∃ A, μ.map (eucl t (fun i => realTest (g i) (hg i) (hgc i))) =
          multivariateGaussian 0 A) :
    IsGaussian (μ.map (eucl t φ)) ∧ ∀ L : StrongDual ℝ (EuclideanSpace ℝ (Fin m)),
      ∫ x, L x ∂μ.map (eucl t φ) = 0 := by
  choose u hu huc hlim using fun i : Fin m =>
    schwartz_approximation (t i) (φ i) (hft _) hX (fun N => hat N _) (hct _)
  let ψ := fun (j : ℕ) (i : Fin m) => realTest (u i j) (hu i j) (huc i j)
  have ht : TendstoInMeasure μ (fun j => fieldVector t (ψ j)) atTop (fieldVector t φ) := by
    rw [tendstoInMeasure_iff_norm]
    refine finite_tail (μ := fun _ => μ) (X := fun _ => fieldVector t φ)
      (Y := fun j => fieldVector t (ψ j)) ?_
    intro i
    simpa only [Real.norm_eq_abs,fieldVector,ψ] using! tendstoInMeasure_iff_norm.mp (hlim i le_rfl μ h)
  have hv := ht.tendstoInDistribution_of_aemeasurable
    (fun j => (fieldVector_cont _ _).aemeasurable) (fieldVector_cont _ _).aemeasurable
  refine gaussian_limit (hv.continuous_comp (PiLp.continuous_toLp 2 (fun _ : Fin m => ℝ))) ?_
  intro j
  obtain ⟨A,hA⟩ := hc (fun i => u i j) (fun i => hu i j) (fun i => huc i j)
  change IsGaussian (μ.map (eucl t (ψ j))) ∧ ∀ L : StrongDual ℝ (EuclideanSpace ℝ (Fin m)),
    ∫ x, L x ∂μ.map (eucl t (ψ j)) = 0
  change μ.map (eucl t (ψ j)) = _ at hA
  rw [hA]
  refine ⟨inferInstance,fun L => ?_⟩
  rw [L.integral_comp_id_comm IsGaussian.integrable_id, integral_id_multivariateGaussian, map_zero]

#print axioms eucl_gaussian
end KineticRiesz.Pro.Tagged
