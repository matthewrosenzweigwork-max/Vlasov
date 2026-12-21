module
public import KineticRiesz.Ext.KRT8.Finite

set_option autoImplicit false
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal
namespace KineticRiesz.Pro.T8

open KineticRiesz.Fluct
variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {d k m : ℕ} {q : ℝ} {T : ℝ≥0}

/-- T4 by the two successive approximation limits. First remove the large-radius cutoff
at each fixed smoothing scale. Then let the smoothing index tend to infinity. The maps R
are precisely of the type returned by the tagged response estimate. -/
theorem tagged_of_impulses
    {Z0 : Ω → Fin k → Phase d} {ζ : Ω → C(Icc (0:ℝ) T, Hq d q)}
    (hZ : AEMeasurable Z0 P) (hζ : AEMeasurable ζ P) (hind : IndepFun ζ Z0 P)
    (hg : IsGaussian (P.map ζ))
    (hm : ∀ L : StrongDual ℝ C(Icc (0:ℝ) T, Hq d q), ∫ x, L x ∂P.map ζ = 0)
    (R : Phase d → VelSpace d T m →L[ℝ] TagSpace d T m)
    {C : ℝ} (hC : 0 ≤ C) (hR : Measurable (Function.uncurry fun z J => R z J))
    (hRL : ∀ z J K, ‖R z J - R z K‖ ≤ C * ‖J-K‖)
    (G : ℕ → ℕ → Phase d → C(Icc (0:ℝ) T, Hq d q) →L[ℝ] VelSpace d T m)
    (hG : ∀ n j, Measurable (fun p : Phase d × C(Icc (0:ℝ) T, Hq d q) => G n j p.1 p.2))
    (Y : ℕ → Ω → Fin k → VelSpace d T m) (J : Ω → Fin k → VelSpace d T m)
    (hy : ∀ n i, TendstoInMeasure P (fun j ω => G n j (Z0 ω i) (ζ ω)) atTop (fun ω => Y n ω i))
    (hj : ∀ i, TendstoInMeasure P (fun n ω => Y n ω i) atTop (fun ω => J ω i)) :
    let ab := fun ω i => R (Z0 ω i) (J ω i)
    ∀ᵐ ω ∂P, IsGaussian (condDistrib ab Z0 P (Z0 ω)) ∧
      ∀ L : StrongDual ℝ (Fin k → TagSpace d T m), ∫ x, L x ∂(condDistrib ab Z0 P (Z0 ω)) = 0 := by
  let X (n j : ℕ) (ω : Ω) (i : Fin k) := G n j (Z0 ω i) (ζ ω)
  let F (n j : ℕ) (z : Fin k → Phase d) :
      C(Icc (0:ℝ) T, Hq d q) →L[ℝ] (Fin k → TagSpace d T m) :=
    ContinuousLinearMap.pi fun i => (R (z i)).comp (G n j (z i))
  have hF (n j) : Measurable (fun p : (Fin k → Phase d) × C(Icc (0:ℝ) T, Hq d q) =>
      F n j p.1 p.2) := by
    refine measurable_pi_iff.mpr fun i => ?_
    have hi : Measurable (fun z : Fin k → Phase d => z i) := measurable_pi_apply i
    exact hR.comp ((hi.comp measurable_fst).prodMk
      ((hG n j).comp ((hi.comp measurable_fst).prodMk measurable_snd)))

  let W (n : ℕ) (ω : Ω) (i : Fin k) := R (Z0 ω i) (Y n ω i)
  have h₁ (n : ℕ) :
      TendstoInMeasure P (fun j ω => F n j (Z0 ω) (ζ ω)) atTop (W n) :=
    responses_tendsto (fun z v => R z v) hC hRL Z0 (X := X n) (Y := Y n) (hy n)
  have h₂ : TendstoInMeasure P W atTop (fun ω i => R (Z0 ω i) (J ω i)) :=
    responses_tendsto (fun z v => R z v) hC hRL Z0 (X := Y) (Y := J) hj
  have hW (n) : AEMeasurable (W n) P :=
    (h₁ n).aemeasurable (fun j => (hF n j).comp_aemeasurable (hZ.prodMk hζ))
  exact condGaussian_limit hZ hW (h₂.aemeasurable hW) h₂
    (fun n => tagged_of_linear_limit hZ hζ hind hg hm (F n) (hF n) (h₁ n))

#check tagged_of_impulses
#print axioms tagged_of_impulses
end KineticRiesz.Pro.T8
