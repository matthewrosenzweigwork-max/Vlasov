module
public import KineticRiesz.Ext.KRImpulse.Concrete
public import KineticRiesz.Ext.KRImpulse.Map
public import KineticRiesz.Ext.KRImpulse.Bound
public import KineticRiesz.Ext.KRTag.DevN
public import KineticRiesz.Ext.KRField.Slutsky

set_option autoImplicit false
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Set SchwartzMap BesselPotentialSpace
open scoped ENNReal NNReal
namespace KineticRiesz.Pro.Tagged
open KineticRiesz.Fluct KineticRiesz.Pro.Fluct
variable {d k m : ℕ} {q : ℝ} {T : ℝ≥0}
  {K : Pos d → Pos d} {f : ℝ → Phase d → ℝ} {f₀ : Phase d → ℝ}
  {Zf : Icc (0:ℝ) T → Icc (0:ℝ) T → Phase d → Phase d}
  {s CK : ℝ} {tν : Fin m → ℝ}
variable {μ : Measure C(Icc (0:ℝ) T, Hq d q)} [IsProbabilityMeasure μ]
  {ζN : (n : ℕ) → Config d (k+n) → C(Icc (0:ℝ) T, Hq d q)}

variable {I : (Config d k × C(Icc (0:ℝ) T, Hq d q)) → (Fin k → VelSpace d T m)} {R : Phase d → VelSpace d T m →L[ℝ] TagSpace d T m} {C : ℝ}
def predicted (R : Phase d → VelSpace d T m →L[ℝ] TagSpace d T m)
    (z : Config d k) (u : (Fin k → VelSpace d T m)) : (Fin k → TagSpace d T m) := fun i => R (z i) (u i)

theorem predicted_meas (hR : Measurable (Function.uncurry fun z v => R z v)) :
    Measurable (Function.uncurry (predicted (k := k) R)) := by
  refine Measurable.of_eval fun i => ?_
  exact hR.comp (show Measurable fun p : Config d k × (Fin k → VelSpace d T m) => (p.1 i,p.2 i) by fun_prop)

theorem predicted_lip (hC : 0 ≤ C)
    (hl : ∀ z v w, ‖R z v - R z w‖ ≤ C * ‖v-w‖)
    (z : Config d k) (v w : (Fin k → VelSpace d T m)) :
    dist (predicted R z v) (predicted R z w) ≤ C * dist v w := by
  rw [dist_eq_norm,dist_eq_norm]
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => ?_
  exact (hl _ _ _).trans (mul_le_mul_of_nonneg_left (norm_le_pi_norm (v-w) i) hC)

theorem predicted_limit (hf : IsProbDensity f₀)
    (hX : letI := fun N => LaneE.prodLaw_isProbabilityMeasure hf N
      TendstoInDistribution (fun n Z => (obs k ζN n Z,impulses k K K f T tν n Z)) atTop
        (fun x => (x,I x)) (fun n => prodLaw f₀ (k+n)) ((prodLaw f₀ k).prod μ))
    (hC : 0 ≤ C) (hm : Measurable (Function.uncurry fun z v => R z v))
    (hl : ∀ z v w, ‖R z v - R z w‖ ≤ C * ‖v-w‖) :
    letI := fun N => LaneE.prodLaw_isProbabilityMeasure hf N
    TendstoInDistribution (fun n Z => (labels k n Z,ζN n Z,
        predicted R (labels k n Z) (impulses k K K f T tν n Z))) atTop
      (fun x => (x.1,x.2,predicted R x.1 (I x)))
      (fun n => prodLaw f₀ (k+n)) ((prodLaw f₀ k).prod μ) := by
  haveI := fun N => LaneE.prodLaw_isProbabilityMeasure hf N
  exact map_response hX (μ := prodLaw f₀ k) (fun n => labels_map hf k n)
    (predicted R) (predicted_meas hm) hC (predicted_lip hC hl)

#print axioms predicted_limit
end KineticRiesz.Pro.Tagged
