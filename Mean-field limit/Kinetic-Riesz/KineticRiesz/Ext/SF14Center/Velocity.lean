module
public import KineticRiesz.Ext.SF14Center.Mean
public import KineticRiesz.Ext.SF14Center.Bound

set_option autoImplicit false
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
namespace KineticRiesz.Pro.Fluct
open KineticRiesz.Fluct
open KineticRiesz.Impl.LaneC.LemPairAux

variable {d : ℕ}

open CenterVel

/-- Centering in the second phase variable preserves a.e. differentiability in the two
velocities. Its derivative on the product probability space costs at most a factor of two. -/
theorem centerSecond_velocity {ρ : Phase d → ℝ} (hρ : IsProbDensity ρ)
    (B : Phase d → Phase d → Pos d) {L : ℝ≥0}
    (hB : LipschitzWith L (Function.uncurry B)) {C : ℝ} (hbd : ∀ z z', ‖B z z'‖ ≤ C)
    {p : ℝ} (hp : 1 < p) :
    let μ := densMeas ρ
    let b := centerSecond ρ B
    (∀ᵐ q ∂(μ.prod μ), DifferentiableAt ℝ
      (fun vv : Pos d × Pos d => b (q.1.1, vv.1) (q.2.1, vv.2)) (q.1.2, q.2.2)) ∧
    AEStronglyMeasurable (Function.uncurry (velPairFDeriv b)) (μ.prod μ) ∧
    eLpNorm (Function.uncurry (velPairFDeriv b)) (ENNReal.ofReal p) (μ.prod μ) ≤
      2 * eLpNorm (Function.uncurry (velPairFDeriv B)) (ENNReal.ofReal p) (μ.prod μ) := by
  intro μ b
  have : IsProbabilityMeasure μ := prob hρ
  have hμ : μ ≪ volume := withDensity_absolutelyContinuous _ _
  obtain ⟨hm,hd⟩ := reg hB hμ
  let F := Function.uncurry (velPairFDeriv B)
  have hder : ∀ᵐ q ∂(μ.prod μ),
      HasFDerivAt (slice b (q.1.1,q.2.1)) ((F - mean μ F) q) (q.1.2,q.2.2) := by
    have hf := (Measure.quasiMeasurePreserving_fst (ν := μ)).ae
      (Measure.ae_ae_of_ae_prod hd)
    filter_upwards [hd, hf] with q hq hy
    exact hq.hasFDerivAt.sub (derivative_mean hρ hB hbd hm q hy)
  have heq : Function.uncurry (velPairFDeriv b) =ᵐ[μ.prod μ] F - mean μ F :=
    hder.mono fun q hq => hq.fderiv
  refine ⟨hder.mono fun q hq => hq.differentiableAt, ?_, ?_⟩
  · exact (hm.sub (meas_mean hm)).aestronglyMeasurable.congr heq.symm
  rw [eLpNorm_congr_ae heq, two_mul]
  exact (eLpNorm_sub_le (ENNReal.one_le_ofReal.2 hp.le)).trans
    (add_le_add le_rfl (bound hm hp.le))

#check centerSecond_velocity
#print axioms centerSecond_velocity

end KineticRiesz.Pro.Fluct
