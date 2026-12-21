module
public import KineticRiesz.Ext.SF14Center.Reg

set_option autoImplicit false
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
namespace KineticRiesz.Pro.Fluct
open KineticRiesz.Fluct
open KineticRiesz.Impl.LaneC.LemPairAux

variable {d : ℕ}

namespace CenterVel

/-- Differentiate only the free velocity of the mean. Lipschitz domination suffices even
when pointwise differentiability holds only for almost every phase pair. -/
theorem derivative_mean {ρ : Phase d → ℝ} (hρ : IsProbDensity ρ)
    {B : Phase d → Phase d → Pos d} {L : ℝ≥0} (hB : LipschitzWith L (Function.uncurry B))
    {C : ℝ} (hbd : ∀ z z', ‖B z z'‖ ≤ C)
    (hm : Measurable (Function.uncurry (velPairFDeriv B))) (q : Phase d × Phase d)
    (hd : ∀ᵐ y ∂densMeas ρ, DifferentiableAt ℝ (slice B (q.1.1, y.1)) (q.1.2,y.2)) :
    HasFDerivAt (fun v : Pos d × Pos d => ∫ y, ρ y • B (q.1.1, v.1) y)
      (mean (densMeas ρ) (Function.uncurry (velPairFDeriv B)) q) (q.1.2, q.2.2) := by
  let μ := densMeas ρ
  have : IsProbabilityMeasure μ := prob hρ
  let v₀ := (q.1.2,q.2.2)
  let G (v : Pos d × Pos d) (y : Phase d) := B (q.1.1,v.1) y
  let Dg (y : Phase d) := (velPairFDeriv B q.1 y).comp (P d)
  have hG (v) : AEStronglyMeasurable (G v) μ :=
    (hB.continuous.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
  have hi : Integrable (G v₀) μ := (integrable_const C).mono' (hG v₀)
    (ae_of_all _ fun y => hbd _ _)
  have hDg : AEStronglyMeasurable Dg μ :=
    ((meas_comp_P hm).comp measurable_prodMk_left).aestronglyMeasurable
  have hl : ∀ᵐ y ∂μ, ∀ v ∈ (univ : Set (Pos d × Pos d)),
      ‖G v y - G v₀ y‖ ≤ (L : ℝ) * ‖v - v₀‖ := by
    refine ae_of_all _ fun y v _ => ?_
    rw [← dist_eq_norm, ← dist_eq_norm]
    refine (hB.dist_le_mul ((q.1.1,v.1),y) ((q.1.1,v₀.1),y)).trans ?_
    simp only [Prod.dist_eq, dist_self, max_eq_right dist_nonneg, max_eq_left dist_nonneg]
    exact mul_le_mul_of_nonneg_left (le_max_left _ _) L.coe_nonneg
  have hdg : ∀ᵐ y ∂μ, HasFDerivAt (fun v => G v y) (Dg y) v₀ := by
    filter_upwards [hd] with y hy
    have hp : HasFDerivAt (fun v : Pos d × Pos d => (v.1,y.2)) (P d) v₀ :=
      hasFDerivAt_fst.prodMk (hasFDerivAt_const _ _)
    exact hy.hasFDerivAt.comp v₀ hp
  have hh := (hasFDerivAt_integral_of_dominated_loc_of_lip' (μ := μ)
    (F := G) (F' := Dg) (x₀ := v₀) (bound := fun _ => (L : ℝ)) univ_mem
      (fun x _ => hG x) hi hDg hl (integrable_const _) hdg).2
  have heq : (fun v => ∫ y, G v y ∂μ) =
      (fun v : Pos d × Pos d => ∫ y, ρ y • B (q.1.1, v.1) y) := by
    funext v
    unfold μ densMeas
    rw [integral_withDensity_eq_integral_toReal_smul₀
      hρ.2.1.aemeasurable.ennreal_ofReal (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
    exact integral_congr_ae (ae_of_all _ fun y => by simp only [G, ENNReal.toReal_ofReal (hρ.1 y)])
  rw [heq] at hh
  exact hh

end CenterVel
end KineticRiesz.Pro.Fluct
