module

public import KineticRiesz.Impl.LaneI.X7gIC3Stress2
public import KineticRiesz.Impl.LaneE.SingIBP
public import KineticRiesz.Impl.LaneA.FieldSmooth
public import KineticRiesz.Impl.LaneH.FieldOffSupport
public import KineticRiesz.Frozen.Shared.rieszFieldSmooth
public import KineticRiesz.Frozen.Shared.rieszForce
public import KineticRiesz.Frozen.Shared.spatialDensity
public import KineticRiesz.Frozen.Shared.Phase

/-!
# X7g IC.3a: `serreStress_props` (source l.8935-8968)

The statement is the QB-approved text of `Workers/I/shared/X7gIC3_stmt_v1.txt` (sha256 13029b93...). Items 1-4 are
`X7gIC3Stress1.posSemidef / support_zero / entry_integrable / trace_integral`, item 5 is `X7gIC3Stress2.weak_div_gen`
with the kernel identified with `rieszFieldSmooth` through the staged `SingIBP.rieszFieldSmooth_eq_integral`.
-/

set_option autoImplicit false

@[expose] public section

namespace KineticRiesz.Impl.LaneI.X7gIC3

open MeasureTheory KineticRiesz KineticRiesz.Impl.LaneI.X7gIC2

theorem serreStress_props {d : ℕ} {s : ℝ} (hs0 : 0 < s) (hsd : s + 1 < d) {f : Phase d → ℝ}
    (hρ0 : ∀ x, 0 ≤ spatialDensity f x) (hρ1 : ContDiff ℝ 1 (spatialDensity f))
    (hρc : HasCompactSupport (spatialDensity f)) :
    (∀ x, (serreStress s (spatialDensity f) x).PosSemidef) ∧
    (∀ x, x ∉ convexHull ℝ (Function.support (spatialDensity f)) →
      serreStress s (spatialDensity f) x = 0) ∧
    (∀ k l, Integrable (fun x => serreStress s (spatialDensity f) x k l)) ∧
    (∫ x, (serreStress s (spatialDensity f) x).trace =
      s * ((1 / 2 : ℝ) * ∫ q : Pos d × Pos d,
        rieszPotential s (q.1 - q.2) * (spatialDensity f q.1 * spatialDensity f q.2))) ∧
    (∀ ψ : Pos d → Pos d, ContDiff ℝ 1 ψ → HasCompactSupport ψ →
      ∫ x, ∑ k, ∑ l, serreStress s (spatialDensity f) x k l *
          fderiv ℝ (fun y => ψ y k) x (EuclideanSpace.single l 1) =
        ∫ x, spatialDensity f x * ∑ k, rieszFieldSmooth s f x k * ψ x k) := by
  have hsd' : s < d := by linarith
  have hd1 : 1 ≤ d := X7gIC3Stress1.hd1_of hs0 hsd'
  have hρ : Continuous (spatialDensity f) := hρ1.continuous
  refine ⟨fun x => X7gIC3Stress1.posSemidef hs0 hsd' hρ hρc hρ0 x,
    fun x hx => X7gIC3Stress1.support_zero x hx,
    fun k l => X7gIC3Stress1.entry_integrable hs0 hsd' hρ hρc k l,
    X7gIC3Stress1.trace_integral hs0 hsd' hρ hρc, ?_⟩
  intro ψ hψ hψc
  have hmain := X7gIC3Stress2.weak_div_gen hs0 hsd hρ hρc hψ hψc
  refine hmain.trans ?_
  refine integral_congr_ae (Filter.Eventually.of_forall (fun x => ?_))
  dsimp only
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  have hint : Integrable (fun y : Pos d => spatialDensity f (x - y) • rieszForce s y) :=
    (KineticRiesz.LaneA.locallyIntegrable_rieszForce hd1 hs0.le hsd).integrable_smul_left_of_hasCompactSupport
      (hρ.comp (continuous_const.sub continuous_id))
      (KineticRiesz.Impl.LaneH.hasCompactSupport_comp_sub hρc x)
  have hE : rieszFieldSmooth s f x k =
      ∫ y, X7gIC3Stress2.akf s k y * spatialDensity f (x - y) := by
    rw [KineticRiesz.Impl.LaneE.SingIBP.rieszFieldSmooth_eq_integral hs0.le hsd hρ1 hρc x]
    have h := (EuclideanSpace.proj (𝕜 := ℝ) k).integral_comp_comm hint
    refine h.symm.trans (integral_congr_ae (Filter.Eventually.of_forall (fun y => ?_)))
    show (spatialDensity f (x - y) • rieszForce s y) k =
      X7gIC3Stress2.akf s k y * spatialDensity f (x - y)
    simp only [rieszForce, X7gIC3Stress2.akf, PiLp.smul_apply, smul_eq_mul]
    rw [div_eq_inv_mul]
    ring
  rw [hE]
  ring

end KineticRiesz.Impl.LaneI.X7gIC3
