module
public import KineticRiesz.Pro.MainCMidR
set_option autoImplicit false
@[expose] public section
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal
namespace KineticRiesz.Pro.MainC
open KineticRiesz.LaneC.Sec2 KineticRiesz.Impl.LaneC.LemFieldderAux
variable {d N : ℕ} {K : Pos d → Pos d} {w f₀ a₀ : Phase d → ℝ}
    {f : ℝ → Phase d → ℝ} {Φ : ℝ → Phase d → Phase d}
    {χ : Pos d → ℝ} {ψ : ℝ → ℝ} {r₀ M δ H α r b h u₀ t ζ : ℝ}
    {T : ℝ≥0} {Zf : Icc (0 : ℝ) T → Icc (0 : ℝ) T → Phase d → Phase d}

open KineticRiesz.Impl.LaneB.Vacuum KineticRiesz.Impl.LaneC.LemPairAux

open KineticRiesz.Exponents KineticRiesz.Impl.LaneE.Criterion KineticRiesz.Impl.LaneB.LemStats
open KineticRiesz.Impl.LaneC.ShiftsAux


section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem rem_vanish {D : E → (E →L[ℝ] ℝ)} (hc : Continuous D) (x : E) :
    HasFDerivAt (fun y => D y (y-x)) (D x) x := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero,Asymptotics.isLittleO_iff]
  intro ε hε
  have ht : Tendsto (fun h => ‖D (x+h) - D x‖) (𝓝 (0:E)) (𝓝 0) := by
    simpa using (((hc.comp ((continuous_const (y := x)).add continuous_id)).continuousAt (x := 0)).tendsto.sub
      (tendsto_const_nhds (x := D x))).norm
  filter_upwards [ht.eventually (gt_mem_nhds hε)] with h hh
  simpa [sub_apply] using ((D (x+h) - D x).le_opNorm h).trans
    (mul_le_mul_of_nonneg_right hh.le (norm_nonneg _))

/-- Freezing the force in the score derivative needs no derivative of
    the score integrand. The difference factors through the velocity increment. -/
theorem rem_freeze {F S : E → ℝ → Pos d} {J : E → ℝ → E →L[ℝ] Pos d}
    (hF : Continuous (Function.uncurry F)) (hS : Continuous (Function.uncurry S))
    (hJ : Continuous (Function.uncurry J))
    (hd : ∀ v u, HasFDerivAt (fun x => F x u) (J v u) v)
    (l t : ℝ) (x : E) (U : E → ℝ) (hu : DifferentiableAt ℝ U x)
    (he : ∀ v, U v = ∫ u in l..t, inner ℝ (F v u) (S v u)) (w : E) :
    fderiv ℝ U x w =
      fderiv ℝ (fun v => ∫ u in l..t, inner ℝ (F x u) (S v u)) x w +
      ∫ u in l..t, inner ℝ (S x u) (J x u w) := by
  let R := fun (v : E) (u a : ℝ) => J (x + a • (v-x)) u
  have hc : Continuous fun q : (E × ℝ) × ℝ => R q.1.1 q.1.2 q.2 :=
    hJ.comp (show Continuous (fun q : (E × ℝ) × ℝ => (x + q.2 • (q.1.1-x),q.1.2)) by fun_prop)
  let M := fun (v : E) (u : ℝ) => ∫ a in (0:ℝ)..1, R v u a
  have hm : Continuous (Function.uncurry M) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hc 0 1
  let P := fun (v : E) (u : ℝ) => (innerSL ℝ (S v u)).comp (M v u)
  have hp : Continuous (Function.uncurry P) :=
    ((innerSL ℝ).continuous.comp hS).clm_comp hm
  let D := fun v => ∫ u in l..t, P v u
  have hD : Continuous D := intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hp l t
  have hi (v) : IntervalIntegrable (P v) volume l t :=
    (hp.comp (continuous_const.prodMk continuous_id)).intervalIntegrable _ _
  have hm' (v : E) (u : ℝ) : M v u (v-x) = F v u - F x u := by
    have hr : Continuous (R v u) := hc.comp ((continuous_const (y := (v,u))).prodMk continuous_id)
    have hder (a : ℝ) : HasDerivAt (fun a : ℝ => F (x + a • (v-x)) u)
        (R v u a (v-x)) a :=
      (hd _ u).comp_hasDerivAt a (by simpa using ((hasDerivAt_id' a).smul_const (v-x)).const_add x)
    unfold M
    rw [ContinuousLinearMap.intervalIntegral_apply (hr.intervalIntegrable _ _),
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun a _ => hder a)
        ((hr.clm_apply continuous_const).intervalIntegrable _ _)]
    simp
  have heq : (fun v => ∫ u in l..t, inner ℝ (F x u) (S v u)) = U - (fun v => D v (v-x)) := by
    funext v
    have hli : Continuous (F v) := hF.comp (continuous_const.prodMk continuous_id)
    have hsi : Continuous (S v) := hS.comp (continuous_const.prodMk continuous_id)
    unfold D
    rw [Pi.sub_apply,he,ContinuousLinearMap.intervalIntegral_apply (hi v),
      ← intervalIntegral.integral_sub ((hli.inner hsi).intervalIntegrable _ _)
        ((show Continuous (fun u => P v u (v-x)) from ((hp.comp ((continuous_const (y := v)).prodMk continuous_id)).clm_apply continuous_const)).intervalIntegrable _ _)]
    refine intervalIntegral.integral_congr fun u _ => ?_
    change _ = _ - inner ℝ (S v u) (M v u (v-x))
    rw [hm' v u,real_inner_comm (F v u - F x u),inner_sub_left]
    ring
  rw [heq,(hu.hasFDerivAt.sub (rem_vanish hD x)).fderiv,sub_apply]
  have heD : D x w = ∫ u in l..t, inner ℝ (S x u) (J x u w) := by
    unfold D
    rw [ContinuousLinearMap.intervalIntegral_apply (hi x)]
    refine intervalIntegral.integral_congr fun u _ => ?_
    change inner ℝ (S x u) (M x u w) = _
    simp [M,R]
  rw [heD,sub_add_cancel]

#print axioms rem_freeze
end
end KineticRiesz.Pro.MainC
