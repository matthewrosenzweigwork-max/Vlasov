module
public import KineticRiesz.Pro.MainCPairAE
public import KineticRiesz.Pro.MainCPull

/-! The Vlasov material derivative of a pair kernel is measurable at
each time and agrees with differentiation on characteristics. -/
set_option autoImplicit false
@[expose] public section
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal
namespace KineticRiesz.Pro.MainC
open KineticRiesz.Impl.LaneE.Criterion

variable {d : ℕ} {K : Pos d → Pos d} {w f₀ : Phase d → ℝ}
    {f : ℝ → Phase d → ℝ} {Φ : ℝ → Phase d → Phase d} {T : ℝ≥0}
    {U : ℝ × Phase d × Phase d → ℝ} {C : ℝ}

noncomputable def pairMean (K : Pos d → Pos d) (g : Phase d → ℝ)
    (z : Phase d × Phase d) : Phase d × Phase d :=
  ((z.1.2, vlasovForce K g z.1.1), (z.2.2, vlasovForce K g z.2.1))

noncomputable def pairM (K : Pos d → Pos d) (f : ℝ → Phase d → ℝ)
    (U : ℝ × Phase d × Phase d → ℝ) (t : ℝ) (z : Phase d × Phase d) : ℝ :=
  fderiv ℝ U (t,z) (1,pairMean K (f t) z)

theorem pairM_meas {t : ℝ} (h : Continuous (vlasovForce K (f t)))
    (U : ℝ × Phase d × Phase d → ℝ) : Measurable (pairM K f U t) := by
  have hm : Continuous (pairMean K (f t)) := by unfold pairMean; fun_prop
  have h1 : Measurable fun p : Phase d × Phase d =>
      (fderiv ℝ U (t,p), ((1:ℝ),pairMean K (f t) p)) :=
    ((measurable_fderiv ℝ U).comp (measurable_const.prodMk measurable_id)).prodMk
      (measurable_const.prodMk hm.measurable)
  exact isBoundedBilinearMap_apply.continuous.measurable.comp h1

theorem lift_deriv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {l r t : ℝ} {γ : ℝ → E} {U : ℝ × E → ℝ} {v : E}
    (ht : t ∈ Ioo l r)
    (hdiff : DifferentiableAt ℝ U (t,γ t))
    (hder : HasDerivWithinAt γ v (Icc l r) t) :
    HasDerivAt (fun u => U (u,γ u)) (fderiv ℝ U (t,γ t) (1,v)) t := by
  have hp : HasDerivAt (fun u => (u,γ u)) (1,v) t :=
    HasDerivAt.prodMk (hasDerivAt_id' t) (hder.hasDerivAt (Icc_mem_nhds ht.1 ht.2))
  exact hdiff.hasFDerivAt.comp_hasDerivAt t hp

theorem along_deriv (hsol : IsWeightedCharSol K w f₀ T f Φ)
    {t : ℝ} (ht : t ∈ Ioo (0:ℝ) T) (p : Phase d × Phase d)
    (hd : DifferentiableAt ℝ U (t,Φ t p.1, Φ t p.2)) :
    HasDerivAt (fun u => along Φ U (u,p)) (pairM K f U t (Φ t p.1, Φ t p.2)) t := by
  have ht' := Ioo_subset_Icc_self ht
  exact lift_deriv (γ := fun u => (Φ u p.1, Φ u p.2)) ht hd
    (join_deriv (hsol.flow_ode p.1 t ht') (hsol.flow_ode p.2 t ht') subset_rfl)

#print axioms pairM_meas
#print axioms along_deriv
end KineticRiesz.Pro.MainC
