module
public import KineticRiesz.Pro.MainCAE
public import KineticRiesz.Pro.MainCTransfer

/-! Transfer of characteristic regularity to both the primitive and
its projection against the transported density. -/
set_option autoImplicit false
@[expose] public section
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal
namespace KineticRiesz.Pro.MainC
open KineticRiesz.Impl.LaneE.Criterion

variable {d : ℕ} {K : Pos d → Pos d} {w f₀ : Phase d → ℝ}
    {f : ℝ → Phase d → ℝ} {Φ : ℝ → Phase d → Phase d} {T : ℝ≥0}
    {U : ℝ × Phase d × Phase d → ℝ} {C : ℝ}

variable {Z : Icc (0 : ℝ) T → Icc (0 : ℝ) T → Phase d → Phase d}
    {L M : ℝ≥0}

theorem prob_initial (hf₀ : IsLengthAdmissible w f₀) : IsProbabilityMeasure (densMeas f₀) := by
  constructor
  rw [densMeas, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal hf₀.1.2.1 (Filter.Eventually.of_forall hf₀.1.1),
    hf₀.1.2.2, ENNReal.ofReal_one]

theorem law_flow (hsol : IsWeightedCharSol K w f₀ T f Φ) {t : ℝ} (ht : t ∈ Icc (0:ℝ) T) :
    MeasurePreserving (Φ t) (densMeas f₀) (densMeas (f t)) :=
  ⟨(hsol.flow_continuous t ht).measurable,hsol.pushforward t ht⟩

theorem proj_along (hf₀ : IsLengthAdmissible w f₀) (hsol : IsWeightedCharSol K w f₀ T f Φ)
    (hU : LocallyLipschitzOn (Icc (0:ℝ) T ×ˢ univ) U)
    {t : ℝ} (ht : t ∈ Icc (0:ℝ) T) (p : Phase d × Phase d) :
    along Φ (project (fun t => densMeas (f t)) U) (t,p) =
      project (fun _ => densMeas f₀) (along Φ U) (t,p) := by
  have := prob_initial hf₀
  have hmc : Continuous (fun z => U (t,z)) := hU.continuousOn.comp_continuous
    (continuous_const.prodMk continuous_id) (fun z => ⟨ht,mem_univ _⟩)
  exact (recenter_map (law_flow hsol ht) (V := fun z => U (t,z)) hmc.measurable p.1 p.2).symm

theorem pair_regular_project
    (hf₀ : IsLengthAdmissible w f₀) (hsol : IsWeightedCharSol K w f₀ T f Φ)
    (hZ : IsVlasovTwoTimeFlowOn K T (fun t : Icc (0 : ℝ) T => f t) Z)
    (hL : ∀ t ∈ Icc (0:ℝ) T, LipschitzWith L (vlasovForce K (f t)))
    (hM : ∀ t ∈ Icc (0:ℝ) T, ∀ x, ‖vlasovForce K (f t) x‖ ≤ M)
    (h : PairBound T (along Φ U) C) :
    LocallyLipschitzOn (Icc (0:ℝ) T ×ˢ univ) U ∧
    LocallyLipschitzOn (Icc (0:ℝ) T ×ˢ univ) (project (fun t => densMeas (f t)) U) := by
  have := prob_initial hf₀
  let W := fun p : ℝ × Phase d =>
    Z ⟨0, left_mem_Icc.2 T.2⟩ (projIcc 0 (T:ℝ) T.2 p.1) p.2
  have hW : LocallyLipschitz W := inverse_lip hZ hL hM
  have hi (u : ℝ) (hu : u ∈ Icc (0:ℝ) T) (z : Phase d) : Φ u (W (u,z)) = z := by
    have he : projIcc 0 (T:ℝ) T.2 u = ⟨u,hu⟩ := projIcc_of_mem T.2 hu
    simp only [W, he]
    exact (KineticRiesz.Impl.LaneB.Vacuum.Glaeser.twoTime_inverse
      (F := fun t => vlasovForce K (f t)) hL hsol.flow_zero hsol.flow_ode hZ ⟨u,hu⟩ z).2
  have hU := pair_lip_of_pull hW hi h
  have hp := h.projection (densMeas f₀)
  refine ⟨hU, pair_lip_of_pull (C := 4*C) hW hi ?_⟩
  refine ⟨hp.1, ?_, ?_⟩
  · intro t ht z
    rw [proj_along hf₀ hsol hU ht]
    exact hp.2.1 t ht z
  · intro t ht u hu z y
    rw [proj_along hf₀ hsol hU ht, proj_along hf₀ hsol hU hu]
    exact hp.2.2 t ht u hu z y

#print axioms pair_regular_project
end KineticRiesz.Pro.MainC
