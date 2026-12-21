module
public import KineticRiesz.Pro.MainCPairM
public import KineticRiesz.Pro.MainCLaw

/-! Projection commutes with the Vlasov material derivative. The
argument differentiates the pullback integrals, never the density. -/
set_option autoImplicit false
@[expose] public section
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal
namespace KineticRiesz.Pro.MainC
open KineticRiesz.Impl.LaneE.Criterion

variable {d : ℕ} {K : Pos d → Pos d} {w f₀ : Phase d → ℝ}
    {f : ℝ → Phase d → ℝ} {Φ : ℝ → Phase d → Phase d} {T : ℝ≥0}
    {U : ℝ × Phase d × Phase d → ℝ} {C : ℝ}

open KineticRiesz.Impl.LaneB.LemStats

theorem recenter_meas {E : Type*} [MeasurableSpace E] {μ : Measure E} [IsProbabilityMeasure μ]
    {V : E × E → ℝ} (hV : Measurable V) :
    Measurable (fun p : E × E => recenter μ (fun x y => V (x,y)) p.1 p.2) := by
  have hm := hV.stronglyMeasurable
  have h1 : StronglyMeasurable (fun y => ∫ x, V (x,y) ∂μ) := hm.integral_prod_left'
  have h2 : StronglyMeasurable (fun x => ∫ y, V (x,y) ∂μ) := hm.integral_prod_right'
  exact ((hV.sub (h1.measurable.comp measurable_snd)).sub
    (h2.measurable.comp measurable_fst)).add measurable_const

theorem pairM_project (hf₀ : IsLengthAdmissible w f₀)
    (hsol : IsWeightedCharSol K w f₀ T f Φ)
    (hF : ∀ u ∈ Icc (0:ℝ) T, Continuous (vlasovForce K (f u)))
    (hU : LocallyLipschitzOn (Icc (0:ℝ) T ×ˢ univ) U)
    (hP : LocallyLipschitzOn (Icc (0:ℝ) T ×ˢ univ) (project (fun t => densMeas (f t)) U))
    (h : PairBound T (along Φ U) C) :
    ∀ᵐ t ∂volume.restrict (Icc (0:ℝ) T),
      ∀ᵐ p ∂(densMeas (f t)).prod (densMeas (f t)),
      pairM K f (project (fun u => densMeas (f u)) U) t p =
        recenter (densMeas (f t)) (fun x y => pairM K f U t (x,y)) p.1 p.2 := by
  have := prob_initial hf₀
  let P := project (fun u => densMeas (f u)) U
  filter_upwards [pair_ae hsol hU,pair_ae hsol hP] with t ht ht'
  have hts := Ioo_subset_Icc_self ht.1
  have := isProbabilityMeasure_densMeas_sol hf₀ hsol hts
  have hmp := law_flow hsol hts
  have hmp2 := hmp.prod hmp
  let V := fun p : Phase d × Phase d => pairM K f U t (Φ t p.1, Φ t p.2)
  have hd : ∀ᵐ p ∂(densMeas f₀).prod (densMeas f₀),
      HasDerivAt (fun u => along Φ U (u,p)) (V p) t := by
    filter_upwards [hmp2.quasiMeasurePreserving.ae ht.2] with p hp
    exact along_deriv hsol ht.1 p hp
  have hproj := (h.deriv_project ht.1 hd).2
  have hm := pairM_meas (hF t hts) U
  have hmP := pairM_meas (hF t hts) P
  have hset := measurableSet_eq_fun hmP (recenter_meas (μ := densMeas (f t)) hm)
  refine (show ∀ᵐ p ∂(densMeas (f t)).prod (densMeas (f t)),
      pairM K f P t p = recenter (densMeas (f t)) (fun x y => pairM K f U t (x,y)) p.1 p.2 from ?_)
  rw [← hmp2.map_eq]
  refine (ae_map_iff hmp2.measurable.aemeasurable hset).mpr ?_
  filter_upwards [hproj, hmp2.quasiMeasurePreserving.ae ht'.2] with p hp hp'
  have he : (fun u => along Φ P (u,p)) =ᶠ[𝓝 t]
      (fun u => project (fun _ => densMeas f₀) (along Φ U) (u,p)) := by
    filter_upwards [Icc_mem_nhds ht.1.1 ht.1.2] with u hu using proj_along hf₀ hsol hU hu p
  have h1 := (along_deriv (U := P) hsol ht.1 p hp').unique (hp.congr_of_eventuallyEq he)
  exact h1.trans (recenter_map hmp hm p.1 p.2)

#print axioms pairM_project
end KineticRiesz.Pro.MainC
