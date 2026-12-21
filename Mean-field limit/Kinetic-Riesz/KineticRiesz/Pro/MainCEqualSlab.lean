module
public import KineticRiesz.Pro.MainCEqualRaw
public import KineticRiesz.Pro.MainCJointCost
set_option autoImplicit false
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
namespace KineticRiesz.Pro.MainC.Equal
open KineticRiesz.LaneC.Sec2 KineticRiesz.Impl.LaneC.LemPairAux
open KineticRiesz.Impl.LaneB.Vacuum KineticRiesz.Impl.LaneB.LemStats
open KineticRiesz.Exponents KineticRiesz.Impl.LaneD.PairParams
open KineticRiesz.Impl.LaneE.Criterion KineticRiesz.Impl.LaneC.PairFlow

variable {d N : ℕ} {K : Pos d → Pos d} {w f₀ : Phase d → ℝ}
    {f : ℝ → Phase d → ℝ} {Φ : ℝ → Phase d → Phase d}
    {χ : Pos d → ℝ} {ψ : ℝ → ℝ} {r b l R h t : ℝ}
    {Q : ℝ → Phase d × Phase d → ℝ → Phase d × Phase d} {T : ℝ≥0}
    {U : ℝ × Phase d × Phase d → ℝ}

theorem raw_slab (hK : Measurable K) (hR : Measurable (KR K χ R))
    (hU : LocallyLipschitzOn (Icc (0:ℝ) T ×ˢ univ) U) :
    Measurable (fun p : ℝ × Phase d × Phase d =>
      raw K χ R U (projIcc 0 (T:ℝ) T.2 p.1) p.2.1 p.2.2) := by
  let π := fun t : ℝ => (projIcc 0 (T:ℝ) T.2 t : ℝ)
  have hπ : Continuous π := continuous_subtype_val.comp continuous_projIcc
  let G := fun (z : ℝ × Pos d × Pos d) (v : Pos d × Pos d) =>
    U (π z.1,(z.2.1,v.1),(z.2.2,v.2))
  have hG : Continuous (Function.uncurry G) :=
    hU.continuousOn.comp_continuous
      (show Continuous fun p : (ℝ × Pos d × Pos d) × Pos d × Pos d =>
        (π p.1.1,(p.1.2.1,p.2.1),(p.1.2.2,p.2.2)) by fun_prop)
      (fun p => ⟨(projIcc 0 (T:ℝ) T.2 p.1.1).2,mem_univ _⟩)
  have hV : Measurable (fun p : ℝ × Phase d × Phase d => velocity U (π p.1) p.2) :=
    (measurable_fderiv_with_param ℝ hG).comp (by fun_prop :
      Measurable fun p : ℝ × Phase d × Phase d =>
        ((p.1,p.2.1.1,p.2.2.1),(p.2.1.2,p.2.2.2)))
  have h1 := (hK.sub hR).comp (by fun_prop :
    Measurable fun p : ℝ × Phase d × Phase d => p.2.1.1-p.2.2.1)
  have h2 := (hK.sub hR).comp (by fun_prop :
    Measurable fun p : ℝ × Phase d × Phase d => p.2.2.1-p.2.1.1)
  exact isBoundedBilinearMap_apply.continuous.measurable.comp
    (hV.prodMk (h1.prodMk h2))

theorem mean_slab (hf₀ : IsLengthAdmissible w f₀) (hsol : IsWeightedCharSol K w f₀ T f Φ)
    {E : ℝ → Phase d → Phase d → ℝ}
    (he : Measurable (fun p : ℝ × Phase d × Phase d =>
      E (projIcc 0 (T:ℝ) T.2 p.1) p.2.1 p.2.2)) :
    Measurable (fun t : ℝ => pairMean (densMeas (f (projIcc 0 (T:ℝ) T.2 t)))
      (E (projIcc 0 (T:ℝ) T.2 t))) := by
  let π := fun t : ℝ => (projIcc 0 (T:ℝ) T.2 t : ℝ)
  let Ψ := fun (t : ℝ) z => Φ (π t) z
  have hΨ : Measurable (Function.uncurry Ψ) := by
    apply measurable_uncurry_of_continuous_of_measurable
    · intro z
      have hc : ContinuousOn (fun t => Φ t z) (Icc 0 (T : ℝ)) :=
        fun t ht => (hsol.flow_ode z t ht).continuousWithinAt
      exact hc.comp_continuous (continuous_subtype_val.comp continuous_projIcc)
        (fun t => (projIcc 0 (T : ℝ) T.2 t).2)
    · intro t
      exact (hsol.flow_continuous _ (projIcc 0 (T : ℝ) T.2 t).2).measurable
  have h₀ := prob_initial hf₀
  let G := fun p : ℝ × Phase d × Phase d =>
    E (π p.1) (Ψ p.1 p.2.1) (Ψ p.1 p.2.2)
  have hg : Measurable G := he.comp (measurable_fst.prodMk
    ((hΨ.comp (measurable_fst.prodMk measurable_snd.fst)).prodMk
      (hΨ.comp (measurable_fst.prodMk measurable_snd.snd))))
  have eq : (fun t => pairMean (densMeas (f (π t))) (E (π t))) =
      fun t => ∫ z, G (t,z) ∂(densMeas f₀).prod (densMeas f₀) := by
    funext t
    have ht := (projIcc 0 (T : ℝ) T.2 t).2
    have := isProbabilityMeasure_densMeas_sol hf₀ hsol ht
    have hmp := (law_flow hsol ht).prod (law_flow hsol ht)
    unfold pairMean
    change (∫ z, Function.uncurry (E (π t)) z
      ∂(densMeas (f (projIcc 0 (T:ℝ) T.2 t))).prod (densMeas (f (projIcc 0 (T:ℝ) T.2 t)))) = _
    rw [← hmp.map_eq]
    have hm : Measurable (Function.uncurry (E (π t))) :=
      he.comp (measurable_const.prodMk measurable_id)
    exact integral_map hmp.measurable.aemeasurable hm.aestronglyMeasurable
  rw [eq]
  exact hg.stronglyMeasurable.integral_prod_right'.measurable

theorem sameDev_slab (N : ℕ) (hf₀ : IsLengthAdmissible w f₀) (hsol : IsWeightedCharSol K w f₀ T f Φ)
    {E : ℝ → Phase d → Phase d → ℝ}
    (he : Measurable (fun p : ℝ × Phase d × Phase d =>
      E (projIcc 0 (T:ℝ) T.2 p.1) p.2.1 p.2.2)) :
    Measurable (fun p : ℝ × Config d N =>
      sameDev (densMeas (f (projIcc 0 (T:ℝ) T.2 p.1)))
        (E (projIcc 0 (T:ℝ) T.2 p.1)) p.2) := by
  have hx (i : Fin N) : Measurable (fun p : ℝ × Config d N => p.2 i) :=
    (measurable_pi_apply i).comp measurable_snd
  unfold sameDev ustat
  exact (measurable_const.mul (measurable_const.mul (Finset.measurable_sum _ fun (r : Fin N × Fin N) _ =>
    he.comp (measurable_fst.prodMk ((hx r.1).prodMk (hx r.2)))))).sub
    (measurable_const.mul ((mean_slab hf₀ hsol he).comp measurable_fst))

#print axioms raw_slab
#print axioms sameDev_slab
end KineticRiesz.Pro.MainC.Equal
