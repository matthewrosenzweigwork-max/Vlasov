module
public import KineticRiesz.Pro.MainCEqualForce
public import KineticRiesz.Pro.MainCEqualDefect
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

open KineticRiesz.Impl.LaneA.ForceC1
attribute [local instance] sigmaFinite_volume_pos isAddHaarMeasure_volume_pos isAddHaarMeasure_volume_phase

/- The full ordered pair contributes once after moving the second
velocity derivative to the first endpoint by exchange symmetry. -/
def part (K : Pos d → Pos d) (χ : Pos d → ℝ) (R : ℝ)
    (U : ℝ × Phase d × Phase d → ℝ) (t : ℝ) (i : Bool) (x y : Phase d) :=
  let v : Phase d := (0,KR K χ R (x.1-y.1))
  if i then spatial U t (x,y) (v,0) else spatial U t (y,x) (0,v)

theorem part_integrable (μ : Measure (Phase d)) [IsProbabilityMeasure μ]
    (hm : Continuous (KR K χ R)) {C D : ℝ} (hC : 0 ≤ C)
    (hl : ∀ p q, |U (t,p)-U (t,q)| ≤ C * ‖p-q‖)
    (hD : ∀ y, ‖KR K χ R y‖ ≤ D) (i : Bool) :
    Integrable (Function.uncurry (part K χ R U t i)) (μ.prod μ) := by
  let F := fun z : Phase d × Phase d => ((0:Pos d),KR K χ R (z.1.1-z.2.1))
  have hF : Continuous F := by unfold F; fun_prop
  have h0 := (norm_nonneg _).trans (hD 0)
  have hZF : ∀ z, ‖F z‖ ≤ D := fun z => max_le (norm_zero.trans_le h0) (hD _)
  have hpart : Measurable (Function.uncurry (part K χ R U t i)) := by
    cases i
    · exact isBoundedBilinearMap_apply.continuous.measurable.comp
        (((measurable_fderiv ℝ U).comp (measurable_const.prodMk measurable_swap)).prodMk
          (measurable_const.prodMk (measurable_const.prodMk hF.measurable)))
    · exact isBoundedBilinearMap_apply.continuous.measurable.comp
        (((measurable_fderiv ℝ U).comp (measurable_const.prodMk measurable_id)).prodMk
          (measurable_const.prodMk (hF.measurable.prodMk measurable_const)))
  refine Integrable.of_bound hpart.aestronglyMeasurable (C*D) (ae_of_all _ fun z => ?_)
  rw [Real.norm_eq_abs]
  cases i
  · exact (spatial_bound hC hl z.swap (0,F z)).trans
      (mul_le_mul_of_nonneg_left (max_le (norm_zero.trans_le h0) (hZF z)) hC)
  · exact (spatial_bound hC hl z (F z,0)).trans
      (mul_le_mul_of_nonneg_left (max_le (hZF z) (norm_zero.trans_le h0)) hC)

theorem partner_ibp {g : Phase d → ℝ} [IsProbabilityMeasure (densMeas g)]
    (hg : ContDiff ℝ 1 g) (hgp : IsProbDensity g)
    (hU : LocallyLipschitzOn (Icc (0:ℝ) T ×ˢ univ) U)
    (ht : t ∈ Icc (0:ℝ) T) {C : ℝ} (hB : ∀ p, |U (t,p)| ≤ C)
    (hd : ∀ᵐ p ∂(densMeas g).prod (densMeas g), DifferentiableAt ℝ U (t,p))
    (hi : ∀ i, Integrable (Function.uncurry (part K χ R U t i))
      ((densMeas g).prod (densMeas g)))
    (hs : Integrable (fun z : Phase d × Phase d =>
      scoreForce (KR K χ R) g z.1 z.2 * symPair U t z.1 z.2) ((densMeas g).prod (densMeas g))) :
    let μ := densMeas g
    Integrable (Function.uncurry (partnerDeriv K χ R U t)) (μ.prod μ) ∧
    pairMean μ (partnerDeriv K χ R U t) =
      -(∫ z, scoreForce (KR K χ R) g z.1 z.2 * symPair U t z.1 z.2 ∂μ.prod μ) := by
  intro μ
  let A := Function.uncurry (part K χ R U t true)
  let B := Function.uncurry (part K χ R U t false)
  have hA : Integrable A (μ.prod μ) := hi true
  have hB' : Integrable B (μ.prod μ) := hi false
  have hswap : Integrable (fun z => B z.swap) (μ.prod μ) :=
    Measure.measurePreserving_swap.integrable_comp_of_integrable hB'
  have he : Function.uncurry (partnerDeriv K χ R U t) = fun z => A z + B z.swap := by
    funext z
    let v : Phase d := (0,KR K χ R (z.1.1-z.2.1))
    let w : Phase d := (0,KR K χ R (z.2.1-z.1.1))
    change fderiv ℝ U (t,z) (0,v,w) =
      fderiv ℝ U (t,z) (0,v,0) + fderiv ℝ U (t,z) (0,0,w)
    rw [← map_add]
    simp [Prod.mk_add_mk]
  rw [pairMean,he]
  refine ⟨hA.add hswap,?_⟩
  have hAB : Integrable (fun z => A z + B z) (μ.prod μ) := hA.add hB'
  have hb : (∫ z, B z.swap ∂μ.prod μ) = ∫ z, B z ∂μ.prod μ := by
    rw [integral_prod _ hswap,integral_prod_symm _ hB']
    rfl
  have hi' : Integrable (fun z => B z.swap) (μ.prod μ) := hswap
  rw [integral_add hA hi',hb,← integral_add hA hB',integral_prod_symm _ hAB,
    integral_prod_symm _ hs,← integral_neg]
  have hd' : ∀ᵐ y ∂μ, ∀ᵐ x ∂μ, DifferentiableAt ℝ U (t,x,y) ∧ DifferentiableAt ℝ U (t,y,x) :=
    Measure.ae_ae_of_ae_prod ((ae_swap_of_ae hd).and hd)
  apply integral_congr_ae
  filter_upwards [hd',hAB.prod_left_ae,hs.prod_left_ae] with y hy hy' hy''
  let V := fun x => symPair U t x y
  let c := fun x => KR K χ R (x-y.1)
  have hV : LocallyLipschitz V := symPair_lip hU ht _
  have hvi : Integrable V μ := Integrable.of_bound hV.continuous.aestronglyMeasurable (C+C)
    (ae_of_all _ fun x => (Real.norm_eq_abs _).trans_le
      ((abs_add_le _ _).trans (add_le_add (hB _) (hB _))))
  have hder : (fun x => fderiv ℝ V x (0,c x.1)) =ᵐ[μ] fun x => A (x,y) + B (x,y) := by
    filter_upwards [hy] with x hx
    exact symPair_fderiv hx.1 hx.2 _
  have hsc (x) : scoreForce (KR K χ R) g x y = fderiv ℝ g x (0,c x.1) / g x :=
    score_inner hg hgp.1 x _
  simp only [hsc] at hy'' ⊢
  exact (integral_congr_ae hder.symm).trans (velocity_ibp hg hgp hV hvi c
    (hy'.congr hder.symm) hy'')

#print axioms partner_ibp
end KineticRiesz.Pro.MainC.Equal
