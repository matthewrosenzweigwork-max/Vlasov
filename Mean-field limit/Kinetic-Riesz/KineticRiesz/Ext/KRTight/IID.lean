module
public import KineticRiesz.Ext.KRTight.Compact
public import KineticRiesz.Ext.KRTight.Moment
public import KineticRiesz.Ext.KRTight.Approx

/-! Uniform tightness of normalized i.i.d. sums in a complex separable Hilbert space. -/
set_option autoImplicit false
@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal
namespace KineticRiesz.Pro.Fluct

theorem centeredSum_tight {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {X : Type} [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
    {g : X → E} (hg : StronglyMeasurable g) {b : ℝ} (hb : ∀ x, ‖g x‖ ≤ b)
    (h0 : ∫ x, g x ∂μ = 0) :
    IsTightMeasureSet (Set.range fun N =>
      (Measure.pi (fun _ : Fin N => μ)).map (centeredSum g N)) := by
  apply tight_of_compact_approx
  intro δ ε hδ hε
  let A := ∫ x, ‖g x‖ ^ 2 ∂μ
  have ha : 0 ≤ A := integral_nonneg (fun _ => sq_nonneg _)
  let R := Real.sqrt ((A + 1) / (ε / 2))
  have hR : 0 < R := by dsimp only [R]; positivity
  have hR' : A ≤ ε / 2 * R^2 := by
    rw [show R^2 = (A + 1) / (ε / 2) from Real.sq_sqrt (by positivity),
      mul_div_cancel₀ _ (by positivity)]
    exact le_add_of_nonneg_right zero_le_one
  obtain ⟨V,hV,hgV⟩ := exists_span_approx μ hg hb (by positivity : 0 < ε / 2 * δ^2)
  let P := ContinuousLinearMap.id ℂ E - V.starProjection
  let K := {x | ‖x‖ ≤ R} ∩ {x | ‖P x‖ ≤ δ}
  have hK : IsClosed K :=
    (isClosed_le continuous_norm continuous_const).inter (isClosed_le P.continuous.norm continuous_const)
  let := FiniteDimensional.proper ℂ V
  let F := Subtype.val '' closedBall (0 : V) R
  refine ⟨K,F,hK,(isCompact_closedBall _ _).image continuous_subtype_val,?_,?_⟩
  · intro x hx
    refine ⟨V.starProjection x,⟨⟨_,V.starProjection_apply_mem x⟩,?_,rfl⟩,?_⟩
    · rw [mem_closedBall,dist_zero_right]
      exact (V.norm_starProjection_apply_le x).trans hx.1
    · rw [dist_eq_norm]
      exact hx.2
  · rintro _ ⟨N,rfl⟩
    have hm : Measurable (centeredSum g N) := by
      have hgm := hg.measurable
      unfold centeredSum
      fun_prop
    rw [Measure.map_apply hm hK.measurableSet.compl]
    let Pₙ := Measure.pi (fun _ : Fin N => μ)
    let G := fun x => P (g x)
    have hG : StronglyMeasurable G := P.continuous.comp_stronglyMeasurable hg
    have hGb (x : X) : ‖G x‖ ≤ b := by
      change ‖g x - V.starProjection (g x)‖ ≤ b
      rw [← Submodule.starProjection_orthogonal_val]
      exact (Submodule.norm_starProjection_apply_le _ _).trans (hb x)
    have hG0 : (∫ x, G x ∂μ) = 0 := by
      rw [show G = (fun x => P (g x)) from rfl, P.integral_comp_comm
        (Integrable.of_bound hg.aestronglyMeasurable b (Eventually.of_forall hb)), h0, map_zero]
    have h1 := centeredSum_tail μ hg hb h0 N hR hR'
    have h2 := centeredSum_tail μ hG hGb hG0 N hδ (show ∫ x, ‖G x‖ ^ 2 ∂μ ≤ ε/2*δ^2 from hgV.le)
    refine le_trans (measure_mono ?_) ((measure_union_le _ _).trans ((add_le_add h1 h2).trans ?_))
    · intro Z hZ
      have he : centeredSum G N Z = P (centeredSum g N Z) := by
        simp only [G,centeredSum,map_smul,map_sum]
      change R < ‖centeredSum g N Z‖ ∨ δ < ‖centeredSum G N Z‖
      rw [he]
      exact or_iff_not_imp_left.mpr fun hR₀ =>
        lt_of_not_ge fun hδ₀ => hZ ⟨le_of_not_gt hR₀,hδ₀⟩
    · rw [← ENNReal.ofReal_add (by positivity) (by positivity), add_halves]

#print axioms centeredSum_tight
end KineticRiesz.Pro.Fluct
