module
public import KineticRiesz.Pro.PrManyConditionalTail

set_option autoImplicit false
@[expose] public section
noncomputable section
namespace KineticRiesz.Pro.PrMany
open MeasureTheory ProbabilityTheory Set
open KineticRiesz.LaneF KineticRiesz.Impl.LaneF
open KineticRiesz.Impl.LaneA.LemEst
open scoped ENNReal NNReal
open KineticRiesz.Pro.Class (Vertex massKept trimmed)

variable {d q n N : ℕ} {hq : 2*q ≤ d} {side : Fin n → Fin q → ℕ} {c u : ℝ}
  {μ h : Phase d → ℝ}

def clippedKinetic (M : ℝ) (z : Phase d) : ℝ :=
  clip M ((1/2:ℝ)*‖z.2‖^2)

theorem clippedKinetic_measurable (M : ℝ) : Measurable (clippedKinetic (d := d) M) :=
  (show Measurable (clip M) from measurable_const.max (measurable_const.min measurable_id)).comp
    (measurable_const.mul (measurable_snd.norm.pow_const 2))

theorem clipped_kinetic_bias (e : Fin N ≃ Vertex side) (U : Config d N)
    (hb : BumpWith q hq c h μ) (hu : 0 < u) (ha : 0 < massKept μ u)
    (hm : ∀ j z, |μ z - μ (z+U j)| ≤ u/2)
    (i : Fin n) (a : GridIdx (side i)) {M : ℝ} (hM : 0 ≤ M) :
    |(∫ Z, clippedKinetic M (vertexOf (hq := hq) e U i a (Z i))
      ∂(prodLaw (trimmed μ u) n)) -
      (∫ z, clippedKinetic M z ∂densMeas μ)| ≤ 2*M*(1-massKept μ u) := by
  let ν := densMeas (trimmed μ u)
  let H := vertexOf (hq := hq) e U i a
  have hν : IsProbabilityMeasure ν := restore_densMeas_isProb (KineticRiesz.Pro.Class.trimmed_spec hb hu ha).1
  have hμ : IsProbabilityMeasure (densMeas μ) :=
    restore_densMeas_isProb ⟨bump_nonneg hb,bump_integrable hb,bump_integral hb⟩
  have hH : Measurable H := (vertexOf_continuous (hq := hq) e U i a).measurable
  have hP : IsProbabilityMeasure (ν.map H) :=
    (Measure.isProbabilityMeasure_map_iff hH.aemeasurable).2 hν
  have he := integral_bias_of_prob_dom (ν.map H) (densMeas μ) ha.le (KineticRiesz.Pro.Class.mass_bounds hb hu).2.le
    (one_trim_vertex_dom e U hb hu ha hm i a) (clippedKinetic_measurable M)
    (fun z => clip_bound hM ((1/2:ℝ)*‖z.2‖^2))
  rw [integral_map hH.aemeasurable (clippedKinetic_measurable M).aestronglyMeasurable] at he
  have hce := integral_comp_eval (μ := fun _ : Fin n => ν) (i := i) (f := clippedKinetic M ∘ H)
    ((clippedKinetic_measurable M).comp hH).aestronglyMeasurable
  rw [prodLaw]
  change |(∫ Z, (clippedKinetic M ∘ H) (Z i) ∂(Measure.pi fun _ : Fin n => ν)) - _| ≤ _
  rw [hce]
  exact he

/-- A normalized average of numbers all within ε of C is still within ε of C. -/
theorem avg_abs_sub_le {I : Type*} [Fintype I] [Nonempty I] (x : I → ℝ) {C ε : ℝ}
    (h : ∀ i, |x i-C| ≤ ε) :
    |((Fintype.card I:ℝ)⁻¹ * ∑ i, x i) - C| ≤ ε := by
  classical
  have hc : 0 < (Fintype.card I:ℝ) := by exact_mod_cast Fintype.card_pos
  have he : (Fintype.card I:ℝ)⁻¹ * (∑ _ : I, C) = C := by
    rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,← mul_assoc,inv_mul_cancel₀ hc.ne',one_mul]
  conv_lhs => rw [← he]
  rw [←mul_sub,←Finset.sum_sub_distrib,abs_mul,abs_of_nonneg (inv_nonneg.2 hc.le)]
  refine (mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum fun i _ => h i)) (inv_nonneg.2 hc.le)).trans_eq ?_
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,←mul_assoc,inv_mul_cancel₀ hc.ne',one_mul]

theorem kinetic_mean_bias (e : Fin N ≃ Vertex side) (U : Config d N)
    (hS : ∀ i j, 0 < side i j) (hb : BumpWith q hq c h μ) (hu : 0 < u)
    (ha : 0 < massKept μ u) (hm : ∀ j z, |μ z - μ (z+U j)| ≤ u/2)
    (i : Fin n) {M : ℝ} (hM : 0 ≤ M) :
    |(∫ Z, kineticMean (hq := hq) e U M i (Z i) ∂(prodLaw (trimmed μ u) n)) -
      (∫ z, clippedKinetic M z ∂densMeas μ)| ≤ 2*M*(1-massKept μ u) := by
  let P := prodLaw (trimmed μ u) n
  have hν : IsProbabilityMeasure (densMeas (trimmed μ u)) :=
    restore_densMeas_isProb (KineticRiesz.Pro.Class.trimmed_spec hb hu ha).1
  have hP : IsProbabilityMeasure P := by unfold P prodLaw; infer_instance
  have hI : Nonempty (GridIdx (side i)) := Fintype.card_pos_iff.1 (by
    rw [KineticRiesz.Impl.LaneA.ThClassAliasOp.card_gridIdx]; exact Finset.prod_pos fun l _ => hS i l)
  let X := fun a : GridIdx (side i) => fun Z : Config d n =>
    clippedKinetic M (vertexOf (hq := hq) e U i a (Z i))
  have hX (a) : Integrable (X a) P :=
    Integrable.of_bound (((clippedKinetic_measurable M).comp
      ((vertexOf_continuous (hq := hq) e U i a).measurable.comp
        (measurable_pi_apply i))).aestronglyMeasurable) M
      (ae_of_all _ fun _ => by simpa only [X,Real.norm_eq_abs,clippedKinetic] using clip_bound hM _)
  change |(∫ Z, (nodeMass (side := side) i)⁻¹ * ∑ a, X a Z ∂P) - _| ≤ _
  rw [integral_const_mul,integral_finsetSum _ (fun a _ => hX a)]
  exact avg_abs_sub_le _ (fun a => clipped_kinetic_bias e U hb hu ha hm i a hM)

theorem distinct_mean_bias (e : Fin N ≃ Vertex side) (U : Config d N)
    (hS : ∀ i j, 0 < side i j) (hb : BumpWith q hq c h μ) (hu : 0 < u)
    (ha : 0 < massKept μ u) (hm : ∀ j z, |μ z - μ (z+U j)| ≤ u/2)
    {i j : Fin n} (hij : i ≠ j) (s : ℝ) {M : ℝ} (hM : 0 ≤ M) :
    let W := fun p : Phase d × Phase d => clip M (rieszPotential s (p.1.1-p.2.1))
    |(∫ Z, distinctPairMean (hq := hq) e U s M i j (Z i) (Z j) ∂(prodLaw (trimmed μ u) n)) -
      (∫ p, W p ∂((densMeas μ).prod (densMeas μ)))| ≤ 2*M*(1-(massKept μ u)^2) := by
  dsimp only
  let P := prodLaw (trimmed μ u) n
  let W := fun p : Phase d × Phase d => clip M (rieszPotential s (p.1.1-p.2.1))
  have hW : Measurable W :=
    (show Measurable (clip M) from measurable_const.max (measurable_const.min measurable_id)).comp
      ((restore_measurable_rieszPotential s).comp
        ((measurable_fst.comp measurable_fst).sub (measurable_fst.comp measurable_snd)))
  have hν : IsProbabilityMeasure (densMeas (trimmed μ u)) :=
    restore_densMeas_isProb (KineticRiesz.Pro.Class.trimmed_spec hb hu ha).1
  have hP : IsProbabilityMeasure P := by unfold P prodLaw; infer_instance
  have hI : Nonempty (GridIdx (side i) × GridIdx (side j)) := by
    apply Fintype.card_pos_iff.1
    rw [Fintype.card_prod]
    exact Nat.mul_pos (by rw [KineticRiesz.Impl.LaneA.ThClassAliasOp.card_gridIdx]; exact Finset.prod_pos fun l _ => hS i l)
      (by rw [KineticRiesz.Impl.LaneA.ThClassAliasOp.card_gridIdx]; exact Finset.prod_pos fun l _ => hS j l)
  let X := fun a : GridIdx (side i) × GridIdx (side j) => fun Z : Config d n =>
    W (pairV (hq := hq) e U a.1 a.2 Z)
  have hX (a) : Integrable (X a) P :=
    Integrable.of_bound (hW.comp (pairV_measurable e U a.1 a.2)).aestronglyMeasurable M
      (ae_of_all _ fun _ => by simpa only [X,Real.norm_eq_abs,W] using clip_bound hM _)
  simp only [distinctPairMean,if_neg hij]
  change |(∫ Z, ((Fintype.card (GridIdx (side i)) : ℝ)*(Fintype.card (GridIdx (side j)) : ℝ))⁻¹ *
    (∑ a, ∑ b, X (a,b) Z) ∂P) - _| ≤ _
  simp_rw [←Fintype.sum_prod_type']
  rw [integral_const_mul,integral_finsetSum _ (fun a _ => hX a),
    ←Nat.cast_mul,←Fintype.card_prod]
  exact avg_abs_sub_le _ (fun a => clipped_pair_bias e U hb hu ha hm hij a.1 a.2 s hM)

end KineticRiesz.Pro.PrMany
