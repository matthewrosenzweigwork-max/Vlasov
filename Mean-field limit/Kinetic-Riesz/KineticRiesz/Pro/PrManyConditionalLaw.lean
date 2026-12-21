module
public import KineticRiesz.Pro.PrManyEnergyDeviation
public import KineticRiesz.Pro.PrManyPhysicalMoments
public import KineticRiesz.Pro.ClassRotate

set_option autoImplicit false
@[expose] public section
noncomputable section
namespace KineticRiesz.Pro.PrMany
open MeasureTheory ProbabilityTheory Set
open KineticRiesz.LaneF KineticRiesz.Pro.Class KineticRiesz.Impl.LaneF
open scoped ENNReal NNReal
attribute [local instance] phaseHaar configHaar

variable {d q n N : ℕ} {hq : 2*q ≤ d} {side : Fin n → Fin q → ℕ} {c u : ℝ}
  {μ h : Phase d → ℝ}

def pairV (e : Fin N ≃ Vertex side) (U : Config d N) {i j : Fin n}
    (a : GridIdx (side i)) (b : GridIdx (side j)) (Z : Config d n) :=
  (vertexOf (hq := hq) e U i a (Z i),vertexOf (hq := hq) e U j b (Z j))

theorem pairV_measurable (e : Fin N ≃ Vertex side) (U : Config d N) {i j : Fin n}
    (a : GridIdx (side i)) (b : GridIdx (side j)) :
    Measurable (pairV (hq := hq) e U a b) :=
  ((vertexOf_continuous (hq := hq) e U i a).measurable.comp (measurable_pi_apply i)).prodMk
    ((vertexOf_continuous (hq := hq) e U j b).measurable.comp (measurable_pi_apply j))

theorem one_trim_vertex_dom (e : Fin N ≃ Vertex side) (U : Config d N)
    (hb : BumpWith q hq c h μ) (hu : 0 < u) (ha : 0 < massKept μ u)
    (hm : ∀ j z, |μ z - μ (z+U j)| ≤ u/2)
    (i : Fin n) (a : GridIdx (side i)) :
    ENNReal.ofReal (massKept μ u) • (densMeas (trimmed μ u)).map
      (vertexOf (hq := hq) e U i a) ≤ densMeas μ := by
  let H := vertexOf (hq := hq) e U i a
  have hH : MeasurePreserving H volume volume :=
    (KineticRiesz.Impl.LaneE.X5a.measurePreserving_rotME q hq _).comp (measurePreserving_add_right volume _)
  have h := preserving_bound hH (bump_contDiff hb (n := 0)).continuous.measurable
    (inv_nonneg.2 ha.le) (f := trimmed μ u)
    (fun z => (twist_trim hb hu ha (gridAngle a) z (U (e.symm ⟨i,a⟩)) (hm _ z)).1)
  have hh : ENNReal.ofReal (massKept μ u) * ENNReal.ofReal (massKept μ u)⁻¹ = 1 := by
    rw [ENNReal.ofReal_inv_of_pos ha,ENNReal.mul_inv_cancel (ENNReal.ofReal_pos.2 ha).ne'
      ENNReal.ofReal_ne_top]
  refine (smul_le_smul_left (ENNReal.ofReal (massKept μ u)) h).trans_eq ?_
  rw [smul_smul,hh,one_smul]
  rfl

theorem pair_trim_vertex_dom (e : Fin N ≃ Vertex side) (U : Config d N)
    (hb : BumpWith q hq c h μ) (hu : 0 < u) (ha : 0 < massKept μ u)
    (hm : ∀ j z, |μ z - μ (z+U j)| ≤ u/2)
    {i j : Fin n} (hij : i ≠ j) (a : GridIdx (side i)) (b : GridIdx (side j)) :
    ENNReal.ofReal (massKept μ u)^2 • (prodLaw (trimmed μ u) n).map
      (pairV (hq := hq) e U a b) ≤ (densMeas μ).prod (densMeas μ) := by
  let ν := densMeas (trimmed μ u)
  let P := Measure.pi fun _ : Fin n => ν
  let H := vertexOf (hq := hq) e U i a
  let J := vertexOf (hq := hq) e U j b
  have hν : IsProbabilityMeasure ν := restore_densMeas_isProb (trimmed_spec hb hu ha).1
  have hH : Measurable H := (vertexOf_continuous (hq := hq) e U i a).measurable
  have hJ : Measurable J := (vertexOf_continuous (hq := hq) e U j b).measurable
  have hmap := (((restore_iIndep_pi ν n).indepFun hij).comp hH hJ).map_prod_eq_prod_map_map
    (hH.comp (measurable_pi_apply i)).aemeasurable (hJ.comp (measurable_pi_apply j)).aemeasurable
  change ENNReal.ofReal (massKept μ u)^2 • P.map (pairV (hq := hq) e U a b) ≤ _
  change P.map (pairV (hq := hq) e U a b) = _ at hmap
  rw [hmap, ←Measure.map_map hH (measurable_pi_apply i),
    ←Measure.map_map hJ (measurable_pi_apply j),
    (measurePreserving_eval (fun _ : Fin n => ν) i).map_eq,
    (measurePreserving_eval (fun _ : Fin n => ν) j).map_eq]
  rw [pow_two,mul_smul,←Measure.prod_smul_right,← Measure.prod_smul_left]
  have hμp : IsProbabilityMeasure (densMeas μ) :=
    restore_densMeas_isProb ⟨bump_nonneg hb,bump_integrable hb,bump_integral hb⟩
  exact Measure.prod_mono (one_trim_vertex_dom e U hb hu ha hm i a)
    (one_trim_vertex_dom e U hb hu ha hm j b)

theorem clipped_pair_bias (e : Fin N ≃ Vertex side) (U : Config d N)
    (hb : BumpWith q hq c h μ) (hu : 0 < u) (ha : 0 < massKept μ u)
    (hm : ∀ j z, |μ z - μ (z+U j)| ≤ u/2)
    {i j : Fin n} (hij : i ≠ j) (a : GridIdx (side i)) (b : GridIdx (side j))
    (s : ℝ) {M : ℝ} (hM : 0 ≤ M) :
    let W := fun p : Phase d × Phase d => clip M (rieszPotential s (p.1.1-p.2.1))
    |(∫ Z, W (pairV (hq := hq) e U a b Z) ∂(prodLaw (trimmed μ u) n)) -
      (∫ p, W p ∂((densMeas μ).prod (densMeas μ)))| ≤ 2*M*(1-(massKept μ u)^2) := by
  dsimp only
  let F := pairV (hq := hq) e U a b
  let P := prodLaw (trimmed μ u) n
  let W := fun p : Phase d × Phase d => clip M (rieszPotential s (p.1.1-p.2.1))
  have hp : IsProbabilityMeasure (densMeas (trimmed μ u)) :=
    restore_densMeas_isProb (trimmed_spec hb hu ha).1
  have hpt : IsProbabilityMeasure P := by unfold P prodLaw; infer_instance
  have hμ : IsProbabilityMeasure (densMeas μ) :=
    restore_densMeas_isProb ⟨bump_nonneg hb,bump_integrable hb,bump_integral hb⟩
  have hF : Measurable F := pairV_measurable e U a b
  have hW : Measurable W :=
    (show Measurable (clip M) from measurable_const.max (measurable_const.min measurable_id)).comp
      ((restore_measurable_rieszPotential s).comp
        ((measurable_fst.comp measurable_fst).sub (measurable_fst.comp measurable_snd)))
  have hN : IsProbabilityMeasure (P.map F) := (Measure.isProbabilityMeasure_map_iff hF.aemeasurable).2 hpt
  have hm' : massKept μ u ≤ 1 := (mass_bounds hb hu).2.le
  have hdom := pair_trim_vertex_dom e U hb hu ha hm hij a b
  rw [←ENNReal.ofReal_pow ha.le] at hdom
  have hh := integral_bias_of_prob_dom (P.map F) ((densMeas μ).prod (densMeas μ))
    (sq_nonneg _) (by nlinarith only [mul_nonneg ha.le (sub_nonneg.2 hm'),ha.le,hm'])
    hdom hW (fun _ => clip_bound hM _)
  rw [integral_map hF.aemeasurable hW.aestronglyMeasurable] at hh
  exact hh

end KineticRiesz.Pro.PrMany
