module
public import KineticRiesz.Pro.PrManyGoodLabels
public import KineticRiesz.Impl.LaneA.ThClassBlocks

set_option autoImplicit false
@[expose] public section
noncomputable section
namespace KineticRiesz.Pro.PrMany
open KineticRiesz.LaneF KineticRiesz.Pro.Class KineticRiesz.Impl.LaneF
open MeasureTheory Set Filter Topology ProbabilityTheory InformationTheory
open scoped ENNReal NNReal

theorem prod_weight_first {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (P : Measure α) (ν : Measure β) [SFinite ν] {w : α → ℝ≥0∞} (hw : Measurable w) :
    (P.prod ν).withDensity (w ∘ Prod.fst) = (P.withDensity w).prod ν := by
  exact (prod_withDensity_left (μ := P) (ν := ν) hw).symm

variable {d q n N k : ℕ} {hq : 2*q ≤ d} {μ h : Phase d → ℝ}
variable {c u t s r E L : ℝ} {side : Fin n → Fin q → ℕ}
variable {f : Config d N → ℝ}

def selectedWeight (μ : Phase d → ℝ) (u : ℝ) (z : Config d k) :=
  ENNReal.ofReal (∏ i, retentionFactor μ u (z i))

theorem selectedWeight_meas (hb : BumpWith q hq c h μ) :
    Measurable (selectedWeight (k := k) μ u) :=
  ENNReal.measurable_ofReal.comp (Finset.measurable_prod _ fun i _ =>
    (measurable_retentionFactor hb).comp (measurable_pi_apply i))

theorem selectedWeight_le_one (hb : BumpWith q hq c h μ) (hu : 0 < u) (z : Config d k) :
    selectedWeight μ u z ≤ 1 := by
  rw [← ENNReal.ofReal_one]
  exact ENNReal.ofReal_le_ofReal (Finset.prod_le_one₀ (fun i _ => (retentionFactor_bounds hb hu (z i)).1)
    (fun i _ => (retentionFactor_bounds hb hu (z i)).2))

theorem thinSelected_normalized (hb : BumpWith q hq c h μ) (hu : 0 < u)
    (ha : 0 < massKept μ u) :
    thinReps μ u (prodLaw μ k) =
      (ENNReal.ofReal (massKept μ u))^k • prodLaw (trimmed μ u) k := by
  have hprob : IsProbabilityMeasure (densMeas (trimmed μ u)) :=
    restore_densMeas_isProb (trimmed_spec hb hu ha).1
  have hfin : IsFiniteMeasure (densMeas (trimmed μ u)) := by infer_instance
  have hμ : densMeas (kept μ u) = ENNReal.ofReal (massKept μ u) • densMeas (trimmed μ u) := by
    unfold densMeas
    rw [← withDensity_smul' _ _ ENNReal.ofReal_ne_top]
    congr 1
    funext x
    simp only [Pi.smul_apply,smul_eq_mul,trimmed]
    rw [← ENNReal.ofReal_mul ha.le, mul_div_cancel₀ _ ha.ne']
  rw [thin_prod_eq hb hu,hμ,restore_pi_smul _ ENNReal.ofReal_ne_top]
  rfl

theorem selected_reference_accept (e : Fin N ≃ Vertex side) (b : Fin k ↪ Fin N)
    (hf : GoodNoise e t f) (hS : ∀ i j, 0 < side i j)
    (hb : BumpWith q hq c h μ) (hu : 0 < u) (ha : 0 < massKept μ u)
    (ht : 0 < t) (hmargin : ∀ z v, ‖v‖ ≤ 2*t → |μ z - μ (z+v)| ≤ u/2) :
    ((thinReps μ u (prodLaw μ k)).prod (configMeas f)).map (selectedDisplay hq e b) ≤ prodLaw μ k := by
  have hν := hf.2.2.2.1
  rw [thinSelected_normalized hb hu ha,Measure.prod_smul_left,
    Measure.map_smul _ (selectedDisplay_meas (hq := hq) e b).aemeasurable]
  let C := ENNReal.ofReal (massKept μ u)
  let D := ENNReal.ofReal (massKept μ u)⁻¹
  let P := (prodLaw (trimmed μ u) k).prod (configMeas f)
  have hcomp : P.map (selectedDisplay hq e b) ≤ D^k • prodLaw μ k := by
    have hμ := restore_densMeas_isProb (trimmed_spec hb hu ha).1
    have hP : IsProbabilityMeasure (prodLaw (trimmed μ u) k) := by unfold prodLaw; infer_instance
    apply product_condition' (selectedDisplay_meas e b)
    filter_upwards [config_supported hf.1.continuous.measurable] with U hU
    let α := fun i => gridAngle (e (b i)).2
    exact twist_good hb hu ha α (fun i => U (b i))
      (fun i => additive_margin e hS hf hmargin ht U hU (b i))
  have hCD : C*D = 1 := by
    dsimp only [C,D]
    rw [ENNReal.ofReal_inv_of_pos ha,ENNReal.mul_inv_cancel (ENNReal.ofReal_pos.mpr ha).ne'
      ENNReal.ofReal_ne_top]
  calc
    _ ≤ C^k • (D^k • prodLaw μ k) := smul_le_smul_left (C^k) hcomp
    _ = _ := by rw [smul_smul,← mul_pow,hCD,one_pow,one_smul]

theorem retained_good_marginal (e : Fin N ≃ Vertex side) (b : Fin k ↪ Fin N)
    {R : Measure (Config d n)} [IsProbabilityMeasure R] {f : Config d N → ℝ}
    (hsel : Function.Injective (fun i => (e (b i)).1))
    (hf : GoodNoise e t f) (hS : ∀ i j, 0 < side i j)
    (hb : BumpWith q hq c h μ) (hu : 0 < u)
    (ha : 0 < massKept μ u) (ht : 0 < t)
    (hmargin : ∀ z v, ‖v‖ ≤ 2*t → |μ z - μ (z+v)| ≤ u/2)
    (D : Measure (DataSp d q n side))
    (hD : D ≤ rawExperiment e (thinReps μ u R) f)
    (haD : 0 < D univ) (haD1 : D univ < 1) :
    let W := D.map (fun ξ i => arrayMap hq ξ (e (b i)))
    D univ * klDiv ((D univ)⁻¹ • W) (prodLaw μ k) ≤
      klDiv (R.map (selected e b)) (prodLaw μ k) +
        ENNReal.ofReal (Real.log (1+(1-(ENNReal.ofReal (massKept μ u))^k).toReal)) +
        ENNReal.ofReal (Real.binEntropy (1-(D univ).toReal)) := by
  let w := fun p : Config d k × Config d N => selectedWeight μ u p.1
  let F := selectedDisplay hq e b
  let μk := prodLaw μ k
  let Pk := R.map (selected e b)
  let ν := configMeas f
  let W := D.map (fun ξ i => arrayMap hq ξ (e (b i)))
  have hm := selectedWeight_meas (k := k) (u := u) hb
  have hsv : Measurable (selected (d := d) e b) :=
    measurable_pi_iff.mpr fun i => measurable_pi_apply (e (b i)).1
  have hμ := restore_densMeas_isProb ⟨bump_nonneg hb,bump_integrable hb,bump_integral hb⟩
  have : IsProbabilityMeasure μk := by unfold μk prodLaw; infer_instance
  have : IsProbabilityMeasure Pk := (Measure.isProbabilityMeasure_map_iff hsv.aemeasurable).2 inferInstance
  have : IsProbabilityMeasure ν := hf.2.2.2.1
  have hF : Measurable F := selectedDisplay_meas e b
  have hmw : Measurable w := hm.comp measurable_fst
  have hselm : Measurable (fun ξ : DataSp d q n side => fun i => arrayMap hq ξ (e (b i))) :=
    measurable_pi_iff.mpr fun i => (measurable_pi_apply _).comp (labelled_measurable hq e)
  have hM : W univ = D univ := by
    dsimp only [W]
    rw [Measure.map_apply hselm MeasurableSet.univ,preimage_univ]
  have hprod (M : Measure (Config d k)) :
      (M.prod ν).withDensity w = (M.withDensity (selectedWeight μ u)).prod ν := by
    change (M.prod ν).withDensity (selectedWeight μ u ∘ Prod.fst) = _
    exact prod_weight_first M ν hm
  have hS' : W ≤ ((Pk.prod ν).withDensity w).map F := by
    refine (Measure.map_mono hD hselm).trans ?_
    rw [rawExperiment_display,hprod Pk]
    have h : display hq e b = F ∘ Prod.map (selected e b) id := rfl
    rw [h,← Measure.map_map hF (hsv.prodMap measurable_id),← Measure.map_prod_map _ _ hsv measurable_id,
      Measure.map_id]
    exact Measure.map_mono
      (Measure.prod_mono (thin_selected_map_le e b hsel hb hu R) le_rfl) hF
  have hQ' : ((μk.prod ν).withDensity w).map F ≤ μk := by
    rw [hprod μk]
    exact selected_reference_accept e b hf hS hb hu ha ht hmargin
  have hcut : ∫⁻ a, 1-w a ∂(μk.prod ν) = 1-(ENNReal.ofReal (massKept μ u))^k := by
    have hw1 (a) : w a ≤ 1 := selectedWeight_le_one hb hu a.1
    have hfin : (∫⁻ a, w a ∂(μk.prod ν)) ≠ ⊤ := by
      exact (lt_of_le_of_lt ((lintegral_mono hw1).trans_eq (by simp)) ENNReal.one_lt_top).ne
    rw [lintegral_sub hmw hfin (ae_of_all _ hw1),lintegral_const,measure_univ,mul_one]
    have hw_eq : (∫⁻ a, w a ∂(μk.prod ν)) = thinReps μ u μk univ := by
      calc
        _ = ((μk.prod ν).withDensity w) univ := by
          rw [withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ]
        _ = _ := by
          rw [hprod μk]
          change ((thinReps μ u μk).prod ν) univ = _
          have hν : ν univ = 1 := measure_univ
          rw [←univ_prod_univ,Measure.prod_prod,hν,mul_one]
    rw [hw_eq,thin_prod_mass hb hu]
  have hh := completed_accept_entropy ν hF hmw (fun p => selectedWeight_le_one hb hu p.1)
    hS' hQ' (hM.symm ▸ haD) (hM.symm ▸ haD1)
  rw [hM,hcut] at hh
  exact hh

end KineticRiesz.Pro.PrMany
