module
public import KineticRiesz.Ext.KRLaw.Split
public import KineticRiesz.Ext.KRLaw.Avg
set_option autoImplicit false
public section
noncomputable section
namespace KineticRiesz.Pro.Round

open MeasureTheory ProbabilityTheory Set Filter Topology
open KineticRiesz.LaneG KineticRiesz.Impl.LaneG.Failure
open scoped ENNReal

variable {d n : ℕ}

open Metric KineticRiesz.Impl.LaneC.FailIII KineticRiesz.Impl.LaneG.FailEnt
open scoped NNReal
variable {s : ℝ} {δ : FailData d} {j k : ℕ}


@[expose] def insideLaw (δ : FailData d) : Measure (Inside d) :=
  (pairParamLaw δ.π δ.ϑ δ.g).prod shiftLaw

theorem pair_prob (hd : 2 ≤ d) (hδ : IsFailData d s δ) :
    IsProbabilityMeasure (pairParamLaw δ.π δ.ϑ δ.g) := by
  obtain ⟨_,_,_,e,f,i,t,l,m⟩ := pair_data_facts hd hδ
  exact isProbabilityMeasure_pairParamLaw δ.π δ.ϑ δ.g e f i t l m

theorem inside_prob (hd : 2 ≤ d) (hδ : IsFailData d s δ) :
    IsProbabilityMeasure (insideLaw δ) := by
  have := pair_prob hd hδ
  unfold insideLaw
  infer_instance

@[expose] def speed (o : Bool) (a : Fin 2) (q : Inside d) : Pos d :=
  pairSgn a • (q.1.1 • (if o then q.1.2.2.1 else q.1.2.1))

@[expose] def turnPhase (o : Bool) (z : Config d k) : Config d k :=
  if o then phaseMap (srcS d) z else z

theorem turn_meas (o : Bool) : Measurable (turnPhase (k := k) (d := d) o) := by
  cases o
  · exact measurable_id
  exact (measurePreserving_phaseMap _).measurable

@[expose] def kernel (δ : FailData d) (o : Bool) (a : Fin 2) (q : Inside d) (y : Phase d) :
    ℝ≥0∞ := ENNReal.ofReal (δ.rC ‖y.1‖ * δ.rP ‖y.2 - speed o a q‖)

@[expose] def adjKernel (δ : FailData d) (o : Bool) (a : Fin 2) (q : Inside d) (y : Phase d) :
    ℝ≥0∞ := ENNReal.ofReal (δ.rC ‖y.1‖ * δ.rP ‖y.2 - pairSgn a • (q.1.1 •
      (if o then srcS d q.1.2.2.1 else q.1.2.1))‖)

theorem kernel_meas (hδ : IsFailData d s δ) (o : Bool) (a : Fin 2) :
    Measurable (Function.uncurry (kernel δ o a)) ∧
    Measurable (Function.uncurry (adjKernel δ o a)) := by
  obtain ⟨_,_,hC,hP,_⟩ := hδ
  constructor
  · exact measurable_kernel_uncurry (δ := δ) hC.continuous hP.continuous (speed o a)
      (by unfold speed; cases o <;> simp <;> fun_prop)
  · exact measurable_kernel_uncurry (δ := δ) hC.continuous hP.continuous
      (fun q : Inside d => pairSgn a • (q.1.1 • (if o then srcS d q.1.2.2.1 else q.1.2.1)))
      (by cases o <;> simp <;> fun_prop)

theorem integral_kernel (hd : 2 ≤ d) (hδ : IsFailData d s δ) (o : Bool) (y : Phase d) :
    ∑ a, ∫⁻ q, adjKernel δ o a q y ∂(insideLaw δ) = 2 * ENNReal.ofReal (failF δ s y) := by
  have := pair_prob hd hδ
  have he (a : Fin 2) :
      ∫⁻ q, adjKernel δ o a q y ∂(insideLaw δ) =
        ∫⁻ x, adjKernel δ o a (x,0) y ∂(pairParamLaw δ.π δ.ϑ δ.g) :=
    lintegral_prod_fst_of_prob (pairParamLaw δ.π δ.ϑ δ.g) shiftLaw
      (f := fun x => adjKernel δ o a (x,0) y)
      ((kernel_meas hδ o a).2.comp (f := fun x : ℝ × Pos d × Pos d × ℝ => ((x,(0:ℝ)),y)) (by fun_prop))
  simp only [he]
  cases o
  · exact pair_kernel_minus hd hδ y
  exact pair_kernel_plus hd hδ y


theorem agg_kernel (hd : 2 ≤ d) (hδ : IsFailData d s δ) (o : Bool)
    (W : ℝ≥0∞) (hW : W ≠ ∞) {B : Set (Config d k)} (hB : MeasurableSet B) :
    ∑ a : Fin k → Fin 2, ∫⁻ t, W * ∫⁻ y in turnPhase o ⁻¹' B,
        ∏ i, kernel δ o (a i) (t i) (y i) ∂(volume : Measure (Config d k))
        ∂(Measure.pi fun _ : Fin k => insideLaw δ) =
      W * 2^k * prodLaw (failF δ s) k B := by
  have := inside_prob hd hδ
  have he (a : Fin k → Fin 2) (t : Fin k → Inside d) :
      ∫⁻ y in turnPhase o ⁻¹' B, ∏ i, kernel δ o (a i) (t i) (y i) ∂(volume : Measure (Config d k)) =
        ∫⁻ y in B, ∏ i, adjKernel δ o (a i) (t i) (y i) ∂(volume : Measure (Config d k)) := by
    cases o
    · rfl
    change ∫⁻ y in phaseMap (srcS d) ⁻¹' B, _ = _
    rw [lintegral_phaseMap_preimage _ (srcS_srcS d)]
    refine lintegral_congr fun y => Finset.prod_congr rfl fun i _ => ?_
    exact srcS_kernel_eq (δ := δ) hd (y i) (a i) (t i).1.1 (t i).1.2.2.1
  have hf := isCcProbDensity_failF hd hδ
  have hm := hf.1.continuous.measurable
  simp only [he,lintegral_const_mul' W _ hW,← Finset.mul_sum]
  rw [prodLaw_apply hf.2.2.1 hm _ hB,mul_assoc]
  congr 1
  rw [show (volume : Measure (Config d k)) = Measure.pi fun _ : Fin k => (volume : Measure (Phase d))
    from volume_pi]
  exact agg_sum _ _ _ _ (adjKernel δ o) (fun a => (kernel_meas hδ o a).2)
    _ hm.ennreal_ofReal _ (integral_kernel hd hδ o) hB

end KineticRiesz.Pro.Round
