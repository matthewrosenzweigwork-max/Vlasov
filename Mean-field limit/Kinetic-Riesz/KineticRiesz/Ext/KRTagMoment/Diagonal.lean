module
public import KineticRiesz.Ext.KRTagMoment.Force
public import KineticRiesz.Ext.SF14Center.Velocity
public import KineticRiesz.Pro.MainCSameOrder

set_option autoImplicit false
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
namespace KineticRiesz.Pro.Tagged
open KineticRiesz.Pro.Fluct.CenterVel KineticRiesz.Fluct
variable {d : ℕ} {μ : Measure (Phase d)} {K : Pos d → Pos d} {ρ : Phase d → ℝ}
   {b : Phase d → Phase d → Pos d}

def diag (K : Pos d → Pos d) (ρ : Phase d → ℝ) (b : Phase d → Phase d → Pos d)
    (x y : Phase d) := velPairFDeriv b x y (drift K ρ x y,drift K ρ y x)

theorem projected_enorm (μ : Measure (Phase d)) (F : Phase d × Phase d → D d)
    (q : Phase d × Phase d) (v : Pos d × Pos d) :
    ‖mean μ F q v‖ₑ ≤ (∫⁻ z, ‖F (q.1,z)‖ₑ ∂μ) * ‖v.1‖ₑ := by
  unfold mean
  by_cases h : Integrable (fun y => (F (q.1,y)).comp (P d)) μ
  · rw [ContinuousLinearMap.integral_apply h, ← lintegral_mul_const' _ _ enorm_ne_top]
    refine (enorm_integral_le_lintegral_enorm _).trans (lintegral_mono fun y => ?_)
    rw [← ofReal_norm,← ofReal_norm,← ofReal_norm,← ENNReal.ofReal_mul (norm_nonneg _)]
    change ENNReal.ofReal ‖(F (q.1,y)) (v.1,0)‖ ≤ _
    apply ENNReal.ofReal_le_ofReal
    refine ((F (q.1,y)).le_opNorm _).trans_eq ?_
    rw [Prod.norm_def,norm_zero,max_eq_left (norm_nonneg _)]
  · rw [integral_undef h,ContinuousLinearMap.zero_apply,enorm_zero]
    exact bot_le

theorem center_velocity_eq (hρ : IsProbDensity ρ)
    (B : Phase d → Phase d → Pos d) {L : ℝ≥0}
    (hB : LipschitzWith L (Function.uncurry B)) {C : ℝ} (hbd : ∀ z z', ‖B z z'‖ ≤ C) :
    let μ := densMeas ρ
    let F := Function.uncurry (velPairFDeriv B)
    Measurable F ∧ Function.uncurry (velPairFDeriv (centerSecond ρ B)) =ᵐ[μ.prod μ] F - mean μ F := by
  intro μ F
  have hμ : μ ≪ volume := withDensity_absolutelyContinuous _ _
  have : IsProbabilityMeasure μ := prob hρ
  obtain ⟨hm,hd⟩ := reg hB hμ
  refine ⟨hm,?_⟩
  have hf := (Measure.quasiMeasurePreserving_fst (ν := μ)).ae
    (Measure.ae_ae_of_ae_prod hd)
  filter_upwards [hd, hf] with q hq hy
  exact (hq.hasFDerivAt.sub (derivative_mean hρ hB hbd hm q hy)).fderiv

theorem diag_raw_cost (hρ : IsProbDensity ρ) (hd : Measurable (Function.uncurry (drift K ρ)))
    (B : Phase d → Phase d → Pos d) {L : ℝ≥0}
    (hB : LipschitzWith L (Function.uncurry B)) {C : ℝ} (hbd : ∀ z z', ‖B z z'‖ ≤ C)
    (J : Phase d × Phase d → ℝ≥0∞) (hJ : Measurable J)
    (h1 : ∀ x, 1 ≤ J x)
    (hpair : ∀ x y, ‖(drift K ρ x y,drift K ρ y x)‖ₑ ≤ J (x,y))
    {W : ℝ≥0∞} (hW : W ≠ ⊤) (hforce : ∀ x, ∫⁻ y, ‖drift K ρ x y‖ₑ ∂densMeas ρ ≤ W)
    {A : ℝ≥0∞}
    (hcost : ∀ y, ∫⁻ x, J (x,y) * ‖velPairFDeriv B x y‖ₑ ∂densMeas ρ ≤ A) :
    let μ := densMeas ρ
    AEStronglyMeasurable (Function.uncurry (diag K ρ (centerSecond ρ B))) (μ.prod μ) ∧
    ∫⁻ q, ‖diag K ρ (centerSecond ρ B) q.1 q.2‖ₑ ∂μ.prod μ ≤ A + A*W := by
  intro μ
  have : IsProbabilityMeasure μ := prob hρ
  let F := Function.uncurry (velPairFDeriv B)
  let v := fun q : Phase d × Phase d => (drift K ρ q.1 q.2,drift K ρ q.2 q.1)
  have hv : Measurable v := hd.prodMk (hd.comp measurable_swap)
  obtain ⟨hm,he⟩ := center_velocity_eq hρ B hB hbd
  let X (q : Phase d × Phase d) := (F - mean μ F) q (v q)
  have hX : Measurable X := isBoundedBilinearMap_apply.continuous.measurable.comp
    ((hm.sub (meas_mean hm)).prodMk hv)
  have he' : Function.uncurry (diag K ρ (centerSecond ρ B)) =ᵐ[μ.prod μ] X :=
    he.mono fun q hq => congrArg (fun A : D d => A (v q)) hq
  refine ⟨hX.aestronglyMeasurable.congr he'.symm,?_⟩
  have hA : ∫⁻ q, J q * ‖F q‖ₑ ∂μ.prod μ ≤ A := by
    rw [lintegral_prod_symm _ (show Measurable (fun q => J q * ‖F q‖ₑ) from hJ.mul hm.enorm).aemeasurable]
    exact (lintegral_mono (μ:=μ) hcost).trans_eq (by simp)
  have hA' : ∫⁻ q, ‖F q‖ₑ ∂μ.prod μ ≤ A :=
    (lintegral_mono fun q => le_mul_of_one_le_left' (h1 q)).trans hA
  have hm' : Measurable (fun q => mean μ F q (v q)) :=
    isBoundedBilinearMap_apply.continuous.measurable.comp ((meas_mean hm).prodMk hv)
  have heM : ∫⁻ q, ‖mean μ F q (v q)‖ₑ ∂μ.prod μ ≤ A*W := by
    rw [lintegral_prod _ hm'.enorm.aemeasurable]
    refine le_trans ?_ (mul_le_mul_left hA' W)
    rw [lintegral_prod _ hm.enorm.aemeasurable, ← lintegral_mul_const' _ _ hW]
    refine lintegral_mono fun x => ?_
    refine (lintegral_mono fun y => projected_enorm μ F (x,y) (v (x,y))).trans ?_
    have hme : Measurable (drift K ρ x) := hd.comp measurable_prodMk_left
    change (∫⁻ y, (∫⁻ z, ‖F (x,z)‖ₑ ∂μ) * ‖drift K ρ x y‖ₑ ∂μ) ≤ _
    rw [lintegral_const_mul _ hme.enorm]
    exact mul_le_mul_right (hforce x) _
  refine le_trans ?_ (add_le_add hA heM)
  rw [← lintegral_add_right _ hm'.enorm]
  refine lintegral_mono_ae ?_
  filter_upwards [he'] with q hq
  change ‖Function.uncurry (diag K ρ (centerSecond ρ B)) q‖ₑ ≤ _
  rw [hq]
  change ‖F q (v q) - mean μ F q (v q)‖ₑ ≤ _
  refine enorm_sub_le.trans (add_le_add ?_ le_rfl)
  refine le_trans ?_ (mul_le_mul_left (hpair q.1 q.2) (‖F q‖ₑ))
  rw [mul_comm, ← ofReal_norm,← ofReal_norm,← ofReal_norm,← ENNReal.ofReal_mul (norm_nonneg _)]
  exact ENNReal.ofReal_le_ofReal ((F q).le_opNorm _)

#print axioms diag_raw_cost
end KineticRiesz.Pro.Tagged
