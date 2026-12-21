module
public import KineticRiesz.Pro.MainCThreeColor

/-! Conditional mixed moment estimate for the innermost color. -/
set_option autoImplicit false
@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal
namespace KineticRiesz.Pro.MainC
open KineticRiesz.Impl.LaneB.LemStats
variable {d N : ℕ} {μ : Measure (Phase d)} [IsProbabilityMeasure μ]
  {p : ℝ} {G : Phase d → Phase d → Phase d → ℝ}


theorem mpow {α : Type*} [MeasurableSpace α] {ν : Measure α} {F : α → ℝ}
    (hp : 1 ≤ p) (hF : Measurable F) :
    (eLpNorm F (ENNReal.ofReal p) ν) ^ p = ∫⁻ z, ‖F z‖ₑ ^ p ∂ν := by
  have hp0 : 0 < p := by linarith
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (ENNReal.ofReal_pos.mpr hp0).ne'
      ENNReal.ofReal_ne_top hF.aestronglyMeasurable, ENNReal.toReal_ofReal hp0.le,one_div,
    ENNReal.rpow_inv_rpow hp0.ne']

theorem mroot {L M : ℝ≥0∞} (hp : 1 ≤ p) (h : L ^ p ≤ M ^ p) : L ≤ M := by
  have hp0 : 0 < p := by linarith
  simpa only [ENNReal.rpow_rpow_inv hp0.ne'] using ENNReal.rpow_le_rpow h (inv_nonneg.mpr hp0.le)

theorem mge (hp : 1 ≤ p) : 1 ≤ ENNReal.ofReal p :=
  by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hp

theorem middle_raw (hp : 1 ≤ p) (hp2 : p ≤ 2)
    {F : Phase d → ℝ} (hm : Measurable F) (hi : Integrable F μ) (J : Finset (Fin N)) :
    eLpNorm (fun Z => ∑ j ∈ J, F (Z j) - ∑ _j ∈ J, ∫ z, F z ∂μ)
      (ENNReal.ofReal p) (Measure.pi fun _ : Fin N => μ) ≤
      4 * ENNReal.ofReal ((N:ℝ) ^ (1/p)) * eLpNorm F (ENNReal.ofReal p) μ := by
  let V := fun z => F z - ∫ y, F y ∂μ
  let P := Measure.pi fun _ : Fin N => μ
  have hV : Measurable V := hm.sub measurable_const
  have hVi : Integrable V μ := hi.sub (integrable_const _)
  have hV0 : ∫ z, V z ∂μ = 0 := by simp [V,integral_sub hi (integrable_const _)]
  have hmo := cond_singlemoment (fun _ : Fin N => μ) J (fun j z => V (z j)) p hp hp2
    (fun j _ => (hV.comp (measurable_pi_apply j)).aestronglyMeasurable)
    (fun j _ z z' hz _ => congrArg V hz)
    (fun j _ => ae_of_all _ fun Z => by simp only [Function.update_self]; exact ⟨hVi,hV0⟩)
  have hN : (J.card : ℝ≥0∞) ≤ N := by exact_mod_cast (Finset.card_le_univ J).trans (by simp)
  have hp0 : 0 < p := by linarith
  have hL (j : Fin N) : ∫⁻ z, ‖V (z j)‖ₑ ^ p ∂P = eLpNorm V (ENNReal.ofReal p) μ ^ p := by
    rw [mpow hp hV]
    exact (measurePreserving_eval (fun _ : Fin N => μ) j).lintegral_comp (hV.enorm.pow_const _)
  have hVb : eLpNorm V (ENNReal.ofReal p) μ ≤ 2 * eLpNorm F (ENNReal.ofReal p) μ := by
    unfold V
    refine (eLpNorm_sub_le (mge hp)).trans ?_
    rw [two_mul,eLpNorm_const _ (ENNReal.ofReal_pos.mpr hp0).ne' (NeZero.ne _)]
    simp only [measure_univ, ENNReal.one_rpow,mul_one]
    refine add_le_add le_rfl ((enorm_integral_le_lintegral_enorm _).trans ?_)
    rw [← eLpNorm_one_eq_lintegral_enorm hm.aestronglyMeasurable]
    exact eLpNorm_le_eLpNorm_of_exponent_le (mge hp)
  simp only [← Finset.sum_sub_distrib]
  refine (mroot (p := p) hp (M := 2 * ENNReal.ofReal ((N:ℝ)^(1/p)) * eLpNorm V (ENNReal.ofReal p) μ)
    ?_).trans ((mul_le_mul_right hVb _).trans_eq (by ring))
  change (eLpNorm (fun Z => ∑ j ∈ J, V (Z j)) _ P) ^ p ≤ _
  rw [mpow (F := fun Z : Fin N → Phase d => ∑ j ∈ J, V (Z j)) hp (Finset.measurable_fun_sum J fun j _ => hV.comp (measurable_pi_apply j))]
  refine hmo.trans ?_
  rw [ENNReal.mul_rpow_of_nonneg _ _ hp0.le,ENNReal.mul_rpow_of_nonneg _ _ hp0.le,
    ENNReal.ofReal_rpow_of_nonneg (by positivity) hp0.le,← Real.rpow_mul (by positivity),
    one_div,inv_mul_cancel₀ hp0.ne',Real.rpow_one,ENNReal.ofReal_natCast]
  change 2 ^ p * ∑ j ∈ J, (∫⁻ z, ‖V (z j)‖ₑ ^ p ∂P) ≤ _
  simp only [hL,Finset.sum_const,nsmul_eq_mul,mul_assoc]
  gcongr

#print axioms middle_raw
theorem middle_two (hp : 1 ≤ p) (hp2 : p ≤ 2)
    {F A B : Phase d → ℝ} {u : ℝ} (hu : 0 ≤ u)
    (hm : Measurable F) (hi : Integrable F μ) (ha : Measurable A)
    (hb : ∀ᵐ y ∂μ, ‖F y‖ ≤ u * (‖A y‖ + ‖B y‖)) (J : Finset (Fin N)) :
    eLpNorm (fun Z => ∑ j ∈ J, (F (Z j) - ∫ z, F z ∂μ))
      (ENNReal.ofReal p) (Measure.pi fun _ : Fin N => μ) ≤
      ENNReal.ofReal u *
      (8 * ENNReal.ofReal ((N:ℝ) ^ (1/(2:ℝ))) * eLpNorm A (ENNReal.ofReal 2) μ +
       8 * ENNReal.ofReal ((N:ℝ) ^ (1/p)) * eLpNorm B (ENNReal.ofReal p) μ) := by
  classical
  let S := {z | ‖F z‖ ≤ 2 * u * ‖A z‖}
  have hS : MeasurableSet S := measurableSet_le hm.norm (measurable_const.mul ha.norm)
  let V := S.indicator F
  let W := F - V
  have hV : Measurable V := hm.indicator hS
  have hVi : Integrable V μ := hi.indicator hS
  have hW : Measurable W := hm.sub hV
  have hWi : Integrable W μ := hi.sub hVi
  have hVB : eLpNorm V (ENNReal.ofReal 2) μ ≤ ENNReal.ofReal (2*u) * eLpNorm A (ENNReal.ofReal 2) μ := by
    rw [← Real.enorm_eq_ofReal (show 0 ≤ 2 * u by positivity), ← eLpNorm_const_smul]
    apply eLpNorm_mono hV.aestronglyMeasurable
    intro z
    simp only [Pi.smul_apply,norm_smul,Real.norm_of_nonneg (show 0 ≤ 2*u by positivity)]
    by_cases hz : z ∈ S
    · rw [show V z = F z from indicator_of_mem hz _]
      exact hz
    rw [show V z = 0 from indicator_of_notMem hz _,norm_zero]; positivity
  have hWB : eLpNorm W (ENNReal.ofReal p) μ ≤ ENNReal.ofReal (2*u) * eLpNorm B (ENNReal.ofReal p) μ := by
    rw [← Real.enorm_eq_ofReal (show 0 ≤ 2 * u by positivity), ← eLpNorm_const_smul]
    apply eLpNorm_mono_ae hW.aestronglyMeasurable
    filter_upwards [hb] with z hz'
    simp only [W, Pi.sub_apply,Pi.smul_apply,norm_smul,Real.norm_of_nonneg (show 0 ≤ 2*u by positivity)]
    by_cases hz : z ∈ S
    · rw [show V z = F z from indicator_of_mem hz _,sub_self,norm_zero]; positivity
    rw [show V z = 0 from indicator_of_notMem hz _,sub_zero]
    change ¬ ‖F z‖ ≤ 2 * u * ‖A z‖ at hz
    linarith
  let Y := fun (g : Phase d → ℝ) (Z : Config d N) => ∑ j ∈ J, g (Z j) - ∑ _j ∈ J, ∫ z, g z ∂μ
  let P := Measure.pi fun _ : Fin N => μ
  have hfm : Measurable (Y V) :=
    (Finset.measurable_fun_sum J (fun j _ => hV.comp (measurable_pi_apply j))).sub measurable_const
  have he : (fun Z : Config d N => ∑ j ∈ J, (F (Z j) - ∫ z, F z ∂μ)) = Y V + Y W := by
    funext Z
    simp only [Pi.add_apply,Y,W,Pi.sub_apply,integral_sub hi hVi,Finset.sum_sub_distrib]
    ring
  have hle : ENNReal.ofReal p ≤ ENNReal.ofReal 2 := ENNReal.ofReal_le_ofReal hp2
  rw [he]
  refine (eLpNorm_add_le (mge hp)).trans ((add_le_add
    ((eLpNorm_le_eLpNorm_of_exponent_le hle).trans
      ((middle_raw (by norm_num : (1:ℝ) ≤ 2) le_rfl hV hVi J).trans (mul_le_mul_right hVB _)))
    ((middle_raw hp hp2 hW hWi J).trans (mul_le_mul_right hWB _))).trans_eq ?_)
  rw [ENNReal.ofReal_mul (by positivity)]
  norm_num
  ring

#print axioms middle_two
end KineticRiesz.Pro.MainC

/-! Fubini for iterated Lᵖ norms. -/
set_option autoImplicit false
@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal
namespace KineticRiesz.Pro.MainC
open KineticRiesz.Impl.LaneB.LemStats
variable {d N : ℕ} {μ : Measure (Phase d)} [IsProbabilityMeasure μ]
  {p : ℝ} {G : Phase d → Phase d → Phase d → ℝ}

section
variable {α β F : Type*} [MeasurableSpace α] [MeasurableSpace β]
  {ν : Measure α} {ρ : Measure β} [SFinite ρ]
  [TopologicalSpace F] [MeasurableSpace F] [BorelSpace F] [ContinuousENorm F]
  [SecondCountableTopology F] [TopologicalSpace.PseudoMetrizableSpace F]

theorem menorm (x : ℝ≥0∞) : ‖x‖ₑ = x := rfl

theorem mfold_pow {f : α → F} (hp : 1 ≤ p) (hf : Measurable f) :
    eLpNorm f (ENNReal.ofReal p) ν ^ p = ∫⁻ x, ‖f x‖ₑ ^ p ∂ν := by
  have hp0 : 0 < p := by linarith
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (ENNReal.ofReal_pos.mpr hp0).ne'
      ENNReal.ofReal_ne_top hf.aestronglyMeasurable, ENNReal.toReal_ofReal hp0.le,one_div,
    ENNReal.rpow_inv_rpow hp0.ne']

theorem mfold_meas {f : α × β → F} (hp : 1 ≤ p) (hf : Measurable f) :
    Measurable (fun x => eLpNorm (fun y => f (x,y)) (ENNReal.ofReal p) ρ) := by
  have hp0 : 0 < p := by linarith
  have e (x : α) : eLpNorm (fun y => f (x,y)) (ENNReal.ofReal p) ρ =
      (∫⁻ y, ‖f (x,y)‖ₑ ^ p ∂ρ) ^ (1/p) := by
    have hf' : Measurable (fun y => f (x,y)) := hf.comp (measurable_const.prodMk measurable_id)
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (ENNReal.ofReal_pos.mpr hp0).ne'
        ENNReal.ofReal_ne_top hf'.aestronglyMeasurable,
      ENNReal.toReal_ofReal hp0.le]
  simp only [e]
  exact (hf.enorm.pow_const p).lintegral_prod_right'.pow_const _

theorem mfold {f : α × β → F} (hp : 1 ≤ p) (hf : Measurable f) :
    eLpNorm f (ENNReal.ofReal p) (ν.prod ρ) =
    eLpNorm (fun x => eLpNorm (fun y => f (x,y)) (ENNReal.ofReal p) ρ) (ENNReal.ofReal p) ν := by
  have hp0 : 0 < p := by linarith
  suffices ex : (eLpNorm f (ENNReal.ofReal p) (ν.prod ρ)) ^ p =
      (eLpNorm (fun x => eLpNorm (fun y => f (x,y)) (ENNReal.ofReal p) ρ) (ENNReal.ofReal p) ν)^p from
    le_antisymm (mroot hp ex.le) (mroot hp ex.ge)
  rw [mfold_pow hp hf,mfold_pow hp (mfold_meas hp hf),lintegral_prod _ (hf.enorm.pow_const p).aemeasurable]
  refine lintegral_congr fun x => ?_
  rw [menorm]
  exact (mfold_pow (ν := ρ) (f := fun y => f (x,y)) hp
    (hf.comp (measurable_const.prodMk measurable_id))).symm
end

#print axioms mfold
end KineticRiesz.Pro.MainC
