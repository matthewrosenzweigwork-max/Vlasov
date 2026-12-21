module
public import KineticRiesz.Pro.MainCEqualProject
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


variable {p : ℝ} {μ : Measure (Phase d)} [IsProbabilityMeasure μ]

/- Apply the proof of H_moment before adding the two orders. This allows
the distinct projections in decompose to be contracted separately. -/
theorem kickRow_meas (c : Bool) (hK : Measurable K) (hf : Measurable (vlasovForce K (f t)))
    (U : ℝ × Phase d × Phase d → ℝ) :
    Measurable fun z : Phase d × Phase d × Phase d => kickRow c K f U t z.1 z.2.1 z.2.2 := by
  have hD := measurable_fderiv ℝ U
  have hk : Measurable (fun p : Phase d × Phase d × Phase d => kick K (f t) p.1 p.2.2) :=
    measurable_const.prodMk ((hK.comp (measurable_fst.fst.sub measurable_snd.snd.fst)).sub
      (hf.comp measurable_fst.fst))
  cases c
  case true =>
    exact isBoundedBilinearMap_apply.continuous.measurable.comp
      ((hD.comp (measurable_const.prodMk (measurable_fst.prodMk measurable_snd.fst))).prodMk
        (measurable_const.prodMk (hk.prodMk measurable_const)))
  case false =>
    exact isBoundedBilinearMap_apply.continuous.measurable.comp
      ((hD.comp (measurable_const.prodMk (measurable_snd.fst.prodMk measurable_fst))).prodMk
        (measurable_const.prodMk (measurable_const.prodMk hk)))


theorem kickRow_bound (c : Bool) (x y z : Phase d)
    (hxy : DifferentiableAt ℝ U (t,x,y)) (hyx : DifferentiableAt ℝ U (t,y,x))
    (K : Pos d → Pos d) (f : ℝ → Phase d → ℝ) :
    |kickRow c K f U t x y z| ≤
      (‖velocity U t (x,y)‖ + ‖velocity U t (y,x)‖) * ‖K (x.1-z.1) - vlasovForce K (f t) x.1‖ := by
  let v := K (x.1-z.1) - vlasovForce K (f t) x.1
  cases c
  · have he : kickRow false K f U t x y z = velocity U t (y,x) (0,v) := by
      rw [velocity_apply hyx]; rfl
    rw [he]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_left (norm_nonneg _)) (norm_nonneg _))
    simpa only [Prod.norm_def, norm_zero, max_eq_right (norm_nonneg v), Real.norm_eq_abs] using
      (velocity U t (y,x)).le_opNorm (0,v)
  · have he : kickRow true K f U t x y z = velocity U t (x,y) (v,0) := by
      rw [velocity_apply hxy]; rfl
    rw [he]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_right (norm_nonneg _)) (norm_nonneg _))
    simpa only [Prod.norm_def, norm_zero, max_eq_left (norm_nonneg v), Real.norm_eq_abs] using
      (velocity U t (x,y)).le_opNorm (v,0)

theorem kickRow_moment (c : Bool) (hp : 1 ≤ p) (hK : Measurable K) (hf : Measurable (vlasovForce K (f t)))
    (hU : Continuous fun q => U (t,q)) (hd : ∀ᵐ q ∂μ.prod μ, DifferentiableAt ℝ U (t,q))
    {C : ℝ} (hM : ∀ x : Pos d, ∫⁻ z, ‖K (x-z.1) - vlasovForce K (f t) x‖ₑ ^ p ∂μ ≤ ENNReal.ofReal C) :
    threeLp μ p (kickRow c K f U t) ≤
      (2 * eLpNorm (fun q => ‖velocity U t q‖) (ENNReal.ofReal p) (μ.prod μ)) *
        (ENNReal.ofReal C) ^ (1/p) := by
  let D := fun q => ‖velocity U t q‖
  let A := fun q : Phase d × Phase d => D q + D q.swap
  have hD : Measurable D := (velocity_meas hU).norm
  have hA : Measurable A := hD.add (hD.comp measurable_swap)
  have hH := kickRow_meas c hK hf U
  have hp0 : 0 < p := by linarith
  have h1 : (1:ℝ≥0∞) ≤ ENNReal.ofReal p := by
    rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hp
  have he : eLpNorm A (ENNReal.ofReal p) (μ.prod μ) ≤
      2 * eLpNorm D (ENNReal.ofReal p) (μ.prod μ) := by
    change eLpNorm (D + D ∘ Prod.swap) _ _ ≤ _
    refine (eLpNorm_add_le h1).trans ?_
    rw [eLpNorm_comp_measurePreserving hD.aestronglyMeasurable Measure.measurePreserving_swap,two_mul]
  refine le_trans ?_ (mul_le_mul_left he ((ENNReal.ofReal C) ^ (1/p)))
  have hne := (ENNReal.ofReal_pos.mpr hp0).ne'
  unfold threeLp
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hne ENNReal.ofReal_ne_top hH.aestronglyMeasurable,
    eLpNorm_eq_lintegral_rpow_enorm_toReal hne ENNReal.ofReal_ne_top hA.aestronglyMeasurable,
    ENNReal.toReal_ofReal hp0.le, ← ENNReal.mul_rpow_of_nonneg _ _ (by positivity : 0 ≤ 1/p)]
  refine ENNReal.rpow_le_rpow ?_ (by positivity)
  have ha := measurePreserving_prodAssoc μ μ μ
  have hHm := hH.enorm.pow_const p
  have hHm' : Measurable (fun a : (Phase d × Phase d) × Phase d =>
      ‖kickRow c K f U t a.1.1 a.1.2 a.2‖ₑ ^ p) := hHm.comp ha.measurable
  rw [← ha.lintegral_comp hHm]
  change (∫⁻ a : (Phase d × Phase d) × Phase d,
    ‖kickRow c K f U t a.1.1 a.1.2 a.2‖ₑ ^ p ∂(μ.prod μ).prod μ) ≤ _
  rw [lintegral_prod _ hHm'.aemeasurable,
    ← lintegral_mul_const' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono_ae ?_
  filter_upwards [hd,ae_swap_of_ae hd] with q hq hq'
  have hpt (z : Phase d) :
      ‖kickRow c K f U t q.1 q.2 z‖ₑ ^ p ≤
        ‖A q‖ₑ ^ p * ‖K (q.1.1-z.1)-vlasovForce K (f t) q.1.1‖ₑ ^ p := by
    rw [← ENNReal.mul_rpow_of_nonneg _ _ hp0.le]
    refine ENNReal.rpow_le_rpow ?_ hp0.le
    have hAn : 0 ≤ A q := add_nonneg (norm_nonneg _) (norm_nonneg _)
    rw [← ofReal_norm, ← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_mul (norm_nonneg _),
      Real.norm_eq_abs,Real.norm_of_nonneg hAn]
    exact ENNReal.ofReal_le_ofReal (kickRow_bound c q.1 q.2 z hq hq' K f)
  refine (lintegral_mono hpt).trans ?_
  rw [lintegral_const_mul' _ _ (by finiteness)]
  exact mul_le_mul_right (hM q.1.1) _


theorem row_moment (c : Bool) (hp : 1 ≤ p) (hK : Measurable K)
    (hf : Measurable (vlasovForce K (f t)))
    (hU : Continuous fun q => U (t,q)) [IsProbabilityMeasure (densMeas (f t))]
    (hd : ∀ᵐ q ∂(densMeas (f t)).prod (densMeas (f t)), DifferentiableAt ℝ U (t,q))
    {C : ℝ} (hM : ∀ x : Pos d, ∫⁻ z, ‖K (x-z.1) - vlasovForce K (f t) x‖ₑ ^ p
      ∂densMeas (f t) ≤ ENNReal.ofReal C) :
    let μ := densMeas (f t)
    Measurable (Function.uncurry (row c K f U t)) ∧
    eLpNorm (Function.uncurry (row c K f U t)) (ENNReal.ofReal p) (μ.prod μ) ≤
      (2 * eLpNorm (fun q => ‖velocity U t q‖) (ENNReal.ofReal p) (μ.prod μ)) *
        (ENNReal.ofReal C) ^ (1/p) := by
  intro μ
  have hm := mp12 μ
  have hk := kickRow_meas c hK hf U
  have hs := hk.comp hm.measurable
  refine ⟨hs.stronglyMeasurable.integral_prod_left'.measurable,
    (eLpNorm_average (μ := μ) (ν := μ.prod μ) hp hs).trans ?_⟩
  rw [eLpNorm_comp_measurePreserving hk.aestronglyMeasurable hm]
  exact kickRow_moment c hp hK hf hU hd hM

theorem correction_moment (hp : 1 ≤ p) (hK : Measurable K)
    (hf : Measurable (vlasovForce K (f t)))
    (hU : Continuous fun q => U (t,q)) [IsProbabilityMeasure (densMeas (f t))]
    (hd : ∀ᵐ q ∂(densMeas (f t)).prod (densMeas (f t)), DifferentiableAt ℝ U (t,q))
    {C : ℝ} (hM : ∀ x : Pos d, ∫⁻ z, ‖K (x-z.1) - vlasovForce K (f t) x‖ₑ ^ p
      ∂densMeas (f t) ≤ ENNReal.ofReal C)
    {A : ℝ} (hA : ∀ x, ‖vlasovForce K (f t) x‖ ≤ A) :
    let μ := densMeas (f t)
    Measurable (Function.uncurry (correction K f U t)) ∧
    eLpNorm (Function.uncurry (correction K f U t)) (ENNReal.ofReal p) (μ.prod μ) ≤
      (ENNReal.ofReal A + 4 * (ENNReal.ofReal C) ^ (1/p)) *
      eLpNorm (fun q => ‖velocity U t q‖) (ENNReal.ofReal p) (μ.prod μ) := by
  intro μ
  let J := Function.uncurry (drift K f U t)
  let Y := Function.uncurry (row true K f U t)
  let Z := Function.uncurry (row false K f U t)
  let D := fun q => ‖velocity U t q‖
  let q := ENNReal.ofReal p
  let P := μ.prod μ
  have hA0 := (norm_nonneg _).trans (hA 0)
  have hq : 1 ≤ q := by
    rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hp
  have hJ : Measurable J := isBoundedBilinearMap_apply.continuous.measurable.comp
    ((velocity_meas hU).prodMk ((hf.comp measurable_fst.fst).prodMk (hf.comp measurable_snd.fst)))
  obtain ⟨hY,heY⟩ := row_moment true hp hK hf hU hd hM
  obtain ⟨hZ,heZ⟩ := row_moment false hp hK hf hU hd hM
  have heJ : eLpNorm J q P ≤ ENNReal.ofReal A * eLpNorm D q P := by
    rw [← Real.norm_of_nonneg hA0,ofReal_norm,← eLpNorm_const_smul]
    apply eLpNorm_mono hJ.aestronglyMeasurable
    intro z
    rw [Pi.smul_apply,norm_smul,Real.norm_of_nonneg hA0,Real.norm_of_nonneg (norm_nonneg _),mul_comm]
    exact ((velocity U t z).le_opNorm (vlasovForce K (f t) z.1.1,vlasovForce K (f t) z.2.1)).trans (mul_le_mul_of_nonneg_left
      (max_le (hA _) (hA _)) (norm_nonneg _))
  refine ⟨(hJ.add hY).add (hZ.comp measurable_swap),?_⟩
  change eLpNorm (J + Y + Z ∘ Prod.swap) q P ≤ _
  refine (eLpNorm_add_le hq).trans ?_
  rw [eLpNorm_comp_measurePreserving hZ.aestronglyMeasurable Measure.measurePreserving_swap]
  refine (add_le_add ((eLpNorm_add_le hq).trans (add_le_add heJ heY)) heZ).trans_eq ?_
  unfold D q P μ
  ring

#print axioms correction_moment
end KineticRiesz.Pro.MainC.Equal
