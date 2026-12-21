module
public import KineticRiesz.Pro.MainCCanonRemProjection

/-! The score derivative after centering in the middle variable. -/
set_option autoImplicit false
@[expose] public section
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal
namespace KineticRiesz.Pro.MainC
open KineticRiesz.LaneC.Sec2 KineticRiesz.Impl.LaneC.LemFieldderAux
variable {d N : ℕ} {K : Pos d → Pos d} {w f₀ a₀ : Phase d → ℝ}
    {f : ℝ → Phase d → ℝ} {Φ : ℝ → Phase d → Phase d}
    {χ : Pos d → ℝ} {ψ : ℝ → ℝ} {r₀ M δ α r b h u₀ t ζ : ℝ}
    {T : ℝ≥0} {Zf : Icc (0 : ℝ) T → Icc (0 : ℝ) T → Phase d → Phase d}

open KineticRiesz.Impl.LaneB.Vacuum KineticRiesz.Impl.LaneC.LemPairAux

open KineticRiesz.Exponents KineticRiesz.Impl.LaneE.Criterion KineticRiesz.Impl.LaneB.LemStats
open KineticRiesz.Impl.LaneC.ShiftsAux

variable {D : Phase d × Phase d → Pos d × Pos d →L[ℝ] ℝ}
    {μ : Measure (Phase d)} [IsProbabilityMeasure μ] {p : ℝ}

theorem scoreAccel_last_zero (hf₀ : IsLengthAdmissible w f₀)
    (hsol : IsWeightedCharSol K w f₀ T f Φ)
    (ht : t ∈ Icc (0:ℝ) T) (D : Phase d × Phase d → Pos d × Pos d →L[ℝ] ℝ)
    (x y : Phase d) : ∫ z, scoreAccel K f D t x y z ∂densMeas (f t) = 0 := by
  have := isProbabilityMeasure_densMeas_sol hf₀ hsol ht
  let L := (D (x,y)).comp (ContinuousLinearMap.inl ℝ (Pos d) (Pos d))
  let V := fun z : Phase d => K (x.1-z.1) - vlasovForce K (f t) x.1
  obtain ⟨h1,h2⟩ := kernel_integral_densMeas hsol ht x.1
  have hI : Integrable V (densMeas (f t)) := h1.sub (integrable_const _)
  have h0 : ∫ z, V z ∂densMeas (f t) = 0 := by
    unfold V
    rw [integral_sub h1 (integrable_const _), h2, integral_const]
    simp
  change (∫ z, L (V z) ∂densMeas (f t)) = 0
  rw [L.integral_comp_comm hI,h0,map_zero]

theorem scoreAccel_meas (hK : Measurable K) (hf : Measurable (vlasovForce K (f t)))
    (hD : Measurable D) :
    Measurable fun p : Phase d × Phase d × Phase d => scoreAccel K f D t p.1 p.2.1 p.2.2 :=
  isBoundedBilinearMap_apply.continuous.measurable.comp
    ((hD.comp (measurable_fst.prodMk measurable_snd.fst)).prodMk
      (((hK.comp (measurable_fst.fst.sub measurable_snd.snd.fst)).sub
        (hf.comp measurable_fst.fst)).prodMk measurable_const))

theorem scoreAccel_moment (hp : 1 ≤ p) (hK : Measurable K) (hf : Measurable (vlasovForce K (f t)))
    (hD : Measurable D)
    {C : ℝ} (hM : ∀ x : Pos d, ∫⁻ z, ‖K (x-z.1) - vlasovForce K (f t) x‖ₑ ^ p ∂μ ≤ ENNReal.ofReal C) :
    threeLp μ p (scoreAccel K f D t) ≤
      eLpNorm (fun q => ‖D q‖) (ENNReal.ofReal p) (μ.prod μ) * (ENNReal.ofReal C) ^ (1/p) := by
  let A := fun q => ‖D q‖
  have hA : Measurable A := hD.norm
  have hH := scoreAccel_meas hK hf hD
  have hp0 : 0 < p := by linarith
  have hne := (ENNReal.ofReal_pos.mpr hp0).ne'
  unfold threeLp
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hne ENNReal.ofReal_ne_top hH.aestronglyMeasurable,
    eLpNorm_eq_lintegral_rpow_enorm_toReal hne ENNReal.ofReal_ne_top hA.aestronglyMeasurable,
    ENNReal.toReal_ofReal hp0.le, ← ENNReal.mul_rpow_of_nonneg _ _ (by positivity : 0 ≤ 1/p)]
  refine ENNReal.rpow_le_rpow ?_ (by positivity)
  have ha := measurePreserving_prodAssoc μ μ μ
  have hHm := hH.enorm.pow_const p
  have hHm' : Measurable (fun a : (Phase d × Phase d) × Phase d =>
      ‖scoreAccel K f D t a.1.1 a.1.2 a.2‖ₑ ^ p) := hHm.comp ha.measurable
  rw [← ha.lintegral_comp hHm]
  change (∫⁻ a : (Phase d × Phase d) × Phase d,
    ‖scoreAccel K f D t a.1.1 a.1.2 a.2‖ₑ ^ p ∂(μ.prod μ).prod μ) ≤ _
  rw [lintegral_prod _ hHm'.aemeasurable,
    ← lintegral_mul_const' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono_ae ?_
  filter_upwards with q
  have hpt (z : Phase d) :
      ‖scoreAccel K f D t q.1 q.2 z‖ₑ ^ p ≤
        ‖A q‖ₑ ^ p * ‖K (q.1.1-z.1)-vlasovForce K (f t) q.1.1‖ₑ ^ p := by
    rw [← ENNReal.mul_rpow_of_nonneg _ _ hp0.le]
    refine ENNReal.rpow_le_rpow ?_ hp0.le
    have hAn : 0 ≤ A q := norm_nonneg _
    rw [← ofReal_norm, ← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_mul (norm_nonneg _),
      Real.norm_of_nonneg hAn]
    apply ENNReal.ofReal_le_ofReal
    simpa only [A,scoreAccel,kick, Prod.norm_def, norm_zero, max_eq_left (norm_nonneg _)] using
      (D q).le_opNorm (K (q.1.1-z.1)-vlasovForce K (f t) q.1.1,0)
  refine (lintegral_mono hpt).trans ?_
  rw [lintegral_const_mul' _ _ (by finiteness)]
  exact mul_le_mul_right (hM q.1.1) _

theorem centerMid_canonical {S : Phase d → Phase d → Phase d → ℝ}
    (hi : Integrable (fun r : Phase d × Phase d × Phase d => S r.1 r.2.1 r.2.2) (μ.prod (μ.prod μ)))
    (h3 : ∀ x y, ∫ z, S x y z ∂μ = 0) :
    IsCentered μ μ (contract μ (centerMid μ S)) ∧
    CanonicalThree μ (remainder μ (centerMid μ S)) := by
  have h12 : Integrable (fun p : (Phase d × Phase d) × Phase d => S p.1.1 p.1.2 p.2)
      ((μ.prod μ).prod μ) := (measurePreserving_prodAssoc μ μ μ).integrable_comp_of_integrable hi
  have hswap : Integrable (fun r : Phase d × Phase d × Phase d => S r.2.1 r.1 r.2.2)
      (μ.prod (μ.prod μ)) := (mp12 μ).integrable_comp_of_integrable hi
  have hJ : Integrable (Function.uncurry (omitMid μ S)) (μ.prod μ) := hswap.integral_prod_right
  have h0 : ∀ᵐ x ∂μ, ∫ z, omitMid μ S x z ∂μ = 0 := by
    filter_upwards [hi.prod_right_ae] with x hx
    have h' : Integrable (fun p : Phase d × Phase d => S x p.1 p.2) (μ.prod μ) := hx
    unfold omitMid
    rw [← integral_integral_swap h']
    simp only [h3,integral_zero]
  refine contract_centered (G := centerMid μ S)
    (hi.sub ((mp12 μ).integrable_comp_of_integrable
      (measurePreserving_snd.integrable_comp_of_integrable hJ))) ?_ ?_
  · filter_upwards [hswap.prod_left_ae] with q hq
    have h' : Integrable (fun y => S q.1 y q.2) μ := hq
    unfold centerMid
    rw [integral_sub h' (integrable_const _),integral_const]
    simp [omitMid]
  · filter_upwards [h12.prod_right_ae,Measure.quasiMeasurePreserving_fst.ae hJ.prod_right_ae,
      Measure.quasiMeasurePreserving_fst.ae h0] with q hq hjq hz
    have h' : Integrable (fun z => S q.1 q.2 z) μ := hq
    have hj : Integrable (fun z => omitMid μ S q.1 z) μ := hjq
    unfold centerMid
    rw [integral_sub h' hj,h3,hz,sub_zero]

#print axioms centerMid_canonical
#print axioms scoreAccel_moment
end KineticRiesz.Pro.MainC
