module

public import KineticRiesz.Impl.LaneC.LemFieldderKbound
public import KineticRiesz.Frozen.Shared.IsWeightedCharSol
public import KineticRiesz.Frozen.Shared.IsLengthAdmissible
public import KineticRiesz.Impl.LaneB.Glaeser

/-!
# lem:fieldder, conjunct 1: the subtracted mean in `L^♮_w` (eq:trunc, l.1851)

Consumer: lem:fieldder conjunct 1 (`B_i^{ij}(w)` is differentiable in the endpoint velocities and
continuous in `w`) and the mean-zero step (`E_k P_{ik} = 0`, l.2318).

`∫ f_w(y) G(y) dy = ∫ f₀(y) G(Φ_w y) dy` for `w ∈ [0,T]` (pushforward clause). Hence the mean
`m_w(z) = ∫ f_w(y) K^♮(z,y) dy` is differentiable in `z` and, with its derivative, jointly
continuous in `(w, z)` (`w` read through `projIcc`).
-/

set_option autoImplicit false

public section

open Set Filter Topology MeasureTheory Metric
open scoped NNReal ENNReal ContDiff

namespace KineticRiesz.Impl.LaneC.LemFieldderAux

open KineticRiesz KineticRiesz.LaneC.Sec2

variable {d : ℕ}

/-- Transport of integrals: `∫ f_t G = ∫ f₀ (G ∘ Φ_t)` for `t ∈ [0,T]`. -/
theorem integral_f_eq_comp {K : Pos d → Pos d} {w f₀ : Phase d → ℝ} {T : ℝ}
    {f : ℝ → Phase d → ℝ} {Φ : ℝ → Phase d → Phase d} (hf₀ : IsLengthAdmissible w f₀)
    (hsol : IsWeightedCharSol K w f₀ T f Φ) {t : ℝ} (ht : t ∈ Icc 0 T)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {G : Phase d → E} (hG : Continuous G) :
    ∫ y, f t y • G y = ∫ y, f₀ y • G (Φ t y) := by
  have hfc : Continuous (f t) := (hsol.regular t ht).1.continuous
  have hf0c : Continuous f₀ := hf₀.2.1.continuous
  have h1 : ∫ y, f t y • G y =
      ∫ y, G y ∂(volume.withDensity fun z => ENNReal.ofReal (f t z)) := by
    rw [integral_withDensity_eq_integral_toReal_smul hfc.measurable.ennreal_ofReal
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
    congr 1; funext y
    rw [ENNReal.toReal_ofReal (hsol.nonneg t ht y)]
  have h2 : ∫ y, f₀ y • G (Φ t y) =
      ∫ y, G (Φ t y) ∂(volume.withDensity fun z => ENNReal.ofReal (f₀ z)) := by
    rw [integral_withDensity_eq_integral_toReal_smul hf0c.measurable.ennreal_ofReal
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
    congr 1; funext y
    rw [ENNReal.toReal_ofReal (hf₀.1.1 y)]
  rw [h1, h2, ← hsol.pushforward t ht,
    integral_map (hsol.flow_continuous t ht).measurable.aemeasurable hG.aestronglyMeasurable]

/-- `f_t` is integrable for `t ∈ [0,T]`. -/
theorem f_integrable {K : Pos d → Pos d} {w f₀ : Phase d → ℝ} {T : ℝ}
    {f : ℝ → Phase d → ℝ} {Φ : ℝ → Phase d → Phase d} (hf₀ : IsLengthAdmissible w f₀)
    (hsol : IsWeightedCharSol K w f₀ T f Φ) {t : ℝ} (ht : t ∈ Icc 0 T) : Integrable (f t) := by
  have hfc : Continuous (f t) := (hsol.regular t ht).1.continuous
  have hf0c : Continuous f₀ := hf₀.2.1.continuous
  refine ⟨hfc.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun y => hsol.nonneg t ht y)]
  have e : ∫⁻ y, ENNReal.ofReal (f t y) =
      (volume.withDensity fun z => ENNReal.ofReal (f t z)) univ := by
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  rw [e, ← hsol.pushforward t ht, Measure.map_apply (hsol.flow_continuous t ht).measurable
    MeasurableSet.univ, preimage_univ, withDensity_apply _ MeasurableSet.univ,
    Measure.restrict_univ, ← hasFiniteIntegral_iff_ofReal
      (Eventually.of_forall fun y => hf₀.1.1 y)]
  exact hf₀.1.2.1.2

/-- The joint `K^♮` as a function on pairs, its derivative bound. -/
theorem Ksharp_fderiv_bound (hd : 2 ≤ d) {K : Pos d → Pos d} {χ : Pos d → ℝ} {s CK : ℝ}
    (hs : 0 ≤ s) (hK2 : ContDiffOn ℝ 2 K {0}ᶜ) (hK : KernelBounds s CK K) (hχ : IsRadialCutoff χ)
    {r₀ M : ℝ} (hr₀ : 0 < r₀) (hM : 0 < M) (N δ H α : ℝ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ p : Phase d × Phase d,
      ‖Ksharp K χ r₀ M N δ H α p.1 p.2‖ ≤ B ∧
      ‖fderiv ℝ (fun q : Phase d × Phase d => Ksharp K χ r₀ M N δ H α q.1 q.2) p‖ ≤ B := by
  obtain ⟨B, hB0, hB⟩ := Ksharp_bdd_lip hd hs hK2 hK hχ hr₀ hM N δ H α
  have hlip : LipschitzWith ⟨B, hB0⟩
      (fun q : Phase d × Phase d => Ksharp K χ r₀ M N δ H α q.1 q.2) :=
    LipschitzWith.of_dist_le_mul fun p q => by
      rw [dist_eq_norm, dist_eq_norm]; exact (hB p q).2
  exact ⟨B, hB0, fun p => ⟨(hB p p).1, norm_fderiv_le_of_lipschitz ℝ hlip⟩⟩

/-- The mean `m_t(z) = ∫ f_t(y) K^♮(z, y) dy` is differentiable in `z`, `t ∈ [0,T]`. -/
theorem mean_hasFDerivAt (hd : 2 ≤ d) {K : Pos d → Pos d} {χ : Pos d → ℝ} {s CK : ℝ}
    (hs : 0 ≤ s) (hK2 : ContDiffOn ℝ 2 K {0}ᶜ) (hK : KernelBounds s CK K) (hχ : IsRadialCutoff χ)
    {r₀ M : ℝ} (hr₀ : 0 < r₀) (hM : 0 < M) (N δ H α : ℝ) {g : Phase d → ℝ} (hg : Integrable g)
    (z : Phase d) :
    HasFDerivAt (fun z => ∫ y, g y • Ksharp K χ r₀ M N δ H α z y)
      (∫ y, g y • (fderiv ℝ (fun q : Phase d × Phase d => Ksharp K χ r₀ M N δ H α q.1 q.2)
        (z, y)).comp (ContinuousLinearMap.inl ℝ (Phase d) (Phase d))) z := by
  haveI : ContinuousSMul ℝ (Phase d × Phase d) := Prod.continuousSMul
  set J : Phase d × Phase d → Pos d := fun q => Ksharp K χ r₀ M N δ H α q.1 q.2 with hJ
  have hJc : ContDiff ℝ 2 J := Ksharp_contDiff hχ hK2 hr₀ hM N δ H α
  have hJd : Differentiable ℝ J := hJc.differentiable (by norm_num)
  have hJfc : Continuous (fderiv ℝ J) := hJc.continuous_fderiv (by norm_num)
  obtain ⟨B, hB0, hB⟩ := Ksharp_fderiv_bound hd hs hK2 hK hχ hr₀ hM N δ H α
  have hdiff : ∀ y z, HasFDerivAt (fun z => J (z, y))
      ((fderiv ℝ J (z, y)).comp (ContinuousLinearMap.inl ℝ (Phase d) (Phase d))) z := by
    intro y z
    exact (hJd (z, y)).hasFDerivAt.comp z (hasFDerivAt_prodMk_left (𝕜 := ℝ) z y)
  have hinl : ‖ContinuousLinearMap.inl ℝ (Phase d) (Phase d)‖ ≤ 1 :=
    ContinuousLinearMap.norm_inl_le_one _ _ _
  have hcz : ∀ z : Phase d, Continuous fun y : Phase d => J (z, y) := fun z =>
    hJd.continuous.comp (continuous_const.prodMk continuous_id)
  have hm : ∀ z : Phase d, AEStronglyMeasurable (fun y : Phase d => g y • J (z, y))
      (volume : Measure (Phase d)) := fun z =>
    hg.aestronglyMeasurable.smul (hcz z).aestronglyMeasurable
  have hcz' : Continuous fun y : Phase d =>
      (fderiv ℝ J (z, y)).comp (ContinuousLinearMap.inl ℝ (Phase d) (Phase d)) :=
    (hJfc.comp (continuous_const.prodMk continuous_id)).clm_comp continuous_const
  have hm' : AEStronglyMeasurable (fun y : Phase d =>
      g y • (fderiv ℝ J (z, y)).comp (ContinuousLinearMap.inl ℝ (Phase d) (Phase d)))
      (volume : Measure (Phase d)) :=
    hg.aestronglyMeasurable.smul hcz'.aestronglyMeasurable
  have hint : Integrable (fun y : Phase d => g y • J (z, y)) (volume : Measure (Phase d)) := by
    refine (hg.norm.mul_const B).mono' (hm z) (Eventually.of_forall fun y => ?_)
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_left (hB (z, y)).1 (norm_nonneg _)
  refine hasFDerivAt_integral_of_dominated_of_fderiv_le (μ := (volume : Measure (Phase d))) (x₀ := z)
    (bound := fun y => ‖g y‖ * B)
    (F := fun z y => g y • J (z, y))
    (F' := fun z y => g y • (fderiv ℝ J (z, y)).comp (ContinuousLinearMap.inl ℝ (Phase d) (Phase d)))
    (ball_mem_nhds z zero_lt_one) (Eventually.of_forall fun z => hm z) hint hm' ?_
    (hg.norm.mul_const B) ?_
  · refine Eventually.of_forall fun y z' _ => ?_
    rw [norm_smul]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
      ((mul_le_mul (hB (z', y)).2 hinl (norm_nonneg _) hB0).trans (by rw [mul_one]))
  · exact Eventually.of_forall fun y z' _ => (hdiff y z').const_smul (g y)

/-- `Φ_t z` is continuous in `t ∈ [0,T]`. -/
theorem flow_continuousOn_time {K : Pos d → Pos d} {w f₀ : Phase d → ℝ} {T : ℝ}
    {f : ℝ → Phase d → ℝ} {Φ : ℝ → Phase d → Phase d} (hsol : IsWeightedCharSol K w f₀ T f Φ)
    (z : Phase d) : ContinuousOn (fun t => Φ t z) (Icc 0 T) := fun t ht =>
  (hsol.flow_ode z t ht).continuousWithinAt

/-- Means against `f_t` of a bounded continuous kernel are jointly continuous in `(t, z)` on
`[0,T] × 𝔻` (dominated convergence after transport to `f₀`). -/
theorem mean_continuousOn {K : Pos d → Pos d} {w f₀ : Phase d → ℝ} {T : ℝ}
    {f : ℝ → Phase d → ℝ} {Φ : ℝ → Phase d → Phase d} (hf₀ : IsLengthAdmissible w f₀)
    (hsol : IsWeightedCharSol K w f₀ T f Φ) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {G : Phase d × Phase d → E} (hG : Continuous G) {B : ℝ} (hGb : ∀ p, ‖G p‖ ≤ B) :
    ContinuousOn (fun q : ℝ × Phase d => ∫ y, f q.1 y • G (q.2, y)) (Icc 0 T ×ˢ univ) := by
  have hf0c : Continuous f₀ := hf₀.2.1.continuous
  by_cases hT : 0 ≤ T
  swap
  · intro q hq; exact absurd (hq.1.1.trans hq.1.2) hT
  set π : ℝ → ℝ := fun t => ((projIcc 0 T hT t : Icc (0 : ℝ) T) : ℝ) with hπ
  have hπc : Continuous π := continuous_subtype_val.comp continuous_projIcc
  have hπm : ∀ t, π t ∈ Icc (0 : ℝ) T := fun t => (projIcc 0 T hT t).2
  have hΦc : ∀ y, Continuous fun t => Φ (π t) y := fun y =>
    (flow_continuousOn_time hsol y).comp_continuous hπc hπm
  have hc : Continuous fun q : ℝ × Phase d => ∫ y, f₀ y • G (q.2, Φ (π q.1) y) := by
    refine continuous_of_dominated (bound := fun y => ‖f₀ y‖ * B) (fun q => ?_)
      (fun q => Eventually.of_forall fun y => ?_) (hf₀.1.2.1.norm.mul_const B)
      (Eventually.of_forall fun y => ?_)
    · refine hf0c.aestronglyMeasurable.smul ?_
      exact (hG.comp (continuous_const.prodMk (hsol.flow_continuous _ (hπm q.1)))).aestronglyMeasurable
    · rw [norm_smul]; exact mul_le_mul_of_nonneg_left (hGb _) (norm_nonneg _)
    · exact continuous_const.smul (hG.comp (continuous_snd.prodMk ((hΦc y).comp continuous_fst)))
  refine hc.continuousOn.congr fun q hq => ?_
  have hq1 : π q.1 = q.1 := by simp only [hπ, projIcc_of_mem hT hq.1]
  simp only [hq1]
  exact integral_f_eq_comp hf₀ hsol hq.1 (hG.comp (continuous_const.prodMk continuous_id))

end KineticRiesz.Impl.LaneC.LemFieldderAux
