module
public import KineticRiesz.Impl.LaneH.SlowUltra.Galilean
public import KineticRiesz.Impl.LaneH.SlowUltra.EntropyJointWeak
public import Mathlib.MeasureTheory.Group.Convolution

set_option autoImplicit false
@[expose] public section
noncomputable section
namespace KineticRiesz.Impl.LaneH.SlowUltra
open MeasureTheory Set Filter Topology Metric KineticRiesz
open scoped ENNReal NNReal BoundedContinuousFunction
variable {d : ℕ}

theorem uniform_on_compact_of_common_lipschitz {X : Type*} [PseudoMetricSpace X]
    {K : Set X} (hK : IsCompact K) {L : ℝ≥0} {F : ℕ → X → ℝ} {G : X → ℝ}
    (hF : ∀ n, LipschitzWith L (F n)) (hG : LipschitzWith L G)
    (h : ∀ x ∈ K, Tendsto (fun n => F n x) atTop (𝓝 (G x))) :
    TendstoUniformlyOn F G atTop K := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  let r := ε/(3*((L:ℝ)+1))
  have hr : 0 < r := by dsimp [r]; positivity
  obtain ⟨S,hS⟩ := hK.elim_finite_subcover (fun u : K => ball u.1 r) (fun _ => isOpen_ball)
    (fun x hx => mem_iUnion.2 ⟨⟨x,hx⟩,mem_ball_self hr⟩)
  have hh : ∀ᶠ n in atTop, ∀ u ∈ S, dist (G u.1) (F n u.1) < ε/3 := by
    rw [eventually_all_finset]
    intro u _
    exact (Metric.tendsto_nhds.1 (h u.1 u.2) (ε/3) (by positivity)).mono (fun n hn => by rwa [dist_comm])
  filter_upwards [hh] with n hn x hx
  obtain ⟨u,hu,hxu⟩ := mem_iUnion₂.1 (hS hx)
  have hxu : dist x u.1 < r := mem_ball.1 hxu
  have hL : (L:ℝ)*r ≤ ε/3 := by
    have hpos : (0:ℝ) < (L:ℝ)+1 := by positivity
    dsimp [r]
    rw [← mul_div_assoc,div_le_iff₀ (mul_pos (by norm_num) hpos)]
    nlinarith [NNReal.coe_nonneg L]
  have hleft := (hG.dist_le_mul x u.1).trans ((mul_le_mul_of_nonneg_left hxu.le (NNReal.coe_nonneg L)).trans hL)
  have hright := (hF n).dist_le_mul u.1 x
  rw [dist_comm u.1 x] at hright
  have hright' := hright.trans ((mul_le_mul_of_nonneg_left hxu.le (NNReal.coe_nonneg L)).trans hL)
  linarith [dist_triangle (G x) (G u.1) (F n x),dist_triangle (G u.1) (F n u.1) (F n x),hn u hu]

def mollifiedMarginal (P : Measure (Phase d)) (b : Phase d → ℝ) (x : Phase d) : ℝ :=
  ∫ y, b (x-y) ∂P

theorem mollifiedMarginal_lip (P : Measure (Phase d)) [IsProbabilityMeasure P]
    (b : Phase d → ℝ) {L : ℝ≥0} (hL : LipschitzWith L b)
    {M : ℝ} (hM : ∀ x, ‖b x‖ ≤ M) : LipschitzWith L (mollifiedMarginal P b) := by
  apply LipschitzWith.of_dist_le_mul
  intro x z
  rw [Real.dist_eq,← Real.norm_eq_abs]
  have hi (a : Phase d) : Integrable (fun y => b (a-y)) P :=
    (integrable_const M).mono' (hL.continuous.comp (continuous_const.sub continuous_id)).aestronglyMeasurable
      (ae_of_all _ fun y => hM (a-y))
  unfold mollifiedMarginal
  rw [← integral_sub (hi x) (hi z)]
  have h : ‖∫ y, b (x-y)-b (z-y) ∂P‖ ≤ (L:ℝ)*dist x z * P.real univ :=
    norm_integral_le_of_norm_le_const (ae_of_all P fun y => by
      rw [← dist_eq_norm,← show dist (x-y) (z-y) = dist x z by simp [dist_eq_norm,sub_sub_sub_cancel_right]]
      exact hL.dist_le_mul (x-y) (z-y))
  simpa only [probReal_univ,mul_one] using h

theorem mollifiedMarginal_uniform (P : ℕ → Measure (Phase d)) (Q : Measure (Phase d))
    [∀ n, IsProbabilityMeasure (P n)] [IsProbabilityMeasure Q]
    (h : ∀ ψ : Phase d →ᵇ ℝ, Tendsto (fun n => ∫ z, ψ z ∂P n) atTop (𝓝 (∫ z, ψ z ∂Q)))
    (b : Phase d → ℝ) {L : ℝ≥0} (hL : LipschitzWith L b) {M : ℝ} (hM : ∀ x, ‖b x‖ ≤ M)
    {K : Set (Phase d)} (hK : IsCompact K) :
    TendstoUniformlyOn (fun n => mollifiedMarginal (P n) b) (mollifiedMarginal Q b) atTop K := by
  apply uniform_on_compact_of_common_lipschitz hK (fun n => mollifiedMarginal_lip (P n) b hL hM)
    (mollifiedMarginal_lip Q b hL hM)
  intro x _
  let F : C(Phase d,ℝ) := ⟨fun y => b (x-y),hL.continuous.comp (continuous_const.sub continuous_id)⟩
  let ψ := BoundedContinuousFunction.mkOfBound F (2*M) (fun y z => by
    change dist (b (x-y)) (b (x-z)) ≤ _
    exact (dist_le_norm_add_norm _ _).trans (by linarith [hM (x-y),hM (x-z)]))
  exact h ψ

theorem mollifiedMarginal_eq_withDensity (P : Measure (Phase d)) [IsProbabilityMeasure P]
    (b : Phase d → ℝ) (hb : Continuous b) (hn : ∀ x, 0 ≤ b x)
    {M : ℝ} (hM : ∀ x, ‖b x‖ ≤ M) (hpb : IsProbDensity b) :
    (P.prod (densMeas b)).map (fun p : Phase d × Phase d => p.1+p.2) =
      densMeas (mollifiedMarginal P b) := by
  have := LaneE.densMeas_isProbabilityMeasure hpb
  have : (volume : Measure (Phase d)).IsAddHaarMeasure := Measure.prod.instIsAddHaarMeasure volume volume
  let f := fun x y : Phase d => ENNReal.ofReal (b (x-y))
  have hfm : Measurable (Function.uncurry f) := hb.measurable.comp (measurable_fst.sub measurable_snd) |>.ennreal_ofReal
  have he (x : Phase d) : ENNReal.ofReal (mollifiedMarginal P b x) = ∫⁻ y, f x y ∂P := by
    have hi : Integrable (fun y => b (x-y)) P :=
      (integrable_const M).mono' (hb.comp (continuous_const.sub continuous_id)).aestronglyMeasurable
        (ae_of_all _ fun y => hM (x-y))
    exact ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun _ => hn _)
  ext1 A hA
  have hm : Measurable (fun p : Phase d × Phase d => p.1+p.2) := measurable_fst.add measurable_snd
  rw [Measure.map_apply hm hA]
  conv_rhs => rw [densMeas,withDensity_apply _ hA]
  simp_rw [he]
  rw [← lintegral_indicator hA]
  let I := fun q : Phase d × Phase d => (A.indicator (fun x => f x q.2)) q.1
  have hi : Measurable I := hfm.indicator (measurable_fst hA)
  rw [show (∫⁻ x, A.indicator (fun z => ∫⁻ y, f z y ∂P) x) =
      ∫⁻ q, I q ∂(volume.prod P) from by
      rw [lintegral_prod _ hi.aemeasurable]
      apply lintegral_congr; intro x
      by_cases hx : x ∈ A <;> simp [I,hx]]
  rw [← lintegral_prod_swap I]
  rw [← lintegral_indicator_one (hm hA)]
  let J : Phase d × Phase d → ℝ≥0∞ := ((fun p : Phase d × Phase d => p.1+p.2) ⁻¹' A).indicator (fun _ => 1)
  have hJm : Measurable J := measurable_const.indicator (hm hA)
  change (∫⁻ q, J q ∂P.prod (densMeas b)) = ∫⁻ q, (I ∘ Prod.swap) q ∂P.prod volume
  rw [lintegral_prod _ hJm.aemeasurable, lintegral_prod _ (hi.comp measurable_swap).aemeasurable]
  apply lintegral_congr; intro y
  have hai : MeasurableSet ((fun z : Phase d => y+z) ⁻¹' A) := (measurable_const.add measurable_id) hA
  rw [show (fun x : Phase d => J (y,x)) =
      (((fun z : Phase d => y+z) ⁻¹' A).indicator (fun _ => (1:ℝ≥0∞))) from by
      funext z; by_cases hz : y+z ∈ A <;> simp [J,hz],
    lintegral_indicator hai,lintegral_const,Measure.restrict_apply_univ,one_mul,
    densMeas,withDensity_apply _ hai,← lintegral_indicator hai]
  refine (lintegral_congr (fun z => ?_)).trans ((measurePreserving_add_left volume y).lintegral_comp
    ((hb.measurable.comp (measurable_id.sub measurable_const)).ennreal_ofReal.indicator hA))
  by_cases hz : y+z ∈ A
  · simp [I,f,hz,add_sub_cancel_left]
  · simp [I,hz]

end KineticRiesz.Impl.LaneH.SlowUltra
