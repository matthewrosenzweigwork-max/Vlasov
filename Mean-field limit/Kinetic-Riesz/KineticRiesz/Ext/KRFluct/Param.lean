module
public import KineticRiesz.Ext.KRFluct.Centered
public import KineticRiesz.Ext.KRIBP.Source
public import KineticRiesz.Frozen.LaneE.LinBackwardExistsUnique

/-! Joint measurability for time-indexed fields. -/
set_option autoImplicit false
@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set
open KineticRiesz.Impl.LaneE.Criterion (kernel_integral_densMeas measurable_kernel)
open scoped ENNReal NNReal
namespace KineticRiesz.Pro.Fluct
open KineticRiesz.Fluct

variable {d N : ℕ} {K : Pos d → Pos d} {w f₀ : Phase d → ℝ}
  {T : ℝ≥0} {f : ℝ → Phase d → ℝ} {Φ : ℝ → Phase d → Phase d}
  {Zf : Icc (0:ℝ) T → Icc (0:ℝ) T → Phase d → Phase d}
  {A U : Type*} [MeasurableSpace A] [MeasurableSpace U]

/-- Directional derivatives by difference quotients, without joint smoothness. -/
theorem meas_dir {G : U → Phase d → ℝ} (hm : Measurable (Function.uncurry G))
    (hd : ∀ u, ContDiff ℝ 1 (G u)) {a : A → U} {x v : A → Phase d}
    (ha : Measurable a) (hx : Measurable x) (hv : Measurable v) :
    Measurable fun z => fderiv ℝ (G (a z)) (x z) (v z) := by
  let H (n : ℕ) (z : A) := ((n:ℝ)+1) *
    (G (a z) (x z + (1 / ((n:ℝ)+1)) • v z) - G (a z) (x z))
  have hH (n : ℕ) : Measurable (H n) :=
    (measurable_const (a := ((n:ℝ)+1))).mul ((hm.comp (ha.prodMk (hx.add ((measurable_const (a := 1 / ((n:ℝ)+1))).smul hv)))).sub
      (hm.comp (ha.prodMk hx)))
  refine measurable_of_tendsto_metrizable hH (tendsto_pi_nhds.mpr fun z => ?_)
  have hφ : HasFDerivAt (G (a z)) (fderiv ℝ (G (a z)) (x z)) (x z + (0 : ℝ) • v z) := by
    rw [zero_smul, add_zero]
    exact ((hd (a z)).differentiable one_ne_zero (x z)).hasFDerivAt
  have hl : HasDerivAt (fun t : ℝ => x z + t • v z) ((1 : ℝ) • v z) 0 :=
    ((hasDerivAt_id' (0 : ℝ)).smul_const (v z)).const_add (x z)
  rw [one_smul] at hl
  have hslope := hasDerivAt_iff_tendsto_slope_zero.mp (hφ.comp_hasDerivAt (0:ℝ) hl)
  have ht : Tendsto (fun m : ℕ => 1 / ((m : ℝ) + 1)) atTop (𝓝[≠] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨tendsto_one_div_add_atTop_nhds_zero_nat,
      Eventually.of_forall (fun m => ne_of_gt (by positivity))⟩
  refine (hslope.comp ht).congr (fun m => ?_)
  simp only [Function.comp_apply, zero_add, smul_eq_mul, one_div, inv_inv, H, zero_smul, add_zero]

theorem clamped_flow_meas (hsol : IsWeightedCharSol K w f₀ T f Φ) :
    Measurable (Function.uncurry fun (b : ℝ) (z : Phase d) => Φ (clampT T b) z) := by
  have hc : Continuous (clampT T) := continuous_projIcc (h := T.2)
  refine measurable_uncurry_of_continuous_of_measurable (fun z => ?_)
    (fun b => (hsol.flow_continuous _ (clampT T b).2).measurable)
  exact (continuousOn_iff_continuous_domRestrict.mp
    (show ContinuousOn (fun u => Φ u z) (Icc (0:ℝ) T) from
      fun u hu => (hsol.flow_ode z u hu).continuousWithinAt)).comp hc

theorem meas_int {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [MeasurableSpace V] [BorelSpace V] [SecondCountableTopology V]
    (hsol : IsWeightedCharSol K w f₀ T f Φ)
    {b : A → ℝ} (hb : Measurable b) {F : A → Phase d → V}
    (hm : Measurable (Function.uncurry F)) :
    Measurable fun p => ∫ y, F p y ∂densMeas (f (clampT T (b p))) := by
  have he (p : A) : ∫ y, F p y ∂densMeas (f (clampT T (b p))) =
      ∫ z, F p (Φ (clampT T (b p)) z) ∂densMeas f₀ := by
    have hm0 : Measurable (F p) := hm.comp measurable_prodMk_left
    rw [densMeas, ← hsol.pushforward _ (clampT T (b p)).2,
      integral_map (hsol.flow_continuous _ (clampT T (b p)).2).measurable.aemeasurable
        hm0.aestronglyMeasurable]
    rfl
  have : SFinite (densMeas f₀) := by unfold densMeas; infer_instance
  simp_rw [he]
  exact (hm.comp (measurable_fst.prodMk ((clamped_flow_meas hsol).comp
    ((hb.comp measurable_fst).prodMk measurable_snd)))).stronglyMeasurable.integral_prod_right'.measurable

theorem meas_source (hd : 2 ≤ d) (hK2 : ContDiffOn ℝ 2 K {0}ᶜ)
    {s CK : ℝ} (hs : 0 ≤ s) (hKb : KernelBounds s CK K) (hr : EqRange d s)
    (hw : IsAdmissibleWeight w) (hf : IsLengthAdmissible w f₀)
    (hsol : IsWeightedCharSol K w f₀ T f Φ) {t : Icc (0:ℝ) T}
    {g : Phase d → ℝ} {G : Icc (0:ℝ) t → Phase d → ℝ}
    (hG : BackwardSolves K T (fun t => f t) Zf t g G) :
    Measurable (Function.uncurry fun (b : ℝ) (z : Phase d) =>
      linSource K (f (clampT T b)) (G (clampSub t b)) z) := by
  obtain ⟨C,hC⟩ := hG.2.1
  have hk := measurable_kernel hK2
  have hc : Continuous (clampSub t) := continuous_projIcc (h := t.2.1)
  unfold Function.uncurry
  simp_rw [linSource_eq hd hK2 hs hKb hr hw hf hsol _ _ (hG.1 _) (hC _)]
  apply meas_int hsol measurable_fst
  exact meas_dir hG.2.2.1 hG.1 (hc.measurable.comp (measurable_fst.comp measurable_fst))
    measurable_snd (measurable_const.prodMk (hk.comp ((measurable_fst.comp measurable_snd).sub
      (measurable_fst.comp (measurable_snd.comp measurable_fst)))))

#print axioms meas_source

theorem meas_row (hsol : IsWeightedCharSol K w f₀ T f Φ)
    {G : U → Phase d → ℝ} (hm : Measurable (Function.uncurry G))
    (hd : ∀ u, ContDiff ℝ 1 (G u)) (hk : Measurable K)
    {a : A → U} {b : A → ℝ} {x y : A → Phase d}
    (ha : Measurable a) (hb : Measurable b) (hx : Measurable x) (hy : Measurable y) :
    Measurable fun z => rowForce K (f (clampT T (b z))) (G (a z)) (x z) (y z) := by
  have hF : Measurable fun z => vlasovForce K (f (clampT T (b z))) (x z).1 := by
    have hEq (z : A) := (kernel_integral_densMeas hsol (clampT T (b z)).2 (x z).1).2
    simp_rw [← hEq]
    apply meas_int hsol hb
    exact hk.comp ((hx.fst.comp measurable_fst).sub (measurable_fst.comp measurable_snd))
  exact meas_dir hm hd ha hx (measurable_const.prodMk ((hk.comp (hx.fst.sub hy.fst)).sub hF))

theorem meas_centered (hsol : IsWeightedCharSol K w f₀ T f Φ)
    {G : U → Phase d → ℝ} (hm : Measurable (Function.uncurry G))
    (hd : ∀ u, ContDiff ℝ 1 (G u)) (hk : Measurable K)
    {a : A → U} {b : A → ℝ} {x y : A → Phase d}
    (ha : Measurable a) (hb : Measurable b) (hx : Measurable x) (hy : Measurable y) :
    Measurable fun z => centeredForce K (f (clampT T (b z))) (G (a z)) (x z) (y z) := by
  apply (meas_row hsol hm hd hk ha hb hx hy).sub
  apply meas_int hsol hb
  exact meas_row hsol hm hd hk (ha.comp measurable_fst) (hb.comp measurable_fst)
    measurable_snd (hy.comp measurable_fst)

def absResidual (K : Pos d → Pos d) (f : ℝ → Phase d → ℝ) (t : Icc (0:ℝ) T)
    (G : Icc (0:ℝ) t → Phase d → ℝ) (N : ℕ) (p : ℝ × Config d N) :=
  |residual (centeredForce K (f (clampT T p.1)) (G (clampSub t p.1))) p.2|

theorem meas_absResidual (hsol : IsWeightedCharSol K w f₀ T f Φ)
    {t : Icc (0:ℝ) T} {g : Phase d → ℝ} {G : Icc (0:ℝ) t → Phase d → ℝ}
    (hG : BackwardSolves K T (fun t => f t) Zf t g G) (hk : Measurable K) (N : ℕ) :
    Measurable (absResidual K f t G N) := by
  have hc : Continuous (clampSub t) := continuous_projIcc (h := t.2.1)
  refine (measurable_const.mul (Finset.measurable_fun_sum _ fun i _ =>
    Finset.measurable_fun_sum _ fun j _ => ?_)).abs
  exact meas_centered hsol hG.2.2.1 hG.1 hk (hc.measurable.comp measurable_fst) measurable_fst
    ((measurable_pi_apply i).comp measurable_snd) ((measurable_pi_apply j).comp measurable_snd)

#print axioms meas_absResidual
end KineticRiesz.Pro.Fluct
