module
public import KineticRiesz.Ext.KRFluct.Param
public import KineticRiesz.Ext.KRField.CLT
public import KineticRiesz.Impl.LaneC.LemFieldderMeanZero
public import KineticRiesz.LaneE.SourceMeas

/-! Integrated Duhamel formula along the weighted characteristic flow. -/
set_option autoImplicit false
@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set
open KineticRiesz.Impl.LaneE.Criterion (isProbabilityMeasure_densMeas_sol measurable_kernel)
open scoped ENNReal NNReal
namespace KineticRiesz.Pro.Fluct
open KineticRiesz.Fluct

variable {d N : ℕ} {K : Pos d → Pos d} {w f₀ : Phase d → ℝ}
  {T : ℝ≥0} {f : ℝ → Phase d → ℝ} {Φ : ℝ → Phase d → Phase d}
  {Zf : Icc (0:ℝ) T → Icc (0:ℝ) T → Phase d → Phase d}
open KineticRiesz.Impl.LaneC.LemFieldderAux (flowAt_comp_phi)

def sourceMean (K : Pos d → Pos d) (f : ℝ → Phase d → ℝ) (t : Icc (0:ℝ) T)
    (G : Icc (0:ℝ) t → Phase d → ℝ) (a : ℝ) :=
  ∫ y, linSource K (f a) (G (clampSub t a)) y ∂densMeas (f a)

theorem mean_identity (hd : 2 ≤ d) (hK2 : ContDiffOn ℝ 2 K {0}ᶜ)
    {s CK : ℝ} (hs : 0 ≤ s) (hKb : KernelBounds s CK K) (hr : EqRange d s)
    (hw : IsAdmissibleWeight w) (hf : IsLengthAdmissible w f₀)
    (hT : (T : ℝ≥0∞) < vlasovTStar K w f₀)
    (hsol : IsWeightedCharSol K w f₀ T f Φ) (hZ : IsVlasovTwoTimeFlowOn K T (fun t => f t) Zf)
    {t : Icc (0:ℝ) T} {g : Phase d → ℝ} {G : Icc (0:ℝ) t → Phase d → ℝ}
    (hg : Continuous g) (hgc : HasCompactSupport g)
    (hG : BackwardSolves K T (fun t => f t) Zf t g G) :
    IntervalIntegrable (sourceMean K f t G) volume 0 t ∧
    (∫ y, G ⟨0,le_rfl,t.2.1⟩ y * f₀ y) =
      (∫ y, g y * f t y) + ∫ a in (0:ℝ)..t, sourceMean K f t G a := by
  have := densMeas_isProbabilityMeasure' hf.1
  have hμ : IsProbDensity (f t) := by
    have hprob := isProbabilityMeasure_densMeas_sol hf hsol t.2
    exact KineticRiesz.Impl.LaneE.Criterion.isProbDensity_of_continuous
      (hsol.regular t t.2).1.continuous (hsol.nonneg t t.2) hprob
  let A := Ioc (0:ℝ) (t:ℝ)
  let S (a : ℝ) (z : Phase d) := linSource K (f (clampT T a)) (G (clampSub t a)) z
  let H (a : ℝ) (z : Phase d) := S a (Φ (clampT T a) z)
  have hm : Measurable (Function.uncurry S) := meas_source hd hK2 hs hKb hr hw hf hsol hG
  have hHm : Measurable (Function.uncurry H) :=
    hm.comp (measurable_fst.prodMk (clamped_flow_meas hsol))
  obtain ⟨C,hC⟩ := KineticRiesz.LaneE.linBackward_B0 hd hK2 hs hKb hr hw hf hT hsol
  obtain ⟨D,hD⟩ := hG.2.1
  have hHi : Integrable (Function.uncurry H) ((volume.restrict A).prod (densMeas f₀)) := by
    have : IsFiniteMeasure (volume.restrict A) := by unfold A; infer_instance
    refine Integrable.of_bound hHm.aestronglyMeasurable (C*D) (Eventually.of_forall fun p => ?_)
    rw [Real.norm_eq_abs]
    exact (hC _ (clampT T p.1).2 _ (hG.1 (clampSub t p.1)).continuous.measurable
      D (fun z => (hD _ z).1) _).2
  have hmean : sourceMean K f t G =ᵐ[volume.restrict A] fun a => ∫ z, H a z ∂densMeas f₀ := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with a ha
    have haT : a ∈ Icc (0:ℝ) T := ⟨ha.1.le,ha.2.trans t.2.2⟩
    have hcl : (clampT T a : ℝ) = a := congrArg Subtype.val (projIcc_of_mem T.2 haT)
    have hmS : Measurable (S a) := hm.comp measurable_prodMk_left
    have he : ∫ z, S a z ∂densMeas (f a) = ∫ z, S a (Φ a z) ∂densMeas f₀ := by
      rw [densMeas, ← hsol.pushforward a haT,
        integral_map (hsol.flow_continuous a haT).measurable.aemeasurable hmS.aestronglyMeasurable]
      rfl
    simpa only [sourceMean, H, S, hcl] using he
  have hcomp (a : ℝ) (ha : a ∈ Icc (0:ℝ) T) (y : Phase d) :
      Zf (clampT T a) (clampT T 0) y = Φ a y := by
    have h := flowAt_comp_phi hd hK2 hs hKb hr hw hsol hZ ha (left_mem_Icc.mpr T.2) y
    rw [hsol.flow_zero] at h
    exact h
  have hpoint (z : Phase d) :
      G ⟨0,le_rfl,t.2.1⟩ z = g (Φ t z) + ∫ a in A, H a z := by
    have he := (hG.2.2.2 ⟨0,le_rfl,t.2.1⟩ z).2.2
    have hc : clampT T t = t := projIcc_val T.2 t
    have ht' := hcomp t t.2 z
    rw [hc] at ht'
    refine he.trans (congrArg₂ (· + ·) (congrArg g ht') ?_)
    rw [intervalIntegral.integral_of_le t.2.1]
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with a ha
    have haT : a ∈ Icc (0:ℝ) T := ⟨ha.1.le,ha.2.trans t.2.2⟩
    have hcl : (clampT T a : ℝ) = a := congrArg Subtype.val (projIcc_of_mem T.2 haT)
    simp only [H, S, hcomp a haT, hcl]
  refine ⟨(intervalIntegrable_iff_integrableOn_Ioc_of_le t.2.1).mpr
    (hHi.integral_prod_left.congr hmean.symm), ?_⟩
  have hterm : Integrable (fun z => g (Φ t z)) (densMeas f₀) := by
    obtain ⟨B,hB⟩ := hgc.exists_bound_of_continuous hg
    exact Integrable.of_bound (hg.comp (hsol.flow_continuous t t.2)).aestronglyMeasurable
      B (Eventually.of_forall fun z => hB _)
  have hpush : ∫ y, g y ∂densMeas (f t) = ∫ z, g (Φ t z) ∂densMeas f₀ := by
    rw [densMeas, ← hsol.pushforward t t.2,
      integral_map (hsol.flow_continuous t t.2).measurable.aemeasurable hg.aestronglyMeasurable]
    rfl
  rw [← integral_densMeas hf.1, ← integral_densMeas hμ, hpush,
    intervalIntegral.integral_of_le t.2.1, integral_congr_ae hmean]
  simp_rw [hpoint]
  have hswap : Integrable (fun z => ∫ a in A, H a z) (densMeas f₀) := hHi.integral_prod_right
  rw [integral_add hterm hswap]
  exact congrArg (_ + ·) (integral_integral_swap (f := H) hHi).symm

#print axioms mean_identity
end KineticRiesz.Pro.Fluct
