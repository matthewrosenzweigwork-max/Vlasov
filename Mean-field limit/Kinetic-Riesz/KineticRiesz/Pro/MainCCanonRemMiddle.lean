module
public import KineticRiesz.Pro.MainCCanonRemSplit
public import KineticRiesz.Pro.MainCRemBound
public import KineticRiesz.Pro.MainCRemConvolution

/-! Integrate the middle variable of the position term against the
actual one-particle law. Spatial integration by parts in that variable
is supplied by rem_convolution for each of the two score placements. -/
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

theorem averaged_mid_integral {μ : Measure (Phase d)} [IsProbabilityMeasure μ]
    {A B M : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (hh : 0 < h) (ht : 0 ≤ t)
    {F G : Phase d → ℝ → ℝ}
    (hc : Continuous (Function.uncurry F)) (hd : Continuous (Function.uncurry G))
    (hFG : ∀ y, ∀ u ∈ Icc (max (t-h) 0) t, ‖F y u‖ ≤ M ∧ ‖G y u‖ ≤ M)
    (hav : ∀ u ∈ Icc (max (t-h) 0) t,
      |∫ y, F y u ∂μ| ≤ A ∧ |∫ y, G y u ∂μ| ≤ B) :
    |∫ y, (∫ u in max (t-h) 0..t, (1-(t-u)/h)*F y u - (1-(t-u)/h)*G y u) ∂μ| ≤
      (A+B)*h := by
  let W := fun (y : Phase d) (u : ℝ) => (1-(t-u)/h)*F y u - (1-(t-u)/h)*G y u
  have hl : max (t-h) 0 ≤ t := max_le (by linarith) ht
  have hw : Continuous (Function.uncurry W) := by
    have hL : Continuous fun q : Phase d × ℝ => 1-(t-q.2)/h := by fun_prop
    exact (hL.mul hc).sub (hL.mul hd)
  have hi : Integrable (Function.uncurry W)
      (μ.prod (volume.restrict (Ioc (max (t-h) 0) t))) := by
    apply Integrable.of_bound hw.aestronglyMeasurable (M+M)
    filter_upwards [Measure.quasiMeasurePreserving_snd.ae
        (ae_restrict_mem (μ := volume) (measurableSet_Ioc (a := max (t-h) 0) (b := t)))] with q hq
    have hu := Ioc_subset_Icc_self hq
    refine (norm_sub_le _ _).trans (add_le_add ?_ ?_) <;>
      rw [norm_mul,Real.norm_eq_abs (1-_)] <;>
      refine (mul_le_of_le_one_left (norm_nonneg _) (triangular_weight_bound hh hu)).trans ?_
    · exact (hFG q.1 q.2 hu).1
    · exact (hFG q.1 q.2 hu).2
  change |∫ y, (∫ u in max (t-h) 0..t, W y u) ∂μ| ≤ _
  simp only [intervalIntegral.integral_of_le hl]
  rw [integral_integral_swap hi, ← intervalIntegral.integral_of_le hl, ← Real.norm_eq_abs]
  refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := A+B) ?_).trans ?_
  · intro u hu
    rw [uIoc_of_le hl] at hu
    have hu' := Ioc_subset_Icc_self hu
    have hF : Integrable (fun y => F y u) μ :=
      Integrable.of_bound (hc.comp (continuous_id.prodMk continuous_const)).measurable.aestronglyMeasurable
        M (Eventually.of_forall fun y => (hFG y u hu').1)
    have hG : Integrable (fun y => G y u) μ :=
      Integrable.of_bound (hd.comp (continuous_id.prodMk continuous_const)).measurable.aestronglyMeasurable
        M (Eventually.of_forall fun y => (hFG y u hu').2)
    unfold W
    rw [integral_sub (hF.const_mul _) (hG.const_mul _), integral_const_mul, integral_const_mul,
      ← mul_sub, norm_mul,Real.norm_eq_abs (1-_)]
    refine (mul_le_of_le_one_left (norm_nonneg _) (triangular_weight_bound hh hu')).trans ?_
    rw [Real.norm_eq_abs]
    exact (abs_sub _ _).trans (add_le_add (hav u hu').1 (hav u hu').2)
  · rw [abs_of_nonneg (sub_nonneg.mpr hl)]
    exact mul_le_mul_of_nonneg_left (by linarith [le_max_left (t-h) 0]) (add_nonneg hA hB)

#print axioms averaged_mid_integral
end KineticRiesz.Pro.MainC
