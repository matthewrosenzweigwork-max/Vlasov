module
public import KineticRiesz.Ext.KRDJ.Weak
public import Mathlib.MeasureTheory.Function.AEEqOfIntegral

set_option autoImplicit false
@[expose] public section
noncomputable section
open MeasureTheory Filter Set Metric Topology
open scoped ENNReal ComplexConjugate
namespace KineticRiesz.Pro.DJ
open KineticRiesz.Impl.LaneE.Criterion
attribute [local instance] sigmaFinite_volume_pos isAddHaarMeasure_volume_pos
  isAddHaarMeasure_volume_phase isAddHaarMeasure_volume_rconfig isAddHaarMeasure_volume_config

theorem bound_ae {E : Type} [MeasurableSpace E] {μ : Measure E}
    {w : E → ℂ} (hw : MemLp w ∞ μ) :
    ∀ᵐ x ∂μ, ‖w x‖ ≤ (eLpNorm w ∞ μ).toReal := by
  filter_upwards [ae_le_eLpNormEssSup (μ:=μ) (f:=w)] with x hx
  rw [← eLpNorm_exponent_top hw.aestronglyMeasurable] at hx
  simpa using ENNReal.toReal_mono hw.eLpNorm_ne_top hx

theorem bound_of_pairings {E : Type} [MeasurableSpace E] {μ : Measure E} [SigmaFinite μ]
    {u : E → ℂ} (hu : MemLp u ∞ μ) {C : ℝ} (hC : 0 ≤ C)
    (hb : ∀ ψ : E → ℂ, Integrable ψ μ →
      ‖∫ x, ψ x * u x ∂μ‖ ≤ ∫ x, C * ‖ψ x‖ ∂μ) : ∀ᵐ x ∂μ, ‖u x‖ ≤ C := by
  have H (n : ℕ) : ∀ᵐ x ∂μ, x ∈ spanningSets μ n → ‖u x‖ ≤ C := by
    let B := spanningSets μ n
    have hm : MeasurableSet B := measurableSet_spanningSets μ n
    let w := B.indicator u
    have hi : Integrable w μ :=
      (memLp_integrableOn hu (measure_spanningSets_lt_top μ n).ne).integrable_indicator hm
    have hw : ∀ᵐ x ∂μ, ‖‖w x‖‖ ≤ (eLpNorm u ∞ μ).toReal := by
      filter_upwards [bound_ae hu] with x hx
      by_cases h : x ∈ B
      · simpa [w,h]
      simp [w,h]
    have h2 : Integrable (fun x => ‖w x‖ ^ 2) μ := by
      simp_rw [sq]
      exact hi.norm.mul_bdd hi.norm.aestronglyMeasurable hw
    have hp : (fun x => ‖w x‖ ^ 2) ≤ᵐ[μ] fun x => C * ‖w x‖ := by
      refine ae_le_of_forall_setIntegral_le h2 (hi.norm.const_mul C) ?_
      intro S hS _
      have hj : Integrable (fun x => conj (w x)) μ := by
        exact hi.mono (Complex.continuous_conj.comp_aestronglyMeasurable hi.aestronglyMeasurable) (Eventually.of_forall fun x => by simp)
      have e := hb _ (hj.indicator hS)
      have hmul : (fun x => S.indicator (fun x => conj (w x)) x * u x) =
          S.indicator (fun x => ((‖w x‖ ^ 2 : ℝ) : ℂ)) := by
        funext x
        by_cases hx : x ∈ S
        · simp only [indicator_of_mem hx]
          by_cases hy : x ∈ B
          · simp only [w,indicator_of_mem hy,mul_comm (conj _),Complex.mul_conj,Complex.sq_norm]
          simp [w,hy]
        simp [hx]
      have hnorm : (fun x => C * ‖S.indicator (fun x => conj (w x)) x‖) =
          S.indicator (fun x => C * ‖w x‖) := by
        funext x
        by_cases hx : x ∈ S <;> simp [hx]
      rw [hmul,hnorm,integral_indicator hS,integral_indicator hS,
        integral_complex_ofReal, Complex.norm_real, Real.norm_eq_abs] at e
      exact (le_abs_self _).trans e
    filter_upwards [hp] with x hx hxB
    have he : ‖u x‖ ^ 2 ≤ C * ‖u x‖ := by
      simpa only [w,indicator_of_mem (show x ∈ B from hxB)] using hx
    nlinarith
  filter_upwards [ae_all_iff.2 H] with x hx
  obtain ⟨k,hk⟩ := mem_iUnion.mp (show x ∈ ⋃ n, spanningSets μ n by simp)
  exact hx k hk

variable {d N : ℕ} {K : Pos d → Pos d} {T : ℝ}
  {uT : Config d N → ℂ} {u : ℝ → Config d N → ℂ}
local notation "Y" => Config d N
local notation "Z" => ℝ × Config d N

theorem slice_bound (hu : IsBackwardWeakSol K T uT u) {s : ℝ} (hs : s ≤ T) :
    ∀ᵐ y ∂volume, ‖u s y‖ ≤ (eLpNorm uT ∞ volume).toReal := by
  refine bound_of_pairings (show MemLp (u s) ∞ volume from (hu.2.2.2.1 s hs).2)
    ENNReal.toReal_nonneg ?_
  intro ψ hψ
  let C := (eLpNorm uT ∞ volume).toReal
  have hb : ∀ᵐ t ∂volume.restrict (Iic T), ∀ᵐ y ∂volume, ‖u t y‖ ≤ C := by
    filter_upwards [Measure.ae_ae_of_ae_prod (bound_ae (spacetime_lp hu))] with t ht
    exact ht.mono fun y hy => hy.trans (ENNReal.toReal_mono hu.1.2.ne hu.2.2.1)
  have hc := (hu.2.2.2.2.1 ψ hψ).norm s hs
  by_contra! hn
  obtain ⟨δ,hδ,hd⟩ := Metric.mem_nhdsWithin_iff.mp (hc.preimage_mem_nhdsWithin (lt_mem_nhds hn))
  have ha : ∀ᵐ t ∂volume, t ∈ Iic T → ∀ᵐ y ∂volume, ‖u t y‖ ≤ C :=
    (ae_restrict_iff' measurableSet_Iic).mp hb
  obtain ⟨t,ht,h⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae
    (μ:=volume) (s := Ioo (s-δ) s) (by rw [Real.volume_Ioo];exact (ENNReal.ofReal_pos.mpr (by linarith)).ne') (ae_restrict_of_ae ha)
  have htT := ht.2.le.trans hs
  have hlt := hd (show t ∈ ball s δ ∩ Iic T from
    ⟨by rw [mem_ball,Real.dist_eq]; exact abs_lt.mpr ⟨by linarith [ht.1],by linarith [ht.2]⟩, htT⟩)
  exact (not_lt.mpr (norm_integral_le_of_norm_le (hψ.norm.const_mul C)
    ((h htT).mono fun y hy => by
      rw [norm_mul,mul_comm];exact mul_le_mul_of_nonneg_right hy (norm_nonneg _)))) hlt
#print axioms slice_bound
end KineticRiesz.Pro.DJ
