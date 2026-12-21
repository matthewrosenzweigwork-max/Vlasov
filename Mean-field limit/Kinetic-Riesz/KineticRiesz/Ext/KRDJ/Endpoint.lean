module
public import KineticRiesz.Ext.KRDJ.Identity

set_option autoImplicit false
@[expose] public section
noncomputable section
open MeasureTheory Filter Set Metric Topology
open scoped ENNReal ComplexConjugate
namespace KineticRiesz.Pro.DJ
open KineticRiesz.Impl.LaneE.Criterion
attribute [local instance] sigmaFinite_volume_pos isAddHaarMeasure_volume_pos
  isAddHaarMeasure_volume_phase isAddHaarMeasure_volume_rconfig isAddHaarMeasure_volume_config


theorem weighted_limit {F : ℝ → ℂ} {s t δ : ℝ} (hst : s ≤ t) (hδ : 0 < δ)
    (hc : ContinuousOn F (Iic t)) {y : ℂ}
    (h : ∀ r : ℝ, 0 < r → r ≤ δ → ∀ a : ℝ → ℝ, ContDiff ℝ 1 a →
      tsupport a ⊆ Icc (s-r) (t+r) → a t = 1 →
      (∫ x in Iic t, ((deriv a x : ℝ) : ℂ) * F x) = y) :
    F s = y := by
  apply Eq.symm
  rw [← sub_eq_zero,← norm_eq_zero]
  apply le_antisymm _ (norm_nonneg _)
  apply le_of_forall_pos_le_add
  intro ε hε
  obtain ⟨ρ,hρ,hc'⟩ := Metric.continuousWithinAt_iff.mp (hc s hst) ε hε
  let r := min δ (ρ/2)
  have hr : 0 < r := lt_min hδ (half_pos hρ)
  obtain ⟨a,ha,hs,hat,hp,hsub,hi,hm⟩ := time_cut hst hr
  have hb : ∀ x ≤ t, ‖((deriv a x : ℝ) : ℂ) * (F x - F s)‖ ≤ deriv a x * ε := by
    intro x hx
    by_cases he : deriv a x = 0
    · simp [he]
    rw [norm_mul, Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (hp x hx)]
    apply mul_le_mul_of_nonneg_left _ (hp x hx)
    rw [← dist_eq_norm]
    apply (hc' hx _).le
    obtain ⟨h₁,h₂⟩ := hsub x hx he
    rw [Real.dist_eq]
    exact abs_lt.mpr ⟨by linarith [show r ≤ ρ/2 from min_le_right _ _],by linarith⟩
  have hi' : IntegrableOn (fun x => ((deriv a x : ℝ) : ℂ) * (F x - F s)) (Iic t) := by
    apply (hi.mul_const ε).mono'
    · exact (Complex.continuous_ofReal.comp (ha.continuous_deriv le_rfl)).aestronglyMeasurable.mul
        ((hc.sub continuousOn_const).aestronglyMeasurable measurableSet_Iic)
    exact (ae_restrict_mem measurableSet_Iic).mono hb
  have hi0 : IntegrableOn (fun x => ((deriv a x : ℝ) : ℂ) * F s) (Iic t) :=
    hi.ofReal.mul_const _
  have hie : IntegrableOn (fun x => ((deriv a x : ℝ) : ℂ) * F x) (Iic t) :=
    (hi'.add hi0).congr (Eventually.of_forall fun x => by simp [mul_sub])
  have he := norm_integral_le_of_norm_le (hi.mul_const ε)
    ((ae_restrict_mem measurableSet_Iic).mono hb)
  simp_rw [mul_sub] at he
  rw [integral_sub hie hi0,h r hr (min_le_left _ _) a ha hs hat,integral_mul_const,
    integral_complex_ofReal, hm, integral_mul_const, hm] at he
  simpa using he

variable {d N : ℕ} {K : Pos d → Pos d} {T : ℝ}
  {uT : Config d N → ℂ} {u : ℝ → Config d N → ℂ}
local notation "Y" => Config d N
local notation "Z" => ℝ × Config d N


theorem pullback (hK : ContDiffOn ℝ 2 K {0}ᶜ) : WeakTrace (N:=N) K T := by
  intro R hR X s t hs hst ht v u hu ψ hψ hc hsub
  have hp : ContDiff ℝ 1 ψ := hψ.of_le (by simp)
  obtain ⟨δ,hδ,hsep⟩ := X.test_localize (hs.trans (hst.trans ht)) hc hsub
  refine weighted_limit hst hδ (X.weak_cont hu hp hc) ?_
  intro r hr hrδ a ha hac hat
  apply X.weak_mean hR hK hu hp hc ha hac hat
  intro p hx h
  exact hsep p hx ⟨by linarith [h.1],by linarith [h.2]⟩

#print axioms pullback
end KineticRiesz.Pro.DJ
