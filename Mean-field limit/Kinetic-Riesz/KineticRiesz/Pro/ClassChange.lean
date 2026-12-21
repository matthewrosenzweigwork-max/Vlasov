module
public import KineticRiesz.Pro.ClassFreeze
set_option autoImplicit false
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
namespace KineticRiesz.Pro.Class
variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X] {T r : ℝ}

def rate (T M : ℝ) (F : X → ℝ → ℝ) (t : ℝ) (z : X) :=
  if t ∈ Ioo 0 T then min M |deriv (F z) t| else 0

theorem rate_meas {F : X → ℝ → ℝ} (hF : Continuous (Function.uncurry F)) (T M : ℝ) :
    Measurable (fun p : X × ℝ => rate T M F p.2 p.1) := by
  have h : Measurable (fun p : X × ℝ => deriv (F p.1) p.2) := by
    exact (show Continuous (fun L : ℝ →L[ℝ] ℝ => L 1) by fun_prop).measurable.comp
      (measurable_fderiv_with_param ℝ hF)
  exact (measurable_const.min h.abs).ite (measurable_snd measurableSet_Ioo) measurable_const

theorem rate_nonneg {M : ℝ} (hM : 0 ≤ M) (F : X → ℝ → ℝ) (t : ℝ) (z : X) :
    0 ≤ rate T M F t z ∧ rate T M F t z ≤ M := by
  unfold rate
  split
  · exact ⟨le_min hM (abs_nonneg _),min_le_left _ _⟩
  · exact ⟨le_rfl,hM⟩

theorem change_le {t : ℝ} (ht : t ∈ Icc 0 T)
    {F D : ℝ → ℝ} (hc : ContinuousOn F (Icc 0 t)) (hi : IntervalIntegrable D volume 0 t)
    (hD : ∀ u ∈ Ioo 0 t, ∃ v, HasDerivAt F v u ∧ |v| = D u) :
    |F t - F 0| ≤ ∫ u in (0:ℝ)..t, D u := by
  have he : ∀ᵐ u : ℝ ∂volume.restrict (Ioc 0 t), ‖deriv F u‖ = D u := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc,
      (show ∀ᵐ u : ℝ, u ≠ t from by simp [ae_iff]).filter_mono
        (ae_mono Measure.restrict_le_self)] with u hu hn
    obtain ⟨v,hv,h⟩ := hD u ⟨hu.1,lt_of_le_of_ne hu.2 hn⟩
    rwa [hv.deriv,Real.norm_eq_abs]
  have hi' : IntervalIntegrable (deriv F) volume 0 t := by
    refine hi.mono_fun' (measurable_deriv F).aestronglyMeasurable.restrict ?_
    rw [uIoc_of_le ht.1]
    exact he.mono fun _ h => h.le
  have hftc : (∫ u in (0:ℝ)..t, deriv F u) = F t - F 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1 hc
      (fun u hu => by obtain ⟨v,hv,_⟩ := hD u hu; rw [hv.deriv]; exact hv) hi'
  rw [← hftc,intervalIntegral.integral_of_le ht.1,intervalIntegral.integral_of_le ht.1,
    ← Real.norm_eq_abs]
  exact (norm_integral_le_integral_norm _).trans_eq (integral_congr_ae he)
