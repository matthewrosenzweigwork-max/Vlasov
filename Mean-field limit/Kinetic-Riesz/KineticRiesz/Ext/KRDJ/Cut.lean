module
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import Mathlib.Analysis.Calculus.ContDiff.Deriv

set_option autoImplicit false
@[expose] public section
noncomputable section
open MeasureTheory Filter Set Metric Topology Real
namespace KineticRiesz.Pro.DJ

/-- A unit transition just before s. It remains equal to one through T. -/
theorem time_cut {s T r : ℝ} (hs : s ≤ T) (hr : 0 < r) :
    ∃ a : ℝ → ℝ, ContDiff ℝ 1 a ∧ tsupport a ⊆ Icc (s-r) (T+r) ∧ a T = 1 ∧
      (∀ t ≤ T, 0 ≤ deriv a t) ∧ (∀ t ≤ T, deriv a t ≠ 0 → t ∈ Icc (s-r) s) ∧
      IntegrableOn (deriv a) (Iic T) ∧ (∫ t in Iic T, deriv a t) = 1 := by
  let b (t : ℝ) := smoothTransition (1+(t-s)/r)
  let a (t : ℝ) := b t * smoothTransition (2*(T+r-t)/r)
  have hsm : ContDiff ℝ 1 smoothTransition := smoothTransition.contDiff (n:=1)
  have hA : ContDiff ℝ 1 a := by unfold a b; fun_prop
  have hleft (x : ℝ) (hx : x < s-r) : a x = 0 := by
    have he : 1 + (x-s)/r ≤ 0 := by
      rw [← le_sub_iff_add_le',div_le_iff₀ hr]
      linarith
    simp [a,b,smoothTransition.zero_of_nonpos he]
  have hab (t : ℝ) (ht : t ≤ T) : a =ᶠ[𝓝 t] b := by
    filter_upwards [gt_mem_nhds (show t < T+r/2 by linarith)] with y hy
    have he : 1 ≤ 2*(T+r-y)/r := (le_div_iff₀ hr).mpr (by linarith)
    simp [a,smoothTransition.one_of_one_le he]
  have haT : a T = 1 := by
    rw [(hab _ le_rfl).eq_of_nhds]
    exact smoothTransition.one_of_one_le (le_add_of_nonneg_right (div_nonneg (sub_nonneg.mpr hs) hr.le))
  have hc : tsupport a ⊆ Icc (s-r) (T+r) := by
    apply closure_minimal _ isClosed_Icc
    intro t ht
    constructor
    · exact le_of_not_gt fun h => ht (hleft t h)
    · by_contra! h
      exact ht (by simp [a,smoothTransition.zero_of_nonpos
        (show 2*(T+r-t)/r ≤ 0 from div_nonpos_of_nonpos_of_nonneg (by linarith) hr.le)])
  have hsc : HasCompactSupport a := isCompact_Icc.of_isClosed_subset (isClosed_tsupport _) hc
  have hd : IntegrableOn (deriv a) (Iic T) :=
    ((hA.continuous_deriv le_rfl).integrable_of_hasCompactSupport hsc.deriv).integrableOn
  refine ⟨a,hA,hc,haT,?_,?_,hd,?_⟩
  · intro t ht
    rw [(hab _ ht).deriv_eq]
    have hb : Monotone b := fun x y h => smoothTransition.monotone (by gcongr)
    exact hb.deriv_nonneg
  · intro t ht h
    constructor
    · by_contra! h'
      have he : a =ᶠ[𝓝 t] fun _ => (0:ℝ) :=
        (gt_mem_nhds h').mono fun x hx => hleft x hx
      exact h (he.deriv_eq.trans (deriv_const _ _))
    · by_contra! h'
      have he : b =ᶠ[𝓝 t] fun _ => (1:ℝ) :=
        (lt_mem_nhds h').mono fun x hx => smoothTransition.one_of_one_le
          (le_add_of_nonneg_right (div_nonneg (sub_nonneg.mpr hx.le) hr.le))
      exact h (((hab t ht).trans he).deriv_eq.trans (deriv_const _ _))
  · have ht : Tendsto a atBot (𝓝 0) :=
      tendsto_const_nhds.congr' ((eventually_lt_atBot (s-r)).mono fun x hx => (hleft x hx).symm)
    rw [integral_Iic_of_hasDerivAt_of_tendsto hA.continuous.continuousWithinAt
      (fun x _ => (hA.differentiable one_ne_zero x).hasDerivAt) hd ht, sub_zero,haT]
#print axioms time_cut
end KineticRiesz.Pro.DJ
