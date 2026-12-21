module
public import KineticRiesz.Ext.SF14.Base
set_option autoImplicit false
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology Metric
open scoped ENNReal NNReal
namespace KineticRiesz.Pro.SF

theorem small_window (L : ℝ≥0) {h₀ β : ℝ} (_hh₀ : 0 < h₀) (hβ : 0 < β) :
    ∃ r₀ : ℝ, 0 < r₀ ∧ ∀ r : ℝ, 0 < r → r ≤ r₀ →
      r ≤ 1/2 ∧ h₀*r^β ≤ 1 ∧ (L:ℝ)*(h₀*r^β)^2 ≤ 1/32 := by
  have h : Tendsto (fun r : ℝ => h₀*r^β) (𝓝 0) (𝓝 0) := by
    simpa [Real.zero_rpow hβ.ne'] using
      (tendsto_const_nhds (x := h₀)).mul (Real.continuousAt_rpow_const
        (0:ℝ) β (Or.inr hβ.le)).tendsto
  have h' : Tendsto (fun r : ℝ => (L:ℝ)*(h₀*r^β)^2) (𝓝 0) (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := (L:ℝ))).mul (h.pow 2)
  obtain ⟨δ,hδ,hb⟩ := Metric.mem_nhds_iff.mp
    ((h.eventually_lt_const (show (0:ℝ) < 1 by norm_num)).and
      (h'.eventually_lt_const (show (0:ℝ) < 1 / 32 by norm_num)))
  refine ⟨min (1/2) (δ/2),by positivity,fun r hr hr' => ?_⟩
  obtain ⟨h₁,h₂⟩ := le_min_iff.mp hr'
  have hd : r ∈ ball (0:ℝ) δ := by rw [mem_ball,Real.dist_eq,sub_zero,abs_of_pos hr]; linarith
  exact ⟨h₁,(hb hd).1.le,(hb hd).2.le⟩

#print axioms small_window
end KineticRiesz.Pro.SF
