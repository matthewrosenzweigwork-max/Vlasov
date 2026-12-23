module
public import KineticRiesz.Ext.KRCycles.Exponents
public import KineticRiesz.Ext.KRFinal.Density
public import KineticRiesz.Ext.KRCycles.Bridge
set_option autoImplicit false
public section
noncomputable section
namespace KRCycles
open KineticRiesz KineticRiesz.LaneG KineticRiesz.LaneH KRObs
open MeasureTheory Set Metric Filter Topology
open scoped ENNReal
variable {d : ℕ}

theorem bounded_weight {K : Set (Active d)} (hK : IsCompact K)
    {w : Active d → ℝ≥0∞} (hw : ∀ x ∈ K, ContinuousAt w x) (hf : ∀ x, w x ≠ ⊤) :
    ∃ M : ℝ, 0 < M ∧ ∀ x ∈ K, w x ≤ ENNReal.ofReal M := by
  have hc : ContinuousOn (fun x => (w x).toReal) K :=
    fun x hx => ((ENNReal.continuousAt_toReal (hf x)).comp (hw x hx)).continuousWithinAt
  obtain ⟨M,hM⟩ := hK.bddAbove_image hc
  refine ⟨max M 1,zero_lt_one.trans_le (le_max_right _ _),fun x hx => ?_⟩
  have h : (w x).toReal ≤ max M 1 := (hM (mem_image_of_mem _ hx)).trans (le_max_left _ _)
  exact (ENNReal.ofReal_toReal (hf x)).symm.le.trans (ENNReal.ofReal_le_ofReal h)

theorem uniform_positive {K : Set (Active d)} (hK : IsCompact K)
    {f : Phase d → ℝ} (hf : Continuous f)
    (hp : ∀ x ∈ K, 0 < f (broken 0 x).1 ∧ 0 < f (broken 0 x).2) :
    ∃ r : ℝ, 0 < r ∧ ∀ x ∈ K, ∀ h : ℝ, |h| ≤ r → ∀ z : Duo d,
      dist z (broken h x) ≤ r → r ≤ f z.1 ∧ r ≤ f z.2 := by
  by_contra! hno
  let R := fun n : ℕ => 1 / ((n : ℝ)+1)
  have hR : Tendsto R atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  choose x hx h hh z hz he using fun n : ℕ => hno (R n) (by unfold R; positivity)
  obtain ⟨q,hq,φ,hφ,hxφ⟩ := hK.tendsto_subseq hx
  have t := hR.comp hφ.tendsto_atTop
  have ht : Tendsto (h ∘ φ) atTop (𝓝 0) := by
    rw [tendsto_iff_dist_tendsto_zero]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds t
      (fun _ => dist_nonneg) (fun n => ?_)
    rw [dist_zero_right, Real.norm_eq_abs]
    exact hh _
  have m : Continuous (fun p : ℝ × Active d => broken p.1 p.2) := by unfold broken; fun_prop
  have tb : Tendsto (fun n => broken (h (φ n)) (x (φ n))) atTop (𝓝 (broken 0 q)) :=
    (m.tendsto _).comp (ht.prodMk_nhds hxφ)
  have tz : Tendsto (z ∘ φ) atTop (𝓝 (broken 0 q)) := by
    rw [tendsto_iff_dist_tendsto_zero]
    have tu := t.add (tendsto_iff_dist_tendsto_zero.mp tb)
    rw [zero_add] at tu
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds tu
      (fun _ => dist_nonneg) (fun n => (dist_triangle _ _ _).trans (add_le_add (hz (φ n)) le_rfl))
  obtain ⟨n,hn₁,hn₂⟩ := ((t.eventually_lt ((hf.comp continuous_fst).tendsto _ |>.comp tz) (hp _ hq).1).and
    (t.eventually_lt ((hf.comp continuous_snd).tendsto _ |>.comp tz) (hp _ hq).2)).exists
  exact (he (φ n) hn₁.le).not_ge hn₂.le

end KRCycles
end
