module
public import KineticRiesz.Ext.KRFinal.Density
public import KineticRiesz.Impl.LaneC.FailIII.CpPi
set_option autoImplicit false
@[expose] public section
noncomputable section
namespace KineticRiesz.Pro.Round
open MeasureTheory Set Metric Filter Topology KineticRiesz.LaneG
  KineticRiesz.Impl.LaneG.Failure KineticRiesz.Impl.LaneC.FailIII KineticRiesz.Impl.LaneG.FailEnt
open scoped ENNReal
variable {d : ℕ}

theorem local_uniform {α : Type*} [MetricSpace α] {K : Set α} (hK : IsCompact K)
    (P : α → α → Prop) (h : ∀ x ∈ K, ∀ᶠ p : α × α in 𝓝 (x,x), P p.1 p.2) :
    ∃ r : ℝ, 0 < r ∧ ∀ x ∈ K, ∀ y, dist x y ≤ r → P x y := by
  by_contra! hno
  choose x hx y hyd hy using fun n : ℕ => hno (1 / ((n:ℝ)+1)) (by positivity)
  obtain ⟨z,hz,φ,hφ,hxφ⟩ := hK.tendsto_subseq hx
  have ht : Tendsto (fun n => 1 / ((φ n:ℝ) + 1)) atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ.tendsto_atTop
  have hyφ : Tendsto (y ∘ φ) atTop (𝓝 z) := by
    rw [tendsto_iff_dist_tendsto_zero]
    have h0 := ht.add (tendsto_iff_dist_tendsto_zero.mp hxφ)
    rw [zero_add] at h0
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h0
      (fun _ => dist_nonneg) fun n => ?_
    exact (dist_triangle_left _ _ (x (φ n))).trans
      (by simpa [dist_comm, Function.comp] using add_le_add (hyd (φ n)) (le_refl (dist z (x (φ n)))))
  obtain ⟨k,hk⟩ := ((hxφ.prodMk_nhds hyφ).eventually (h z hz)).exists
  exact hy (φ k) hk

theorem weight_compare {α : Type*} [MetricSpace α] {K K' : Set α} (hK : IsCompact K)
    (hi : ∀ x ∈ K, K' ∈ 𝓝 x) {w : α → ℝ≥0∞} (hf : ∀ x, w x ≠ ⊤)
    (hc : ∀ x ∈ K, ContinuousAt w x) (hp : ∀ x ∈ K, 0 < w x)
    {ε : ℝ} (he : 0 < ε) :
    ∃ r : ℝ, 0 < r ∧ ∀ x ∈ K, ∀ y, dist x y ≤ r →
      y ∈ K' ∧ w x ≤ ENNReal.ofReal (Real.exp ε) * w y := by
  apply local_uniform hK
  intro x hx
  have ha : ContinuousAt (fun p : α × α => w p.1) (x,x) := (hc x hx).comp continuousAt_fst
  have hb : ContinuousAt (fun p : α × α => w p.2) (x,x) := (hc x hx).comp continuousAt_snd
  have he' : 1 < ENNReal.ofReal (Real.exp ε) := by
    simpa using ENNReal.ofReal_lt_ofReal_iff (Real.exp_pos ε) |>.mpr (Real.one_lt_exp_iff.mpr he)
  have hl : w x < ENNReal.ofReal (Real.exp ε) * w x := by
    simpa only [one_mul] using (ENNReal.mul_lt_mul_left (hp x hx).ne' (hf x)) he'
  have ht := ENNReal.Tendsto.mul (tendsto_const_nhds (x := ENNReal.ofReal (Real.exp ε))) (Or.inr (hf x)) hb.tendsto (Or.inr ENNReal.ofReal_ne_top)
  have hs : ContinuousAt Prod.snd (x,x) := continuousAt_snd
  have hx1 := (ha.tendsto.prodMk_nhds ht).eventually ((isOpen_lt continuous_fst continuous_snd).mem_nhds hl)
  filter_upwards [hs.tendsto.eventually (hi x hx),hx1] with p hp hq
  exact ⟨hp,le_of_lt hq⟩
end KineticRiesz.Pro.Round
