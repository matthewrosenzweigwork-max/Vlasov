module
public import KineticRiesz.Ext.KRCycles.Uniform
public import KineticRiesz.Ext.KRCycles.Density
public import KineticRiesz.Ext.KRCycles.Terminal
public import KineticRiesz.Ext.KRCycles.Bridge
set_option autoImplicit false
public section
noncomputable section
namespace KRCycles
open KineticRiesz KineticRiesz.LaneG KineticRiesz.LaneH KRObs
open MeasureTheory Set Metric Filter Topology
open scoped ENNReal
variable {d : ℕ}

open KineticRiesz.Impl.LaneG.Failure KineticRiesz.Impl.LaneC.FailIII
open KineticRiesz.Impl.LaneG.FailEnt KineticRiesz.Pro.Round
variable {s : ℝ} {δ : FailData d}

theorem actual_dom (hd : 2 ≤ d) (hδ : IsFailData d s δ)
    {α a b p : ℝ} (hα : 0 < α) (ha : 0 < a) (hb : α < b) (hp : α + ((d:ℝ)-1)*b < p)
    {j : ℕ} {o : Bool} (V : Bool) (I : Finset (Fin d))
    {K : Set (Active d)} (hK : IsCompact K)
    (hx : ∀ x ∈ K,
      (ContinuousAt (activeWeight δ j o) x ∧ 0 < activeWeight δ j o x) ∧
      0 < failF δ s (KRObs.broken 0 x).1 ∧ 0 < failF δ s (KRObs.broken 0 x).2)
    (hvol : ∃ C : ℝ, 0 < C ∧ ∀ {h u : ℝ}, 0 < h → h ≤ 1 → 0 < u → u / KRObs.side V h ≤ 1 →
    ∀ {s : Set (Active d)} {t : Set (Duo d)}, MeasurableSet s → MeasurableSet t →
    (scaleA h '' s ⊆ K) →
    (∀ p ∈ s, ∀ y : Duo d, 
      observe V I u (scaleZ h y) = observe V I u (KRObs.broken h (scaleA h p)) →
      dist (scaleZ h y) (KRObs.broken h (scaleA h p)) ≤ (d+1) * (u/KRObs.side V h) → y ∈ t) →
    volume s * (ENNReal.ofReal (u/KRObs.side V h))^(d-1) ≤ ENNReal.ofReal C * volume t) :
    ∀ᶠ n : ℕ in atTop,
      let u := width a α b (2*n) V
      let P := (densMeas (failF δ s)).map (obs V I u)
      let J := ((activeLaw δ j o).restrict K).map (observe V I u ∘ KRObs.broken (stepH α (2*n)))
      J ≤ ENNReal.ofReal (((2*n:ℕ):ℝ)^p) • P.prod P := by
  obtain ⟨C,hC,hv⟩ := hvol
  have hf := (isCcProbDensity_failF hd hδ).1.continuous
  obtain ⟨M,hM,hW⟩ := bounded_weight hK (fun x hx' => (hx x hx').1.1)
    (activeWeight_finite δ j o)
  obtain ⟨r,hr,hr'⟩ := uniform_positive hK hf (fun x hx' => (hx x hx').2)
  have h0 : Tendsto (fun N : ℕ => stepH α N) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop hα).comp tendsto_natCast_atTop_atTop
  have h2 : Tendsto (fun n : ℕ => 2*n) atTop atTop :=
    tendsto_id.const_mul_atTop' (by decide : 1 ≤ (2:ℕ))
  filter_upwards [h2.eventually (h0.eventually (ge_mem_nhds hr)),
    h2.eventually (mesh_small hd ha hα hb hp V (M*C/(r*r)) hr)] with n hn he
  obtain ⟨hh,hh',hu,hu',h1,h2,h3⟩ := he
  intro u P J
  have hx' : ∀ x ∈ K, ∀ z : Duo d,
      dist z (KRObs.broken (stepH α (2*n)) x) ≤ (d+1) * (u / KRObs.side V (stepH α (2*n))) →
      ENNReal.ofReal r ≤ ENNReal.ofReal (failF δ s z.1) ∧
        ENNReal.ofReal r ≤ ENNReal.ofReal (failF δ s z.2) := by
    intro x hk z hz
    obtain ⟨l,r'⟩ := hr' x hk _ (by rw [abs_of_pos hh]; exact hn) z (hz.trans h2)
    exact ⟨ENNReal.ofReal_le_ofReal l, ENNReal.ofReal_le_ofReal r'⟩
  unfold J
  rw [(activeLaw_eq hd hδ j o).1]
  refine (pair_dom V I hK.measurableSet hM hW hf.measurable.ennreal_ofReal hh hu'
    hr hC hx' (hv hh hh' hu h1)).trans ?_
  exact Measure.le_iff.mpr fun A _ => by
    rw [Measure.smul_apply, Measure.smul_apply, smul_eq_mul, smul_eq_mul]
    exact mul_le_mul' (ENNReal.ofReal_le_ofReal h3) le_rfl

end KRCycles
end
