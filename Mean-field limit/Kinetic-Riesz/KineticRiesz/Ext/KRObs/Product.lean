module
public import KineticRiesz.Ext.KRObs.Slice
set_option autoImplicit false
@[expose] public section
noncomputable section
open MeasureTheory Set Metric Filter Topology Module
open scoped ENNReal NNReal
namespace KRObs
open KineticRiesz KineticRiesz.LaneH
variable {d : ℕ}


theorem slice_dom {E X Y : Type*} [MeasurableSpace E] [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) [IsProbabilityMeasure μ] (ν : Measure E) [IsProbabilityMeasure ν]
    {S : Set (X × E)} (hS : MeasurableSet S)
    {f : X × E → Y} (hf : Measurable f) {m : Measure Y}
    (h : ∀ e : E, (μ.restrict ((fun x => (x,e)) ⁻¹' S)).map (fun x => f (x,e)) ≤ m) :
    ((μ.prod ν).restrict S).map f ≤ m := by
  refine Measure.le_iff.mpr ?_
  intro B hB
  rw [Measure.map_apply hf hB,Measure.restrict_apply (hf hB),
    Measure.prod_apply_symm ((hf hB).inter hS)]
  calc
    _ ≤ ∫⁻ _ : E, m B ∂ν := by
      apply lintegral_mono
      intro e
      have he : Measurable (fun x => f (x,e)) := hf.comp (measurable_id.prodMk measurable_const)
      have hh := h e B
      rw [Measure.map_apply he hB,Measure.restrict_apply (he hB)] at hh
      exact hh
    _ = _ := by simp

def J {d : ℕ} (V : Bool) (I : Finset (Fin d)) (u h : ℝ) (ρ : Measure (Active d))
    (K' : Set (Active d)) : Measure (Duo d) :=
  (ρ.restrict K').map (observe V I u ∘ broken h)

def outcome {n : ℕ} {E : Type} [MeasurableSpace E] (ν : Measure E) (V : Bool)
    (I : Finset (Fin d)) (w : Active d → ℝ≥0∞) (K' : Set (Active d)) (ε h u : ℝ)
    (S : Set (Arr d n × E)) (z : Arr d n × E → Fin n → Duo d) : Prop :=
  let W : Measure (Active d) := volume.withDensity w
  let U : Measure (Arr d n) := Measure.pi (fun _ : Fin n => W)
  let ρ : Measure (Arr d n × E) := U.prod ν
  let T : Measure (Fin n → Duo d) := Measure.pi (fun _ : Fin n => J V I u h W K')
  let g : Arr d n × E → Fin n → Duo d := fun x i => observe V I u (z x i)
  (ρ.restrict S).map g ≤ ENNReal.ofReal (Real.exp (ε*(2*n))) • T

theorem outcome_of {n : ℕ} {E : Type} [MeasurableSpace E] (ν : Measure E) [IsProbabilityMeasure ν]
    (V : Bool) (I : Finset (Fin d)) {w : Active d → ℝ≥0∞} (hw : Measurable w)
    [IsProbabilityMeasure (volume.withDensity w)] {K' : Set (Active d)} (hK' : MeasurableSet K')
    {ε l u : ℝ} (hl : 0 < l) {S : Set (Arr d n × E)} (hS : MeasurableSet S)
    {z : Arr d n × E → Fin n → Duo d} (hz : Measurable z)
    (h₁ : ∀ x ∈ S, ∀ i, corrected V I l (z x i) ∈ K' ∧
      w (x.1 i) ≤ ENNReal.ofReal (Real.exp ε) * w (corrected V I l (z x i)) ∧
      observe V I u (z x i) = observe V I u (broken l (corrected V I l (z x i))))
    (h₂ : ∀ x ∈ S, ∀ y ∈ S, x.2 = y.2 → dist (normalize l x.1) (normalize l y.1) ≤
      (factor d ε:ℝ) * dist (normalize l (fun i => corrected V I l (z x i)))
        (normalize l (fun i => corrected V I l (z y i)))) :
    outcome ν V I w K' ε l u S z := by
  have hz' : Measurable (fun x i => observe V I u (z x i)) :=
    measurable_pi_iff.mpr fun i => (measurable_observe V I u).comp ((measurable_pi_apply i).comp hz)
  let W : Measure (Active d) := volume.withDensity w
  let U : Measure (Arr d n) := Measure.pi (fun _ : Fin n => W)
  let T : Measure (Fin n → Duo d) := Measure.pi (fun _ : Fin n => J V I u l W K')
  have hU : IsProbabilityMeasure U := by unfold U W; infer_instance
  refine slice_dom U ν hS hz' (m := ENNReal.ofReal (Real.exp (ε*(2*n))) • T) ?_
  intro e
  have hm : Measurable (fun x : Arr d n => (x,e)) := measurable_id.prodMk measurable_const
  refine observed_slice V I (ε := ε) (u := u) hw hK' hl (hm hS) (z := fun x => z (x,e)) (hz.comp hm) ?_ ?_
  · exact fun x hx i => h₁ (x,e) hx i
  exact fun x hx y hy => h₂ (x,e) hx (y,e) hy rfl

theorem obs_product (V : Bool) (I : Finset (Fin d))
    {w : Active d → ℝ≥0∞} (hw : Measurable w)
    [IsProbabilityMeasure (volume.withDensity w)]
    {K K' : Set (Active d)} (hK : IsCompact K) (hK' : MeasurableSet K')
    (hax : ∀ p ∈ K, axial p.2 ∧ signOK (broken 1 p))
    {r : ℝ} (hr : 0 < r) {ε : ℝ} (hε : 0 < ε)
    (hc : ∀ p ∈ K, ∀ q, dist p q ≤ r → q ∈ K' ∧ w p ≤ ENNReal.ofReal (Real.exp ε) * w q) :
    ∃ H η : ℝ, 0 < H ∧ 0 < η ∧ ∀ {n : ℕ} {E : Type} [MeasurableSpace E]
      (ν : Measure E) [IsProbabilityMeasure ν] {h u σ : ℝ},
      0 < h → h ≤ 1 → 0 < u → 0 < σ → σ ≤ η →
      ∀ {S : Set (Arr d n × E)}, MeasurableSet S →
      ∀ {z : Arr d n × E → Fin n → Duo d}, Measurable z →
      (∀ x ∈ S, ∀ i, x.1 i ∈ K) →
      (∀ x ∈ S, ∀ i, free V u (side V h * (H * σ)) (broken h (x.1 i))) →
      (∀ x ∈ S, ∀ i, ‖err h (x.1 i) (z x i)‖ ≤ σ) →
      (∀ x ∈ S, ∀ y ∈ S, x.2 = y.2 → ∀ i,
        dist (err h (x.1 i) (z x i)) (err h (y.1 i) (z y i)) ≤
        η * dist (normalize h x.1) (normalize h y.1)) →
      outcome ν V I w K' ε h u S z := by
  obtain ⟨H,η,hH,hη,h⟩ := perturb hK hax V I hr (factor_pos d hε)
  refine ⟨H,η,hH,hη,?_⟩
  intro n E m ν hν l u σ hl hu hu' hσ hs S hS z hz hP hG h₀ h₁
  obtain ⟨hsize,hinv⟩ := h hl hu
  refine outcome_of ν V I hw hK' hl hS hz ?_ ?_
  · intro x hx i
    obtain ⟨hd,he⟩ := hsize (hP x hx i) hσ hs hu' (h₀ _ hx i) (hG _ hx i)
    obtain ⟨ha,hb⟩ := hc _ (hP x hx i) _ hd
    exact ⟨ha,hb,he⟩
  intro x hx y hy hxy
  refine norm_control (factor_pos d hε) _ _ _ _ ?_
  intro i
  exact hinv (hP x hx i) (hP y hy i) dist_nonneg
    (dist_le_pi_dist (normalize l x.1) (normalize l y.1) i) ((h₀ _ hx i).trans hs)
    ((h₀ _ hy i).trans hs) (h₁ _ hx _ hy hxy i)
end KRObs
