module

public import KineticRiesz.Impl.LaneC.TiltEstimates
public import KineticRiesz.Impl.LaneC.ContigDefs
public import KineticRiesz.LaneE.ProdLaw
public import KineticRiesz.Impl.LaneA.ThClassPathMeas

set_option autoImplicit false
@[expose] public section
noncomputable section
namespace KineticRiesz.Impl.LaneC.Tilt
open MeasureTheory Filter Topology Set
open scoped ENNReal

theorem squeeze {x y : ℕ → ℝ} {b D : ℝ} (hb : 0 < b)
    (hx : Tendsto x atTop (𝓝 0)) (hy : ∀ n, 0 ≤ y n)
    (L : ℝ → ℝ) (h : ∀ R : ℝ, 0 < R → ∀ n, b * y n ≤ L R * x n + D / R) :
    Tendsto y atTop (𝓝 0) := by
  refine tendsto_order.2 ⟨fun l hl => Eventually.of_forall fun n => hl.trans_le (hy n), ?_⟩
  intro ε hε
  obtain ⟨R,hR⟩ := exists_gt (max 0 (D / (b * ε)))
  have hR0 := (le_max_left _ _).trans_lt hR
  have hd : D / R < b * ε := by
    rw [div_lt_iff₀ hR0, mul_comm (b * ε)]
    exact (div_lt_iff₀ (mul_pos hb hε)).mp ((le_max_right _ _).trans_lt hR)
  have hlim : Tendsto (fun n => L R * x n + D / R) atTop (𝓝 (D / R)) := by
    simpa using ((hx.const_mul (L R)).add_const (D / R))
  filter_upwards [hlim.eventually (gt_mem_nhds hd)] with n hn
  exact lt_of_mul_lt_mul_left ((h R hR0 n).trans_lt hn) hb.le

variable {d : ℕ} {P : (N : ℕ) → Measure (Config d N)}
  {f : (N : ℕ) → Config d N → ℝ} {C K : ℝ}

theorem mutual_contiguity (hp : ∀ N, IsProbabilityMeasure (P N))
    (h : ∀ N, Control (P N) (f N) C K) :
    ContiguousTo (fun N => law (P N) (f N)) P ∧
      ContiguousTo P (fun N => law (P N) (f N)) := by
  let : ∀ N, IsProbabilityMeasure (P N) := hp
  let Q := fun N => law (P N) (f N)
  have hQ (N : ℕ) : IsProbabilityMeasure (Q N) := (h N).prob
  let : ∀ N, IsProbabilityMeasure (Q N) := hQ
  have ht (R : (N : ℕ) → Measure (Config d N)) (hr : ∀ N, IsProbabilityMeasure (R N))
      (A : (N : ℕ) → Set (Config d N)) :
      Tendsto (fun N => (R N).real (A N)) atTop (𝓝 0) ↔
        Tendsto (fun N => R N (A N)) atTop (𝓝 0) := by
    let : ∀ N, IsProbabilityMeasure (R N) := hr
    exact ENNReal.tendsto_toReal_zero_iff (fun N => measure_ne_top (R N) (A N))
  constructor
  · intro A hA ha
    exact (ht Q hQ A).mp (squeeze (D := C) (Real.exp_pos (-K)) ((ht P hp A).mpr ha)
      (fun _ => ENNReal.toReal_nonneg) (fun r => r) fun r hr n => (h n).forward (hA n) hr)
  · intro A hA ha
    refine (ht P hp A).mp (squeeze (D := 1 + C + K) zero_lt_one ((ht Q hQ A).mpr ha)
      (fun _ => ENNReal.toReal_nonneg) (fun r => Real.exp r * (1 + C)) ?_)
    intro r hr n
    rw [one_mul]
    exact (h n).reverse (hA n) hr

theorem map_preserves {Q : (N : ℕ) → Measure (Config d N)}
    (hc : ContiguousTo Q P) (F : (N : ℕ) → Config d N → Config d N)
    (hm : ∀ N, Measurable (F N)) :
    ContiguousTo (fun N => (Q N).map (F N)) (fun N => (P N).map (F N)) := by
  intro A hA hP
  simp only [Measure.map_apply (hm _) (hA _)] at hP ⊢
  exact hc (fun N => F N ⁻¹' A N) (fun N => hm N (hA N)) hP

theorem ode_eval {s : ℝ} (hs : 0 ≤ s) {t : ℝ} (ht : 0 ≤ t) (N : ℕ) :
    Measurable (fun Z : Config d N => particlePath (odeField s 1) t Z ⟨t,ht,le_rfl⟩) :=
  ContinuousMap.measurable_iff_eval.mp
    (KineticRiesz.Impl.LaneA.ThClassPathMeas.measurable_particlePathC_ode hs t) ⟨t,ht,le_rfl⟩

theorem ode_contiguous {Q : (N : ℕ) → Measure (Config d N)}
    (hc : ContiguousTo Q P) {s : ℝ} (hs : 0 ≤ s) {t : ℝ} (ht : 0 ≤ t) :
    ContiguousTo (fun N => lawAt (odeField s 1) t (Q N) ⟨t,ht,le_rfl⟩)
      (fun N => lawAt (odeField s 1) t (P N) ⟨t,ht,le_rfl⟩) :=
  map_preserves hc _ (ode_eval hs ht)

open KineticRiesz.Impl.LaneC.Contig

/-- The actual Gibbs definitions, no assumption on the velocity law or conditional velocity. -/
theorem gibbs_pair {s : ℝ} (hs : 0 ≤ s) {f₀ : Phase d → ℝ} (hf₀ : IsProbDensity f₀)
    {β : ℕ → ℝ} (h : ∀ N, Control (prodLaw f₀ N)
      (fun Z => -β N * modEnergy s f₀ Z) C K) :
    (ContiguousTo (fun N => modGibbs s f₀ N (β N)) (prodLaw f₀) ∧
      ContiguousTo (prodLaw f₀) (fun N => modGibbs s f₀ N (β N))) ∧
    ∀ t : ℝ, ∀ ht : 0 ≤ t, ∀ N : ℕ,
      AEMeasurable (fun Z => particlePath (odeField s 1) t Z ⟨t, ht, le_rfl⟩) (prodLaw f₀ N) ∧
      AEMeasurable (fun Z => particlePath (odeField s 1) t Z ⟨t, ht, le_rfl⟩)
          (modGibbs s f₀ N (β N)) := by
  refine ⟨mutual_contiguity (KineticRiesz.LaneE.prodLaw_isProbabilityMeasure hf₀) h, ?_⟩
  intro t ht N
  have H := ode_eval (d := d) hs ht N
  exact ⟨H.aemeasurable, H.aemeasurable⟩

end KineticRiesz.Impl.LaneC.Tilt
