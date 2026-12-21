module
public import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution

/-! Convergence together for triangular arrays on varying probability spaces. -/
set_option autoImplicit false
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Set Metric
open scoped ENNReal NNReal
namespace KineticRiesz.Pro.Tagged

variable {Ω E : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  [MetricSpace E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
  {S : ℕ → Type} [∀ n, MeasurableSpace (S n)]
  {Q : (n : ℕ) → Measure (S n)} [∀ n, IsProbabilityMeasure (Q n)]

theorem law_close {X Y : Ω → E} (hX : AEMeasurable X P) (hY : AEMeasurable Y P)
    {ε : ℝ} (he : 0 < ε) (h : P {x | ε ≤ dist (X x) (Y x)} ≤ ENNReal.ofReal ε) :
    levyProkhorovDist (P.map X) (P.map Y) ≤ ε := by
  have step (f g : Ω → E) (hf : AEMeasurable f P) (hg : AEMeasurable g P)
      (ht : P {x | ε ≤ dist (f x) (g x)} ≤ ENNReal.ofReal ε)
      (r : ℝ≥0∞) (B : Set E) (hr : ENNReal.ofReal ε < r) (hr' : r < ∞) (hb : MeasurableSet B) :
      P.map f B ≤ P.map g (thickening r.toReal B) + r := by
    rw [Measure.map_apply_of_aemeasurable hf hb,
      Measure.map_apply_of_aemeasurable hg isOpen_thickening.measurableSet]
    refine (measure_mono (t := g ⁻¹' thickening r.toReal B ∪ {x | ε ≤ dist (f x) (g x)}) ?_).trans
      ((measure_union_le _ _).trans (add_le_add le_rfl (ht.trans hr.le)))
    intro x hx
    rcases le_or_gt ε (dist (f x) (g x)) with h1|h1
    · exact Or.inr h1
    apply Or.inl
    refine mem_thickening_iff.mpr ⟨f x,hx,?_⟩
    rw [dist_comm]
    exact h1.trans ((ENNReal.ofReal_lt_iff_lt_toReal he.le hr'.ne).mp hr)
  apply (ENNReal.toReal_le_of_le_ofReal he.le)
  apply levyProkhorovEDist_le_of_forall
  intro r B hr hr' hb
  exact ⟨step _ _ hX hY h r B hr hr' hb,step _ _ hY hX
    (by simpa only [dist_comm] using h) r B hr hr' hb⟩

theorem converge_together {X : (n : ℕ) → S n → E} {Y : Ω → E}
    (hX : ∀ n, AEMeasurable (X n) (Q n)) (hY : AEMeasurable Y P)
    (ha : ∀ ε : ℝ, 0 < ε →
      ∃ (A : (n : ℕ) → S n → E) (B : Ω → E), TendstoInDistribution A atTop B Q P ∧
        (∀ᶠ n in atTop, Q n {x | ε ≤ dist (X n x) (A n x)} ≤ ENNReal.ofReal ε) ∧
        P {x | ε ≤ dist (Y x) (B x)} ≤ ENNReal.ofReal ε) :
    TendstoInDistribution X atTop Y Q P := by
  refine ⟨hX,hY,?_⟩
  let F (n : ℕ) : ProbabilityMeasure E := ⟨(Q n).map (X n),by have := (hX n); infer_instance⟩
  let G : ProbabilityMeasure E := ⟨P.map Y,by have := hY; infer_instance⟩
  suffices hh : Tendsto (fun n => LevyProkhorov.ofMeasure (F n)) atTop
      (𝓝 (LevyProkhorov.ofMeasure G)) from
    (LevyProkhorov.continuous_toMeasure_probabilityMeasure.tendsto _).comp hh
  refine Metric.tendsto_nhds.mpr fun ε he => ?_
  have hp : 0 < ε/4 := by positivity
  obtain ⟨A,B,h,hA,hB⟩ := ha _ hp
  have ht := (LevyProkhorov.continuous_ofMeasure_probabilityMeasure.tendsto _).comp h.tendsto
  filter_upwards [hA,Metric.tendsto_nhds.mp ht _ hp] with n hn hn'
  let U : LevyProkhorov (ProbabilityMeasure E) := LevyProkhorov.ofMeasure (⟨(Q n).map (A n),by have := (h.forall_aemeasurable n); infer_instance⟩ : ProbabilityMeasure E)
  let V : LevyProkhorov (ProbabilityMeasure E) := LevyProkhorov.ofMeasure (⟨P.map B,by have := h.aemeasurable_limit; infer_instance⟩ : ProbabilityMeasure E)
  have h1 : dist (LevyProkhorov.ofMeasure (F n)) U ≤ ε/4 :=
    law_close (hX n) (h.forall_aemeasurable n) hp hn
  have h2 : dist U V < ε/4 := hn'
  have h3 : dist (LevyProkhorov.ofMeasure G) V ≤ ε/4 := law_close hY h.aemeasurable_limit hp hB
  rw [dist_comm] at h3
  exact (dist_triangle4 _ U V _).trans_lt (by linarith)

#print axioms converge_together
end KineticRiesz.Pro.Tagged
