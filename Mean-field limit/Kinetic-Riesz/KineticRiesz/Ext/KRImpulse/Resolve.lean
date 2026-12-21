module
public import KineticRiesz.Ext.KRImpulse.Transfer
public import KineticRiesz.Ext.KRImpulse.Approx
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

variable {D : Type} [MetricSpace D] [MeasurableSpace D] [BorelSpace D]
  [SecondCountableTopology D] {μ : Measure D} [IsProbabilityMeasure μ]
  {X : (n : ℕ) → S n → D}

variable [CompleteSpace E] {A : (n : ℕ) → S n → E}
  {ι : Type} [LinearOrder ι] [Nonempty ι] [(atTop : Filter ι).IsCountablyGenerated]

def ApproxBy (μ : Measure D) (Q : (n : ℕ) → Measure (S n)) (X : (n : ℕ) → S n → D)
    (A : (n : ℕ) → S n → E) (F : D → E) (ε : ℝ) (δ : ℝ≥0∞) : Prop :=
  ∃ g : D → E, Continuous g ∧ Near Q X A g ε δ ∧ μ {x | ε ≤ dist (g x) (F x)} ≤ δ

theorem approx_pair (hX : TendstoInDistribution X atTop id Q μ)
    {Y Z : D → E} {ε : ℝ} (he : 0 < ε) {δ : ℝ≥0∞}
    (hy : ApproxBy μ Q X A Y (ε/2/2/2/2) (δ/2/2/2))
    (hz : ApproxBy μ Q X A Z (ε/2/2/2/2) (δ/2/2/2)) :
    μ {x | ε ≤ dist (Y x) (Z x)} ≤ δ := by
  obtain ⟨g,hg,gn,gl⟩ := hy
  obtain ⟨h,hh,hn,hl⟩ := hz
  have hc := near_pair hX hg hh (show 0 < ε/2/2 by positivity) (δ := δ/2/2) gn hn
  refine tail_tri μ Y Z g ?_ (tail_tri μ Z g h ?_ hc)
  · refine (measure_mono ?_).trans (gl.trans ?_)
    · intro x hx
      change ε/2 ≤ dist (Y x) (g x) at hx
      rw [dist_comm] at hx
      exact le_trans (by linarith : ε/2/2/2/2 ≤ ε/2) hx
    exact (ENNReal.half_le_self).trans (ENNReal.half_le_self)
  · refine (measure_mono ?_).trans (hl.trans (ENNReal.half_le_self))
    intro x hx
    change ε/2/2 ≤ dist (Z x) (h x) at hx
    rw [dist_comm] at hx
    exact le_trans (by linarith : ε/2/2/2/2 ≤ ε/2/2) hx

theorem approx_exists (hX : TendstoInDistribution X atTop id Q μ)
    {F : ι → D → E} (hm : ∀ᶠ i in atTop, AEMeasurable (F i) μ)
    (ha : ∀ ε : ℝ, 0 < ε → ∀ δ : ℝ≥0∞, 0 < δ →
        ∀ᶠ i in atTop, ApproxBy μ Q X A (F i) ε δ) :
    ∃ Y : D → E, AEMeasurable Y μ ∧
      (∀ ε : ℝ, 0 < ε → Tendsto (fun i => μ {x | ε ≤ dist (F i x) (Y x)}) atTop (𝓝 0)) ∧
      ∀ ε : ℝ, 0 < ε → ∀ δ : ℝ≥0∞, 0 < δ → ApproxBy μ Q X A Y ε δ := by
  have hp {a : ℝ≥0∞} (h : 0 < a) : 0 < a/2 := ENNReal.div_pos h.ne' (by simp)
  have hc : ∀ ε : ℝ, 0 < ε → ∀ δ : ℝ≥0∞, 0 < δ → ∃ i : ι, ∀ j ≥ i, ∀ k ≥ i,
      μ {x | ε ≤ dist (F j x) (F k x)} ≤ δ := by
    intro ε he δ hd
    obtain ⟨i,hi⟩ := eventually_atTop.1
      (ha (ε/2/2/2/2) (by positivity) (δ/2/2/2) (hp (hp (hp hd))))
    exact ⟨i, fun j hj k hk => approx_pair hX he (hi j hj) (hi k hk)⟩
  obtain ⟨Y,hY,ht⟩ := KineticRiesz.Pro.Fluct.cauchy_in_probability F hm hc
  refine ⟨Y,hY,ht,fun ε he δ hd => ?_⟩
  obtain ⟨i,⟨g,hg,gn,gl⟩,hi⟩ := ((ha (ε/2) (by positivity) (δ/2) (hp hd)).and
    ((ht (ε/2) (by positivity)).eventually_lt_const (hp hd))).exists
  refine ⟨g,hg,?_,tail_tri μ g Y (F i) gl ?_⟩
  · filter_upwards [gn] with n hn
    refine (measure_mono ?_).trans (hn.trans (ENNReal.half_le_self))
    exact fun x hx => (half_lt_self he).le.trans hx
  · simpa only [dist_comm] using hi.le

theorem approx_joint (hX : TendstoInDistribution X atTop id Q μ)
    {Y : D → E} (hY : AEMeasurable Y μ) (hm : ∀ n, AEMeasurable (A n) (Q n))
    (ha : ∀ ε : ℝ, 0 < ε → ∀ δ : ℝ≥0∞, 0 < δ → ApproxBy μ Q X A Y ε δ) :
    TendstoInDistribution (fun n x => (X n x,A n x)) atTop (fun x => (x,Y x)) Q μ := by
  apply converge_together (fun n => (hX.forall_aemeasurable n).prodMk (hm n))
    (aemeasurable_id.prodMk hY)
  intro ε he
  obtain ⟨g,hg,gn,gl⟩ := ha ε he _ (ENNReal.ofReal_pos.mpr he)
  refine ⟨_,_, hX.continuous_comp (continuous_id.prodMk hg),?_,?_⟩
  · filter_upwards [gn] with n hn
    simpa only [Function.comp_apply,id_eq,Prod.dist_eq,dist_self,max_eq_right dist_nonneg,
      dist_comm] using hn
  · simpa only [Function.comp_apply,id_eq,Prod.dist_eq,dist_self,max_eq_right dist_nonneg,
      dist_comm] using gl

#print axioms approx_joint
#print axioms approx_exists
end KineticRiesz.Pro.Tagged
