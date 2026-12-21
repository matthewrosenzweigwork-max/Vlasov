module
public import KineticRiesz.Ext.KRImpulse.Resolve
/-! Cutoff comparison. Each approximation is chosen before the number of particles. -/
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

def Tail (Q : (n : ℕ) → Measure (S n)) (A : (n : ℕ) → S n → E)
    (B : ℕ → (n : ℕ) → S n → E) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ δ : ℝ≥0∞, 0 < δ →
    ∀ᶠ j in atTop, ∀ᶠ n in atTop, Q n {x | ε ≤ dist (B j n x) (A n x)} ≤ δ

def Far (Q : (n : ℕ) → Measure (S n)) (X : (n : ℕ) → S n → D)
    (B : ℕ → (n : ℕ) → S n → E) (F : ℕ → ℝ → D → E) : Prop :=
  ∀ j, ∀ ε : ℝ, 0 < ε → ∀ δ : ℝ≥0∞, 0 < δ →
    ∀ᶠ R in atTop, Near Q X (B j) (F j R) ε δ

theorem cutoff_inner (hX : TendstoInDistribution X atTop id Q μ)
    {B : ℕ → (n : ℕ) → S n → E} {F : ℕ → ℝ → D → E}
    (hc : ∀ j R, Continuous (F j R)) (h1 : Far Q X B F) (h2 : Tail Q A B) :
    ∃ Y : ℕ → D → E, (∀ j, AEMeasurable (Y j) μ) ∧
      (∀ j, ∀ ε : ℝ, 0 < ε → Tendsto (fun R => μ {x | ε ≤ dist (F j R x) (Y j x)})
        atTop (𝓝 0)) ∧
      ∀ ε : ℝ, 0 < ε → ∀ δ : ℝ≥0∞, 0 < δ →
        ∀ᶠ j in atTop, ApproxBy μ Q X A (Y j) ε δ := by
  have inn j := approx_exists (F := F j) (A := B j) hX
    (Eventually.of_forall fun R => (hc j R).measurable.aemeasurable)
    (fun ε he δ hd => (h1 j ε he δ hd).mono fun R hr =>
      ⟨F j R,hc j R,hr,by simp [not_le.mpr he]⟩)
  choose Y hm ht ha using inn
  refine ⟨Y,hm,ht,fun ε he δ hd => ?_⟩
  have hp : 0 < δ/2 := ENNReal.div_pos hd.ne' (by simp)
  filter_upwards [h2 (ε/2) (by positivity) (δ/2) hp] with j hj
  obtain ⟨g,hg,gn,gl⟩ := ha j (ε/2) (by positivity) (δ/2) hp
  refine ⟨g,hg,?_,?_⟩
  · filter_upwards [gn,hj] with n hn hn'
    exact tail_tri (Q n) (g ∘ X n) (A n) (B j n) hn (by simpa only [dist_comm] using hn')
  · exact (measure_mono (fun x hx => (half_lt_self he).le.trans hx)).trans
      (gl.trans ENNReal.half_le_self)

theorem cutoff_outer (hX : TendstoInDistribution X atTop id Q μ)
    {J : D → E} {Y : ℕ → D → E}
    (hj : ∀ ε : ℝ, 0 < ε → ∀ δ : ℝ≥0∞, 0 < δ → ApproxBy μ Q X A J ε δ)
    (hy : ∀ ε : ℝ, 0 < ε → ∀ δ : ℝ≥0∞, 0 < δ →
        ∀ᶠ j in atTop, ApproxBy μ Q X A (Y j) ε δ) :
    ∀ ε : ℝ, 0 < ε → Tendsto (fun j => μ {x | ε ≤ dist (Y j x) (J x)}) atTop (𝓝 0) := by
  intro ε he
  apply ENNReal.tendsto_atTop_zero.mpr
  intro δ hd
  have hp {a : ℝ≥0∞} (h : 0 < a) : 0 < a/2 := ENNReal.div_pos h.ne' (by simp)
  obtain ⟨n,hn⟩ := eventually_atTop.1
    (hy (ε/2/2/2/2) (by positivity) (δ/2/2/2) (hp (hp (hp hd))))
  exact ⟨n,fun j h => approx_pair hX he (hn j h) (hj _ (by positivity) _ (hp (hp (hp hd))))⟩

#print axioms cutoff_inner
#print axioms cutoff_outer
end KineticRiesz.Pro.Tagged
