module
public import KineticRiesz.Pro.MainCLip
public import KineticRiesz.Impl.LaneB.LemStatsC

/-! The two-coordinate projection preserves joint Lipschitz continuity
after pullback and commutes with the pushforward of both coordinates. -/
set_option autoImplicit false
@[expose] public section
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal
namespace KineticRiesz.Pro.MainC
open KineticRiesz.Impl.LaneB.LemStats

variable {E : Type*} [MetricSpace E] {τ : ℝ} {U : ℝ × E × E → ℝ} {C : ℝ}

def PairBound (τ : ℝ) (U : ℝ × E × E → ℝ) (C : ℝ) : Prop :=
  0 ≤ C ∧ (∀ t ∈ Icc (0:ℝ) τ, ∀ z, |U (t,z)| ≤ C) ∧
  ∀ t ∈ Icc (0:ℝ) τ, ∀ v ∈ Icc (0:ℝ) τ, ∀ z y,
    |U (t,z) - U (v,y)| ≤ C * (|t-v| + dist z y)

theorem pairBound_of_ordered {A D L : ℝ}
    (hA : 0 ≤ A) (hD : 0 ≤ D) (hL : 0 ≤ L)
    (hb : ∀ t ∈ Icc (0:ℝ) τ, ∀ z, |U (t,z)| ≤ A)
    (ha : ∀ t ∈ Icc (0:ℝ) τ, ∀ v ∈ Icc (0:ℝ) t, ∀ z, |U (v,z) - U (t,z)| ≤ D * (t-v))
    (hl : ∀ t ∈ Icc (0:ℝ) τ, ∀ z y, |U (t,z) - U (t,y)| ≤ L * dist z y) :
    PairBound τ U (A+D+L) := by
  refine ⟨by positivity, fun t ht z => (hb t ht z).trans (by linarith), ?_⟩
  intro t ht v hv z y
  have h1 : |U (t,z)-U (v,z)| ≤ D * |t-v| := by
    rcases le_total t v with h|h
    · rw [abs_sub_comm t, abs_of_nonneg (sub_nonneg.mpr h)]
      exact ha v hv t ⟨ht.1,h⟩ z
    · rw [abs_sub_comm (U (t,z)), abs_of_nonneg (sub_nonneg.mpr h)]
      exact ha t ht v ⟨hv.1,h⟩ z
  rw [mul_add]
  exact (abs_sub_le _ _ _).trans (add_le_add
    (h1.trans (mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)))
    ((hl v hv z y).trans (mul_le_mul_of_nonneg_right (by linarith) dist_nonneg)))

def along (Φ : ℝ → E → E) (U : ℝ × E × E → ℝ) (p : ℝ × E × E) : ℝ :=
  U (p.1, Φ p.1 p.2.1, Φ p.1 p.2.2)

variable {E : Type*} [MetricSpace E] [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E] {τ : ℝ} {U : ℝ × E × E → ℝ} {C : ℝ}
    {μ : Measure E} [IsProbabilityMeasure μ] {Φ : ℝ → E → E}

noncomputable def project (μ : ℝ → Measure E) (U : ℝ × E × E → ℝ) (p : ℝ × E × E) : ℝ :=
  recenter (μ p.1) (fun x y => U (p.1,x,y)) p.2.1 p.2.2

theorem PairBound.cont (hU : PairBound τ U C) {t : ℝ} (ht : t ∈ Icc (0:ℝ) τ) :
    Continuous (fun z : E × E => U (t,z)) := by
  refine (LipschitzWith.of_dist_le_mul (K := ⟨C,hU.1⟩) (f := fun z : E × E => U (t,z))
    (fun z y => ?_)).continuous
  change dist (U (t,z)) (U (t,y)) ≤ C * dist z y
  simpa only [Real.dist_eq, sub_self, abs_zero, zero_add] using hU.2.2 t ht t ht z y

theorem PairBound.both (hU : PairBound τ U C) {t : ℝ} (ht : t ∈ Icc (0:ℝ) τ) :
    Integrable (fun z : E × E => U (t,z)) (μ.prod μ) := by
  refine Integrable.of_bound (hU.cont ht).aestronglyMeasurable C (ae_of_all _ fun z => ?_)
  exact (Real.norm_eq_abs _).trans_le (hU.2.1 t ht z)

theorem PairBound.row (hU : PairBound τ U C) {t : ℝ} (ht : t ∈ Icc (0:ℝ) τ) (x : E) :
    Integrable (fun y => U (t,x,y)) μ ∧ Integrable (fun y => U (t,y,x)) μ := by
  constructor
  · exact Integrable.of_bound ((hU.cont ht).comp
      (continuous_const.prodMk continuous_id)).aestronglyMeasurable C
      (ae_of_all _ fun z => (Real.norm_eq_abs _).trans_le (hU.2.1 t ht (x,z)))
  · exact Integrable.of_bound ((hU.cont ht).comp
      (continuous_id.prodMk continuous_const)).aestronglyMeasurable C
      (ae_of_all _ fun z => (Real.norm_eq_abs _).trans_le (hU.2.1 t ht (z,x)))

theorem PairBound.projection (hU : PairBound τ U C) (μ : Measure E) [IsProbabilityMeasure μ] :
    PairBound τ (project (fun _ => μ) U) (4*C) := by
  refine ⟨mul_nonneg (by norm_num) hU.1, ?_, ?_⟩
  · intro t ht z
    exact (recenter_props (μ := μ) (T := fun x y => U (t,x,y)) (hU.cont ht).stronglyMeasurable
      C (fun x y => hU.2.1 t ht (x,y))).2.1 z.1 z.2
  intro t ht v hv z y
  let D := C * (|t-v| + dist z y)
  have hb (p q : E × E) (hpq : dist p q ≤ dist z y) : |U (t,p)-U (v,q)| ≤ D :=
    (hU.2.2 t ht v hv p q).trans
      (mul_le_mul_of_nonneg_left (add_le_add le_rfl hpq) hU.1)
  have h1 : |(∫ x, U (t,x,z.2) ∂μ) - ∫ x, U (v,x,y.2) ∂μ| ≤ D := by
    rw [← integral_sub (hU.row ht z.2).2 (hU.row hv y.2).2]
    refine abs_integral_le_of_bound fun x => hb _ _ ?_
    rw [Prod.dist_eq, Prod.dist_eq, dist_self]
    exact max_le_max dist_nonneg le_rfl
  have h2 : |(∫ x, U (t,z.1,x) ∂μ) - ∫ x, U (v,y.1,x) ∂μ| ≤ D := by
    rw [← integral_sub (hU.row ht z.1).1 (hU.row hv y.1).1]
    refine abs_integral_le_of_bound fun x => hb _ _ ?_
    rw [Prod.dist_eq, Prod.dist_eq, dist_self]
    exact max_le_max le_rfl dist_nonneg
  have h3 : |(∫ x, ∫ u, U (t,x,u) ∂μ ∂μ) - ∫ x, ∫ u, U (v,x,u) ∂μ ∂μ| ≤ D := by
    rw [← integral_prod _ (hU.both ht), ← integral_prod _ (hU.both hv),
      ← integral_sub (hU.both ht) (hU.both hv)]
    exact abs_integral_le_of_bound fun p => hb p p (by rw [dist_self]; exact dist_nonneg)
  have h0 := hb z y le_rfl
  simp only [project, recenter]
  change |U (t,z) - _ - _ + _ - (U (v,y) - _ - _ + _)| ≤ _
  have hD : 4*C * (|t-v| + dist z y) = 4*D := by unfold D; ring
  rw [hD, abs_le]
  constructor <;> linarith [(abs_le.mp h0).1,(abs_le.mp h0).2,(abs_le.mp h1).1,
    (abs_le.mp h1).2,(abs_le.mp h2).1,(abs_le.mp h2).2,(abs_le.mp h3).1,(abs_le.mp h3).2]

#print axioms PairBound.projection
end KineticRiesz.Pro.MainC
