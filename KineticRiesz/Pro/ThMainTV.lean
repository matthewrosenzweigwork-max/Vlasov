module

public import KineticRiesz.Pro.ThMainMix
public import KineticRiesz.Pro.ThMainPaths
public import KineticRiesz.Frozen.LaneF.TVFixed
public import KineticRiesz.Frozen.Shared.pushDensity
public import KineticRiesz.Impl.LaneE.CriterionHellinger
set_option autoImplicit false
@[expose] public section
noncomputable section
namespace KineticRiesz.Pro.ThMain
open KineticRiesz KineticRiesz.LaneF MeasureTheory Filter Topology Set
open scoped ENNReal NNReal
open KineticRiesz.Impl.LaneF InformationTheory

variable {d N k : ℕ} {s T : ℝ}

open KineticRiesz.Impl.LaneE.Criterion
open KineticRiesz.Impl.LaneA.ThClassPathMeas

theorem prod_delta {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ ν : Measure X} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {ρ₁ ρ₂ : Measure Y} [IsProbabilityMeasure ρ₁] [IsProbabilityMeasure ρ₂]
    {δ : ℝ≥0∞} (h : ∀ S, MeasurableSet S → ρ₁ S ≤ ρ₂ S + δ)
    {S : Set (X × Y)} (hs : MeasurableSet S) :
    μ.prod ρ₁ S ≤ ν.prod ρ₂ S + (δ + etvDist μ ν) := by
  calc
    _ ≤ μ.prod ρ₂ S + δ := by
      rw [Measure.prod_apply hs, Measure.prod_apply hs]
      refine (lintegral_mono fun x => h _ (measurable_prodMk_left hs)).trans ?_
      rw [lintegral_add_right _ measurable_const, lintegral_const, measure_univ, mul_one]
    _ ≤ ν.prod ρ₂ S + etvDist μ ν + δ := by
      refine add_le_add_left ?_ _
      rw [Measure.prod_apply_symm hs, Measure.prod_apply_symm hs]
      refine (lintegral_mono fun y => measure_le_add_etvDist
        (ν := ν) (A := (fun x => (x,y)) ⁻¹' S) (measurable_prodMk_right hs)).trans ?_
      rw [lintegral_add_right _ measurable_const, lintegral_const, measure_univ, mul_one]
    _ = _ := by ac_rfl

theorem pi_delta {X : Type*} [MeasurableSpace X] (μ ν : Measure X)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    ∀ k : ℕ, ∀ S : Set (Fin k → X), MeasurableSet S →
      (Measure.pi fun _ : Fin k => μ) S ≤
        (Measure.pi fun _ : Fin k => ν) S + k * etvDist μ ν
  | 0, S, hs => by rw [Measure.pi_of_empty, Measure.pi_of_empty]; exact le_self_add
  | k+1, S, hs => by
    have eμ := (measurePreserving_piFinSuccAbove (fun _ : Fin (k + 1) => μ) 0).map_eq
    have eν := (measurePreserving_piFinSuccAbove (fun _ : Fin (k + 1) => ν) 0).map_eq
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) => X) 0

    rw [← e.map_symm_map (μ := Measure.pi fun _ : Fin (k + 1) => μ),
      ← e.map_symm_map (μ := Measure.pi fun _ : Fin (k + 1) => ν), eμ, eν,
      Measure.map_apply e.symm.measurable hs, Measure.map_apply e.symm.measurable hs,
      Nat.cast_succ, add_mul, one_mul]
    exact prod_delta (pi_delta μ ν k) (e.symm.measurable hs)

theorem blend_delta {X : Type*} [MeasurableSpace X] {a : ℝ} (ha : 0 < a) (ha1 : a < 1)
    (P R : Measure X) [IsProbabilityMeasure P] [IsProbabilityMeasure R] :
    etvDist (blend a P R) P ≤ 2 * ENNReal.ofReal (1-a) := by
  have := blend_prob P R ha ha1
  rw [etvDist_comm]
  refine etvDist_le_two_mul fun S _ => ?_
  rw [blend, Measure.add_apply, Measure.smul_apply, Measure.smul_apply, smul_eq_mul, smul_eq_mul]
  exact add_le_add (mul_le_of_le_one_left zero_le (by simpa using ha1.le))
    (mul_le_of_le_one_right zero_le prob_le_one)

theorem pi_tv {X : Type*} [MeasurableSpace X] (μ ν : Measure X)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (k : ℕ) :
    etvDist (Measure.pi fun _ : Fin k => μ) (Measure.pi fun _ => ν) ≤
      2 * (k * etvDist μ ν) := by
  rw [etvDist_comm]
  exact etvDist_le_two_mul (pi_delta μ ν k)


theorem blend_marg_tv (hs : 0 ≤ s) {a : ℝ} (ha : 0 < a) (ha1 : a < 1)
    (P R : Measure (Config d N)) [IsProbabilityMeasure P] [IsProbabilityMeasure R]
    (μ ν : Measure (Phase d)) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hk : k ≤ N) (t : Icc (0:ℝ) T) :
    etvDist (margLE k hk (lawAt (odeField s 1) T (blend a P R) t))
      (Measure.pi fun _ => ν) ≤
        2 * ENNReal.ofReal (1-a) +
          (etvDist (margLE k hk (lawAt (odeField s 1) T P t)) (Measure.pi fun _ => μ)
           + 2 * (k * etvDist μ ν)) := by
  have hm : Measurable (fun Z : Config d N => particlePath (odeField s 1) T Z t) :=
    ContinuousMap.measurable_iff_eval.1 (measurable_particlePathC_ode hs T) t
  have hm' : Measurable (fun Z : Config d N => fun i : Fin k => Z (Fin.castLE hk i)) :=
    Measurable.of_eval fun _ => measurable_pi_apply _
  have hprob (A : Measure (Config d N)) [IsProbabilityMeasure A] :
      IsProbabilityMeasure (margLE k hk (lawAt (odeField s 1) T A t)) := by
    have : IsProbabilityMeasure (lawAt (odeField s 1) T A t) :=
      (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).2 inferInstance
    unfold margLE
    infer_instance
  refine (etvDist_triangle _ (margLE k hk (lawAt (odeField s 1) T P t)) _).trans ?_
  refine add_le_add ?_ ((etvDist_triangle _ (Measure.pi fun _ => μ) _).trans
    (add_le_add_right (pi_tv _ _ _) _))
  rw [lawAt, blend_map _ _ hm, margLE, blend_map _ _ hm']
  exact blend_delta ha ha1 (margLE k hk (lawAt (odeField s 1) T P t))
    (margLE k hk (lawAt (odeField s 1) T R t))


def tvErr (s T : ℝ) (P : Measure (Config d N)) (μ : Icc (0:ℝ) T → Measure (Phase d))
    (k : ℕ) :=
  ⨆ (hk : k ≤ N) (t : Icc (0:ℝ) T),
    etvDist (margLE k hk (lawAt (odeField s 1) T P t)) (Measure.pi fun _ => μ t)

theorem fixed_iff {P : (n : ℕ) → Measure (Config d n)}
    {μ : Icc (0:ℝ) T → Measure (Phase d)} :
    TVFixed (fun n => n) (fun _ => odeField s 1) T P μ ↔
    ∀ k, 1 ≤ k → Tendsto (fun n => tvErr s T (P n) μ k) atTop (𝓝 0) := by
  constructor
  · intro h k hk
    refine ENNReal.tendsto_nhds_zero.2 fun ε hε => ?_
    filter_upwards [h k hk ε hε] with n hn
    exact iSup_le fun hn' => iSup_le fun t => hn hn' t
  · intro h k hk ε hε
    filter_upwards [ENNReal.tendsto_nhds_zero.1 (h k hk) ε hε] with n hn
    exact fun hn' t => (le_iSup₂ hn' t).trans hn

theorem fixed_blend (hs : 0 ≤ s) {a : ℕ → ℝ} (ha : ∀ n, 0 < a n)
    (ha1 : ∀ n, a n < 1) (ht : Tendsto a atTop (𝓝 1))
    (P R : (n : ℕ) → Measure (Config d n)) [∀ n, IsProbabilityMeasure (P n)]
    [∀ n, IsProbabilityMeasure (R n)]
    (μ : ℕ → Icc (0:ℝ) T → Measure (Phase d)) (ν : Icc (0:ℝ) T → Measure (Phase d))
    [∀ n t, IsProbabilityMeasure (μ n t)] [∀ t, IsProbabilityMeasure (ν t)]
    (hc : ∀ ε : ℝ≥0∞, 0 < ε → ∀ᶠ n in atTop, ∀ t, etvDist (μ n t) (ν t) ≤ ε)
    (htv : ∀ k, 1 ≤ k → Tendsto (fun n => tvErr s T (P n) (μ n) k) atTop (𝓝 0)) :
    TVFixed (fun n => n) (fun _ => odeField s 1) T (fun n => blend (a n) (P n) (R n)) ν := by

  apply fixed_iff.2
  intro k hk
  have hδ : Tendsto (fun n => ⨆ t, etvDist (μ n t) (ν t)) atTop (𝓝 0) := by
    refine ENNReal.tendsto_nhds_zero.2 fun ε hε => ?_
    filter_upwards [hc ε hε] with n hn using iSup_le hn
  have hx := ENNReal.Tendsto.const_mul hδ (Or.inr (ENNReal.natCast_ne_top k))
  have hy := ENNReal.Tendsto.const_mul hx (Or.inr (by norm_num : (2:ℝ≥0∞) ≠ ⊤))
  have hz := ENNReal.Tendsto.const_mul (ENNReal.tendsto_ofReal (ht.const_sub 1))
    (Or.inr (by norm_num : (2:ℝ≥0∞) ≠ ⊤))
  have hsum := hz.add ((htv k hk).add hy)
  simp only [sub_self, ENNReal.ofReal_zero, mul_zero, add_zero] at hsum
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum (fun _ => zero_le)
    fun n => iSup_le fun hn => iSup_le fun t => ?_
  refine (blend_marg_tv hs (ha n) (ha1 n) (P n) (R n) (μ n t) (ν t) hn t).trans ?_
  refine add_le_add_right (add_le_add ?_ ?_) _
  · unfold tvErr
    refine le_iSup_of_le hn ?_
    exact le_iSup_of_le t le_rfl
  · exact mul_le_mul_right (mul_le_mul_right (le_iSup (fun r => etvDist (μ n r) (ν r)) t) _) _

