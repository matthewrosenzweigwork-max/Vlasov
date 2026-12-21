module

public import KineticRiesz.Pro.ThMainConserve
public import KineticRiesz.Pro.ThMainCompare
public import KineticRiesz.Pro.ThMainTrack
public import KineticRiesz.LaneG.FailureInteractE5b
public import KineticRiesz.LaneG.FailureSmoothN
public import KineticRiesz.Frozen.Shared.ContiguousTo
public import KineticRiesz.Impl.LaneE.CriterionHellinger
set_option autoImplicit false
@[expose] public section
noncomputable section
namespace KineticRiesz.Pro.ThMain
open KineticRiesz KineticRiesz.LaneF MeasureTheory Filter Topology Set
open scoped ENNReal NNReal
open KineticRiesz.Impl.LaneF InformationTheory

variable {d N k : ℕ} {s T : ℝ}

variable {q : ℕ} {hq : 2*q ≤ d} {f : Phase d → ℝ}

open KineticRiesz.Impl.LaneG.Failure
variable {r L R ε : ℝ} {Φ : ℝ → Phase d → Phase d}

variable {P : (N : ℕ) → Measure (Config d N)} [∀ N, IsProbabilityMeasure (P N)]

open KineticRiesz.LaneG

def tailK (s r : ℝ) (p : Phase d × Phase d) : ℝ≥0∞ :=
  if ‖p.1.1 - p.2.1‖ < r then ENNReal.ofReal (rieszPotential s (p.1.1 - p.2.1)) else 0

def tailCost (s r : ℝ) (Z : Config d N) : ℝ≥0∞ :=
  (N:ℝ≥0∞)⁻¹ * ((N:ℝ≥0∞)⁻¹ * ∑ i, ∑ j, tailK s r (Z i, Z j))

theorem tailK_meas (s r : ℝ) : Measurable (tailK (d:=d) s r) :=
  Measurable.ite (measurableSet_lt ((measurable_fst.fst.sub measurable_snd.fst).norm)
    measurable_const) (measurable_rieszPotential_diff s).ennreal_ofReal measurable_const

theorem tailCost_meas (s r : ℝ) : Measurable (tailCost (d:=d) (N:=N) s r) :=
  measurable_const.mul (measurable_const.mul (Finset.measurable_sum _ fun i _ =>
    Finset.measurable_sum _ fun j _ =>
      (tailK_meas s r).comp ((measurable_pi_apply i).prodMk (measurable_pi_apply j))))

theorem tailK_limit (hs : 0 < s) (hf : IsProbDensity f) (hfm : Measurable f)
    (hfE : VlasovEnergyFinite s f) :
    Tendsto (fun r => ∫⁻ p, tailK s r p ∂((densMeas f).prod (densMeas f)))
      (𝓝[>] 0) (𝓝 0) := by
  have := restore_densMeas_isProb hf
  have hpos := (interaction_eq_lintegral hfm s).1
  have h0 := hfE.2.1.ne
  rw [hpos] at h0
  have hh := tendsto_lintegral_filter_of_dominated_convergence
    (μ := (densMeas f).prod (densMeas f))
    (l := 𝓝[>] (0:ℝ)) (F := fun r => tailK s r) (f:=fun _ => 0)
    (fun p => ENNReal.ofReal (rieszPotential s (p.1.1 - p.2.1)))
    (Eventually.of_forall (fun r => tailK_meas s r))
    (Eventually.of_forall (fun r => ae_of_all _ (fun p => by unfold tailK; split <;> simp)))
    h0 (ae_of_all _ fun p => by
      by_cases hh : p.1.1 - p.2.1 = 0
      · simp [tailK,hh,rieszPotential,hs.ne',Real.zero_rpow (neg_ne_zero.mpr hs.ne')]
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [nhdsWithin_le_nhds (gt_mem_nhds (norm_pos_iff.mpr hh))] with r hr
      exact (ite_eq_right (not_lt.mpr (le_of_lt hr))).symm)
  simpa using hh

def tailSmall (s : ℝ) (Q : (N : ℕ) → Measure (Config d N)) : Prop :=
  ∀ ε : ℝ≥0∞, 0 < ε → ∀ᶠ r in 𝓝[>] (0:ℝ), ∀ᶠ N in atTop,
    (∫⁻ Z, tailCost s r Z ∂Q N) ≤ ε


theorem pair_lost (hs : 0 < s) (hr : 0 < r)
    {p : Phase d × Phase d} (hp : p.1.1 ≠ p.2.1) (hb : ‖p.1.1-p.2.1‖ ≤ L)
    (hrL : r ≤ L) :
    ENNReal.ofReal |rieszPotential s (p.1.1-p.2.1) - potTr s r L p| ≤ tailK s r p := by
  rw [potTr,min_eq_left (max_le hb hrL),tailK]
  split_ifs with h
  · rw [max_eq_right h.le, rieszPotential_eq_gRad]
    have hg := gRad_anti hs.le (norm_pos_iff.mpr (sub_ne_zero.mpr hp)) h.le
    have hr' : 0 ≤ gRad s r := by
      simp only [gRad,hs.ne',↓reduceIte]; positivity
    rw [abs_of_nonneg (sub_nonneg.mpr hg)]
    exact ENNReal.ofReal_le_ofReal (sub_le_self _ hr')
  · rw [max_eq_left (le_of_not_gt h),rieszPotential_eq_gRad,sub_self,abs_zero,ENNReal.ofReal_zero]

theorem tail_le (hs : 0 < s) (hr : 0 < r)
    (hrL : r ≤ 2*R) (hN : 0 < N) (Z : Config d N) (hZ : NoCollision Z)
    (hb : ∀ i, ‖Z i‖ ≤ R) :
    ENNReal.ofReal |particleEnergy s Z - trEnergy s r (2*R) Z| ≤ tailCost s r Z := by
  have hn : (0:ℝ) < N := by positivity
  rw [particleEnergy, trEnergy, pairs, add_sub_add_left_eq_sub, ← mul_sub, ← Finset.sum_sub_distrib,
    abs_mul, abs_of_nonneg (by positivity : 0 ≤ ((N:ℝ)^2)⁻¹), ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_inv_of_pos (by positivity), ENNReal.ofReal_pow (by positivity),
    ENNReal.ofReal_natCast, ENNReal.inv_pow, sq,tailCost, ← mul_assoc]
  refine mul_le_mul_right ((ENNReal.ofReal_le_ofReal (Finset.abs_sum_le_sum_abs _ _)).trans ?_) _
  rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ => abs_nonneg _), ← Fintype.sum_prod_type
    (f := fun p : Fin N × Fin N => tailK s r (Z p.1,Z p.2))]
  refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ (pairs N)) (fun _ _ _ => zero_le))
  refine Finset.sum_le_sum fun p hp => pair_lost (p := (Z p.1,Z p.2)) hs hr
    (hZ p.1 p.2 (Finset.mem_filter.mp hp).2.ne)
    ((norm_sub_le (Z p.1).1 (Z p.2).1).trans (le_trans (add_le_add ((norm_fst_le _).trans (hb p.1))
      ((norm_fst_le _).trans (hb p.2))) (by linarith))) hrL

#print axioms tail_le

