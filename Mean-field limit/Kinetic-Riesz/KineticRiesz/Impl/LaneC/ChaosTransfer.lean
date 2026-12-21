module

public import KineticRiesz.Impl.LaneC.ChaosVariance

/-! Contiguity transports probability convergence of block averages.
The limit need not have a density, and finite-system total variation is not needed. -/
set_option autoImplicit false
@[expose] public section
noncomputable section
namespace KineticRiesz.Impl.LaneC.Chaos
open Set MeasureTheory Filter Topology
open KineticRiesz.Impl.LaneE.Criterion KineticRiesz.Impl.LaneC.Contig
open scoped BoundedContinuousFunction ENNReal

variable {d k N : ℕ}
variable (u : Config d k →ᵇ ℝ)

theorem average_bound {Q : Measure (Config d N)} [IsProbabilityMeasure Q]
    {ε : ℝ} (hε : 0 < ε) :
    |∫ z, avg u z ∂Q| ≤ ε + ‖u‖ * Q.real {z | ε ^ 2 ≤ avg u z ^ 2} := by
  let A : Set (Config d N) := {z | ε ^ 2 ≤ avg u z ^ 2}
  have ha : MeasurableSet A := measurableSet_le measurable_const ((avg_meas u).pow_const 2)
  have hi : Integrable (A.indicator (1 : Config d N → ℝ)) Q := (integrable_const _).indicator ha
  have hpoint (z : Config d N) : ‖avg u z‖ ≤ ε + ‖u‖ * A.indicator (1 : Config d N → ℝ) z := by
    rw [Real.norm_eq_abs]
    by_cases hz : z ∈ A
    · rw [indicator_of_mem hz, Pi.one_apply, mul_one]
      exact le_add_of_nonneg_of_le hε.le (avg_le u z)
    · rw [indicator_of_notMem hz, mul_zero, add_zero]
      have hlt : avg u z ^ 2 < ε ^ 2 := not_le.mp hz
      rw [abs_le]
      constructor <;> nlinarith
  rw [← Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm _).trans ?_
  refine (integral_mono (avg_int u).norm
    ((integrable_const ε).add (hi.const_mul ‖u‖)) hpoint).trans ?_
  change (∫ z, ε + ‖u‖ * A.indicator (1 : Config d N → ℝ) z ∂Q) ≤ _
  rw [integral_add (integrable_const _) (hi.const_mul _), integral_const_mul,
    integral_const, probReal_univ, one_smul, integral_indicator_one ha]

variable {P Q : (N : ℕ) → Measure (Config d N)} {ν : Measure (Phase d)}

theorem transfer_avg (hp : ∀ N, IsProbabilityMeasure (P N)) (hq : ∀ N, IsProbabilityMeasure (Q N))
    (hv : Tendsto (fun N => ∫ z, avg u z ^ 2 ∂P N) atTop (𝓝 0)) (hc : ContiguousTo Q P) :
    Tendsto (fun N => ∫ z, avg u z ∂Q N) atTop (𝓝 0) := by
  let : ∀ N, IsProbabilityMeasure (Q N) := hq
  refine Metric.tendsto_nhds.mpr ?_
  intro ε hε
  let r := ε / 2
  have hr : 0 < r := half_pos hε
  let A : (N : ℕ) → Set (Config d N) := fun _ => {z | r ^ 2 ≤ avg u z ^ 2}
  have hm (N : ℕ) : MeasurableSet (A N) :=
    measurableSet_le measurable_const ((avg_meas u).pow_const 2)
  have hc' : Tendsto (fun N => (Q N).real (A N)) atTop (𝓝 0) :=
    (ENNReal.tendsto_toReal_zero_iff (fun N => measure_ne_top (Q N) (A N))).mpr
      (hc A hm (small_event u hp hv hr))
  have hlim : Tendsto (fun N => ‖u‖ * (Q N).real (A N)) atTop (𝓝 0) := by
    simpa using hc'.const_mul ‖u‖
  filter_upwards [hlim.eventually (gt_mem_nhds hr)] with N hN
  rw [Real.dist_eq, sub_zero]
  refine (average_bound (Q := Q N) u hr).trans_lt ?_
  change r + ‖u‖ * (Q N).real (A N) < ε
  change ‖u‖ * (Q N).real (A N) < r at hN
  exact (add_lt_add_right hN r).trans_eq (add_halves ε)

theorem transfer [IsProbabilityMeasure ν]
    (hp : ∀ N, IsProbabilityMeasure (P N)) (hq : ∀ N, IsProbabilityMeasure (Q N))
    (hs : ∀ N, IsSymmetric (P N)) (hs' : ∀ N, IsSymmetric (Q N))
    (hc : ContiguousTo Q P) (hchaos : IsChaoticM P ν) :
    IsChaoticM Q ν := by
  let : ∀ N, IsProbabilityMeasure (Q N) := hq
  intro k hk φ
  let R := Measure.pi (fun _ : Fin k => ν)
  let c := ∫ z, φ z ∂R
  let g := φ - BoundedContinuousFunction.const (Config d k) c
  have hmean (M : Measure (Config d k)) [IsProbabilityMeasure M] :
      (∫ z, g z ∂M) = (∫ z, φ z ∂M) - c := by
    have hi : Integrable (fun z => φ z) M :=
      Integrable.of_bound φ.continuous.measurable.aestronglyMeasurable ‖φ‖
        (ae_of_all _ fun z => φ.norm_coe_le_norm z)
    change (∫ z, φ z - c ∂M) = _
    rw [integral_sub hi (integrable_const c), integral_const, probReal_univ, one_smul]
  have hg : (∫ z, g z ∂R) = 0 := (hmean R).trans (sub_self c)
  have hm : Tendsto (fun n : ℕ => k+n) atTop atTop :=
    tendsto_atTop_mono (fun n => Nat.le_add_left n k) tendsto_id
  have hlim := (transfer_avg g hp hq (variance_limit g hk hp hs hchaos hg) hc).comp hm
  have hsum : Tendsto (fun n => (∫ z, avg g z ∂Q (k+n)) + c) atTop (𝓝 c) := by
    simpa [Function.comp_def] using hlim.add_const c
  refine hsum.congr' (Eventually.of_forall fun n => ?_)
  have hi : IsProbabilityMeasure (marg k n (Q (k+n))) := by
    unfold marg
    exact (Measure.isProbabilityMeasure_map_iff
      (Measurable.of_eval fun i => measurable_pi_apply (Fin.castAdd n i)).aemeasurable).mpr (hq _)
  rw [avg_integral g (hs' _) (Nat.le_add_right k n) (Nat.div_pos (by omega) hk)]
  change (∫ z, g z ∂marg k n (Q (k+n))) + c = _
  rw [hmean, sub_add_cancel]

end KineticRiesz.Impl.LaneC.Chaos
