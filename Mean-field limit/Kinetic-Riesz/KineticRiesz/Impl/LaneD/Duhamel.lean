module

public import KineticRiesz.Impl.LaneD.FlowDeriv
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Integral.Prod

/-!
# lem:local, node L2e: Duhamel representation for the linearised backward flow (lane D)

Source: proof of lem:local, l.9660-9672 ("Solve by variation of constants"): the top-order state derivative
`W_u = D^m Z_{u,t}` solves `W_u = -∫_u^t (A_r W_r + S_r) dr` with `A_r = DH_r(Z_{r,t})`. Its source `S_r`
contains `D^m H_r`, which costs one derivative. The exact representation `W_u = -∫_u^t P(u,r) S_r dr`
(variation of constants with the propagator `P`) exposes the averaged term `eq:regularavg` (L3).

* `triangle_swap`: `∫_u^t ∫_r^t h r s ds dr = ∫_u^t ∫_u^s h r s dr ds` for jointly continuous `h`;
* `duhamel`: if `P u r = 1 - ∫_u^r A_s ∘ P(s, r) ds` (the propagator identity, from `KinFlowQ.rebase`) and
  `W_u = -∫_u^t (A_r W_r + S_r) dr`, then `W_u = -∫_u^t P(u, r) S_r dr` on `[u₀, t]`.

Hypotheses on arbitrary functions; no frozen statement.
-/

set_option autoImplicit false

public section

open MeasureTheory Set Filter Topology Function

namespace KineticRiesz.Impl.LaneD.Duhamel

open KineticRiesz.Impl.LaneD.FlowDeriv

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

omit [CompleteSpace E] in
/-- Fubini on the triangle `u ≤ r ≤ s ≤ t`. -/
theorem triangle_swap {h : ℝ → ℝ → E} (hh : Continuous (uncurry h)) {u t : ℝ} (hut : u ≤ t) :
    ∫ r in u..t, (∫ s in r..t, h r s) = ∫ s in u..t, (∫ r in u..s, h r s) := by
  set K : ℝ → ℝ → E := fun r s => if r ≤ s then h r s else 0 with hK
  set μ : Measure ℝ := volume.restrict (Ioc u t)
  -- integrability of `K` on the square
  have hcomp : IsCompact (Icc u t ×ˢ Icc u t) := isCompact_Icc.prod isCompact_Icc
  obtain ⟨C, hC⟩ := hcomp.exists_bound_of_continuousOn hh.continuousOn
  have hKm : StronglyMeasurable (uncurry K) := by
    have hm : MeasurableSet {p : ℝ × ℝ | p.1 ≤ p.2} := measurableSet_le measurable_fst measurable_snd
    have : uncurry K = {p : ℝ × ℝ | p.1 ≤ p.2}.indicator (uncurry h) := by
      funext p; simp [hK, indicator, uncurry]
    rw [this]
    exact hh.stronglyMeasurable.indicator hm
  have hKi : Integrable (uncurry K) (μ.prod μ) := by
    refine (integrable_const C).mono' hKm.aestronglyMeasurable ?_
    rw [Measure.prod_restrict, ae_restrict_iff' (measurableSet_Ioc.prod measurableSet_Ioc)]
    refine Eventually.of_forall fun p hp => ?_
    simp only [uncurry, hK]
    split_ifs
    · exact hC p ⟨Ioc_subset_Icc_self hp.1, Ioc_subset_Icc_self hp.2⟩
    · simpa using (norm_nonneg _).trans (hC p ⟨Ioc_subset_Icc_self hp.1, Ioc_subset_Icc_self hp.2⟩)
  have hswap := integral_integral_swap hKi
  -- the two iterated integrals of `K`
  have hL : ∫ r in u..t, (∫ s in r..t, h r s) = ∫ r, (∫ s, K r s ∂μ) ∂μ := by
    rw [intervalIntegral.integral_of_le hut]
    refine setIntegral_congr_fun measurableSet_Ioc fun r hr => ?_
    rw [intervalIntegral.integral_of_le hr.2, ← integral_Icc_eq_integral_Ioc,
      ← integral_indicator measurableSet_Icc]
    have hsub : Icc r t ⊆ Ioc u t := fun s hs => ⟨hr.1.trans_le hs.1, hs.2⟩
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Ioc u t) (fun s hs => by
      exact indicator_of_notMem (fun h => hs (hsub h)) _)]
    refine setIntegral_congr_fun measurableSet_Ioc fun s hs => ?_
    simp only [indicator, mem_Icc, hK, hs.2, and_true]
  have hR : ∫ s in u..t, (∫ r in u..s, h r s) = ∫ s, (∫ r, K r s ∂μ) ∂μ := by
    rw [intervalIntegral.integral_of_le hut]
    refine setIntegral_congr_fun measurableSet_Ioc fun s hs => ?_
    rw [intervalIntegral.integral_of_le hs.1.le, ← integral_indicator measurableSet_Ioc]
    have hsub : Ioc u s ⊆ Ioc u t := Ioc_subset_Ioc_right hs.2
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Ioc u t) (fun r hr => by
      exact indicator_of_notMem (fun h => hr (hsub h)) _)]
    refine setIntegral_congr_fun measurableSet_Ioc fun r hr => ?_
    simp only [indicator, mem_Ioc, hK, hr.1, true_and]
  rw [hL, hR, hswap]

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]

/-- **Duhamel representation** on `[u₀, t]`. -/
theorem duhamel {A : ℝ → V →L[ℝ] V} {P : ℝ → ℝ → V →L[ℝ] V} {S W : ℝ → V} {u0 t : ℝ}
    (hA : Continuous A) (hP : Continuous (uncurry P)) (hS : Continuous S) (hWc : Continuous W)
    (hPi : ∀ u r, P u r = 1 - ∫ s in u..r, (A s).comp (P s r))
    (hW : ∀ u, W u = -∫ r in u..t, (A r (W r) + S r)) :
    ∀ u ∈ Icc u0 t, W u = -∫ r in u..t, P u r (S r) := by
  set W' : ℝ → V := fun u => -∫ r in u..t, P u r (S r) with hW'
  have hPS : Continuous (uncurry fun u r => P u r (S r)) :=
    hP.clm_apply (hS.comp continuous_snd)
  have hPSr : ∀ r, Continuous (fun s => P r s (S s)) := fun r =>
    (hP.comp (continuous_const.prodMk continuous_id)).clm_apply hS
  have hW'c : Continuous W' := by
    have h1 := intervalIntegral.continuous_parametric_intervalIntegral_of_continuous (a₀ := t)
      (μ := volume) (f := fun u r => P u r (S r)) hPS continuous_id
    refine h1.congr fun u => ?_
    simp only [hW', id, intervalIntegral.integral_symm u t]
  have hAW : ∀ u, u ≤ t → ∫ r in u..t, A r (W' r) = -(∫ r in u..t, S r) - W' u := by
    intro u hut
    have hin : ∀ r, A r (W' r) = -∫ s in r..t, A r (P r s (S s)) := by
      intro r
      simp only [hW', map_neg]
      rw [← (A r).intervalIntegral_comp_comm ((hPSr r).intervalIntegrable _ _)]
    have hhc : Continuous (uncurry fun r s => A r (P r s (S s))) :=
      (hA.comp continuous_fst).clm_apply hPS
    simp_rw [hin]
    rw [intervalIntegral.integral_neg, triangle_swap hhc hut]
    have hinner : ∀ s, ∫ r in u..s, A r (P r s (S s)) = S s - P u s (S s) := by
      intro s
      have hcs : Continuous (fun r => (A r).comp (P r s)) :=
        hA.clm_comp (hP.comp (continuous_id.prodMk continuous_const))
      rw [show (fun r => A r (P r s (S s))) = fun r => ((A r).comp (P r s)) (S s) from rfl,
        ← ContinuousLinearMap.intervalIntegral_apply (hcs.intervalIntegrable _ _) (S s), hPi u s]
      simp
    simp_rw [hinner]
    rw [intervalIntegral.integral_sub (hS.intervalIntegrable _ _) ((hPSr u).intervalIntegrable _ _)]
    simp only [hW']
    abel
  have hW'eq : ∀ u, u ≤ t → W' u = -∫ r in u..t, (A r (W' r) + S r) := by
    intro u hut
    have hAWc : Continuous (fun r => A r (W' r)) := hA.clm_apply hW'c
    rw [intervalIntegral.integral_add (hAWc.intervalIntegrable _ _) (hS.intervalIntegrable _ _),
      hAW u hut]
    abel
  -- uniqueness
  set Er : ℝ → V := fun u => W u - W' u with hEr
  have hErc : Continuous Er := hWc.sub hW'c
  obtain ⟨K0, hK0⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc u0 t) hA.continuousOn
  set K := max K0 0
  have hEq : ∀ u, u ≤ t → Er u = -∫ r in u..t, A r (Er r) := by
    intro u hut
    have hAWc : Continuous (fun r => A r (W r)) := hA.clm_apply hWc
    have hAW'c : Continuous (fun r => A r (W' r)) := hA.clm_apply hW'c
    simp only [hEr, map_sub]
    rw [intervalIntegral.integral_sub (hAWc.intervalIntegrable _ _) (hAW'c.intervalIntegrable _ _),
      hW u, hW'eq u hut,
      intervalIntegral.integral_add (hAWc.intervalIntegrable _ _) (hS.intervalIntegrable _ _),
      intervalIntegral.integral_add (hAW'c.intervalIntegrable _ _) (hS.intervalIntegrable _ _)]
    abel
  have hstep : ∀ u ∈ Icc u0 t, ‖Er u‖ ≤ 0 + K * ∫ r in u..t, ‖Er r‖ := by
    intro u hu
    rw [hEq u hu.2, norm_neg, zero_add, ← intervalIntegral.integral_const_mul]
    refine (intervalIntegral.norm_integral_le_integral_norm hu.2).trans ?_
    refine intervalIntegral.integral_mono_on hu.2
      ((hA.clm_apply hErc).norm.intervalIntegrable _ _)
      ((continuous_const.mul hErc.norm).intervalIntegrable _ _) fun r hr => ?_
    have hrI : r ∈ Icc u0 t := ⟨hu.1.trans hr.1, hr.2⟩
    exact ((A r).le_opNorm _).trans
      (mul_le_mul_of_nonneg_right ((hK0 r hrI).trans (le_max_left _ _)) (norm_nonneg _))
  intro u hu
  have hg := gronwall_backward hErc.norm (le_max_right K0 0) hstep u hu
  rw [zero_mul] at hg
  have : Er u = 0 := norm_le_zero_iff.1 hg
  exact sub_eq_zero.1 this

end KineticRiesz.Impl.LaneD.Duhamel
