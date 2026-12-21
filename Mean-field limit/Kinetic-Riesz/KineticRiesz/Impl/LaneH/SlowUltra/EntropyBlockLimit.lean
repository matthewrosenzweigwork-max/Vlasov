module
public import KineticRiesz.Impl.LaneH.SlowUltra.EntropyFinite
public import Mathlib.MeasureTheory.Measure.Prokhorov
public import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric

set_option autoImplicit false
@[expose] public section
noncomputable section
namespace KineticRiesz.Impl.LaneH.SlowUltra

open MeasureTheory Set InformationTheory ProbabilityTheory Filter Topology
open scoped ENNReal
universe u
variable {α : Type u} [MeasurableSpace α] [StandardBorelSpace α] [Nonempty α]

/-- In the finite-entropy case the superadditivity bound is saturated only by
the product of the actual one-point marginals. -/
theorem pi_of_klDiv_le_sum (ν : Measure α) [IsProbabilityMeasure ν] :
    ∀ (n : ℕ) (P : Measure (Fin n → α)) [IsProbabilityMeasure P],
      (∑ i : Fin n, klDiv (P.map (Function.eval i)) ν) < ∞ →
      klDiv P (Measure.pi fun _ : Fin n => ν) ≤ ∑ i : Fin n, klDiv (P.map (Function.eval i)) ν →
      P = Measure.pi (fun i : Fin n => P.map (Function.eval i))
  | 0, P, _, _, _ => by
    ext A hA
    rcases Set.eq_empty_or_nonempty A with rfl | ⟨Z,hZ⟩
    · simp
    · have h : A = univ := eq_univ_iff_forall.2 fun Y => (Subsingleton.elim Z Y) ▸ hZ
      rw [h]
      simp
  | n+1, P, _, hfin, hle => by
    let R := Measure.pi (fun _ : Fin n => ν)
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => α) 0
    let M : Measure (α × (Fin n → α)) := P.map e
    have hM : IsProbabilityMeasure M := inferInstanceAs (IsProbabilityMeasure (P.map e))
    have hRef : (Measure.pi fun _ : Fin (n+1) => ν).map e = ν.prod R :=
      (measurePreserving_piFinSuccAbove (fun _ : Fin (n+1) => ν) 0).map_eq
    have hF : M.fst = P.map (Function.eval 0) := by
      unfold M Measure.fst
      rw [Measure.map_map measurable_fst e.measurable]
      rfl
    have hS (i : Fin n) : M.snd.map (Function.eval i) = P.map (Function.eval i.succ) := by
      unfold M Measure.snd
      rw [Measure.map_map measurable_snd e.measurable,
        Measure.map_map (measurable_pi_apply i) (measurable_snd.comp e.measurable)]
      rfl
    have hEq : klDiv P (Measure.pi fun _ : Fin (n+1) => ν) =
        klDiv M.fst ν + (klDiv M.snd R + klDiv M (M.fst.prod M.snd)) := by
      rw [← klDiv_map_measEquiv e P _,hRef]
      change klDiv M (ν.prod R) = _
      rw [klDiv_replace_left_ref M ν R]
      have h := klDiv_replace_left_ref (M.map Prod.swap) R M.fst
      have h' : klDiv M (M.fst.prod R) = klDiv M.snd R + klDiv M (M.fst.prod M.snd) := by
        simpa only [Measure.fst_map_swap,← Measure.prod_swap (μ := M.fst) (ν := R),
          ← Measure.prod_swap (μ := M.fst) (ν := M.snd),klDiv_map_swap] using h
      rw [h']
    rw [Fin.sum_univ_succ,← hF] at hfin hle
    rw [hEq] at hle
    simp_rw [← hS] at hfin hle
    have hTfin : (∑ i : Fin n, klDiv (M.snd.map (Function.eval i)) ν) < ∞ :=
      lt_of_le_of_lt le_add_self hfin
    have hFfin : klDiv M.fst ν ≠ ∞ := (lt_of_le_of_lt le_self_add hfin).ne
    have hRem := (ENNReal.add_le_add_iff_left hFfin).1 hle
    have hTail : klDiv M.snd R ≤ ∑ i : Fin n, klDiv (M.snd.map (Function.eval i)) ν :=
      le_self_add.trans hRem
    have hi := finite_marginal_entropy_le ν n M.snd
    change _ ≤ klDiv M.snd R at hi
    have h0 : klDiv M (M.fst.prod M.snd) = 0 := by
      have hbound : (∑ i : Fin n, klDiv (M.snd.map (Function.eval i)) ν) + klDiv M (M.fst.prod M.snd) ≤
          (∑ i : Fin n, klDiv (M.snd.map (Function.eval i)) ν) + 0 := by
        rw [add_zero]
        exact (add_le_add hi le_rfl).trans hRem
      exact le_antisymm ((ENNReal.add_le_add_iff_left hTfin.ne).1 hbound) bot_le
    have hMprod := klDiv_eq_zero_iff.1 h0
    have hRes := pi_of_klDiv_le_sum ν n M.snd hTfin hTail
    let S := Measure.pi (fun i : Fin (n+1) => P.map (Function.eval i))
    have hSmap : S.map e = M.fst.prod M.snd := by
      rw [show S.map e = (P.map (Function.eval 0)).prod (Measure.pi
        (fun i : Fin n => P.map (Function.eval i.succ))) from
        (measurePreserving_piFinSuccAbove (fun i : Fin (n+1) => P.map (Function.eval i)) 0).map_eq,← hF]
      refine congrArg (fun m => M.fst.prod m) ?_
      exact (by rw [hRes]; simp_rw [hS])
    have hh : P.map e = S.map e := hMprod.trans hSmap.symm
    have he : e.symm ∘ e = id := funext e.symm_apply_apply
    have hm := congrArg (fun μ : Measure (α × (Fin n → α)) => μ.map e.symm) hh
    rwa [Measure.map_map e.symm.measurable e.measurable, Measure.map_map e.symm.measurable e.measurable,
      he, Measure.map_id, Measure.map_id] at hm

/-- Compactness and the exact equality case convert one-point weak convergence
plus the sharp entropy upper bound into convergence of the true fixed block. -/
theorem fixed_block_weak_of_sharp_entropy [TopologicalSpace α] [PolishSpace α] [BorelSpace α]
    (k : ℕ) (P : ℕ → ProbabilityMeasure (Fin k → α))
    (μ ν : ProbabilityMeasure α)
    (hmu : klDiv (μ : Measure α) (ν : Measure α) ≠ ∞)
    (hTight : IsTightMeasureSet (Set.range (fun n => (P n : Measure (Fin k → α)))))
    (h1 : ∀ i : Fin k, Tendsto (fun n => (P n).map (Function.eval i)) atTop (𝓝 μ))
    (hBound : ∀ ε : ℝ≥0∞, 0 < ε → ∀ᶠ n in atTop,
      klDiv (P n : Measure (Fin k → α)) (Measure.pi (fun _ : Fin k => (ν : Measure α))) ≤
        ((k : ℝ≥0∞) * klDiv (μ : Measure α) (ν : Measure α)) + ε) :
    Tendsto P atTop (𝓝 (⟨Measure.pi (fun _ : Fin k => (μ : Measure α)),inferInstance⟩ :
      ProbabilityMeasure (Fin k → α))) := by
  let := TopologicalSpace.upgradeIsCompletelyMetrizable (Fin k → α)
  have hc : IsCompact (closure (Set.range P)) :=
    isCompact_closure_of_isTightMeasureSet (by
      rw [show {((μ : ProbabilityMeasure (Fin k → α)) : Measure (Fin k → α)) | μ ∈ Set.range P} =
        Set.range (fun n => (P n : Measure (Fin k → α))) from by ext; simp [Set.mem_range]]
      exact hTight)
  apply tendsto_of_subseq_tendsto
  intro ns hns
  obtain ⟨L,_,ms,hms,hL⟩ := hc.tendsto_subseq (fun n => subset_closure (Set.mem_range_self (ns n)))
  have hseq : Tendsto (fun n => ns (ms n)) atTop atTop := hns.comp hms.tendsto_atTop
  have hLm (i : Fin k) : (L : Measure (Fin k → α)).map (Function.eval i) = μ := by
    have h1' := (h1 i).comp hseq
    have hL' := (ProbabilityMeasure.continuous_map (continuous_apply i)).continuousAt.tendsto.comp hL
    exact congrArg (fun p : ProbabilityMeasure α => (p : Measure α)) (tendsto_nhds_unique hL' h1')
  let Q : Measure (Fin k → α) := Measure.pi (fun _ : Fin k => (ν : Measure α))
  have hlow := klDiv_le_liminf (L : Measure (Fin k → α)) Q
    (fun n => (P (ns (ms n)) : Measure (Fin k → α))) (fun _ => Q)
    (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1 hL)
    (fun _ => tendsto_const_nhds)
  have hkfin : (k : ℝ≥0∞)*klDiv (μ : Measure α) (ν : Measure α) < ∞ := ENNReal.mul_lt_top (by simp) hmu.lt_top
  have hHigh : klDiv (L : Measure (Fin k → α)) Q ≤ (k:ℝ≥0∞)*klDiv (μ : Measure α) (ν : Measure α) := by
    refine ENNReal.le_of_forall_pos_le_add (fun ε hε _ => ?_)
    have hε' : 0 < (ε : ℝ≥0∞) := by exact_mod_cast hε
    have he := hBound (ε : ℝ≥0∞) hε'
    exact hlow.trans (liminf_le_of_frequently_le (hseq.eventually he).frequently)
  have hsum : (∑ i : Fin k, klDiv ((L : Measure (Fin k → α)).map (Function.eval i))
      (ν : Measure α)) = (k:ℝ≥0∞)*klDiv (μ : Measure α) (ν : Measure α) := by
    simp only [hLm,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  have hLprod := pi_of_klDiv_le_sum (ν : Measure α) k (L : Measure (Fin k → α))
    (by rw [hsum]; exact hkfin) (hsum.symm ▸ hHigh)
  have hEq : (L : Measure (Fin k → α)) = Measure.pi (fun _ : Fin k => (μ : Measure α)) := by
    rw [hLprod]; simp_rw [hLm]
  let L' : ProbabilityMeasure (Fin k → α) :=
    ⟨Measure.pi (fun _ : Fin k => (μ : Measure α)),inferInstance⟩
  have hEq' : L = L' := ProbabilityMeasure.toMeasure_injective hEq
  rw [hEq'] at hL
  exact ⟨ms,hL⟩

end KineticRiesz.Impl.LaneH.SlowUltra
