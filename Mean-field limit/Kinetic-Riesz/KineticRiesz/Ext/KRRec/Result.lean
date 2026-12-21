module
public import KineticRiesz.Ext.KRRec.Feasible
set_option autoImplicit false
public section
noncomputable section
open MeasureTheory Filter Set Metric Topology
open scoped ENNReal NNReal
namespace KineticRiesz.Pro.Round.Recovery
variable {d N : ℕ}

open KineticRiesz.Impl.LaneG.Perturb KineticRiesz.LaneG
variable {s h ℓ c S δ lam : ℝ} {n : ℕ}

open KineticRiesz.Impl.LaneG.Failure KineticRiesz.Impl.LaneG.FailEnt
open KineticRiesz.Impl.LaneC.FailIII KineticRiesz.Impl.LaneG.Round
open InformationTheory ProbabilityTheory Real

variable {a b η R r : ℝ} {D : FailData d}

theorem fullKL (H : Powers d s a b c η) (hlam : 0 < lam) (hr : 0 < r) (hR : 0 < R)
    (hD : IsFailData d s D) (j : ℕ) {β : ℝ} (hβ : 0 < β) :
    ∀ᶠ n : ℕ in atTop, ∀ (A : Set (Fin n → Param d)) (X : (Fin n → Param d) → Config d (2*n)),
    MeasurableSet A → ENNReal.ofReal (Real.exp (-((2*n:ℕ):ℝ))) ≤ iid D j n A →
    Measurable X → (∀ᵐ w ∂iid D j n, w ∈ A →
      Feasible s lam (stepH a (2*n)) (sepB c (2*n)) R r (stepH (1/s) (2*n)) X w) →
    (∀ᵐ Z ∂roundLawGen s lam a (params D j) (fun w => w ∈ A) X, ∀ i, β ≤ failF D s (Z i)) →
    IsProbabilityMeasure (mixed D s lam (stepH a (2*n)) j A X) ∧
    (∃ g : Config d (2*n) → ℝ, Measurable g ∧ (∃ C : ℝ, ∀ Z, g Z ∈ Icc 0 C) ∧
      roundLawGen s lam a (params D j) (fun w => w ∈ A) X =
        (prodLaw (failF D s) (2*n)).withDensity fun Z => ENNReal.ofReal (g Z)) ∧
    klDiv (roundLawGen s lam a (params D j) (fun w => w ∈ A) X) (prodLaw (failF D s) (2*n)) ≤
      ENNReal.ofReal (growth d s lam r * ((2*n:ℕ):ℝ) * log (2*n:ℕ)) ∧
    klDiv (mixed D s lam (stepH a (2*n)) j A X) (prodLaw (failF D s) (2*n)) ≤
      ENNReal.ofReal (growth d s lam r * ((2*n:ℕ):ℝ) * log (2*n:ℕ)) := by
  obtain ⟨C,hC,hZ⟩ := prescr_array D H.hd H.hs H.hsd hlam hD j
  have t : Tendsto (fun n : ℕ => log (2*n:ℕ)) atTop atTop :=
    Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp double_inf)
  filter_upwards [eventual_system H hlam hr hR, eventually_gt_atTop 0,
    t.eventually_gt_atTop 1,t.eventually_ge_atTop (log 10),
    t.eventually_ge_atTop (log C),t.eventually_ge_atTop (-log β)]
    with n hsys hn h1 h10 hC' hβ' A X hA hA' hm hx hpos
  obtain ⟨hB,sys⟩ := hsys
  have hN : 1 ≤ 2*n := by omega
  have hf := isProbDensity_of_isCcProbDensity (isCcProbDensity_failF H.hd hD)
  have hc := central H.hd H.hs H.hsd hlam hD sys
    (Z:=prescribed s lam) (B:=(C * (((2*n:ℕ) : ℝ) ^ (1 / s)) ^ d) ^ n)
    (by positivity) (hZ n hn) hA hA' hm (hx.mono fun w hw hw' =>
      feasible_good H sys.hh (by unfold sepB; positivity) hB (hw hw'))
  have := params_prob H.hd hD j
  have : IsProbabilityMeasure (iid D j n) := by unfold iid; infer_instance
  have := cond_isProbabilityMeasure ((ENNReal.ofReal_pos.mpr (Real.exp_pos _)).trans_le hA').ne'
  have : IsProbabilityMeasure (((iid D j n)[|A]).map X) :=
    (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).mpr inferInstance
  obtain ⟨hp,he⟩ := endpoints_le H.hs H.hsd hlam sys.hh.le hc
  have hcost := cost_pos (d := d) (N := 2*n) sys.hℓ (steps s lam r (2*n))
  rw [roundLawGen_eq] at hpos ⊢
  obtain ⟨hshape,hk,hk'⟩ := shape_KL_of_vol hf (by positivity) hβ he hpos
  have hlog := ENNReal.ofReal_le_ofReal (log_bound (d:=d) H.hs hlam hr sys.hℓ rfl hN h1 h10
    (show n ≤ 2*n by omega) hC hβ hC' hβ')
  exact ⟨hp,hshape,hk.trans hlog,hk'.trans hlog⟩

#print axioms fullKL
#print axioms growth_nonneg

end KineticRiesz.Pro.Round.Recovery
