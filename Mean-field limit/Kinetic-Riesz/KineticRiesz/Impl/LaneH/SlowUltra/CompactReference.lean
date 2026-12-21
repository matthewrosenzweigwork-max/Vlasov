module
public import KineticRiesz.Impl.LaneH.SlowUltra.ReferenceCap
public import KineticRiesz.Impl.LaneH.SlowUltra.StageDomination
public import KineticRiesz.Impl.LaneH.SlowUltra.NormalizePositive

set_option autoImplicit false
@[expose] public section
noncomputable section
namespace KineticRiesz.Impl.LaneH.SlowUltra
open MeasureTheory Set Filter Topology InformationTheory KineticRiesz KineticRiesz.LaneG
open KineticRiesz.Impl.LaneE.Criterion KineticRiesz.Impl.LaneG.Failure
open scoped ENNReal ContDiff
variable {d N : ℕ}

structure CutReference (f : Phase d → ℝ) (K : Set (Phase d)) where
  q : Phase d → ℝ
  χ : Phase d → ℝ
  a : ℝ
  ha : 0 < a
  ha1 : a ≤ 1
  hq : IsCcProbDensity q
  hχc : ContDiff ℝ ∞ χ
  hχ01 : ∀ x, 0 ≤ χ x ∧ χ x ≤ 1
  hχK : ∀ x ∈ K, χ x = 1
  hqE : ∀ x, q x = f x * χ x / a

theorem cutReference_exists (_hd : 2 ≤ d) {f : Phase d → ℝ} (hf : IsProbDensity f)
    (hfp : ∀ z, 0 < f z) (hfc : ContDiff ℝ ∞ f)
    {K : Set (Phase d)} (hK : IsCompact K) :
    Nonempty (CutReference f K) := by
  obtain ⟨R,hR⟩ := hK.isBounded.subset_closedBall (0 : Phase d)
  let r := max R 0 + 1
  have hr : 0 < r := by dsimp [r]; positivity
  let B : ContDiffBump (0 : Phase d) := ⟨r,r+1,hr,lt_add_one _⟩
  let χ : Phase d → ℝ := B
  have hχ (z : Phase d) : 0 ≤ χ z ∧ χ z ≤ 1 := ⟨ContDiffBump.nonneg' _ _,ContDiffBump.le_one _⟩
  have hχK (z : Phase d) (hz : z ∈ K) : χ z = 1 := by
    apply ContDiffBump.one_of_mem_closedBall
    have hx := hR hz
    exact Metric.closedBall_subset_closedBall ((le_max_left _ _).trans (le_add_of_nonneg_right one_pos.le)) hx
  let u := fun z => f z*χ z
  have hm : ContDiff ℝ ∞ u := hfc.mul B.contDiff
  have hi : Integrable u :=
    hf.2.1.mono' hm.continuous.aestronglyMeasurable (ae_of_all _ fun z => by
      rw [Real.norm_of_nonneg (mul_nonneg (hf.1 z) (hχ z).1)]
      exact mul_le_of_le_one_right (hf.1 z) (hχ z).2)
  let a := ∫ z,u z
  have ha1 : a ≤ 1 := by
    rw [← hf.2.2]
    exact integral_mono hi hf.2.1 (fun z => mul_le_of_le_one_right (hf.1 z) (hχ z).2)
  have ha : 0 < a := by
    have hu₀ : 0 < u 0 := by
      change 0 < f 0 * B 0
      have h0 : (0 : Phase d) ∈ Metric.closedBall 0 B.rIn := by
        apply Metric.mem_closedBall.mpr
        rw [dist_self]
        exact hr.le
      rw [ContDiffBump.one_of_mem_closedBall _ h0,mul_one]
      exact hfp 0
    exact integral_pos_of_integrable_nonneg_nonzero hm.continuous hi
      (fun z => mul_nonneg (hf.1 z) (hχ z).1) (ne_of_gt hu₀)
  let q := fun z => u z/a
  have hqc : ContDiff ℝ ∞ q := hm.div_const _
  have hqK : HasCompactSupport q := by
    have hU : HasCompactSupport u := B.hasCompactSupport.mul_left
    exact hU.mono (fun z hz => by
      change u z ≠ 0
      intro h
      exact hz (by change u z/a = 0; rw [h,zero_div]))
  have hq0 (z : Phase d) : 0 ≤ q z := div_nonneg (mul_nonneg (hf.1 z) (hχ z).1) ha.le
  have hq1 : (∫ z,q z) = 1 := by rw [integral_div,div_self ha.ne']
  exact ⟨⟨q,χ,a,ha,ha1,⟨hqc,hqK,hq0,hq1⟩,B.contDiff,hχ,hχK,fun _ => rfl⟩⟩

theorem CutReference.prodLaw_shape {f : Phase d → ℝ} {K : Set (Phase d)} (A : CutReference f K)
    (hf : IsProbDensity f) (hfM : Measurable f) :
    prodLaw A.q N = (prodLaw f N).withDensity
      (fun Z => ENNReal.ofReal (prodDensity A.χ Z / A.a^N)) := by
  have hQ := isProbDensity_of_isCcProbDensity A.hq
  have hm : Measurable (fun Z : Config d N => prodDensity A.χ Z/A.a^N) :=
    (Finset.measurable_prod _ (fun i _ => A.hχc.continuous.measurable.comp (measurable_pi_apply i))).div_const _
  have hfm : Measurable (prodDensity f : Config d N → ℝ) :=
    Finset.measurable_prod _ (fun i _ => hfM.comp (measurable_pi_apply i))
  rw [prodLaw_eq_withDensity hf,← withDensity_mul _ hfm.ennreal_ofReal hm.ennreal_ofReal,prodLaw_eq_withDensity hQ]
  congr 1
  funext Z
  change ENNReal.ofReal (prodDensity A.q Z) =
    ENNReal.ofReal (prodDensity f Z) * ENNReal.ofReal (prodDensity A.χ Z / A.a^N)
  have hpf : 0 ≤ prodDensity f Z := Finset.prod_nonneg (fun j _ => hf.1 (Z j))
  rw [← ENNReal.ofReal_mul hpf]
  congr 1
  simp_rw [prodDensity,A.hqE,Finset.prod_div_distrib,Finset.prod_mul_distrib,Finset.prod_const,
    Finset.card_univ,Fintype.card_fin,mul_div_assoc]

end KineticRiesz.Impl.LaneH.SlowUltra
