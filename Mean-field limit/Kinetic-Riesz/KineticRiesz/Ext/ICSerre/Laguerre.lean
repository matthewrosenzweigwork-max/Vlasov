module
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! A direct finite approximation to the bounded-slope potential in Serre's
proof (arXiv:1803.02641, §2.2, Theorem 2.2). Equal centers are allowed.
Increasing one height by ε controls the mass of its ε-contact set. -/
set_option autoImplicit false
@[expose] public section
noncomputable section
open MeasureTheory Set Metric
open scoped ENNReal NNReal ContDiff
namespace KineticRiesz.Pro.ICSerre
variable {n : ℕ} {ι : Type} [Fintype ι] [Nonempty ι]
local notation "X" => EuclideanSpace ℝ (Fin n)

def height (x : ι → X) (a : ι → ℝ) (p : X) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun i => a i + inner ℝ p (x i)

theorem height_le (x : ι → X) (a : ι → ℝ) (p : X) {r : ℝ}
    (h : ∀ i, a i + inner ℝ p (x i) ≤ r) : height x a p ≤ r :=
  Finset.sup'_le _ _ (fun i _ => h i)

theorem le_height (x : ι → X) (a : ι → ℝ) (p : X) (i : ι) :
    a i + inner ℝ p (x i) ≤ height x a p :=
  Finset.le_sup' (f := fun j => a j + inner ℝ p (x j)) (Finset.mem_univ i)

theorem continuous_height (x : ι → X) :
    Continuous (Function.uncurry (height x)) := by
  show Continuous (fun z : (ι → ℝ) × X =>
    Finset.univ.sup' Finset.univ_nonempty (fun i => z.1 i + inner ℝ z.2 (x i)))
  exact Continuous.finset_sup'_apply Finset.univ_nonempty fun i _ =>
    ((continuous_apply i).comp continuous_fst).add (continuous_snd.inner continuous_const)

def gain (x : ι → X) (w a : ι → ℝ) : ℝ :=
  (∑ i, w i * a i) - ∫ p in closedBall (0:X) 1, height x a p

theorem continuous_gain (x : ι → X) (w : ι → ℝ) : Continuous (gain x w) := by
  unfold gain
  exact (continuous_finset_sum _ fun i _ => continuous_const.mul (continuous_apply i)).sub
    (continuous_parametric_integral_of_continuous (μ := volume) (f := height x)
      (continuous_height x) (isCompact_closedBall _ _))

theorem height_integrable (x : ι → X) (a : ι → ℝ) :
    IntegrableOn (height x a) (closedBall (0:X) 1) := by
  have h : Continuous (height x a) :=
    (continuous_height x).comp (continuous_const.prodMk continuous_id)
  exact h.continuousOn.integrableOn_compact (isCompact_closedBall _ _)

theorem gain_max (x : ι → X) (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i)
    (hsum : ∑ i, w i = volume.real (closedBall (0:X) 1)) :
    ∃ a, ∀ b, gain x w b ≤ gain x w a := by
  let R := Finset.univ.sup' Finset.univ_nonempty fun i => ‖x i‖
  have hr (i : ι) : ‖x i‖ ≤ R :=
    Finset.le_sup' (f := fun j => ‖x j‖) (Finset.mem_univ i)
  have h0 : 0 ≤ R := (norm_nonneg _).trans (hr (Classical.arbitrary ι))
  let lo : ι → ℝ := fun _ => -(2*R)
  have hne : (Icc lo (0:ι → ℝ)).Nonempty := ⟨0,fun i => by
    change -(2*R) ≤ 0; linarith,le_rfl⟩
  obtain ⟨a,_,ha⟩ := isCompact_Icc.exists_isMaxOn hne (continuous_gain x w).continuousOn
  refine ⟨a, fun b => ?_⟩
  obtain ⟨k,_,hk⟩ := Finset.exists_max_image Finset.univ b Finset.univ_nonempty
  let z : ι → ℝ := fun i => max (lo i) (b i - b k)
  have hz : z ∈ Icc lo (0:ι → ℝ) := by
    refine ⟨fun i => le_max_left _ _,fun i => max_le ?_ (sub_nonpos.mpr (hk i (Finset.mem_univ i)))⟩
    change -(2 * R) ≤ 0
    linarith
  refine le_trans ?_ (ha hz)
  have hb : ∑ i, w i * b i - (∑ i, w i) * b k ≤ ∑ i, w i * z i := by
    rw [Finset.sum_mul,← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [← mul_sub]
    exact mul_le_mul_of_nonneg_left (le_max_right _ _) (hw i)
  let S := closedBall (0:X) 1
  have hc : IntegrableOn (fun _ : X => b k) S := by
    exact continuous_const.continuousOn.integrableOn_compact (isCompact_closedBall _ _)
  have hd : (∫ p in S, height x z p) ≤ ∫ p in S, height x b p - b k := by
    refine setIntegral_mono_on (height_integrable _ _) ((height_integrable _ _).sub hc)
      measurableSet_closedBall fun p hp => height_le x z p fun i => ?_
    have hp1 : ‖p‖ ≤ 1 := by simpa [S] using hp
    have he (j : ι) : |inner ℝ p (x j)| ≤ R :=
      (abs_real_inner_le_norm p (x j)).trans
        ((mul_le_of_le_one_left (norm_nonneg _) hp1).trans (hr j))
    dsimp only [z,lo]
    rw [max_add]
    exact max_le (by linarith [(abs_le.mp (he i)).2, (abs_le.mp (he k)).1, le_height x b p k])
      (by linarith [le_height x b p i])
  rw [integral_sub (height_integrable x b) hc, setIntegral_const, smul_eq_mul] at hd
  rw [hsum] at hb
  unfold gain
  unfold S at hd
  linarith

theorem laguerre (x : ι → X) (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i)
    (hsum : ∑ i, w i = volume.real (closedBall (0:X) 1)) {ε : ℝ} (hε : 0 < ε) :
    ∃ a : ι → ℝ, ∀ i, ∃ S : Set X, IsCompact S ∧ w i ≤ volume.real S ∧
      ∀ p ∈ S, ‖p‖ ≤ 1 ∧ height x a p ≤ a i + inner ℝ p (x i) + ε := by
  classical
  obtain ⟨a,ha⟩ := gain_max x w hw hsum
  refine ⟨a,fun i => ?_⟩
  let D := closedBall (0:X) 1
  let S := D ∩ {p | height x a p ≤ a i + inner ℝ p (x i) + ε}
  have hcont : Continuous (height x a) :=
    (continuous_height x).comp (continuous_const.prodMk continuous_id)
  have hS : IsCompact S := (isCompact_closedBall _ _).inter_right
    (isClosed_le hcont ((continuous_const.add (continuous_id.inner continuous_const)).add continuous_const))
  refine ⟨S,hS,?_,fun p hp => ⟨by simpa [D] using hp.1,hp.2⟩⟩
  let b := fun j => a j + if j = i then ε else 0
  have hpt (p : X) (hp : p ∈ D) :
      height x b p - height x a p ≤ S.indicator (fun _ : X => ε) p := by
    by_cases h : p ∈ S
    · rw [indicator_of_mem h,sub_le_iff_le_add]
      refine height_le x b p fun j => ?_
      have hδ : (if j = i then ε else 0) ≤ ε := by split <;> linarith
      unfold b
      linarith [le_height x a p j]
    rw [indicator_of_notMem h,sub_nonpos]
    refine height_le x b p fun j => ?_
    by_cases he : j = i
    · subst j
      have hn : ¬ height x a p ≤ a i + inner ℝ p (x i) + ε := fun t => h ⟨hp,t⟩
      simp only [b,if_true]
      linarith
    simpa [b,he] using le_height x a p j
  have hc : IntegrableOn (fun _ : X => ε) D :=
    continuous_const.continuousOn.integrableOn_compact (isCompact_closedBall _ _)
  have hd := setIntegral_mono_on ((height_integrable x b).sub (height_integrable x a))
    (hc.indicator hS.measurableSet) measurableSet_closedBall hpt
  have hsub : S ⊆ D := inter_subset_left
  simp only [Pi.sub_apply] at hd
  unfold D at hsub
  rw [integral_sub (height_integrable x b) (height_integrable x a),
    setIntegral_indicator hS.measurableSet, inter_eq_self_of_subset_right hsub,
    setIntegral_const, smul_eq_mul] at hd
  have hh := ha b
  unfold gain at hh
  have hwz : ∑ j, w j * b j = ∑ j, w j * a j + w i * ε := by
    simp [b,mul_add,Finset.sum_add_distrib]
  rw [hwz] at hh
  apply le_of_mul_le_mul_right _ hε
  linarith

#print axioms laguerre
end KineticRiesz.Pro.ICSerre
