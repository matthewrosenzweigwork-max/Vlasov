module
public import KineticRiesz.LaneG.PerturbFixed
public import KineticRiesz.LaneG.PerturbPairsPos
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Topology.MetricSpace.Contracting
public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Topology.ContinuousMap.Algebra
set_option autoImplicit false
@[expose] public section
noncomputable section
open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal
namespace KineticRiesz.Pro.Round.Traj
open KineticRiesz.LaneG KineticRiesz.Impl.LaneG.Perturb
variable {K ℓ t τ R : ℝ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

def wgt (K ℓ u : ℝ) := Real.exp (barrierPhi K ℓ u) *
    (1 + K * u ^ 2 * ℓ ^ 2 / (ℓ ^ 2 + u ^ 2) ^ 2)

theorem wgt_one (hK : 0 ≤ K) (u : ℝ) : 1 ≤ wgt K ℓ u :=
  one_le_mul_of_one_le_of_one_le (Real.one_le_exp (barrierPhi_nonneg hK u))
    (le_add_of_nonneg_right (by positivity))

theorem wgt_cont (hl : 0 < ℓ) : Continuous (wgt K ℓ) := by
  unfold wgt barrierPhi
  fun_prop (disch := intro x; positivity)

theorem wgt_prim (K ℓ τ : ℝ) (hl : 0 < ℓ) (u : ℝ) :
    HasDerivAt (fun t => (t - τ) * Real.exp (barrierPhi K ℓ (t-τ))) (wgt K ℓ (u-τ)) u := by
  have h := (hasDerivAt_id' u).sub_const τ
  have h' := ((hasDerivAt_barrierPhi (K := K) hl (u-τ)).comp u h).exp
  exact (h.mul h').congr_deriv (by simp only [wgt, Function.comp_apply]; ring)

def prim (τ : ℝ) (f : ℝ → E) (t : ℝ) := ∫ x in τ..t, f x

theorem der_prim (τ : ℝ) {f : ℝ → E} (hf : Continuous f) (t : ℝ) :
    HasDerivAt (prim τ f) (f t) t :=
  intervalIntegral.integral_hasDerivAt_right (hf.intervalIntegrable τ t)
    hf.aestronglyMeasurable.stronglyMeasurableAtFilter hf.continuousAt

theorem prim_cont (τ : ℝ) {f : ℝ → E} (hf : Continuous f) : Continuous (prim τ f) :=
  continuous_iff_continuousAt.mpr fun t => (der_prim τ hf t).continuousAt

@[simp] theorem prim_zero (τ : ℝ) (f : ℝ → E) : prim τ f τ = 0 :=
  intervalIntegral.integral_same

theorem prim_sub {f g : ℝ → E} (hf : Continuous f) (hg : Continuous g) (τ : ℝ) :
    prim τ f - prim τ g = prim τ (f - g) := by
  ext t
  exact (intervalIntegral.integral_sub (hf.intervalIntegrable τ t) (hg.intervalIntegrable τ t)).symm

theorem prim_bound {f : ℝ → E} (hK : 0 ≤ K) (hl : 0 < ℓ) (hR : 0 ≤ R)
    (hb : ∀ u, ‖f u‖ ≤ R * wgt K ℓ (u-τ)) (t : ℝ) :
    ‖prim τ f t‖ ≤ R * (|t-τ| * Real.exp (barrierPhi K ℓ (t-τ))) := by
  let g : ℝ → ℝ := fun u => R * wgt K ℓ (u-τ)
  have hg : Continuous g := continuous_const.mul ((wgt_cont hl).comp (continuous_id'.sub continuous_const))
  have ht : (∫ u in τ..t, g u) = R * ((t-τ) * Real.exp (barrierPhi K ℓ (t-τ))) := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ =>
      (wgt_prim K ℓ τ hl x).const_mul R) (hg.intervalIntegrable _ _)]
    simp
  unfold prim
  rcases le_total τ t with h|h
  · rw [abs_of_nonneg (sub_nonneg.mpr h), ← ht]
    exact intervalIntegral.norm_integral_le_of_norm_le h (ae_of_all _ fun x _ => hb x)
      (hg.intervalIntegrable _ _)
  · rw [intervalIntegral.integral_symm, norm_neg]
    refine (intervalIntegral.norm_integral_le_of_norm_le h (ae_of_all _ fun x _ => hb x)
      (hg.intervalIntegrable _ _)).trans ?_
    rw [intervalIntegral.integral_symm, ht, abs_of_nonpos (sub_nonpos.mpr h)]
    exact le_of_eq (by ring)

theorem phi_mono (hK : 0 ≤ K) (hl : 0 < ℓ) {u v : ℝ} (h : |u| ≤ |v|) :
    barrierPhi K ℓ u ≤ barrierPhi K ℓ v := by
  unfold barrierPhi
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have hsq : u ^ 2 ≤ v ^ 2 := by rw [← sq_abs u, ← sq_abs v]; gcongr
  nlinarith [mul_le_mul_of_nonneg_left hsq (sq_nonneg ℓ)]

theorem prim_bound2 {f : ℝ → E} (hK : 0 ≤ K) (hl : 0 < ℓ) (hR : 0 ≤ R)
    (hb : ∀ u, ‖f u‖ ≤ R * wgt K ℓ (u-τ)) (t : ℝ) :
    ‖prim τ (prim τ f) t‖ ≤ R * ((t-τ)^2 * Real.exp (barrierPhi K ℓ (t-τ))) := by
  let C := R * (|t-τ| * Real.exp (barrierPhi K ℓ (t-τ)))
  have hi : ∀ u ∈ uIoc τ t, ‖prim τ f u‖ ≤ C := by
    intro u hu
    have h : |u-τ| ≤ |t-τ| := by
      rw [← Real.dist_eq, ← Real.dist_eq]
      rw [dist_comm u τ, dist_comm t τ]
      exact Real.dist_left_le_of_mem_uIcc (uIoc_subset_uIcc hu)
    refine (prim_bound hK hl hR hb u).trans ?_
    dsimp [C]
    gcongr
    exact phi_mono hK hl h
  have h := intervalIntegral.norm_integral_le_of_norm_le_const hi
  exact h.trans_eq (by dsimp [C]; rw [← sq_abs (t-τ)]; ring)

