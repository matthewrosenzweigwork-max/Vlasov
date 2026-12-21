module

public import KineticRiesz.Frozen.Shared.IsAdmissibleWeight
public import Mathlib.Analysis.Normed.Operator.NormedSpace
public import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.InnerProductSpace.Calculus

/-! A concrete admissible weight on the product phase space with its max norm. -/
set_option autoImplicit false
@[expose] public section
noncomputable section
namespace KineticRiesz.Pro.ThMain
open KineticRiesz MeasureTheory Set
open scoped ENNReal NNReal
variable {d : ℕ}

def quadPair (L : Phase d →L[ℝ] Pos d) : Phase d →L[ℝ] Phase d →L[ℝ] ℝ :=
  ((innerSL ℝ).comp L).flip.comp L

def quadSum (d : ℕ) : Phase d →L[ℝ] Phase d →L[ℝ] ℝ :=
  quadPair (ContinuousLinearMap.fst ℝ _ _) + quadPair (ContinuousLinearMap.snd ℝ _ _)

def quadGrad (d : ℕ) : Phase d →L[ℝ] Phase d →L[ℝ] ℝ := quadSum d + (quadSum d).flip

def bracketSq (z : Phase d) := 1 + quadSum d z z

theorem bracketSq_eq (z : Phase d) :
    bracketSq z = 1 + (‖z.1‖ ^ 2 + ‖z.2‖ ^ 2) := by
  simp [bracketSq, quadSum, quadPair]

theorem bracketSq_ge (z : Phase d) : 1 + ‖z‖ ^ 2 ≤ bracketSq z := by
  rw [bracketSq_eq, Prod.norm_def, max_def]
  split <;> linarith [sq_nonneg ‖z.1‖, sq_nonneg ‖z.2‖]

theorem bracketSq_pos (z : Phase d) : 0 < bracketSq z := lt_of_lt_of_le (by positivity) (bracketSq_ge z)

theorem bracketSq_diff (z : Phase d) : HasFDerivAt bracketSq (quadGrad d z) z := by
  simpa only [bracketSq, quadGrad, add_apply, id_eq, ContinuousLinearMap.comp_id]
    using! (((quadSum d).hasFDerivAt (x := z)).clm_apply (hasFDerivAt_id (𝕜 := ℝ) z)).const_add (1 : ℝ)

theorem quadGrad_le (z : Phase d) : ‖quadGrad d z‖ ≤ ‖quadGrad d‖ * bracketSq z := by
  refine ((quadGrad d).le_opNorm z).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
  nlinarith [bracketSq_ge z, sq_nonneg (‖z‖ - 1)]

def wt (p : ℝ) (z : Phase d) := bracketSq z ^ p

theorem wt_pos (p : ℝ) (z : Phase d) : 0 < wt p z := Real.rpow_pos_of_pos (bracketSq_pos z) _

theorem wt_smooth (p : ℝ) {k : WithTop ℕ∞} : ContDiff ℝ k (wt (d := d) p) := by
  have h : ContDiff ℝ k (bracketSq (d := d)) := by unfold bracketSq; fun_prop
  exact h.rpow_const_of_ne (fun z => (bracketSq_pos z).ne')

theorem wt_shift (p : ℝ) (z : Phase d) : wt (p-1) z * bracketSq z = wt p z := by
  unfold wt
  rw [← Real.rpow_add_one (bracketSq_pos z).ne', sub_add_cancel]

theorem wt_diff (p : ℝ) (z : Phase d) :
    HasFDerivAt (wt p) ((p * wt (p-1) z) • quadGrad d z) z :=
  (bracketSq_diff z).rpow_const (Or.inl (bracketSq_pos z).ne')

theorem wt_grad (p : ℝ) (z : Phase d) :
    ‖fderiv ℝ (wt p) z‖ ≤ |p| * ‖quadGrad d‖ * wt p z := by
  rw [(wt_diff p z).fderiv, norm_smul, Real.norm_eq_abs, abs_mul, abs_of_pos (wt_pos _ z)]
  refine (mul_le_mul_of_nonneg_left (quadGrad_le z)
    (mul_nonneg (abs_nonneg p) (wt_pos _ z).le)).trans_eq ?_
  rw [← wt_shift p z]; ring

theorem wt_hess (p : ℝ) (z : Phase d) :
    ‖iteratedFDeriv ℝ 2 (wt p) z‖ ≤
      (|p| * ‖quadGrad d‖ + |p| * (|p-1| * ‖quadGrad d‖) * ‖quadGrad d‖) * wt p z := by
  have he : fderiv ℝ (wt p) = fun y : Phase d => (p * wt (p-1) y) • quadGrad d y :=
    funext fun y => (wt_diff p y).fderiv
  have hc := ((wt_smooth (d := d) (k := 1) (p-1)).differentiable (by simp) z).hasFDerivAt.const_mul p
  have ht : ‖iteratedFDeriv ℝ 2 (wt p) z‖ = ‖fderiv ℝ (fderiv ℝ (wt p)) z‖ := by
    rw [← norm_iteratedFDeriv_one (𝕜 := ℝ) (fderiv ℝ (wt p)), norm_iteratedFDeriv_fderiv]
  rw [ht, he]
  erw [(hc.smul (quadGrad d).hasFDerivAt).fderiv]
  refine le_trans (norm_add_le ((p * wt (p-1) z) • quadGrad d)
    ((p • fderiv ℝ (wt (p-1)) z).smulRight (quadGrad d z))) ?_
  have hx (t : ℝ) : ‖t • quadGrad d‖ ≤ ‖t‖ * ‖quadGrad d‖ := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun y => ?_
    rw [ContinuousLinearMap.smul_apply, norm_smul, mul_assoc]
    exact mul_le_mul_of_nonneg_left ((quadGrad d).le_opNorm _) (norm_nonneg _)
  refine le_trans (add_le_add (hx (p * wt (p-1) z)) le_rfl) ?_
  rw [ContinuousLinearMap.norm_smulRight_apply, norm_smul, Real.norm_eq_abs,
    Real.norm_eq_abs, abs_mul, abs_of_pos (wt_pos _ z)]
  have h1 : wt (p-1) z ≤ wt p z := by
    have h : 1 ≤ bracketSq z := (le_add_of_nonneg_right (sq_nonneg _)).trans (bracketSq_ge z)
    exact (le_mul_of_one_le_right (wt_pos _ _).le h).trans_eq (wt_shift p z)
  rw [add_mul]
  refine add_le_add ?_ ?_
  · rw [mul_right_comm]
    exact mul_le_mul_of_nonneg_left h1 (by positivity)
  · refine le_trans (mul_le_mul (mul_le_mul_of_nonneg_left (wt_grad (p-1) z) (abs_nonneg _))
      (quadGrad_le z) (norm_nonneg _) (by have := wt_pos (p-1) z; positivity)) ?_
    rw [← wt_shift p z]; exact le_of_eq (by ring)

theorem exists_wt (d : ℕ) :
    ∃ w : Phase d → ℝ, IsAdmissibleWeight w ∧ ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) w := by
  let r := (Module.finrank ℝ (Phase d) : ℝ) + 2
  let p := -r/2 - 1
  refine ⟨wt p, ⟨wt_pos p, wt_smooth p, ?_, ?_⟩, wt_smooth p⟩
  · refine ⟨|p| * ‖quadGrad d‖ +
        (|p| * ‖quadGrad d‖ + |p| * (|p-1| * ‖quadGrad d‖) * ‖quadGrad d‖), fun z => ?_⟩
    rw [add_mul]; exact add_le_add (wt_grad _ _) (wt_hess _ _)
  · have hr : (Module.finrank ℝ (Phase d) : ℝ) < r := by unfold r; linarith
    have hr' : 0 < r := (Nat.cast_nonneg _).trans_lt hr
    have hc := (wt_smooth (d := d) (k := 1) p).continuous
    have : (volume : Measure (Phase d)).IsAddHaarMeasure := Measure.prod.instIsAddHaarMeasure volume volume
    refine (integrable_rpow_neg_one_add_norm_sq hr).mono' (by fun_prop) (ae_of_all _ fun z => ?_)
    rw [Real.norm_eq_abs, abs_of_pos (mul_pos (by positivity) (wt_pos p z)), mul_comm]
    have h : 1 + ‖z.2‖^2 ≤ bracketSq z := by rw [bracketSq_eq]; linarith [sq_nonneg ‖z.1‖]
    refine (mul_le_mul_of_nonneg_left h (wt_pos p z).le).trans ?_
    rw [show p = -r/2-1 from rfl, wt_shift]
    exact Real.rpow_le_rpow_of_nonpos (by positivity) (bracketSq_ge z) (by linarith)

#print axioms exists_wt
