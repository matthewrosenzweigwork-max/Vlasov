module

public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Calculus.ContDiff.Bounds
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Topology.MetricSpace.Holder
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import KineticRiesz.Frozen.Shared.IsAdmissibleWeight
public import KineticRiesz.Frozen.LaneC.EasyHyp

/-!
# Step R3 of the eq:easy ⇒ eq:length chain (l.856-878): the length scale `a₀`

Author: lane D (R3 assigned by the coordinator; C keeps R4-R6). Quarantined impl helper, not an anchor.

* R3a (`exists_a0_of_le_one`): for `0 ≤ g ≤ 1`, `g ∈ C²` with bounded Hessian that is `1/2`-Hölder,
  `M = g^{1/5} + ‖D²g‖`, `l = (g/M)^{1/2}` (`= 0` off `{g>0}`), `a₀ = min 1 (inf_y (l y + ‖y - z‖))`:
  `a₀` is 1-Lipschitz, `a₀ ∈ [0,1]`, `0 < a₀ ↔ 0 < g`, `c l ≤ a₀ ≤ l`, and the `g`-level bounds
  `g ≤ C a₀²`, `a₀ ‖Dg‖ ≤ C g`, `a₀² ‖D²g‖ ≤ C g`, `g a₀^{-5/2} ≤ C (1 + g^{-1/4} ‖D²g‖^{5/4})`.
* R3a' (`exists_a0`): the same without `g ≤ 1` (rescaling, l.864 "we may suppose g ≤ 1").
* R3b (`exists_a0_weighted`): with an admissible weight `w` and `f₀ = w g`, the first two pointwise
  clauses of eq:length and `f₀ a₀^{-5/2} ≤ C w (1 + g^{-1/4} ‖D²g‖^{5/4})` on `{f₀ > 0}`.
* `exists_a0_of_easyHyp`: R3b packaged from the frozen `KineticRiesz.EasyHyp` / `IsCb2Half`.

The ambient space is any real normed space (used at `Phase d`, max norm).
-/

set_option autoImplicit false

public section

open Set Metric
open scoped NNReal

namespace KineticRiesz.Impl.LaneC.EasyR3

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- `M = g^{1/5} + ‖∇²g‖` (l.866). -/
@[expose] noncomputable def mFun (g : E → ℝ) (z : E) : ℝ :=
  g z ^ (1 / 5 : ℝ) + ‖iteratedFDeriv ℝ 2 g z‖

/-- `l = (g/M)^{1/2}` on `{g > 0}` and `0` elsewhere (l.867); off `{g > 0}` the formula gives `√0 = 0`. -/
@[expose] noncomputable def lFun (g : E → ℝ) (z : E) : ℝ := Real.sqrt (g z / mFun g z)

/-- `a₀ = min 1 (inf_y (l y + ‖y - z‖))` (l.873; the `min 1` is harmless since `l ≤ 1`). -/
@[expose] noncomputable def a0Fun (g : E → ℝ) (z : E) : ℝ := min 1 (⨅ y, lFun g y + ‖y - z‖)

/-! ### Pointwise algebra of `M` and `l` -/

theorem rpow_fifth_pow {x : ℝ} (hx : 0 ≤ x) : (x ^ (1 / 5 : ℝ)) ^ 5 = x := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hx]; norm_num

section Pointwise

variable {g : E → ℝ} {z : E}


theorem mFun_nonneg (hg : 0 ≤ g z) : 0 ≤ mFun g z :=
  add_nonneg (Real.rpow_nonneg hg _) (norm_nonneg _)

theorem rpow_fifth_le_mFun : g z ^ (1 / 5 : ℝ) ≤ mFun g z :=
  le_add_of_nonneg_right (norm_nonneg _)

theorem norm_hess_le_mFun (hg : 0 ≤ g z) : ‖iteratedFDeriv ℝ 2 g z‖ ≤ mFun g z :=
  le_add_of_nonneg_left (Real.rpow_nonneg hg _)

theorem mFun_pos (hg : 0 < g z) : 0 < mFun g z :=
  lt_of_lt_of_le (Real.rpow_pos_of_pos hg _) rpow_fifth_le_mFun

theorem lFun_nonneg : 0 ≤ lFun g z := Real.sqrt_nonneg _

theorem lFun_sq (hg : 0 ≤ g z) : lFun g z ^ 2 = g z / mFun g z :=
  Real.sq_sqrt (div_nonneg hg (mFun_nonneg hg))

theorem lFun_sq_mul (hg : 0 ≤ g z) : lFun g z ^ 2 * mFun g z = g z := by
  rcases hg.lt_or_eq with h | h
  · rw [lFun_sq hg]; field_simp [(mFun_pos h).ne']
  · rw [lFun_sq hg, ← h]; simp

theorem lFun_pos (hg : 0 < g z) : 0 < lFun g z :=
  Real.sqrt_pos.2 (div_pos hg (mFun_pos hg))

theorem lFun_eq_zero (hg : g z = 0) : lFun g z = 0 := by simp [lFun, hg]

/-- `l² ≤ g^{4/5}`, in the form `l² ≤ u⁴` with `u = g^{1/5}`. -/
theorem lFun_sq_le (hg : 0 ≤ g z) : lFun g z ^ 2 ≤ (g z ^ (1 / 5 : ℝ)) ^ 4 := by
  rcases hg.lt_or_eq with h | h
  · set u := g z ^ (1 / 5 : ℝ)
    have hu : 0 < u := Real.rpow_pos_of_pos h _
    rw [lFun_sq hg, div_le_iff₀ (mFun_pos h)]
    have h5 : u ^ 5 = g z := rpow_fifth_pow hg
    have hM : u ≤ mFun g z := rpow_fifth_le_mFun
    nlinarith [pow_pos hu 4]
  · rw [lFun_eq_zero h.symm, sq, zero_mul]; positivity

theorem lFun_le_one (hg : 0 ≤ g z) (hg1 : g z ≤ 1) : lFun g z ≤ 1 := by
  have hu : g z ^ (1 / 5 : ℝ) ≤ 1 := Real.rpow_le_one hg hg1 (by norm_num)
  have hu0 : 0 ≤ g z ^ (1 / 5 : ℝ) := Real.rpow_nonneg hg _
  have h := lFun_sq_le hg
  have h4 : (g z ^ (1 / 5 : ℝ)) ^ 4 ≤ 1 := pow_le_one₀ hu0 hu
  nlinarith [lFun_nonneg (g := g) (z := z)]

theorem lFun_le_mFun_sq (hg : 0 ≤ g z) : lFun g z ≤ mFun g z ^ 2 := by
  have h := lFun_sq_le hg
  have hu0 : 0 ≤ g z ^ (1 / 5 : ℝ) := Real.rpow_nonneg hg _
  have hM : g z ^ (1 / 5 : ℝ) ≤ mFun g z := rpow_fifth_le_mFun
  have h4 : (g z ^ (1 / 5 : ℝ)) ^ 4 ≤ (mFun g z ^ 2) ^ 2 := by
    rw [← pow_mul]; exact pow_le_pow_left₀ hu0 hM 4
  have hl := lFun_nonneg (g := g) (z := z)
  by_contra hc
  replace hc := not_le.mp hc
  nlinarith [mul_self_lt_mul_self (by positivity) hc]

theorem sqrt_lFun_le_mFun (hg : 0 ≤ g z) : Real.sqrt (lFun g z) ≤ mFun g z := by
  calc Real.sqrt (lFun g z) ≤ Real.sqrt (mFun g z ^ 2) := Real.sqrt_le_sqrt (lFun_le_mFun_sq hg)
    _ = mFun g z := Real.sqrt_sq (mFun_nonneg hg)

end Pointwise

/-! ### Second-order Taylor bound and the gradient bound -/

theorem norm_fderiv_fderiv_eq {f : E → ℝ} (x : E) :
    ‖fderiv ℝ (fderiv ℝ f) x‖ = ‖iteratedFDeriv ℝ 2 f x‖ := by
  rw [← norm_iteratedFDeriv_one (𝕜 := ℝ) (fderiv ℝ f), norm_iteratedFDeriv_fderiv]

/-- Second-order Taylor bound on a ball where the Hessian is bounded by `K`. -/
theorem taylor_two_le {f : E → ℝ} (hf : ContDiff ℝ 2 f) {z : E} {r K : ℝ}
    (hK : ∀ y ∈ closedBall z r, ‖iteratedFDeriv ℝ 2 f y‖ ≤ K) {y : E} (hy : y ∈ closedBall z r) :
    |f y - f z - fderiv ℝ f z (y - z)| ≤ K * ‖y - z‖ ^ 2 := by
  set ρ := ‖y - z‖
  have hsub : closedBall z ρ ⊆ closedBall z r := closedBall_subset_closedBall (by
    simpa [ρ, dist_eq_norm] using hy)
  have hyρ : y ∈ closedBall z ρ := by simp [ρ, dist_eq_norm]
  have hzρ : z ∈ closedBall z ρ := mem_closedBall_self (norm_nonneg _)
  have hdf : Differentiable ℝ (fderiv ℝ f) :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)
  have hK0 : 0 ≤ K := (norm_nonneg _).trans (hK z (mem_closedBall_self
    ((norm_nonneg _).trans (by simpa [ρ, dist_eq_norm] using hy))))
  -- the gradient moves by at most `K ρ` on the ball
  have hgrad : ∀ x ∈ closedBall z ρ, ‖fderiv ℝ f x - fderiv ℝ f z‖ ≤ K * ρ := by
    intro x hx
    have := (convex_closedBall z ρ).norm_image_sub_le_of_norm_fderiv_le
      (fun x _ => hdf x) (fun x hx => by rw [norm_fderiv_fderiv_eq]; exact hK x (hsub hx)) hzρ hx
    refine this.trans (mul_le_mul_of_nonneg_left ?_ hK0)
    simpa [dist_eq_norm] using hx
  -- apply the mean value theorem to `ψ = f - Df(z)`
  set L := fderiv ℝ f z
  have hψ : ∀ x ∈ closedBall z ρ, HasFDerivWithinAt (fun x => f x - L x) (fderiv ℝ f x - L)
      (closedBall z ρ) x := fun x _ =>
    (((hf.differentiable (by norm_num)) x).hasFDerivAt.sub L.hasFDerivAt).hasFDerivWithinAt
  have := (convex_closedBall z ρ).norm_image_sub_le_of_norm_hasFDerivWithin_le hψ hgrad hzρ hyρ
  rw [Real.norm_eq_abs] at this
  have e : f y - L y - (f z - L z) = f y - f z - L (y - z) := by rw [map_sub]; ring
  rw [e] at this
  calc _ ≤ K * ρ * ‖y - z‖ := this
    _ = K * ‖y - z‖ ^ 2 := by simp only [ρ]; ring

section Holder

variable {g : E → ℝ} {Hc : ℝ≥0}

/-- On `B(z, l(z))` the Hessian is bounded by `(1 + H) M(z)` (l.869). -/
theorem hess_le_on_ball (hH : HolderWith Hc (1 / 2) (iteratedFDeriv ℝ 2 g)) {z y : E}
    (hg : 0 ≤ g z) (hy : ‖y - z‖ ≤ lFun g z) :
    ‖iteratedFDeriv ℝ 2 g y‖ ≤ (1 + Hc) * mFun g z := by
  have h1 := hH.dist_le_of_le (x := y) (y := z) (d := lFun g z) (by rwa [dist_eq_norm])
  have h2 : lFun g z ^ (((1 / 2 : ℝ≥0)) : ℝ) = Real.sqrt (lFun g z) := by
    rw [Real.sqrt_eq_rpow]; norm_num
  rw [h2, dist_eq_norm] at h1
  have h3 := sqrt_lFun_le_mFun hg
  have h4 := norm_hess_le_mFun hg
  have h5 : ‖iteratedFDeriv ℝ 2 g y‖ ≤ ‖iteratedFDeriv ℝ 2 g z‖ +
      ‖iteratedFDeriv ℝ 2 g y - iteratedFDeriv ℝ 2 g z‖ := norm_le_insert' _ _
  have h6 : (Hc : ℝ) * Real.sqrt (lFun g z) ≤ Hc * mFun g z :=
    mul_le_mul_of_nonneg_left h3 Hc.coe_nonneg
  nlinarith

/-- `l |∇g| ≤ (2 + H) g` (l.870-871: Taylor in the direction opposite to the gradient). -/
theorem lFun_mul_norm_fderiv_le (hgC : ContDiff ℝ 2 g) (hg0 : ∀ x, 0 ≤ g x)
    (hH : HolderWith Hc (1 / 2) (iteratedFDeriv ℝ 2 g)) (z : E) :
    lFun g z * ‖fderiv ℝ g z‖ ≤ (2 + Hc) * g z := by
  set l := lFun g z
  have hl0 : 0 ≤ l := lFun_nonneg
  have hK : ∀ y ∈ closedBall z l, ‖iteratedFDeriv ℝ 2 g y‖ ≤ (1 + Hc) * mFun g z :=
    fun y hy => hess_le_on_ball hH (hg0 z) (by simpa [dist_eq_norm] using hy)
  have hKl : (1 + Hc) * mFun g z * l ^ 2 = (1 + Hc) * g z := by
    rw [mul_assoc, mul_comm (mFun g z), lFun_sq_mul (hg0 z)]
  rw [← norm_smul_of_nonneg hl0]
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity [hg0 z]) fun v => ?_
  rcases eq_or_ne v 0 with rfl | hv
  · simp
  have hvpos : 0 < ‖v‖ := norm_pos_iff.2 hv
  set w : E := (l / ‖v‖) • v
  have hw : ‖w‖ = l := by
    rw [norm_smul, Real.norm_of_nonneg (div_nonneg hl0 hvpos.le), div_mul_cancel₀ _ hvpos.ne']
  have hp : z + w ∈ closedBall z l := by simp [hw]
  have hm : z - w ∈ closedBall z l := by simp [hw]
  have tp := taylor_two_le hgC hK hp
  have tm := taylor_two_le hgC hK hm
  simp only [add_sub_cancel_left, sub_sub_cancel_left, map_neg, norm_neg, hw] at tp tm
  have g1 := hg0 (z + w)
  have g2 := hg0 (z - w)
  have hDw : fderiv ℝ g z w = (l / ‖v‖) * fderiv ℝ g z v := by simp [w]
  have key : |fderiv ℝ g z w| ≤ (2 + Hc) * g z := by
    rw [abs_le]; constructor <;>
    nlinarith [abs_le.1 tp, abs_le.1 tm, hKl]
  have : (l • fderiv ℝ g z) v = ‖v‖ * fderiv ℝ g z w := by
    rw [hDw]; simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]; field_simp
  rw [this, Real.norm_eq_abs, abs_mul, abs_of_pos hvpos, mul_comm]
  exact mul_le_mul_of_nonneg_right key hvpos.le

end Holder

/-! ### Comparability on `B(z, c l(z))` (l.871-872) -/

/-- The comparability radius factor `c = 1/(8(3+H))`. -/
@[expose] noncomputable def cRad (Hc : ℝ≥0) : ℝ := 1 / (8 * (3 + (Hc : ℝ)))

theorem cRad_pos (Hc : ℝ≥0) : 0 < cRad Hc := by unfold cRad; positivity

theorem cRad_le (Hc : ℝ≥0) : cRad Hc ≤ 1 / 24 := by
  unfold cRad; rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith [Hc.coe_nonneg]

theorem cRad_mul_two_add (Hc : ℝ≥0) : cRad Hc * (2 + Hc) ≤ 1 / 8 := by
  unfold cRad; rw [div_mul_eq_mul_div, one_mul, div_le_div_iff₀ (by positivity) (by norm_num)]
  nlinarith [Hc.coe_nonneg]

section Compare

variable {g : E → ℝ} {Hc : ℝ≥0}

theorem compare_on_ball (hgC : ContDiff ℝ 2 g) (hg0 : ∀ x, 0 ≤ g x)
    (hH : HolderWith Hc (1 / 2) (iteratedFDeriv ℝ 2 g)) {z y : E} (hgz : 0 < g z)
    (hy : ‖y - z‖ ≤ cRad Hc * lFun g z) :
    g z / 2 ≤ g y ∧ g y ≤ 2 * g z ∧ mFun g y ≤ (3 + Hc) * mFun g z := by
  set l := lFun g z
  set c := cRad Hc
  have hl0 : 0 ≤ l := lFun_nonneg
  have hc0 := cRad_pos Hc
  have hc1 := cRad_le Hc
  have hc2 := cRad_mul_two_add Hc
  have hH0 := Hc.coe_nonneg
  have hρl : ‖y - z‖ ≤ l := hy.trans (by nlinarith)
  have hK : ∀ x ∈ closedBall z l, ‖iteratedFDeriv ℝ 2 g x‖ ≤ (1 + Hc) * mFun g z :=
    fun x hx => hess_le_on_ball hH (hg0 z) (by simpa [dist_eq_norm] using hx)
  have tay := taylor_two_le hgC hK (y := y) (by simpa [dist_eq_norm] using hρl)
  have hDg := lFun_mul_norm_fderiv_le hgC hg0 hH z
  have hA : |fderiv ℝ g z (y - z)| ≤ ‖fderiv ℝ g z‖ * ‖y - z‖ := by
    rw [← Real.norm_eq_abs]; exact (fderiv ℝ g z).le_opNorm _
  have hB : ‖fderiv ℝ g z‖ * ‖y - z‖ ≤ c * (l * ‖fderiv ℝ g z‖) := by
    nlinarith [mul_le_mul_of_nonneg_left hy (norm_nonneg (fderiv ℝ g z))]
  have hB2 : c * (l * ‖fderiv ℝ g z‖) ≤ g z / 8 := by
    nlinarith [mul_le_mul_of_nonneg_left hDg hc0.le]
  have hM := mFun_pos hgz
  have hlM : l ^ 2 * mFun g z = g z := lFun_sq_mul (hg0 z)
  have hρ2 : ‖y - z‖ ^ 2 ≤ (c * l) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hy 2
  have hT : (1 + Hc) * mFun g z * ‖y - z‖ ^ 2 ≤ g z / 64 := by
    have e1 : (1 + Hc) * mFun g z * ‖y - z‖ ^ 2 ≤ (1 + Hc) * mFun g z * (c * l) ^ 2 :=
      mul_le_mul_of_nonneg_left hρ2 (by positivity)
    have e2 : (1 + Hc) * mFun g z * (c * l) ^ 2 = (c * (1 + Hc)) * c * g z := by
      rw [← hlM]; ring
    have e3 : c * (1 + Hc) ≤ 1 / 8 := by nlinarith
    have e4 : (c * (1 + Hc)) * c ≤ 1 / 8 * (1 / 8) := by
      apply mul_le_mul e3 (by linarith) hc0.le (by norm_num)
    nlinarith [hg0 z]
  have habs := abs_le.1 tay
  have hAb := abs_le.1 hA
  have hgy1 : g z / 2 ≤ g y := by nlinarith
  have hgy2 : g y ≤ 2 * g z := by nlinarith
  refine ⟨hgy1, hgy2, ?_⟩
  -- `M(y) ≤ (3 + H) M(z)`
  have h1 : g y ^ (1 / 5 : ℝ) ≤ 2 * g z ^ (1 / 5 : ℝ) := by
    calc g y ^ (1 / 5 : ℝ) ≤ (2 * g z) ^ (1 / 5 : ℝ) :=
          Real.rpow_le_rpow (hg0 y) hgy2 (by norm_num)
      _ = 2 ^ (1 / 5 : ℝ) * g z ^ (1 / 5 : ℝ) := Real.mul_rpow (by norm_num) (hg0 z)
      _ ≤ 2 * g z ^ (1 / 5 : ℝ) := by
          apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg (hg0 z) _)
          calc (2 : ℝ) ^ (1 / 5 : ℝ) ≤ 2 ^ (1 : ℝ) :=
                Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
            _ = 2 := Real.rpow_one 2
  have h2 := hess_le_on_ball hH (hg0 z) hρl
  have h3 : g z ^ (1 / 5 : ℝ) ≤ mFun g z := rpow_fifth_le_mFun
  unfold mFun at h3 ⊢
  unfold mFun at h2
  nlinarith

/-- `c l(z) ≤ l(y)` on `B(z, c l(z))`. -/
theorem lFun_ge_on_ball (hgC : ContDiff ℝ 2 g) (hg0 : ∀ x, 0 ≤ g x)
    (hH : HolderWith Hc (1 / 2) (iteratedFDeriv ℝ 2 g)) {z y : E} (hgz : 0 < g z)
    (hy : ‖y - z‖ ≤ cRad Hc * lFun g z) : cRad Hc * lFun g z ≤ lFun g y := by
  obtain ⟨hg1, -, hM⟩ := compare_on_ball hgC hg0 hH hgz hy
  set c := cRad Hc
  have hc0 := cRad_pos Hc
  have hc1 := cRad_le Hc
  have hH0 := Hc.coe_nonneg
  have hgy : 0 < g y := by linarith
  have hMy := mFun_pos hgy
  have hMz := mFun_pos hgz
  have hcl : 0 ≤ c * lFun g z := mul_nonneg hc0.le lFun_nonneg
  show c * lFun g z ≤ Real.sqrt (g y / mFun g y)
  rw [← Real.sqrt_sq hcl]
  apply Real.sqrt_le_sqrt
  rw [le_div_iff₀ hMy, mul_pow, lFun_sq (hg0 z)]
  -- `c² (g/M) M(y) ≤ c² (g/M) (3+H) M = c² (3+H) g ≤ g/2 ≤ g(y)`
  have e1 : c ^ 2 * (g z / mFun g z) * mFun g y ≤ c ^ 2 * (g z / mFun g z) * ((3 + Hc) * mFun g z) :=
    mul_le_mul_of_nonneg_left hM (by positivity)
  have e2 : c ^ 2 * (g z / mFun g z) * ((3 + Hc) * mFun g z) = c ^ 2 * (3 + Hc) * g z := by
    field_simp
  have e3 : c ^ 2 * (3 + Hc) ≤ 1 / 2 := by
    have : c * (3 + Hc) = 1 / 8 := by
      simp only [c, cRad]; field_simp
    nlinarith
  nlinarith [hg0 z]

end Compare

/-! ### The function `a₀` -/

section A0

variable {g : E → ℝ}

theorem bddBelow_a0 (z : E) : BddBelow (range fun y => lFun g y + ‖y - z‖) :=
  ⟨0, by rintro _ ⟨y, rfl⟩; exact add_nonneg lFun_nonneg (norm_nonneg _)⟩

theorem iInf_nonneg_a0 (z : E) : 0 ≤ ⨅ y, lFun g y + ‖y - z‖ := by
  have : Nonempty E := ⟨0⟩
  exact le_ciInf fun y => add_nonneg lFun_nonneg (norm_nonneg _)

theorem a0Fun_nonneg (z : E) : 0 ≤ a0Fun g z := le_min zero_le_one (iInf_nonneg_a0 z)

theorem a0Fun_le_one (z : E) : a0Fun g z ≤ 1 := min_le_left _ _

theorem a0Fun_le_lFun (z : E) : a0Fun g z ≤ lFun g z :=
  (min_le_right _ _).trans ((ciInf_le (bddBelow_a0 z) z).trans (by simp))

theorem a0Fun_lipschitz : LipschitzWith 1 (a0Fun g) := by
  have : Nonempty E := ⟨0⟩
  refine LipschitzWith.of_le_add fun x y => ?_
  have hF : (⨅ y', lFun g y' + ‖y' - x‖) ≤ (⨅ y', lFun g y' + ‖y' - y‖) + dist x y := by
    rw [← sub_le_iff_le_add]
    refine le_ciInf fun y' => ?_
    have h1 := ciInf_le (bddBelow_a0 (g := g) x) y'
    have h2 : ‖y' - x‖ ≤ ‖y' - y‖ + dist x y := by
      rw [dist_eq_norm]
      calc ‖y' - x‖ = ‖(y' - y) + (y - x)‖ := by abel_nf
        _ ≤ ‖y' - y‖ + ‖y - x‖ := norm_add_le _ _
        _ = ‖y' - y‖ + ‖x - y‖ := by rw [norm_sub_rev y x]
    linarith
  unfold a0Fun
  have hd := dist_nonneg (x := x) (y := y)
  rcases le_total 1 (⨅ y', lFun g y' + ‖y' - y‖) with h | h
  · rw [min_eq_left h]; linarith [min_le_left 1 (⨅ y', lFun g y' + ‖y' - x‖)]
  · rw [min_eq_right h]; linarith [min_le_right 1 (⨅ y', lFun g y' + ‖y' - x‖)]

/-- `c l ≤ a₀` (l.873: `a₀` is comparable to `l`). -/
theorem cRad_mul_lFun_le_a0 {Hc : ℝ≥0} (hgC : ContDiff ℝ 2 g) (hg0 : ∀ x, 0 ≤ g x)
    (hg1 : ∀ x, g x ≤ 1) (hH : HolderWith Hc (1 / 2) (iteratedFDeriv ℝ 2 g)) (z : E) :
    cRad Hc * lFun g z ≤ a0Fun g z := by
  have : Nonempty E := ⟨0⟩
  have hc0 := cRad_pos Hc
  have hc1 := cRad_le Hc
  rcases (hg0 z).lt_or_eq with hgz | hgz
  · refine le_min ?_ (le_ciInf fun y => ?_)
    · have := lFun_le_one (hg0 z) (hg1 z)
      nlinarith [lFun_nonneg (g := g) (z := z)]
    · rcases le_total ‖y - z‖ (cRad Hc * lFun g z) with hy | hy
      · have := lFun_ge_on_ball hgC hg0 hH hgz hy
        linarith [norm_nonneg (y - z)]
      · linarith [lFun_nonneg (g := g) (z := y)]
  · rw [lFun_eq_zero hgz.symm, mul_zero]; exact a0Fun_nonneg z

theorem a0Fun_pos_iff {Hc : ℝ≥0} (hgC : ContDiff ℝ 2 g) (hg0 : ∀ x, 0 ≤ g x)
    (hg1 : ∀ x, g x ≤ 1) (hH : HolderWith Hc (1 / 2) (iteratedFDeriv ℝ 2 g)) (z : E) :
    0 < a0Fun g z ↔ 0 < g z := by
  constructor
  · intro h
    by_contra hg
    have hgz : g z = 0 := le_antisymm (not_lt.1 hg) (hg0 z)
    have := a0Fun_le_lFun (g := g) z
    rw [lFun_eq_zero hgz] at this
    linarith
  · intro h
    exact lt_of_lt_of_le (mul_pos (cRad_pos Hc) (lFun_pos h)) (cRad_mul_lFun_le_a0 hgC hg0 hg1 hH z)

end A0

/-! ### The final rpow bound and R3a -/

/-- `(u + h)^{5/4} ≤ 4 (u^{5/4} + h^{5/4})` for `u, h ≥ 0`. -/
theorem add_rpow_five_fourths_le {u h : ℝ} (hu : 0 ≤ u) (hh : 0 ≤ h) :
    (u + h) ^ (5 / 4 : ℝ) ≤ 4 * (u ^ (5 / 4 : ℝ) + h ^ (5 / 4 : ℝ)) := by
  have hm : u + h ≤ 2 * max u h := by
    rcases le_total u h with h1 | h1
    · rw [max_eq_right h1]; linarith
    · rw [max_eq_left h1]; linarith
  have hm0 : 0 ≤ max u h := le_max_of_le_left hu
  calc (u + h) ^ (5 / 4 : ℝ) ≤ (2 * max u h) ^ (5 / 4 : ℝ) :=
        Real.rpow_le_rpow (add_nonneg hu hh) hm (by norm_num)
    _ = 2 ^ (5 / 4 : ℝ) * max u h ^ (5 / 4 : ℝ) := Real.mul_rpow (by norm_num) hm0
    _ ≤ 4 * (u ^ (5 / 4 : ℝ) + h ^ (5 / 4 : ℝ)) := by
        have h2 : (2 : ℝ) ^ (5 / 4 : ℝ) ≤ 4 := by
          calc (2 : ℝ) ^ (5 / 4 : ℝ) ≤ 2 ^ (2 : ℝ) :=
                Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
            _ = 4 := by norm_num
        have h3 : max u h ^ (5 / 4 : ℝ) ≤ u ^ (5 / 4 : ℝ) + h ^ (5 / 4 : ℝ) := by
          rcases le_total u h with h1 | h1
          · rw [max_eq_right h1]; linarith [Real.rpow_nonneg hu (5 / 4 : ℝ)]
          · rw [max_eq_left h1]; linarith [Real.rpow_nonneg hh (5 / 4 : ℝ)]
        have h4 : 0 ≤ max u h ^ (5 / 4 : ℝ) := Real.rpow_nonneg hm0 _
        nlinarith

section Final

variable {g : E → ℝ}

/-- `g l^{-5/2} ≤ 4 (1 + g^{-1/4} ‖D²g‖^{5/4})` at `g > 0` (l.877). -/
theorem g_mul_lFun_rpow_le {z : E} (hgz : 0 < g z) :
    g z * lFun g z ^ (-(5 / 2 : ℝ)) ≤
      4 * (1 + g z ^ (-(1 / 4 : ℝ)) * ‖iteratedFDeriv ℝ 2 g z‖ ^ (5 / 4 : ℝ)) := by
  have hM := mFun_pos hgz
  have hgM : 0 ≤ g z / mFun g z := (div_pos hgz hM).le
  have hl : lFun g z ^ (-(5 / 2 : ℝ)) = g z ^ (-(5 / 4 : ℝ)) * mFun g z ^ (5 / 4 : ℝ) := by
    rw [lFun, Real.sqrt_eq_rpow, ← Real.rpow_mul hgM, Real.div_rpow hgz.le hM.le,
      show (1 / 2 : ℝ) * -(5 / 2) = -(5 / 4) by norm_num, Real.rpow_neg hM.le, div_inv_eq_mul]
  have hg1 : g z * g z ^ (-(5 / 4 : ℝ)) = g z ^ (-(1 / 4 : ℝ)) := by
    conv_lhs => arg 1; rw [← Real.rpow_one (g z)]
    rw [← Real.rpow_add hgz]; norm_num
  have hu : (g z ^ (1 / 5 : ℝ)) ^ (5 / 4 : ℝ) = g z ^ (1 / 4 : ℝ) := by
    rw [← Real.rpow_mul hgz.le]; norm_num
  have h1 : g z ^ (-(1 / 4 : ℝ)) * g z ^ (1 / 4 : ℝ) = 1 := by
    rw [← Real.rpow_add hgz]; norm_num
  have hb := add_rpow_five_fourths_le (Real.rpow_nonneg hgz.le (1 / 5 : ℝ))
    (norm_nonneg (iteratedFDeriv ℝ 2 g z))
  have hq : 0 ≤ g z ^ (-(1 / 4 : ℝ)) := Real.rpow_nonneg hgz.le _
  rw [hl, ← mul_assoc, hg1]
  unfold mFun
  rw [hu] at hb
  calc g z ^ (-(1 / 4 : ℝ)) * (g z ^ (1 / 5 : ℝ) + ‖iteratedFDeriv ℝ 2 g z‖) ^ (5 / 4 : ℝ)
      ≤ g z ^ (-(1 / 4 : ℝ)) * (4 * (g z ^ (1 / 4 : ℝ) + ‖iteratedFDeriv ℝ 2 g z‖ ^ (5 / 4 : ℝ))) :=
        mul_le_mul_of_nonneg_left hb hq
    _ = 4 * (g z ^ (-(1 / 4 : ℝ)) * g z ^ (1 / 4 : ℝ) +
          g z ^ (-(1 / 4 : ℝ)) * ‖iteratedFDeriv ℝ 2 g z‖ ^ (5 / 4 : ℝ)) := by ring
    _ = _ := by rw [h1]

/-- **R3a** (l.864-878, with `g ≤ 1`). -/
theorem exists_a0_of_le_one (hgC : ContDiff ℝ 2 g) (hg0 : ∀ z, 0 ≤ g z) (hg1 : ∀ z, g z ≤ 1)
    {B : ℝ} (hB : ∀ z, ‖iteratedFDeriv ℝ 2 g z‖ ≤ B) {Hc : ℝ≥0}
    (hH : HolderWith Hc (1 / 2) (iteratedFDeriv ℝ 2 g)) :
    ∃ C : ℝ, 0 < C ∧ LipschitzWith 1 (a0Fun g) ∧ (∀ z, a0Fun g z ∈ Icc (0 : ℝ) 1) ∧
      (∀ z, 0 < a0Fun g z ↔ 0 < g z) ∧
      (∀ z, lFun g z ≤ C * a0Fun g z) ∧ (∀ z, a0Fun g z ≤ lFun g z) ∧
      (∀ z, g z ≤ C * a0Fun g z ^ 2) ∧
      (∀ z, a0Fun g z * ‖fderiv ℝ g z‖ ≤ C * g z) ∧
      (∀ z, a0Fun g z ^ 2 * ‖iteratedFDeriv ℝ 2 g z‖ ≤ C * g z) ∧
      (∀ z, 0 < g z → g z * a0Fun g z ^ (-(5 / 2 : ℝ)) ≤
        C * (1 + g z ^ (-(1 / 4 : ℝ)) * ‖iteratedFDeriv ℝ 2 g z‖ ^ (5 / 4 : ℝ))) := by
  set c := cRad Hc
  have hc0 := cRad_pos Hc
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0)
  have hH0 := Hc.coe_nonneg
  set C : ℝ := (1 + B) / c ^ 2 + (2 + Hc) + 1 + 4 * c ^ (-(5 / 2 : ℝ)) + 1 / c
  have t1 : 0 ≤ (1 + B) / c ^ 2 := by positivity
  have t4 : 0 ≤ 4 * c ^ (-(5 / 2 : ℝ)) := by positivity
  have t5 : 0 ≤ 1 / c := by positivity
  have hcl : ∀ z, c * lFun g z ≤ a0Fun g z := cRad_mul_lFun_le_a0 hgC hg0 hg1 hH
  have hlC : ∀ z, lFun g z ≤ (1 / c) * a0Fun g z := fun z => by
    rw [one_div, ← div_eq_inv_mul, le_div_iff₀ hc0, mul_comm]; exact hcl z
  refine ⟨C, by positivity, a0Fun_lipschitz, fun z => ⟨a0Fun_nonneg z, a0Fun_le_one z⟩,
    a0Fun_pos_iff hgC hg0 hg1 hH, fun z => ?_, a0Fun_le_lFun, fun z => ?_, fun z => ?_,
    fun z => ?_, fun z hz => ?_⟩
  · have := hlC z
    have ha := a0Fun_nonneg (g := g) z
    nlinarith
  · -- `g = M l² ≤ (1 + B) l² ≤ (1 + B)/c² a₀²`
    have hM : mFun g z ≤ 1 + B := by
      unfold mFun
      have := Real.rpow_le_one (hg0 z) (hg1 z) (by norm_num : (0 : ℝ) ≤ 1 / 5)
      linarith [hB z]
    have hl := lFun_sq_mul (hg0 z)
    have hcl2 : (c * lFun g z) ^ 2 ≤ a0Fun g z ^ 2 :=
      pow_le_pow_left₀ (mul_nonneg hc0.le lFun_nonneg) (hcl z) 2
    have e1 : g z ≤ (1 + B) * lFun g z ^ 2 := by
      rw [← hl]; nlinarith [mul_le_mul_of_nonneg_left hM (sq_nonneg (lFun g z))]
    have e2 : (1 + B) * lFun g z ^ 2 ≤ (1 + B) / c ^ 2 * a0Fun g z ^ 2 := by
      rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
      nlinarith
    have ha2 : 0 ≤ a0Fun g z ^ 2 := sq_nonneg _
    nlinarith
  · have h1 := lFun_mul_norm_fderiv_le hgC hg0 hH z
    have h2 : a0Fun g z * ‖fderiv ℝ g z‖ ≤ lFun g z * ‖fderiv ℝ g z‖ :=
      mul_le_mul_of_nonneg_right (a0Fun_le_lFun z) (norm_nonneg _)
    nlinarith [hg0 z]
  · have h1 : a0Fun g z ^ 2 ≤ lFun g z ^ 2 := pow_le_pow_left₀ (a0Fun_nonneg z) (a0Fun_le_lFun z) 2
    have h2 := norm_hess_le_mFun (hg0 z)
    have h3 := lFun_sq_mul (hg0 z)
    have h4 : a0Fun g z ^ 2 * ‖iteratedFDeriv ℝ 2 g z‖ ≤ lFun g z ^ 2 * mFun g z :=
      mul_le_mul h1 h2 (norm_nonneg _) (sq_nonneg _)
    nlinarith [hg0 z]
  · have hlz := lFun_pos hz
    have hcl0 : 0 < c * lFun g z := mul_pos hc0 hlz
    have s1 : a0Fun g z ^ (-(5 / 2 : ℝ)) ≤ (c * lFun g z) ^ (-(5 / 2 : ℝ)) :=
      Real.rpow_le_rpow_of_nonpos hcl0 (hcl z) (by norm_num)
    rw [Real.mul_rpow hc0.le hlz.le] at s1
    have s2 := g_mul_lFun_rpow_le hz
    have hX : 0 ≤ 1 + g z ^ (-(1 / 4 : ℝ)) * ‖iteratedFDeriv ℝ 2 g z‖ ^ (5 / 4 : ℝ) := by positivity
    have hcp : 0 ≤ c ^ (-(5 / 2 : ℝ)) := by positivity
    calc g z * a0Fun g z ^ (-(5 / 2 : ℝ))
        ≤ g z * (c ^ (-(5 / 2 : ℝ)) * lFun g z ^ (-(5 / 2 : ℝ))) :=
          mul_le_mul_of_nonneg_left s1 hz.le
      _ = c ^ (-(5 / 2 : ℝ)) * (g z * lFun g z ^ (-(5 / 2 : ℝ))) := by ring
      _ ≤ c ^ (-(5 / 2 : ℝ)) * (4 * (1 + g z ^ (-(1 / 4 : ℝ)) *
            ‖iteratedFDeriv ℝ 2 g z‖ ^ (5 / 4 : ℝ))) := mul_le_mul_of_nonneg_left s2 hcp
      _ = 4 * c ^ (-(5 / 2 : ℝ)) * (1 + g z ^ (-(1 / 4 : ℝ)) *
            ‖iteratedFDeriv ℝ 2 g z‖ ^ (5 / 4 : ℝ)) := by ring
      _ ≤ C * _ := mul_le_mul_of_nonneg_right (by linarith) hX

end Final

/-! ### R3a' : removing `g ≤ 1` by rescaling (l.864) -/

section Rescale

variable {g : E → ℝ}

/-- **R3a'**: R3a for any bounded `0 ≤ g ≤ G`, with `a₀` the R3a function of `g / max 1 G`. -/
theorem exists_a0 (hgC : ContDiff ℝ 2 g) (hg0 : ∀ z, 0 ≤ g z) {G : ℝ} (hgG : ∀ z, g z ≤ G)
    {B : ℝ} (hB : ∀ z, ‖iteratedFDeriv ℝ 2 g z‖ ≤ B) {Hc : ℝ≥0}
    (hH : HolderWith Hc (1 / 2) (iteratedFDeriv ℝ 2 g)) :
    ∃ a₀ : E → ℝ, ∃ C : ℝ, 0 < C ∧ LipschitzWith 1 a₀ ∧ (∀ z, a₀ z ∈ Icc (0 : ℝ) 1) ∧
      (∀ z, 0 < a₀ z ↔ 0 < g z) ∧
      (∀ z, g z ≤ C * a₀ z ^ 2) ∧
      (∀ z, a₀ z * ‖fderiv ℝ g z‖ ≤ C * g z) ∧
      (∀ z, a₀ z ^ 2 * ‖iteratedFDeriv ℝ 2 g z‖ ≤ C * g z) ∧
      (∀ z, 0 < g z → g z * a₀ z ^ (-(5 / 2 : ℝ)) ≤
        C * (1 + g z ^ (-(1 / 4 : ℝ)) * ‖iteratedFDeriv ℝ 2 g z‖ ^ (5 / 4 : ℝ))) := by
  set s : ℝ := max 1 G
  have hs1 : 1 ≤ s := le_max_left _ _
  have hs0 : 0 < s := by linarith
  have hsi0 : 0 < s⁻¹ := inv_pos.2 hs0
  have hsi1 : s⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hs1
  obtain ⟨g', hg'def⟩ : ∃ g' : E → ℝ, g' = s⁻¹ • g := ⟨_, rfl⟩
  have hg'eq : ∀ z, g' z = s⁻¹ * g z := fun z => by rw [hg'def]; rfl
  have hg'C : ContDiff ℝ 2 g' := by rw [hg'def]; exact hgC.const_smul (c := s⁻¹)
  have hD1 : ∀ z, fderiv ℝ g' z = s⁻¹ • fderiv ℝ g z := fun z => by
    rw [hg'def]; exact fderiv_const_smul ((hgC.differentiable (by norm_num)) z) _
  have hD2 : ∀ z, iteratedFDeriv ℝ 2 g' z = s⁻¹ • iteratedFDeriv ℝ 2 g z := fun z => by
    have hc : ContDiffAt ℝ (2 : ℕ) g z := hgC.contDiffAt
    rw [hg'def]; exact iteratedFDeriv_const_smul_apply (a := s⁻¹) hc
  have hgg' : ∀ z, g z = s * g' z := fun z => by
    rw [hg'eq]; field_simp
  have hg'0 : ∀ z, 0 ≤ g' z := fun z => by rw [hg'eq]; exact mul_nonneg hsi0.le (hg0 z)
  have hg'1 : ∀ z, g' z ≤ 1 := fun z => by
    rw [hg'eq]
    rw [inv_mul_le_iff₀ hs0, mul_one]; exact (hgG z).trans (le_max_right _ _)
  have hB' : ∀ z, ‖iteratedFDeriv ℝ 2 g' z‖ ≤ B := fun z => by
    rw [hD2, norm_smul, Real.norm_of_nonneg hsi0.le]
    calc s⁻¹ * ‖iteratedFDeriv ℝ 2 g z‖ ≤ 1 * ‖iteratedFDeriv ℝ 2 g z‖ :=
          mul_le_mul_of_nonneg_right hsi1 (norm_nonneg _)
      _ ≤ B := by rw [one_mul]; exact hB z
  have hH' : HolderWith Hc (1 / 2) (iteratedFDeriv ℝ 2 g') := by
    have e : iteratedFDeriv ℝ 2 g' = s⁻¹ • iteratedFDeriv ℝ 2 g := funext hD2
    rw [e]
    refine (hH.smul s⁻¹).mono ?_
    have : ‖s⁻¹‖₊ ≤ 1 := by
      rw [← NNReal.coe_le_coe, coe_nnnorm, Real.norm_of_nonneg hsi0.le]; exact_mod_cast hsi1
    exact mul_le_of_le_one_right (show (0 : ℝ≥0) ≤ Hc from bot_le) this
  obtain ⟨C, hC, hlip, hI, hpos, -, -, h1, h2, h3, h4⟩ :=
    exists_a0_of_le_one hg'C hg'0 hg'1 hB' hH'
  refine ⟨a0Fun g', s * C, by positivity, hlip, hI, fun z => ?_, fun z => ?_, fun z => ?_,
    fun z => ?_, fun z hz => ?_⟩
  · rw [hpos z, hg'eq]; exact ⟨fun h => pos_of_mul_pos_right h hsi0.le, fun h => mul_pos hsi0 h⟩
  · rw [hgg' z, mul_assoc]; exact mul_le_mul_of_nonneg_left (h1 z) hs0.le
  · have e : ‖fderiv ℝ g z‖ = s * ‖fderiv ℝ g' z‖ := by
      rw [hD1, norm_smul, Real.norm_of_nonneg hsi0.le, ← mul_assoc, mul_inv_cancel₀ hs0.ne',
        one_mul]
    calc a0Fun g' z * ‖fderiv ℝ g z‖ = s * (a0Fun g' z * ‖fderiv ℝ g' z‖) := by rw [e]; ring
      _ ≤ s * (C * g' z) := mul_le_mul_of_nonneg_left (h2 z) hs0.le
      _ = C * g z := by rw [hgg' z]; ring
      _ ≤ s * (C * g z) := le_mul_of_one_le_left (mul_nonneg hC.le (hg0 z)) hs1
      _ = s * C * g z := by ring
  · have e : ‖iteratedFDeriv ℝ 2 g z‖ = s * ‖iteratedFDeriv ℝ 2 g' z‖ := by
      rw [hD2, norm_smul, Real.norm_of_nonneg hsi0.le, ← mul_assoc, mul_inv_cancel₀ hs0.ne',
        one_mul]
    calc a0Fun g' z ^ 2 * ‖iteratedFDeriv ℝ 2 g z‖
        = s * (a0Fun g' z ^ 2 * ‖iteratedFDeriv ℝ 2 g' z‖) := by rw [e]; ring
      _ ≤ s * (C * g' z) := mul_le_mul_of_nonneg_left (h3 z) hs0.le
      _ = C * g z := by rw [hgg' z]; ring
      _ ≤ s * (C * g z) := le_mul_of_one_le_left (mul_nonneg hC.le (hg0 z)) hs1
      _ = s * C * g z := by ring
  · have hz' : 0 < g' z := by rw [hgg' z] at hz; exact pos_of_mul_pos_right hz hs0.le
    have k := h4 z hz'
    -- `g'^{-1/4} ‖D²g'‖^{5/4} = s⁻¹ g^{-1/4} ‖D²g‖^{5/4} ≤ g^{-1/4} ‖D²g‖^{5/4}`
    have hh : 0 ≤ ‖iteratedFDeriv ℝ 2 g z‖ := norm_nonneg _
    have e1 : g' z ^ (-(1 / 4 : ℝ)) * ‖iteratedFDeriv ℝ 2 g' z‖ ^ (5 / 4 : ℝ) =
        s⁻¹ * (g z ^ (-(1 / 4 : ℝ)) * ‖iteratedFDeriv ℝ 2 g z‖ ^ (5 / 4 : ℝ)) := by
      rw [hD2, norm_smul, Real.norm_of_nonneg hsi0.le]
      rw [hg'eq, Real.mul_rpow hsi0.le (hg0 z), Real.mul_rpow hsi0.le hh]
      have : s⁻¹ ^ (-(1 / 4 : ℝ)) * s⁻¹ ^ (5 / 4 : ℝ) = s⁻¹ := by
        rw [← Real.rpow_add hsi0]; norm_num
      calc s⁻¹ ^ (-(1 / 4 : ℝ)) * g z ^ (-(1 / 4 : ℝ)) * (s⁻¹ ^ (5 / 4 : ℝ) *
            ‖iteratedFDeriv ℝ 2 g z‖ ^ (5 / 4 : ℝ))
          = (s⁻¹ ^ (-(1 / 4 : ℝ)) * s⁻¹ ^ (5 / 4 : ℝ)) *
            (g z ^ (-(1 / 4 : ℝ)) * ‖iteratedFDeriv ℝ 2 g z‖ ^ (5 / 4 : ℝ)) := by ring
        _ = _ := by rw [this]
    have hX : 0 ≤ g z ^ (-(1 / 4 : ℝ)) * ‖iteratedFDeriv ℝ 2 g z‖ ^ (5 / 4 : ℝ) := by positivity
    have e2 : s⁻¹ * (g z ^ (-(1 / 4 : ℝ)) * ‖iteratedFDeriv ℝ 2 g z‖ ^ (5 / 4 : ℝ)) ≤
        g z ^ (-(1 / 4 : ℝ)) * ‖iteratedFDeriv ℝ 2 g z‖ ^ (5 / 4 : ℝ) := by
      nlinarith
    rw [e1] at k
    calc g z * a0Fun g' z ^ (-(5 / 2 : ℝ)) = s * (g' z * a0Fun g' z ^ (-(5 / 2 : ℝ))) := by
          rw [hgg' z]; ring
      _ ≤ s * (C * (1 + s⁻¹ * (g z ^ (-(1 / 4 : ℝ)) * ‖iteratedFDeriv ℝ 2 g z‖ ^ (5 / 4 : ℝ)))) :=
          mul_le_mul_of_nonneg_left k hs0.le
      _ ≤ s * (C * (1 + g z ^ (-(1 / 4 : ℝ)) * ‖iteratedFDeriv ℝ 2 g z‖ ^ (5 / 4 : ℝ))) := by
          gcongr
      _ = _ := by ring

end Rescale

/-! ### R3b : the weight (l.874-877) -/

section Weighted

variable {d : ℕ}

/-- **R3b**: with an admissible weight `w` and `f₀ = w g`, the pointwise clauses of eq:length and the
integrand bound `f₀ a₀^{-5/2} ≤ C w (1 + g^{-1/4} ‖D²g‖^{5/4})` consumed by R4-R6. -/
theorem exists_a0_weighted {w g : Phase d → ℝ} (hw : IsAdmissibleWeight w) (hgC : ContDiff ℝ 2 g)
    (hg0 : ∀ z, 0 ≤ g z) {G : ℝ} (hgG : ∀ z, g z ≤ G) {B : ℝ}
    (hB : ∀ z, ‖iteratedFDeriv ℝ 2 g z‖ ≤ B) {Hc : ℝ≥0}
    (hH : HolderWith Hc (1 / 2) (iteratedFDeriv ℝ 2 g)) :
    ∃ a₀ : Phase d → ℝ, ∃ C : ℝ, 0 < C ∧ LipschitzWith 1 a₀ ∧ (∀ z, a₀ z ∈ Icc (0 : ℝ) 1) ∧
      (∀ z, 0 < a₀ z ↔ 0 < w z * g z) ∧
      (∀ z, w z * g z ≤ C * w z * a₀ z ^ 2) ∧
      (∀ z, a₀ z * ‖fderiv ℝ (fun x => w x * g x) z‖ +
          a₀ z ^ 2 * ‖fderiv ℝ (fderiv ℝ (fun x => w x * g x)) z‖ ≤ C * (w z * g z)) ∧
      (∀ z, 0 < w z * g z → w z * g z * a₀ z ^ (-(5 / 2 : ℝ)) ≤
        C * (w z * (1 + g z ^ (-(1 / 4 : ℝ)) * ‖iteratedFDeriv ℝ 2 g z‖ ^ (5 / 4 : ℝ)))) := by
  obtain ⟨hwpos, hwC, ⟨Cw, hCw⟩, -⟩ := hw
  obtain ⟨a₀, C, hC, hlip, hI, hpos, h1, h2, h3, h4⟩ := exists_a0 hgC hg0 hgG hB hH
  have hCw0 : 0 ≤ Cw := by
    have : 0 ≤ Cw * w 0 :=
      le_trans (add_nonneg (norm_nonneg _) (norm_nonneg _)) (hCw 0)
    exact (mul_nonneg_iff_of_pos_right (hwpos 0)).1 this
  have hDw : ∀ z, ‖fderiv ℝ w z‖ ≤ Cw * w z := fun z =>
    le_trans (le_add_of_nonneg_right (norm_nonneg _)) (hCw z)
  have hD2w : ∀ z, ‖iteratedFDeriv ℝ 2 w z‖ ≤ Cw * w z := fun z =>
    le_trans (le_add_of_nonneg_left (norm_nonneg _)) (hCw z)
  set K : ℝ := 2 * C + 2 * Cw + 2 * C * Cw
  refine ⟨a₀, max C K, lt_max_of_lt_left hC, hlip, hI, fun z => ?_, fun z => ?_, fun z => ?_,
    fun z hz => ?_⟩
  · rw [hpos z]; exact (mul_pos_iff_of_pos_left (hwpos z)).symm
  · have hm : C * a₀ z ^ 2 ≤ max C K * a₀ z ^ 2 :=
      mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _)
    calc w z * g z ≤ w z * (C * a₀ z ^ 2) := mul_le_mul_of_nonneg_left (h1 z) (hwpos z).le
      _ ≤ w z * (max C K * a₀ z ^ 2) := mul_le_mul_of_nonneg_left hm (hwpos z).le
      _ = max C K * w z * a₀ z ^ 2 := by ring
  · -- Leibniz bounds for the first and second derivatives of `w g`
    have hwz := hwpos z
    have hgz := hg0 z
    have ha0 := (hI z).1
    have ha1 := (hI z).2
    have L1 := norm_iteratedFDeriv_mul_le (𝕜 := ℝ) (N := 2) hwC hgC z (n := 1) (by norm_num)
    have L2 := norm_iteratedFDeriv_mul_le (𝕜 := ℝ) (N := 2) hwC hgC z (n := 2) (by norm_num)
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.reduceSub,
      Nat.choose_zero_right, Nat.choose_self, Nat.choose_one_right, Nat.cast_one, one_mul,
      norm_iteratedFDeriv_zero, norm_iteratedFDeriv_one, Real.norm_of_nonneg hwz.le,
      Real.norm_of_nonneg hgz] at L1 L2
    have c21 : ((2 : ℕ) : ℝ) = 2 := by norm_num
    rw [c21] at L2
    rw [norm_fderiv_fderiv_eq]
    set P := ‖fderiv ℝ w z‖
    set Q := ‖fderiv ℝ g z‖
    set P2 := ‖iteratedFDeriv ℝ 2 w z‖
    set Q2 := ‖iteratedFDeriv ℝ 2 g z‖
    have L1' : ‖fderiv ℝ (fun x => w x * g x) z‖ ≤ w z * Q + P * g z := by
      exact L1
    have L2' : ‖iteratedFDeriv ℝ 2 (fun x => w x * g x) z‖ ≤ w z * Q2 + 2 * P * Q + P2 * g z := L2
    have hP := hDw z
    have hP2 := hD2w z
    have hQ := h2 z
    have hQ2 := h3 z
    have hPn : 0 ≤ P := norm_nonneg _
    have hQn : 0 ≤ Q := norm_nonneg _
    have hP1 : a₀ z * P ≤ Cw * w z :=
      calc a₀ z * P ≤ 1 * P := mul_le_mul_of_nonneg_right ha1 hPn
        _ = P := one_mul _
        _ ≤ Cw * w z := hP
    -- first derivative: `a₀ ‖D(wg)‖ ≤ a₀ (w Q + P g) ≤ C w g + Cw w g`
    have e1 : a₀ z * ‖fderiv ℝ (fun x => w x * g x) z‖ ≤ (C + Cw) * (w z * g z) := by
      have s1 : a₀ z * ‖fderiv ℝ (fun x => w x * g x) z‖ ≤ a₀ z * (w z * Q + P * g z) :=
        mul_le_mul_of_nonneg_left L1' ha0
      have s2 : a₀ z * Q * w z ≤ C * g z * w z := mul_le_mul_of_nonneg_right hQ hwz.le
      have s3 : a₀ z * P * g z ≤ Cw * w z * g z := mul_le_mul_of_nonneg_right hP1 hgz
      linear_combination s1 + s2 + s3
    -- second derivative: `a₀² ‖D²(wg)‖ ≤ a₀² (w Q2 + 2 P Q + P2 g)`
    have e2 : a₀ z ^ 2 * ‖iteratedFDeriv ℝ 2 (fun x => w x * g x) z‖ ≤
        (C + 2 * C * Cw + Cw) * (w z * g z) := by
      have s1 : a₀ z ^ 2 * ‖iteratedFDeriv ℝ 2 (fun x => w x * g x) z‖ ≤
          a₀ z ^ 2 * (w z * Q2 + 2 * P * Q + P2 * g z) :=
        mul_le_mul_of_nonneg_left L2' (sq_nonneg _)
      have s2 : a₀ z ^ 2 * Q2 * w z ≤ C * g z * w z := mul_le_mul_of_nonneg_right hQ2 hwz.le
      have s3 : (a₀ z * P) * (a₀ z * Q) ≤ (Cw * w z) * (C * g z) :=
        mul_le_mul hP1 hQ (mul_nonneg ha0 hQn) (mul_nonneg hCw0 hwz.le)
      have ha2 : a₀ z ^ 2 ≤ 1 := pow_le_one₀ ha0 ha1
      have s4 : a₀ z ^ 2 * P2 ≤ Cw * w z :=
        calc a₀ z ^ 2 * P2 ≤ 1 * P2 := mul_le_mul_of_nonneg_right ha2 (norm_nonneg _)
          _ = P2 := one_mul _
          _ ≤ Cw * w z := hP2
      have s5 : a₀ z ^ 2 * P2 * g z ≤ Cw * w z * g z := mul_le_mul_of_nonneg_right s4 hgz
      linear_combination s1 + s2 + 2 * s3 + s5
    have hwg : 0 ≤ w z * g z := mul_nonneg hwz.le hgz
    have hK : (C + Cw) + (C + 2 * C * Cw + Cw) ≤ max C K :=
      le_max_of_le_right (le_of_eq (by simp only [K]; ring))
    have e3 := mul_le_mul_of_nonneg_right hK hwg
    linear_combination e1 + e2 + e3
  · have hgz : 0 < g z := pos_of_mul_pos_right hz (hwpos z).le
    have k := mul_le_mul_of_nonneg_left (h4 z hgz) (hwpos z).le
    have hX : 0 ≤ w z * (1 + g z ^ (-(1 / 4 : ℝ)) * ‖iteratedFDeriv ℝ 2 g z‖ ^ (5 / 4 : ℝ)) := by
      have := hwpos z; positivity
    calc w z * g z * a₀ z ^ (-(5 / 2 : ℝ)) = w z * (g z * a₀ z ^ (-(5 / 2 : ℝ))) := by ring
      _ ≤ w z * (C * (1 + g z ^ (-(1 / 4 : ℝ)) * ‖iteratedFDeriv ℝ 2 g z‖ ^ (5 / 4 : ℝ))) := k
      _ = C * (w z * (1 + g z ^ (-(1 / 4 : ℝ)) * ‖iteratedFDeriv ℝ 2 g z‖ ^ (5 / 4 : ℝ))) := by ring
      _ ≤ max C K * _ := mul_le_mul_of_nonneg_right (le_max_left _ _) hX

end Weighted

/-! ### Packaging from the frozen `EasyHyp` -/

/-- R3b from the frozen eq:easy hypothesis: the factor `g`, the length scale `a₀`, the pointwise
clauses of eq:length for `f₀`, and the integrand bound consumed by R4-R6. -/
theorem exists_a0_of_easyHyp {d : ℕ} {w f₀ : Phase d → ℝ} (hw : IsAdmissibleWeight w)
    (h : EasyHyp d w f₀) :
    ∃ g : Phase d → ℝ, (∀ z, 0 ≤ g z) ∧ IsCb2Half d g ∧ (∀ z, f₀ z = w z * g z) ∧
      ∃ a₀ : Phase d → ℝ, ∃ C : ℝ, 0 < C ∧ LipschitzWith 1 a₀ ∧ (∀ z, a₀ z ∈ Icc (0 : ℝ) 1) ∧
        (∀ z, 0 < a₀ z ↔ 0 < f₀ z) ∧
        (∀ z, f₀ z ≤ C * w z * a₀ z ^ 2) ∧
        (∀ z, a₀ z * ‖fderiv ℝ f₀ z‖ + a₀ z ^ 2 * ‖fderiv ℝ (fderiv ℝ f₀) z‖ ≤ C * f₀ z) ∧
        (∀ z, 0 < f₀ z → f₀ z * a₀ z ^ (-(5 / 2 : ℝ)) ≤
          C * (w z * (1 + g z ^ (-(1 / 4 : ℝ)) * ‖iteratedFDeriv ℝ 2 g z‖ ^ (5 / 4 : ℝ)))) := by
  obtain ⟨g, hg0, hcb, hf, -⟩ := h
  obtain ⟨hgC, ⟨B, hB⟩, Hc, hH⟩ := hcb
  have hfe : f₀ = fun x => w x * g x := funext hf
  obtain ⟨a₀, C, hC, hlip, hI, hpos, h1, h2, h3⟩ :=
    exists_a0_weighted hw hgC hg0 (G := B) (fun z => (le_abs_self _).trans (hB z).1)
      (fun z => (hB z).2.2) hH
  refine ⟨g, hg0, ⟨hgC, ⟨B, hB⟩, Hc, hH⟩, hf, a₀, C, hC, hlip, hI, ?_⟩
  subst hfe
  exact ⟨hpos, h1, h2, h3⟩

end KineticRiesz.Impl.LaneC.EasyR3
