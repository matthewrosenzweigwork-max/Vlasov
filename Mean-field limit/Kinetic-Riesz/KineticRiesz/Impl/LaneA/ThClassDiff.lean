module

public import KineticRiesz.Impl.LaneA.ThClassGridChar
public import KineticRiesz.Impl.LaneA.ThClassSelf

/-!
# th:class TC-18a, eq:diff (l.4763-4779) (author A)

For `D_± y(γ) = y(γ) - O_{±α} y(γ ± α)` on a grid, with `r = |α̃|` the shortest-representative offset angle:
`|D_± y|_{ρ,0} ≤ r |y|_{ρ,1}` and `|(D_+ + D_-) y|_{ρ,0} ≤ r² |y|_{ρ,2}` (constant `C = 1`).

Route: on the Fourier side the shift is the multiplier `u = gchar k̃ α` with `|u - 1| ≤ |k|₁ r`, and the real
rotation part acts on real and imaginary parts of `ŷ(k)` with `|I - O_{±α}| ≤ r`, `|2I - O_α - O_{-α}| ≤ r²`.
-/

set_option autoImplicit false

@[expose] public section

open Finset Complex

namespace KineticRiesz.Impl.LaneA.ThClassDiff

open KineticRiesz KineticRiesz.LaneF KineticRiesz.Impl.LaneF KineticRiesz.Impl.LaneA.ThClass
  KineticRiesz.Impl.LaneA.ThClassAliasOp

variable {d q : ℕ}

/-! ### 1. Shifts on the grid -/

theorem e1_natMod (S : ℕ) (hS : 0 < S) (x : ℤ) (a : ℕ) : e1 S x ((a % S : ℕ) : ℤ) = e1 S x (a : ℤ) := by
  have h0 := Int.emod_add_mul_ediv (a : ℤ) (S : ℤ)
  have h : ((a % S : ℕ) : ℤ) = (a : ℤ) + S * (-((a : ℤ) / S)) := by
    push_cast; linarith
  rw [h, e1_comm, e1_add_mul S hS, e1_comm]

theorem gchar_add_idx {S : Fin q → ℕ} (hS : ∀ l, 0 < S l) (p : Fin q → ℤ) (γ α : GridIdx S) :
    gchar p (γ + α) = gchar p γ * gchar p α := by
  simp only [gchar_eq_prod, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun l _ => ?_
  rw [e1_mul, Pi.add_apply, Fin.val_add, e1_natMod _ (hS l)]
  push_cast
  rfl

theorem gchar_mul_neg {S : Fin q → ℕ} (p : Fin q → ℤ) (α : GridIdx S) : gchar p α * gchar (-p) α = 1 := by
  rw [← gchar_add, add_neg_cancel]
  simp [gchar]

theorem gchar_mul_neg_idx {S : Fin q → ℕ} (hS : ∀ l, 0 < S l) (p : Fin q → ℤ) (α : GridIdx S) :
    gchar p α * gchar p (-α) = 1 := by
  have : ∀ l, NeZero (S l) := fun l => ⟨(hS l).ne'⟩
  rw [← gchar_add_idx hS, add_neg_cancel]
  simp [gchar, gridAngle]

theorem idx_sub_eq {S : Fin q → ℕ} (hS : ∀ l, 0 < S l) (γ α : GridIdx S) : γ - α = γ + -α := by
  have : ∀ l, NeZero (S l) := fun l => ⟨(hS l).ne'⟩
  exact sub_eq_add_neg γ α

theorem rot_sub (q : ℕ) (hq : 2 * q ≤ d) (θ : Fin q → ℝ) (a b : Pos d) :
    planeRotation q hq θ (a - b) = planeRotation q hq θ a - planeRotation q hq θ b :=
  map_sub (rotCLM q hq θ) a b

/-- The DFT of a shift is a phase times the DFT. -/
theorem gridDFT_shift {S : Fin q → ℕ} (hS : ∀ l, 0 < S l) (v : GridIdx S → Pos d) (α k : GridIdx S) :
    gridDFT (fun γ => v (γ + α)) k = gchar (kRep k) α • gridDFT v k := by
  have : ∀ l, NeZero (S l) := fun l => ⟨(hS l).ne'⟩
  refine PiLp.ext fun c => ?_
  rw [PiLp.smul_apply, gridDFT_apply, gridDFT_apply, smul_eq_mul,
    ← Equiv.sum_comp (Equiv.addRight α) (fun γ => ((v γ).ofLp c : ℂ) * gchar (-kRep k) γ)]
  simp only [Equiv.coe_addRight, gchar_add_idx hS, Finset.mul_sum]
  refine Finset.sum_congr rfl fun γ _ => ?_
  have := gchar_mul_neg (kRep k) α
  linear_combination (-((Fintype.card (GridIdx S) : ℂ)⁻¹ * ((v (γ + α)).ofLp c : ℂ) *
    gchar (-kRep k) γ)) * this

theorem gridDFT_add {S : Fin q → ℕ} (v w : GridIdx S → Pos d) (k : GridIdx S) :
    gridDFT (v + w) k = gridDFT v k + gridDFT w k := by
  refine PiLp.ext fun c => ?_
  simp only [PiLp.add_apply, gridDFT_apply, Pi.add_apply, Complex.ofReal_add, add_mul,
    Finset.sum_add_distrib, mul_add]

theorem gridDFT_sub {S : Fin q → ℕ} (v w : GridIdx S → Pos d) (k : GridIdx S) :
    gridDFT (v - w) k = gridDFT v k - gridDFT w k := by
  refine PiLp.ext fun c => ?_
  simp only [PiLp.sub_apply, gridDFT_apply, Pi.sub_apply, Complex.ofReal_sub, sub_mul,
    Finset.sum_sub_distrib, mul_sub]

theorem gridDFT_two_smul {S : Fin q → ℕ} (v : GridIdx S → Pos d) (k : GridIdx S) :
    gridDFT ((2 : ℝ) • v) k = (2 : ℂ) • gridDFT v k := by
  refine PiLp.ext fun c => ?_
  simp only [PiLp.smul_apply, gridDFT_apply, Pi.smul_apply, smul_eq_mul, Complex.ofReal_mul,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun γ _ => ?_
  push_cast
  ring

/-! ### 2. Real linear maps act on the real and imaginary parts of `ŷ(k)` -/

/-- Real part of a complex Euclidean vector. -/
noncomputable def reV (w : EuclideanSpace ℂ (Fin d)) : Pos d := WithLp.toLp 2 (fun c => (w.ofLp c).re)

/-- Imaginary part of a complex Euclidean vector. -/
noncomputable def imV (w : EuclideanSpace ℂ (Fin d)) : Pos d := WithLp.toLp 2 (fun c => (w.ofLp c).im)

theorem norm_sq_eq_re_im (w : EuclideanSpace ℂ (Fin d)) : ‖w‖ ^ 2 = ‖reV w‖ ^ 2 + ‖imV w‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun c _ => ?_
  simp only [reV, imV, Complex.sq_norm, Complex.normSq_apply]
  ring

/-- The `α`-coefficient of `ŷ(k)`. -/
noncomputable def cf {S : Fin q → ℕ} (k α : GridIdx S) : ℂ :=
  (Fintype.card (GridIdx S) : ℂ)⁻¹ * gchar (-kRep k) α

theorem reV_gridDFT {S : Fin q → ℕ} (v : GridIdx S → Pos d) (k : GridIdx S) :
    reV (gridDFT v k) = ∑ α, (cf k α).re • v α := by
  refine PiLp.ext fun c => ?_
  simp only [reV, gridDFT_apply, Finset.mul_sum, Complex.re_sum]
  simp only [WithLp.ofLp_sum, PiLp.smul_apply, Finset.sum_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [show (Fintype.card (GridIdx S) : ℂ)⁻¹ * (((v α).ofLp c : ℂ) * gchar (-kRep k) α) =
    ((v α).ofLp c : ℂ) * cf k α by simp only [cf]; ring, Complex.re_ofReal_mul]
  ring

theorem imV_gridDFT {S : Fin q → ℕ} (v : GridIdx S → Pos d) (k : GridIdx S) :
    imV (gridDFT v k) = ∑ α, (cf k α).im • v α := by
  refine PiLp.ext fun c => ?_
  simp only [imV, gridDFT_apply, Finset.mul_sum, Complex.im_sum]
  simp only [WithLp.ofLp_sum, PiLp.smul_apply, Finset.sum_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [show (Fintype.card (GridIdx S) : ℂ)⁻¹ * (((v α).ofLp c : ℂ) * gchar (-kRep k) α) =
    ((v α).ofLp c : ℂ) * cf k α by simp only [cf]; ring, Complex.im_ofReal_mul]
  ring

/-- A real linear map of norm `≤ L` acts on `ŷ(k)` with norm `≤ L`. -/
theorem norm_gridDFT_map_le {S : Fin q → ℕ} (M : Pos d →L[ℝ] Pos d) {L : ℝ} (hL : 0 ≤ L)
    (hM : ∀ x, ‖M x‖ ≤ L * ‖x‖) (v : GridIdx S → Pos d) (k : GridIdx S) :
    ‖gridDFT (fun γ => M (v γ)) k‖ ≤ L * ‖gridDFT v k‖ := by
  have hre : reV (gridDFT (fun γ => M (v γ)) k) = M (reV (gridDFT v k)) := by
    rw [reV_gridDFT, reV_gridDFT, map_sum]
    simp only [map_smul]
  have him : imV (gridDFT (fun γ => M (v γ)) k) = M (imV (gridDFT v k)) := by
    rw [imV_gridDFT, imV_gridDFT, map_sum]
    simp only [map_smul]
  have ha := pow_le_pow_left₀ (norm_nonneg _) (hM (reV (gridDFT v k))) 2
  have hb := pow_le_pow_left₀ (norm_nonneg _) (hM (imV (gridDFT v k))) 2
  have h2 : ‖gridDFT (fun γ => M (v γ)) k‖ ^ 2 ≤ (L * ‖gridDFT v k‖) ^ 2 := by
    rw [norm_sq_eq_re_im, hre, him, mul_pow, norm_sq_eq_re_im (gridDFT v k)]
    rw [mul_pow] at ha hb
    linarith
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 h2

/-! ### 3. Rotation bounds -/

/-- The shortest-representative angle `α̃`. -/
noncomputable def tang {S : Fin q → ℕ} (α : GridIdx S) : Fin q → ℝ :=
  fun l => 2 * Real.pi * (shortRep (α l) : ℝ) / (S l : ℝ)

theorem sum_rsq_le (q : ℕ) (hq : 2 * q ≤ d) (y : Pos d) : ∑ j, rsq q hq j y ≤ ‖y‖ ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, sum_split_planes q hq (fun i => y.ofLp i ^ 2)]
  have : 0 ≤ ∑ c ∈ univ.filter (fun c : Fin d => 2 * q ≤ c.val), y.ofLp c ^ 2 :=
    sum_nonneg fun _ _ => sq_nonneg _
  simp only [rsq]
  linarith

theorem norm_sub_rot_le (q : ℕ) (hq : 2 * q ≤ d) (θ : Fin q → ℝ) {L : ℝ} (hL : 0 ≤ L)
    (hθ : ∀ j, 1 - Real.cos (θ j) ≤ L ^ 2 / 2) (y : Pos d) :
    ‖y - planeRotation q hq θ y‖ ≤ L * ‖y‖ := by
  have h : ‖y - planeRotation q hq θ y‖ ^ 2 ≤ (L * ‖y‖) ^ 2 := by
    rw [norm_sub_rot_sq, mul_pow]
    have h1 : ∑ j, (1 - Real.cos (θ j)) * rsq q hq j y ≤ ∑ j, L ^ 2 / 2 * rsq q hq j y :=
      sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (hθ j) (rsq_nonneg q hq j y)
    rw [← mul_sum] at h1
    have h2 := mul_le_mul_of_nonneg_left (sum_rsq_le q hq y) (sq_nonneg L)
    linarith
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 h

theorem norm_planeDiag_le (q : ℕ) (hq : 2 * q ≤ d) (p : Fin q → ℝ) {L : ℝ} (hL : 0 ≤ L)
    (hp : ∀ j, |p j| ≤ L) (y : Pos d) : ‖planeDiag q hq p y‖ ≤ L * ‖y‖ := by
  have h : ‖planeDiag q hq p y‖ ^ 2 ≤ (L * ‖y‖) ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, mul_pow, EuclideanSpace.real_norm_sq_eq, mul_sum]
    refine sum_le_sum fun i _ => ?_
    simp only [planeDiag]
    split_ifs with h
    · rw [mul_pow]
      refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (hp _) 2
    · rw [zero_pow two_ne_zero]
      positivity
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 h

theorem one_sub_cos_gridAngle_le {S : Fin q → ℕ} (α : GridIdx S) {r : ℝ} (hr : ∀ l, |tang α l| ≤ r)
    (l : Fin q) : 0 ≤ 1 - Real.cos (gridAngle α l) ∧ 1 - Real.cos (gridAngle α l) ≤ r ^ 2 / 2 := by
  refine ⟨by linarith [Real.cos_le_one (gridAngle α l)], ?_⟩
  rw [cos_gridAngle_eq]
  have h1 := Real.one_sub_sq_div_two_le_cos (x := tang α l)
  have h2 : tang α l ^ 2 ≤ r ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hr l) 2
  simp only [tang] at h1 h2
  linarith

/-- `I - O_θ` as a continuous linear map. -/
noncomputable def subRot (q : ℕ) (hq : 2 * q ≤ d) (θ : Fin q → ℝ) : Pos d →L[ℝ] Pos d :=
  ContinuousLinearMap.id ℝ (Pos d) - rotCLM q hq θ

theorem subRot_apply (q : ℕ) (hq : 2 * q ≤ d) (θ : Fin q → ℝ) (x : Pos d) :
    subRot q hq θ x = x - planeRotation q hq θ x := rfl

/-- `2I - O_θ - O_{-θ}` as a continuous linear map. -/
noncomputable def sub2Rot (q : ℕ) (hq : 2 * q ≤ d) (θ : Fin q → ℝ) : Pos d →L[ℝ] Pos d :=
  subRot q hq θ + subRot q hq (-θ)

theorem sub2Rot_apply (q : ℕ) (hq : 2 * q ≤ d) (θ : Fin q → ℝ) (x : Pos d) :
    sub2Rot q hq θ x = (x - planeRotation q hq θ x) + (x - planeRotation q hq (-θ) x) := rfl

theorem norm_subRot_le (q : ℕ) (hq : 2 * q ≤ d) {S : Fin q → ℕ} (α : GridIdx S) {r : ℝ} (hr0 : 0 ≤ r)
    (hr : ∀ l, |tang α l| ≤ r) (x : Pos d) :
    ‖subRot q hq (gridAngle α) x‖ ≤ r * ‖x‖ ∧ ‖subRot q hq (-gridAngle α) x‖ ≤ r * ‖x‖ := by
  refine ⟨norm_sub_rot_le q hq _ hr0 (fun j => (one_sub_cos_gridAngle_le α hr j).2) x,
    norm_sub_rot_le q hq _ hr0 (fun j => ?_) x⟩
  rw [Pi.neg_apply, Real.cos_neg]
  exact (one_sub_cos_gridAngle_le α hr j).2

theorem norm_sub2Rot_le (q : ℕ) (hq : 2 * q ≤ d) {S : Fin q → ℕ} (α : GridIdx S) {r : ℝ}
    (hr : ∀ l, |tang α l| ≤ r) (x : Pos d) : ‖sub2Rot q hq (gridAngle α) x‖ ≤ r ^ 2 * ‖x‖ := by
  rw [sub2Rot_apply, sub_rot_add_sub_rot_neg, norm_smul, Real.norm_two]
  have h := norm_planeDiag_le q hq (fun j => 1 - Real.cos (gridAngle α j)) (L := r ^ 2 / 2)
    (by positivity) (fun j => by
      obtain ⟨h0, h1⟩ := one_sub_cos_gridAngle_le α hr j
      rw [abs_of_nonneg h0]; exact h1) x
  linarith

/-! ### 4. The phase multiplier -/

theorem gchar_eq_tang {S : Fin q → ℕ} (hS : ∀ l, 0 < S l) (p : Fin q → ℤ) (α : GridIdx S) :
    gchar p α = Complex.exp (I * ((∑ l, (p l : ℝ) * tang α l : ℝ) : ℂ)) := by
  rw [gchar_eq_prod]
  have : ∀ l, e1 (S l) (p l) ((α l : ℕ) : ℤ) = e1 (S l) (p l) (shortRep (α l)) := fun l => by
    rw [e1_comm, ← e1_shortRep _ (hS l), e1_comm]
  rw [Finset.prod_congr rfl fun l _ => this l]
  simp only [e1]
  rw [← Complex.exp_sum]
  congr 1
  rw [Complex.ofReal_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  simp only [tang]
  push_cast
  ring

theorem norm_gchar {S : Fin q → ℕ} (p : Fin q → ℤ) (α : GridIdx S) : ‖gchar p α‖ = 1 := by
  unfold gchar
  rw [← Complex.ofReal_sum, mul_comm, Complex.norm_exp_ofReal_mul_I]

theorem norm_gchar_sub_one_le {S : Fin q → ℕ} (hS : ∀ l, 0 < S l) (k α : GridIdx S) {r : ℝ}
    (hr : ∀ l, |tang α l| ≤ r) : ‖gchar (kRep k) α - 1‖ ≤ (freqL1 k : ℝ) * r := by
  rw [gchar_eq_tang hS]
  refine Real.norm_exp_I_mul_ofReal_sub_one_le.trans ?_
  rw [Real.norm_eq_abs]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hf : (freqL1 k : ℝ) = ∑ l, ((kRep k l).natAbs : ℝ) := by
    simp only [freqL1, kRep]; push_cast; rfl
  rw [hf, Finset.sum_mul]
  refine Finset.sum_le_sum fun l _ => ?_
  rw [abs_mul, Nat.cast_natAbs, Int.cast_abs]
  exact mul_le_mul_of_nonneg_left (hr l) (abs_nonneg _)

/-! ### 5. Pointwise Fourier bounds -/

theorem norm_add3_le (a b c : EuclideanSpace ℂ (Fin d)) : ‖a + b + c‖ ≤ ‖a‖ + ‖b‖ + ‖c‖ :=
  (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)

theorem diff_pointwise (q : ℕ) (hq : 2 * q ≤ d) {S : Fin q → ℕ} (hS : ∀ l, 0 < S l) (α : GridIdx S)
    {r : ℝ} (hr0 : 0 ≤ r) (hr : ∀ l, |tang α l| ≤ r) (y : GridIdx S → Pos d) (k : GridIdx S) :
    let Dp : GridIdx S → Pos d := fun γ => y γ - planeRotation q hq (gridAngle α) (y (γ + α))
    let Dm : GridIdx S → Pos d := fun γ => y γ - planeRotation q hq (-gridAngle α) (y (γ - α))
    ‖gridDFT Dp k‖ ≤ r * (1 + freqL1 k) * ‖gridDFT y k‖ ∧
      ‖gridDFT Dm k‖ ≤ r * (1 + freqL1 k) * ‖gridDFT y k‖ ∧
      ‖gridDFT (Dp + Dm) k‖ ≤ r ^ 2 * (1 + freqL1 k) ^ 2 * ‖gridDFT y k‖ := by
  intro Dp Dm
  set tp : GridIdx S → Pos d := fun γ => y (γ + α) with htp
  set tm : GridIdx S → Pos d := fun γ => y (γ + -α) with htm
  set u : ℂ := gchar (kRep k) α with hu
  set u' : ℂ := gchar (kRep k) (-α) with hu'
  set Y : ℝ := ‖gridDFT y k‖ with hY
  set e : ℝ := (freqL1 k : ℝ) * r with he
  have he0 : 0 ≤ e := by positivity
  have huu : u * u' = 1 := gchar_mul_neg_idx hS _ _
  have hnu : ‖u‖ = 1 := norm_gchar _ _
  have hnu' : ‖u'‖ = 1 := norm_gchar _ _
  have hE : ‖u - 1‖ ≤ e := norm_gchar_sub_one_le hS k α hr
  have hE' : ‖u' - 1‖ ≤ e := by
    have : u' - 1 = u' * (1 - u) := by linear_combination huu
    rw [this, norm_mul, hnu', one_mul, norm_sub_rev]; exact hE
  have htpF : gridDFT tp k = u • gridDFT y k := gridDFT_shift hS y α k
  have htmF : gridDFT tm k = u' • gridDFT y k := gridDFT_shift hS y (-α) k
  have hsub : ∀ w : ℂ, ‖gridDFT y k - w • gridDFT y k‖ = ‖w - 1‖ * Y := by
    intro w
    rw [show gridDFT y k - w • gridDFT y k = (1 - w) • gridDFT y k by rw [sub_smul, one_smul],
      norm_smul, norm_sub_rev]
  have hrot := norm_subRot_le q hq α hr0 hr
  -- D₊ = (y - τ₊y) + (I - O)(τ₊y)
  have hDp : Dp = (y - tp) + fun γ => subRot q hq (gridAngle α) (tp γ) := by
    funext γ; simp only [Dp, tp, subRot_apply, Pi.add_apply, Pi.sub_apply]; abel
  have hDm : Dm = (y - tm) + fun γ => subRot q hq (-gridAngle α) (tm γ) := by
    funext γ; simp only [Dm, tm, subRot_apply, Pi.add_apply, Pi.sub_apply, idx_sub_eq hS]; abel
  have hDs : Dp + Dm = ((2 : ℝ) • y - tp - tm) + (fun γ => subRot q hq (gridAngle α) ((tp - tm) γ)) +
      fun γ => sub2Rot q hq (gridAngle α) (tm γ) := by
    funext γ
    simp only [Dp, Dm, tp, tm, subRot_apply, sub2Rot_apply, Pi.add_apply, Pi.sub_apply, Pi.smul_apply,
      rot_sub, idx_sub_eq hS]
    module
  have hYn : 0 ≤ Y := norm_nonneg _
  refine ⟨?_, ?_, ?_⟩
  · rw [hDp, gridDFT_add, gridDFT_sub, htpF]
    refine (norm_add_le _ _).trans ?_
    rw [hsub]
    have h2 := norm_gridDFT_map_le (S := S) (subRot q hq (gridAngle α)) hr0 (fun x => (hrot x).1) tp k
    rw [htpF, norm_smul, hnu, one_mul] at h2
    nlinarith
  · rw [hDm, gridDFT_add, gridDFT_sub, htmF]
    refine (norm_add_le _ _).trans ?_
    rw [hsub]
    have h2 := norm_gridDFT_map_le (S := S) (subRot q hq (-gridAngle α)) hr0 (fun x => (hrot x).2) tm k
    rw [htmF, norm_smul, hnu', one_mul] at h2
    nlinarith
  · rw [hDs, gridDFT_add, gridDFT_add, gridDFT_sub, gridDFT_sub, gridDFT_two_smul, htpF, htmF]
    refine (norm_add3_le _ _ _).trans ?_
    have h1 : ‖(2 : ℂ) • gridDFT y k - u • gridDFT y k - u' • gridDFT y k‖ ≤ e ^ 2 * Y := by
      rw [show (2 : ℂ) • gridDFT y k - u • gridDFT y k - u' • gridDFT y k =
          ((1 - u) * (1 - u')) • gridDFT y k by
        rw [show (1 - u) * (1 - u') = 2 - u - u' by linear_combination huu, sub_smul, sub_smul],
        norm_smul, norm_mul, norm_sub_rev 1 u, norm_sub_rev 1 u']
      have := mul_le_mul hE hE' (norm_nonneg _) he0
      nlinarith
    have h2 := norm_gridDFT_map_le (S := S) (subRot q hq (gridAngle α)) hr0 (fun x => (hrot x).1)
      (tp - tm) k
    rw [gridDFT_sub, htpF, htmF, ← sub_smul, norm_smul] at h2
    have hd : ‖u - u'‖ ≤ 2 * e := by
      calc ‖u - u'‖ = ‖(u - 1) - (u' - 1)‖ := by ring_nf
        _ ≤ ‖u - 1‖ + ‖u' - 1‖ := norm_sub_le _ _
        _ ≤ 2 * e := by linarith
    have h3 := norm_gridDFT_map_le (S := S) (sub2Rot q hq (gridAngle α)) (sq_nonneg r)
      (norm_sub2Rot_le q hq α hr) tm k
    rw [htmF, norm_smul, hnu', one_mul] at h3
    have h2' : r * (‖u - u'‖ * Y) ≤ r * (2 * e * Y) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hd hYn) hr0
    have hfin : e ^ 2 * Y + r * (2 * e * Y) + r ^ 2 * Y = r ^ 2 * (1 + freqL1 k) ^ 2 * Y := by
      rw [he]; ring
    linarith

/-- TC-18a, eq:diff (l.4763-4779). The statement is the TC-18a text of the accepted interface
`shared/TC17_19_interface.lean.txt` (fce11d8c), fourth `example`, verbatim. -/
theorem tc18a_diff :
  ∀ (d q : ℕ) (hq : 2 * q ≤ d), 0 < q → ∃ C : ℝ, 0 < C ∧
    ∀ (side : Fin q → ℕ), (∀ l, 0 < side l) → ∀ (α : GridIdx side) (ρ : ℝ), 0 ≤ ρ →
    ∀ y : GridIdx side → Pos d,
      let anorm : ℕ → (GridIdx side → Pos d) → ℝ := fun j v =>
        ∑ k, Real.exp (ρ * freqL1 k) * (1 + (freqL1 k : ℝ)) ^ j * ‖gridDFT v k‖
      let r : ℝ := ‖fun l => 2 * Real.pi * (shortRep (α l) : ℝ) / (side l : ℝ)‖
      let Dp : GridIdx side → Pos d := fun γ => y γ - planeRotation q hq (gridAngle α) (y (γ + α))
      let Dm : GridIdx side → Pos d := fun γ => y γ - planeRotation q hq (-gridAngle α) (y (γ - α))
      anorm 0 Dp ≤ C * r * anorm 1 y ∧ anorm 0 Dm ≤ C * r * anorm 1 y ∧
        anorm 0 (Dp + Dm) ≤ C * r ^ 2 * anorm 2 y := by
  intro d q hq _hq0
  refine ⟨1, one_pos, ?_⟩
  intro side hside α ρ _hρ y
  dsimp only
  set r : ℝ := ‖fun l => 2 * Real.pi * (shortRep (α l) : ℝ) / (side l : ℝ)‖ with hrdef
  have hr0 : 0 ≤ r := norm_nonneg _
  have hr : ∀ l, |tang α l| ≤ r := fun l => by
    rw [← Real.norm_eq_abs]
    exact norm_le_pi_norm (fun l => 2 * Real.pi * (shortRep (α l) : ℝ) / (side l : ℝ)) l
  have hP := fun k => diff_pointwise q hq hside α hr0 hr y k
  refine ⟨?_, ?_, ?_⟩
  · rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ => ?_
    have h := (hP k).1
    have he := (Real.exp_pos (ρ * freqL1 k)).le
    calc Real.exp (ρ * freqL1 k) * (1 + (freqL1 k : ℝ)) ^ 0 * _
        ≤ Real.exp (ρ * freqL1 k) * (r * (1 + freqL1 k) * ‖gridDFT y k‖) := by
          rw [pow_zero, mul_one]; exact mul_le_mul_of_nonneg_left h he
      _ = 1 * r * (Real.exp (ρ * freqL1 k) * (1 + (freqL1 k : ℝ)) ^ 1 * ‖gridDFT y k‖) := by ring
  · rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ => ?_
    have h := (hP k).2.1
    have he := (Real.exp_pos (ρ * freqL1 k)).le
    calc Real.exp (ρ * freqL1 k) * (1 + (freqL1 k : ℝ)) ^ 0 * _
        ≤ Real.exp (ρ * freqL1 k) * (r * (1 + freqL1 k) * ‖gridDFT y k‖) := by
          rw [pow_zero, mul_one]; exact mul_le_mul_of_nonneg_left h he
      _ = 1 * r * (Real.exp (ρ * freqL1 k) * (1 + (freqL1 k : ℝ)) ^ 1 * ‖gridDFT y k‖) := by ring
  · rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ => ?_
    have h := (hP k).2.2
    have he := (Real.exp_pos (ρ * freqL1 k)).le
    calc Real.exp (ρ * freqL1 k) * (1 + (freqL1 k : ℝ)) ^ 0 * _
        ≤ Real.exp (ρ * freqL1 k) * (r ^ 2 * (1 + freqL1 k) ^ 2 * ‖gridDFT y k‖) := by
          rw [pow_zero, mul_one]; exact mul_le_mul_of_nonneg_left h he
      _ = 1 * r ^ 2 * (Real.exp (ρ * freqL1 k) * (1 + (freqL1 k : ℝ)) ^ 2 * ‖gridDFT y k‖) := by ring

end KineticRiesz.Impl.LaneA.ThClassDiff
