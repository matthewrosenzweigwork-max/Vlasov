module

public import KineticRiesz.Impl.LaneG.FailFiv5Chart
public import KineticRiesz.Impl.LaneD.PairI1M0

/-!
# th:failure (iv), Fiv5 node [B3] (Lane S): the Householder frame and the chart inversion algebra

Source l.6510-6528 (eq:vars: `w = p n_σ`, `n_∓ = -cos 2θ n_σ + sin 2θ ω`, `ω ⊥ n_σ` from a frame of `n_σ^⊥`).

* `hhFrame e n` is the reflection in `(n + e)^⊥` (the identity if `n + e = 0`): linear, involutive, isometric
  (`hhLIE`), with `hhFrame e n e = -n` for unit `n, e`, `n + e ≠ 0`.
* Group-0 coordinates of a pair parameter `q = (p, n₋, n₊, u₀)` at the endpoint `σ`: `nSig` (`n_σ`), `nOth` (`n_∓`),
  `wOf = p n_σ`, `nPP = H_{n_σ} n_∓` (the frame-free coordinate of `n_∓`), and the inverse map `qOf`.
* `Fcap e b c = cos 2θ(b) e + sin 2θ(b) c`: then `n_∓(chartK σ e b u₀ c w) = H_{n_σ}(Fcap e b c)`, hence
  `qParam 0 (chartK σ e b u₀ c w) = qOf e σ w (Fcap e b c) u₀` (`qParam_chartK`).

Author S; reviewer B.
-/

set_option autoImplicit false

@[expose] public section
noncomputable section

namespace KineticRiesz.Impl.LaneS.B3

open Set KineticRiesz KineticRiesz.LaneG KineticRiesz.Impl.LaneG.FailEnt KineticRiesz.Impl.LaneD.PairInverse

variable {d : ℕ}

/-! ### The reflection `hhFrame e n` -/

theorem hhFrame_add (e n v v' : Pos d) : hhFrame e n (v + v') = hhFrame e n v + hhFrame e n v' := by
  unfold hhFrame
  rw [inner_add_right, mul_add, add_div, add_smul]
  abel

theorem hhFrame_smul (e n : Pos d) (t : ℝ) (v : Pos d) : hhFrame e n (t • v) = t • hhFrame e n v := by
  unfold hhFrame
  rw [real_inner_smul_right, smul_sub, smul_smul]
  congr 2
  ring

/-- `hhFrame e n` as a linear map. -/
def hhLin (e n : Pos d) : Pos d →ₗ[ℝ] Pos d where
  toFun := hhFrame e n
  map_add' := hhFrame_add e n
  map_smul' := hhFrame_smul e n

theorem inner_hhFrame_self (e n v : Pos d) :
    inner ℝ (n + e) (hhFrame e n v) = -inner ℝ (n + e) v := by
  unfold hhFrame
  rcases eq_or_ne (n + e) 0 with h | h
  · simp [h]
  · have hn : ‖n + e‖ ≠ 0 := norm_ne_zero_iff.2 h
    rw [inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq]
    field_simp
    ring

theorem hhFrame_hhFrame (e n v : Pos d) : hhFrame e n (hhFrame e n v) = v := by
  have h := inner_hhFrame_self e n v
  calc hhFrame e n (hhFrame e n v)
      = hhFrame e n v - ((2 * inner ℝ (n + e) (hhFrame e n v)) / ‖n + e‖ ^ 2) • (n + e) := rfl
    _ = v := by
      rw [h]; unfold hhFrame
      rw [mul_neg, neg_div, neg_smul, sub_neg_eq_add, sub_add_cancel]

theorem norm_hhFrame (e n v : Pos d) : ‖hhFrame e n v‖ = ‖v‖ := by
  unfold hhFrame
  rcases eq_or_ne (n + e) 0 with h | h
  · simp [h]
  · have hn : ‖n + e‖ ≠ 0 := norm_ne_zero_iff.2 h
    have hsq : ‖v - ((2 * inner ℝ (n + e) v) / ‖n + e‖ ^ 2) • (n + e)‖ ^ 2 = ‖v‖ ^ 2 := by
      rw [@norm_sub_sq_real, norm_smul, real_inner_smul_right, Real.norm_eq_abs, mul_pow, sq_abs,
        real_inner_comm]
      field_simp
      ring
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 hsq

/-- `hhFrame e n` as a linear isometry equivalence (an involution). -/
def hhLIE (e n : Pos d) : Pos d ≃ₗᵢ[ℝ] Pos d where
  toLinearEquiv := LinearEquiv.ofInvolutive (hhLin e n) (hhFrame_hhFrame e n)
  norm_map' := norm_hhFrame e n

theorem hhLIE_apply (e n v : Pos d) : hhLIE e n v = hhFrame e n v := rfl

theorem inner_hhFrame_hhFrame (e n v v' : Pos d) :
    inner ℝ (hhFrame e n v) (hhFrame e n v') = inner ℝ v v' :=
  (hhLIE e n).inner_map_map v v'

theorem inner_hhFrame_left (e n v v' : Pos d) :
    inner ℝ (hhFrame e n v) v' = inner ℝ v (hhFrame e n v') := by
  conv_lhs => rw [← hhFrame_hhFrame e n v']
  exact inner_hhFrame_hhFrame e n v (hhFrame e n v')

theorem hhFrame_e {e n : Pos d} (he : ‖e‖ = 1) (hn : ‖n‖ = 1) (hne : n + e ≠ 0) :
    hhFrame e n e = -n := by
  have hu : ‖n + e‖ ^ 2 = 2 * (inner ℝ n e + 1) := by
    rw [@norm_add_sq_real, hn, he]; ring
  have hin : inner ℝ (n + e) e = inner ℝ n e + 1 := by
    rw [inner_add_left, real_inner_self_eq_norm_sq, he]; ring
  have hpos : inner ℝ n e + 1 ≠ 0 := by
    intro h0
    have : ‖n + e‖ ^ 2 = 0 := by rw [hu, h0, mul_zero]
    exact hne (norm_eq_zero.1 (pow_eq_zero_iff (two_ne_zero)|>.1 this))
  unfold hhFrame
  rw [hin, hu, show 2 * (inner ℝ n e + 1) / (2 * (inner ℝ n e + 1)) = (1 : ℝ) from
    div_self (mul_ne_zero two_ne_zero hpos), one_smul]
  abel

theorem hhFrame_n {e n : Pos d} (he : ‖e‖ = 1) (hn : ‖n‖ = 1) (hne : n + e ≠ 0) :
    hhFrame e n n = -e := by
  calc hhFrame e n n = -(hhFrame e n ((-1 : ℝ) • n)) := by rw [hhFrame_smul, neg_one_smul, neg_neg]
    _ = -(hhFrame e n (hhFrame e n e)) := by rw [hhFrame_e he hn hne, neg_one_smul]
    _ = -e := by rw [hhFrame_hhFrame]

theorem add_ne_zero_of_cap {e n : Pos d} (he : ‖e‖ = 1) (hcap : ‖n - e‖ ≤ 1 / 2) : n + e ≠ 0 := by
  intro h
  have : n - e = -(2 : ℝ) • e := by
    rw [show n = -e from eq_neg_of_add_eq_zero_left h]; module
  rw [this, norm_smul, he] at hcap
  norm_num at hcap

/-! ### Group-0 coordinates -/

/-- `n_σ`: `n₊` at the outgoing endpoint (`σ = 1`), else `n₋`. -/
def nSig (σ : ℝ) (q : ℝ × Pos d × Pos d × ℝ) : Pos d := if σ = 1 then q.2.2.1 else q.2.1

/-- `n_∓`: the other direction. -/
def nOth (σ : ℝ) (q : ℝ × Pos d × Pos d × ℝ) : Pos d := if σ = 1 then q.2.1 else q.2.2.1

/-- `w = p n_σ`. -/
def wOf (σ : ℝ) (q : ℝ × Pos d × Pos d × ℝ) : Pos d := q.1 • nSig σ q

/-- The frame-free coordinate `H_{n_σ} n_∓` of `n_∓`. -/
def nPP (e : Pos d) (σ : ℝ) (q : ℝ × Pos d × Pos d × ℝ) : Pos d :=
  hhFrame e (‖wOf σ q‖⁻¹ • wOf σ q) (nOth σ q)

/-- The pair parameter with `w = p n_σ`, `n_∓ = H_{n_σ} m`, and `u₀`. -/
def qOf (e : Pos d) (σ : ℝ) (w m : Pos d) (u : ℝ) : ℝ × Pos d × Pos d × ℝ :=
  (‖w‖, if σ = 1 then hhFrame e (‖w‖⁻¹ • w) m else ‖w‖⁻¹ • w,
    if σ = 1 then ‖w‖⁻¹ • w else hhFrame e (‖w‖⁻¹ • w) m, u)

/-- `cos 2θ(b) e + sin 2θ(b) c`. -/
def Fcap (e : Pos d) (b : ℝ) (c : Pos d) : Pos d :=
  Real.cos (2 * pairTheta 0 b) • e + Real.sin (2 * pairTheta 0 b) • c

theorem norm_wOf {σ : ℝ} {q : ℝ × Pos d × Pos d × ℝ} (hp : 0 < q.1) (hn : ‖nSig σ q‖ = 1) :
    ‖wOf σ q‖ = q.1 := by
  rw [wOf, norm_smul, hn, mul_one, Real.norm_of_nonneg hp.le]

theorem dir_wOf {σ : ℝ} {q : ℝ × Pos d × Pos d × ℝ} (hp : 0 < q.1) (hn : ‖nSig σ q‖ = 1) :
    ‖wOf σ q‖⁻¹ • wOf σ q = nSig σ q := by
  rw [norm_wOf hp hn, wOf, smul_smul, inv_mul_cancel₀ hp.ne', one_smul]

theorem qOf_wOf (e : Pos d) (σ : ℝ) {q : ℝ × Pos d × Pos d × ℝ} (hp : 0 < q.1)
    (hn : ‖nSig σ q‖ = 1) : qOf e σ (wOf σ q) (nPP e σ q) q.2.2.2 = q := by
  have h1 := norm_wOf hp hn
  have h2 := dir_wOf hp hn
  simp only [qOf, nPP, h2, hhFrame_hhFrame]
  rw [h1]
  obtain ⟨p, a, b, u⟩ := q
  unfold nSig nOth
  split_ifs <;> rfl

theorem wOf_qOf (e : Pos d) (σ : ℝ) {w : Pos d} (hw : w ≠ 0) (m : Pos d) (u : ℝ) :
    wOf σ (qOf e σ w m u) = w := by
  have hw' : ‖w‖ ≠ 0 := norm_ne_zero_iff.2 hw
  unfold wOf nSig qOf
  split_ifs <;> simp only [smul_smul, mul_inv_cancel₀ hw', one_smul]

theorem nPP_qOf (e : Pos d) (σ : ℝ) {w : Pos d} (hw : w ≠ 0) (m : Pos d) (u : ℝ) :
    nPP e σ (qOf e σ w m u) = m := by
  unfold nPP
  rw [wOf_qOf e σ hw]
  unfold nOth qOf
  split_ifs <;> simp only [hhFrame_hhFrame]

/-! ### The chart parameter -/

theorem nOth_chartK {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) (e : Pos d) (b u₀ : ℝ) (c w : Pos d) :
    nOth σ (qParam 0 (chartK σ e b u₀ c w)) =
      -Real.cos (2 * pairTheta 0 b) • (‖w‖⁻¹ • w) +
        Real.sin (2 * pairTheta 0 b) • hhFrame e (‖w‖⁻¹ • w) c := by
  have hc2 := Real.cos_two_mul' (pairTheta 0 b)
  have hs2 := Real.sin_two_mul (pairTheta 0 b)
  have h := Real.cos_sq_add_sin_sq (pairTheta 0 b)
  rcases hσ with rfl | rfl
  · simp only [nOth, ite_true, qParam, pairNMinus, chartK, hc2, hs2]
    rw [show ‖w‖⁻¹ • w = (Real.cos (pairTheta 0 b) ^ 2 + Real.sin (pairTheta 0 b) ^ 2) • (‖w‖⁻¹ • w) by
      rw [h, one_smul]]
    module
  · simp only [nOth, show ((-1 : ℝ) = 1) = False by norm_num, ite_false, qParam, pairNPlus, chartK,
      hc2, hs2]
    rw [show ‖w‖⁻¹ • w = (Real.cos (pairTheta 0 b) ^ 2 + Real.sin (pairTheta 0 b) ^ 2) • (‖w‖⁻¹ • w) by
      rw [h, one_smul]]
    module

theorem nSig_chartK {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) (e : Pos d) (b u₀ : ℝ) (c w : Pos d) :
    nSig σ (qParam 0 (chartK σ e b u₀ c w)) = ‖w‖⁻¹ • w := by
  rcases hσ with rfl | rfl
  · simp only [nSig, ite_true, qParam]; exact pairNPlus_chartK e b u₀ c w
  · simp only [nSig, show ((-1 : ℝ) = 1) = False by norm_num, ite_false, qParam]
    exact pairNMinus_chartK e b u₀ c w

theorem hhFrame_Fcap {e n : Pos d} (he : ‖e‖ = 1) (hn : ‖n‖ = 1) (hne : n + e ≠ 0) (b : ℝ) (c : Pos d) :
    hhFrame e n (Fcap e b c) =
      -Real.cos (2 * pairTheta 0 b) • n + Real.sin (2 * pairTheta 0 b) • hhFrame e n c := by
  rw [Fcap, hhFrame_add, hhFrame_smul, hhFrame_smul, hhFrame_e he hn hne, smul_neg, neg_smul]

theorem qParam_chartK {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) {e : Pos d} (he : ‖e‖ = 1) (b u₀ : ℝ) (c : Pos d)
    {w : Pos d} (hw : w ≠ 0) (hne : ‖w‖⁻¹ • w + e ≠ 0) :
    qParam 0 (chartK σ e b u₀ c w) = qOf e σ w (Fcap e b c) u₀ := by
  have hn1 : ‖‖w‖⁻¹ • w‖ = 1 := by
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 hw)]
  have hS := nSig_chartK hσ e b u₀ c w
  have hO := nOth_chartK hσ e b u₀ c w
  rw [← hhFrame_Fcap he hn1 hne] at hO
  have h1 : (qParam 0 (chartK σ e b u₀ c w)).1 = ‖w‖ := rfl
  have h4 : (qParam 0 (chartK σ e b u₀ c w)).2.2.2 = u₀ := rfl
  rcases hσ with rfl | rfl
  · simp only [nSig, nOth, ite_true] at hS hO
    simp only [qOf, ite_true]
    exact Prod.ext h1 (Prod.ext hO (Prod.ext hS h4))
  · simp only [nSig, nOth, show ((-1 : ℝ) = 1) = False by norm_num, ite_false] at hS hO
    simp only [qOf, show ((-1 : ℝ) = 1) = False by norm_num, ite_false]
    exact Prod.ext h1 (Prod.ext hS (Prod.ext hO h4))

/-- The frame vectors of `chartK` are orthonormal (unit `c ⊥ e`, `w ≠ 0` in the cap). -/
theorem frame_chartK {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) {e : Pos d} (he : ‖e‖ = 1) (b u₀ : ℝ) {c w : Pos d}
    (hc : ‖c‖ = 1) (hce : inner ℝ c e = 0) (hw : w ≠ 0) (hne : ‖w‖⁻¹ • w + e ≠ 0) :
    ‖(chartK σ e b u₀ c w).2.2.1‖ = 1 ∧ ‖(chartK σ e b u₀ c w).2.2.2.1‖ = 1 ∧
      inner ℝ (chartK σ e b u₀ c w).2.2.1 (chartK σ e b u₀ c w).2.2.2.1 = 0 := by
  set n := ‖w‖⁻¹ • w with hn
  have hn1 : ‖n‖ = 1 := by
    rw [hn, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 hw)]
  set ω := hhFrame e n c
  have hω : ‖ω‖ = 1 := by rw [norm_hhFrame, hc]
  have hωn : inner ℝ ω n = 0 := by
    rw [inner_hhFrame_left, hhFrame_n he hn1 hne, inner_neg_right, hce, neg_zero]
  have hnω : inner ℝ n ω = 0 := by rw [real_inner_comm]; exact hωn
  have hσ2 : σ ^ 2 = 1 := by rcases hσ with rfl | rfl <;> norm_num
  set C := Real.cos (pairTheta 0 b)
  set S := Real.sin (pairTheta 0 b)
  have hCS : C ^ 2 + S ^ 2 = 1 := Real.cos_sq_add_sin_sq _
  have hnn : inner ℝ n n = 1 := by rw [real_inner_self_eq_norm_sq, hn1, one_pow]
  have hωω : inner ℝ ω ω = 1 := by rw [real_inner_self_eq_norm_sq, hω, one_pow]
  have hA : (chartK σ e b u₀ c w).2.2.1 = σ • (C • n - S • ω) := rfl
  have hB : (chartK σ e b u₀ c w).2.2.2.1 = S • n + C • ω := rfl
  have nsq : ∀ v : Pos d, inner ℝ v v = 1 → ‖v‖ = 1 := fun v hv => by
    rw [real_inner_self_eq_norm_sq] at hv
    exact (sq_eq_sq₀ (norm_nonneg v) zero_le_one).1 (by rw [one_pow]; exact hv)
  refine ⟨nsq _ ?_, nsq _ ?_, ?_⟩
  · rw [hA]
    simp only [inner_smul_left, inner_smul_right, inner_sub_left, inner_sub_right, hnn, hωω, hnω, hωn,
      RCLike.conj_to_real]
    linear_combination σ ^ 2 * hCS + hσ2
  · rw [hB]
    simp only [inner_smul_left, inner_smul_right, inner_add_left, inner_add_right, hnn, hωω, hnω, hωn,
      RCLike.conj_to_real]
    linear_combination hCS
  · rw [hA, hB]
    simp only [inner_smul_left, inner_smul_right, inner_add_right, inner_sub_left, hnn, hωω, hnω, hωn,
      RCLike.conj_to_real]
    ring

end KineticRiesz.Impl.LaneS.B3
