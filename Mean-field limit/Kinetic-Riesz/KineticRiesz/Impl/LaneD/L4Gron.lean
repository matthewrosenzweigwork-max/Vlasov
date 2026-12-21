module

public import KineticRiesz.Impl.LaneD.SingularGronwall
public import KineticRiesz.Impl.LaneD.BIneq

/-!
# lem:local, node L4 step 4b (L4Gron): the field-agnostic Gronwall closure of the order-`m` induction (lane D)

Source: proof of lem:local, l.9700-9712. For `m ≥ 4`, the B-inequality (`l4_pt` / `l4_pt_k1`, emark affine for
`k ≥ 2`) bounds `B(t)` by the top field excess `b_H` and the top flow excess `b_Z(t, ·)`. The flow excess is
controlled by `b_H` (FlowDerivInt), and `b_H ≤ c B` (FieldQuant plus L4Mol).
`gronwall_closure` closes these three inequalities with a bound `M` depending only on `(σ, c, C₀, C₁, C₂, D, K, T)`.
It mentions no field, so other chains can reuse it (lane E, rieszTMax N6-top).
Route: eliminate `b_Z`, then `b_H`, then apply `SingularGronwall.singular_gronwall`.
Hypotheses on arbitrary functions; no frozen statement.
-/

set_option autoImplicit false

public section

open MeasureTheory Set Real

namespace KineticRiesz.Impl.LaneD.L4Gron

open KineticRiesz.Impl.LaneD.SingularGronwall KineticRiesz.Impl.LaneD.BIneq

/-- `b_Z(t, r) ≤ D (1 + K T + ∫_0^t b_H)` for `r ∈ [0, t]`. -/
theorem bZ_le {bH : ℝ → ℝ} {bZ : ℝ → ℝ} {D K T t : ℝ} (hD : 0 ≤ D) (hK : 0 ≤ K)
    (ht : t ∈ Icc 0 T) (hbHc : ContinuousOn bH (Icc 0 t)) (hbH0 : ∀ r ∈ Icc 0 t, 0 ≤ bH r)
    (hbZ : ∀ r ∈ Icc 0 t, bZ r ≤ D * (1 + ∫ u in r..t, (K + bH u))) :
    ∀ r ∈ Icc 0 t, bZ r ≤ D * (1 + K * T + ∫ u in (0 : ℝ)..t, bH u) := by
  intro r hr
  refine (hbZ r hr).trans (mul_le_mul_of_nonneg_left ?_ hD)
  have hsub : Icc r t ⊆ Icc 0 t := Icc_subset_Icc hr.1 le_rfl
  have hi1 : IntervalIntegrable bH volume r t := (hbHc.mono hsub).intervalIntegrable_of_Icc hr.2
  have hi0 : IntervalIntegrable bH volume 0 r :=
    (hbHc.mono (Icc_subset_Icc le_rfl hr.2)).intervalIntegrable_of_Icc hr.1
  rw [intervalIntegral.integral_add intervalIntegrable_const hi1, intervalIntegral.integral_const,
    smul_eq_mul, ← intervalIntegral.integral_add_adjacent_intervals hi0 hi1]
  have h0r : 0 ≤ ∫ u in (0 : ℝ)..r, bH u :=
    intervalIntegral.integral_nonneg hr.1 fun u hu => hbH0 u ⟨hu.1, hu.2.trans hr.2⟩
  have hKt : (t - r) * K ≤ K * T := by nlinarith [hr.1, ht.2]
  linarith

/-- One step: at time `t`, the three inequalities give the singular Gronwall inequality for `B`. -/
theorem step_bound {σ c C0 C1 C2 D K T : ℝ} (hσ1 : σ < 1) (hc : 0 ≤ c) (hC1 : 0 ≤ C1) (hD : 0 ≤ D)
    (hK : 0 ≤ K) (hT : 0 ≤ T) {B bH : ℝ → ℝ} {bZ : ℝ → ℝ} {t : ℝ} (ht : t ∈ Icc 0 T)
    (hBc : ContinuousOn B (Icc 0 t)) (hB0 : ∀ r ∈ Icc 0 t, 0 ≤ B r)
    (hbHc : ContinuousOn bH (Icc 0 t)) (hbH0 : ∀ r ∈ Icc 0 t, 0 ≤ bH r)
    (hbHB : ∀ r ∈ Icc 0 t, bH r ≤ c * B r)
    (hbZc : ContinuousOn bZ (Icc 0 t))
    (hbZ : ∀ r ∈ Icc 0 t, bZ r ≤ D * (1 + ∫ u in r..t, (K + bH u)))
    (hBt : B t ≤ C0 + C1 * (bZ 0 + ∫ r in (0 : ℝ)..t, (bH r + bZ r)) +
      C2 * ∫ r in (0 : ℝ)..t, (1 + (t - r) ^ (-σ)) * B r) :
    B t ≤ (C0 + C1 * (D * (1 + K * T) * (1 + T))) +
      (C1 * (1 + D * (1 + T)) * c + C2) * ∫ r in (0 : ℝ)..t, (1 + (t - r) ^ (-σ)) * B r := by
  have ht0 : 0 ≤ t := ht.1
  set J : ℝ := ∫ u in (0 : ℝ)..t, bH u with hJ
  set IK : ℝ := ∫ r in (0 : ℝ)..t, (1 + (t - r) ^ (-σ)) * B r with hIK
  have hbZ' := bZ_le hD hK ht hbHc hbH0 hbZ
  have hiH : IntervalIntegrable bH volume 0 t := hbHc.intervalIntegrable_of_Icc ht0
  have hiZ : IntervalIntegrable bZ volume 0 t := hbZc.intervalIntegrable_of_Icc ht0
  have hiB : IntervalIntegrable B volume 0 t := hBc.intervalIntegrable_of_Icc ht0
  have hiK : IntervalIntegrable (fun r => (1 + (t - r) ^ (-σ)) * B r) volume 0 t :=
    intervalIntegrable_kernel_mul hσ1 hBc ht0
  have hJ0 : 0 ≤ J := intervalIntegral.integral_nonneg ht0 hbH0
  -- ∫ b_Z ≤ T D (1 + K T + J)
  have hZint : ∫ r in (0 : ℝ)..t, bZ r ≤ T * (D * (1 + K * T + J)) := by
    have h1 : ∫ r in (0 : ℝ)..t, bZ r ≤ ∫ r in (0 : ℝ)..t, D * (1 + K * T + J) :=
      intervalIntegral.integral_mono_on ht0 hiZ intervalIntegrable_const hbZ'
    rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at h1
    refine h1.trans (mul_le_mul_of_nonneg_right ht.2 (by positivity))
  -- J ≤ c IK
  have hJK : J ≤ c * IK := by
    have h1 : J ≤ ∫ r in (0 : ℝ)..t, c * B r :=
      intervalIntegral.integral_mono_on ht0 hiH (hiB.const_mul c) hbHB
    have h2 : ∫ r in (0 : ℝ)..t, B r ≤ IK := by
      refine intervalIntegral.integral_mono_on ht0 hiB hiK fun r hr => ?_
      have hp : 0 ≤ (t - r) ^ (-σ) := rpow_nonneg (by linarith [hr.2]) _
      nlinarith [hB0 r hr]
    rw [intervalIntegral.integral_const_mul] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left h2 hc)
  have hsplit : ∫ r in (0 : ℝ)..t, (bH r + bZ r) = J + ∫ r in (0 : ℝ)..t, bZ r :=
    intervalIntegral.integral_add hiH hiZ
  rw [hsplit] at hBt
  have hZ0 := hbZ' 0 ⟨le_rfl, ht0⟩
  have hsum : bZ 0 + (J + ∫ r in (0 : ℝ)..t, bZ r) ≤
      D * (1 + K * T) * (1 + T) + (1 + D * (1 + T)) * J := by
    nlinarith [hZint, hZ0]
  have hA : C1 * (bZ 0 + (J + ∫ r in (0 : ℝ)..t, bZ r)) ≤
      C1 * (D * (1 + K * T) * (1 + T)) + C1 * (1 + D * (1 + T)) * (c * IK) := by
    have hm : 0 ≤ C1 * (1 + D * (1 + T)) := by positivity
    have := mul_le_mul_of_nonneg_left hsum hC1
    nlinarith [mul_le_mul_of_nonneg_left hJK hm]
  linarith

/-- **L4Ind closure (field-agnostic).** If `B ≥ 0` satisfies, for every `t ∈ [0, T]`,
`B(t) ≤ C₀ + C₁ (b_Z(t, 0) + ∫_0^t (b_H + b_Z(t, ·))) + C₂ ∫_0^t (1 + (t - r)^{-σ}) B(r) dr`,
with `b_Z(t, r) ≤ D (1 + ∫_r^t (K + b_H))` and `0 ≤ b_H ≤ c B`, then `B ≤ M` on `[0, T]`.
`M` depends only on `(σ, c, C₀, C₁, C₂, D, K, T)`. -/
theorem gronwall_closure {σ : ℝ} (hσ1 : σ < 1) {c C0 C1 C2 D K T : ℝ} (hc : 0 ≤ c) (hC0 : 0 ≤ C0)
    (hC1 : 0 ≤ C1) (hC2 : 0 ≤ C2) (hD : 0 ≤ D) (hK : 0 ≤ K) (hT : 0 ≤ T) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ (B bH : ℝ → ℝ) (bZ : ℝ → ℝ → ℝ),
      ContinuousOn B (Icc 0 T) → (∀ r ∈ Icc 0 T, 0 ≤ B r) →
      ContinuousOn bH (Icc 0 T) → (∀ r ∈ Icc 0 T, 0 ≤ bH r) → (∀ r ∈ Icc 0 T, bH r ≤ c * B r) →
      (∀ t ∈ Icc 0 T, ContinuousOn (bZ t) (Icc 0 t)) →
      (∀ t ∈ Icc 0 T, ∀ r ∈ Icc 0 t, bZ t r ≤ D * (1 + ∫ u in r..t, (K + bH u))) →
      (∀ t ∈ Icc 0 T, B t ≤ C0 + C1 * (bZ t 0 + ∫ r in (0 : ℝ)..t, (bH r + bZ t r)) +
        C2 * ∫ r in (0 : ℝ)..t, (1 + (t - r) ^ (-σ)) * B r) →
      ∀ t ∈ Icc 0 T, B t ≤ M := by
  set C0' : ℝ := C0 + C1 * (D * (1 + K * T) * (1 + T)) with hC0'
  set C1' : ℝ := C1 * (1 + D * (1 + T)) * c + C2 with hC1'
  have hC0'0 : 0 ≤ C0' := by positivity
  obtain ⟨γ, hγ, hG⟩ := singular_gronwall hσ1 (show 0 ≤ C1' by positivity)
  refine ⟨2 * C0' * exp (γ * T), by positivity, ?_⟩
  intro B bH bZ hBc hB0 hbHc hbH0 hbHB hbZc hbZ hBt t ht
  have hbdd : ∃ M : ℝ, ∀ t ∈ Icc 0 T, B t ≤ M := by
    obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hBc
    exact ⟨M, fun t ht => (le_abs_self _).trans (hM t ht)⟩
  have hstep : ∀ t ∈ Icc 0 T, B t ≤ C0' + C1' * ∫ u in (0 : ℝ)..t, (1 + (t - u) ^ (-σ)) * B u := by
    intro t ht
    have hsub : Icc 0 t ⊆ Icc 0 T := Icc_subset_Icc le_rfl ht.2
    exact step_bound hσ1 hc hC1 hD hK hT ht (hBc.mono hsub) (fun r hr => hB0 r (hsub hr))
      (hbHc.mono hsub) (fun r hr => hbH0 r (hsub hr)) (fun r hr => hbHB r (hsub hr)) (hbZc t ht)
      (hbZ t ht) (hBt t ht)
  have h := hG 0 T C0' B hB0 hbdd hstep t ht
  rw [sub_zero] at h
  refine h.trans (mul_le_mul_of_nonneg_left (exp_le_exp.2 ?_) (by positivity))
  exact mul_le_mul_of_nonneg_left ht.2 hγ.le

end KineticRiesz.Impl.LaneD.L4Gron
