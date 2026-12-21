module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# lem:perturb provider, piece P3a: the barrier inequality `t² M(t) ≤ 1/4 + K t²τ²/(τ²+t²)²`

Consumer: `CoreHyp.hMt` in the `lem_perturb` assembly (l.6238-6276: the kernel bound
`∫ v M(v) dv ≤ C` for `s > 0`; the split at `t_* = U r₀/√κ` for `s = 0`). Here: near the time scale `τ`
the quantity `t² M` is `O((t/τ)²)`, beyond `U τ` it is `≤ 1/4`.
-/

set_option autoImplicit false

public section
noncomputable section

namespace KineticRiesz.Impl.LaneG.Perturb

/-- Combination: small times quadratic in `t/τ`, large times below `1/4`. -/
theorem barrier_ineq_of_split {f : ℝ → ℝ} {τ U C₁ : ℝ} (hτ : 0 < τ) (hU : 0 ≤ U) (hC₁ : 0 ≤ C₁)
    (hsmall : ∀ t, |t| ≤ U * τ → f t ≤ C₁ * (t / τ) ^ 2)
    (hlarge : ∀ t, U * τ ≤ |t| → f t ≤ 1 / 4) (t : ℝ) :
    f t ≤ 1 / 4 + C₁ * (1 + U ^ 2) ^ 2 * t ^ 2 * τ ^ 2 / (τ ^ 2 + t ^ 2) ^ 2 := by
  have hnn : 0 ≤ C₁ * (1 + U ^ 2) ^ 2 * t ^ 2 * τ ^ 2 / (τ ^ 2 + t ^ 2) ^ 2 := by positivity
  rcases le_total |t| (U * τ) with h | h
  · refine (hsmall t h).trans ?_
    have ht2 : t ^ 2 ≤ U ^ 2 * τ ^ 2 := by
      have := abs_nonneg t
      calc t ^ 2 = |t| ^ 2 := (sq_abs t).symm
        _ ≤ (U * τ) ^ 2 := by gcongr
        _ = U ^ 2 * τ ^ 2 := by ring
    have hden : 0 < τ ^ 2 + t ^ 2 := by positivity
    have key : C₁ * (t / τ) ^ 2 ≤ C₁ * (1 + U ^ 2) ^ 2 * t ^ 2 * τ ^ 2 / (τ ^ 2 + t ^ 2) ^ 2 := by
      rw [div_pow, le_div_iff₀ (by positivity)]
      have h1 : (τ ^ 2 + t ^ 2) ^ 2 ≤ (τ ^ 2 * (1 + U ^ 2)) ^ 2 := by
        have : τ ^ 2 + t ^ 2 ≤ τ ^ 2 * (1 + U ^ 2) := by nlinarith
        gcongr
      have hτ2 : 0 < τ ^ 2 := by positivity
      rw [mul_div_assoc', div_mul_eq_mul_div, div_le_iff₀ hτ2]
      have : 0 ≤ C₁ * t ^ 2 := by positivity
      nlinarith [mul_le_mul_of_nonneg_left h1 this]
    linarith
  · linarith [hlarge t h]

/-- `s > 0`: `C' t² ℓ^s (ℓ+|t|)^{-(s+2)} ≤ 1/4 + K t²ℓ²/(ℓ²+t²)²`, `K` independent of `ℓ`. -/
theorem barrier_ineq_pos {s C' : ℝ} (hs : 0 < s) (hC' : 0 ≤ C') :
    ∃ K, 0 ≤ K ∧ ∀ ℓ > 0, ∀ t : ℝ,
      C' * t ^ 2 * ℓ ^ s * (ℓ + |t|) ^ (-(s + 2)) ≤ 1 / 4 + K * t ^ 2 * ℓ ^ 2 / (ℓ ^ 2 + t ^ 2) ^ 2 := by
  set U : ℝ := (4 * C' + 1) ^ (1 / s)
  have hU0 : 0 < U := Real.rpow_pos_of_pos (by linarith) _
  have hUs : U ^ s = 4 * C' + 1 := by
    rw [← Real.rpow_mul (by linarith), one_div_mul_cancel hs.ne', Real.rpow_one]
  refine ⟨C' * (1 + U ^ 2) ^ 2, by positivity, fun ℓ hℓ t => ?_⟩
  have ha : 0 < ℓ + |t| := by positivity
  have hsplit : (ℓ + |t|) ^ (-(s + 2)) = (ℓ + |t|) ^ (-s) / (ℓ + |t|) ^ 2 := by
    rw [show -(s + 2) = -s + (-2 : ℝ) by ring, Real.rpow_add ha, Real.rpow_neg ha.le (2 : ℝ),
      Real.rpow_two, div_eq_mul_inv]
  have hratio : ℓ ^ s * (ℓ + |t|) ^ (-s) = (ℓ / (ℓ + |t|)) ^ s := by
    rw [Real.div_rpow hℓ.le ha.le, Real.rpow_neg ha.le, div_eq_mul_inv]
  have ht2 : t ^ 2 ≤ (ℓ + |t|) ^ 2 := by
    rw [← sq_abs t]; gcongr; linarith
  refine barrier_ineq_of_split (f := fun t => C' * t ^ 2 * ℓ ^ s * (ℓ + |t|) ^ (-(s + 2)))
    hℓ hU0.le hC' (fun t ht => ?_) (fun t ht => ?_) t
  · -- small times: `(ℓ+|t|)^{-(s+2)} ≤ ℓ^{-(s+2)}`
    have ha' : 0 < ℓ + |t| := by positivity
    have h1 : (ℓ + |t|) ^ (-(s + 2)) ≤ ℓ ^ (-(s + 2)) :=
      Real.rpow_le_rpow_of_nonpos hℓ (by linarith [abs_nonneg t]) (by linarith)
    have h2 : ℓ ^ s * ℓ ^ (-(s + 2)) = (ℓ ^ 2)⁻¹ := by
      rw [← Real.rpow_add hℓ, show s + -(s + 2) = -(2 : ℝ) by ring, Real.rpow_neg hℓ.le,
        Real.rpow_two]
    calc C' * t ^ 2 * ℓ ^ s * (ℓ + |t|) ^ (-(s + 2))
        ≤ C' * t ^ 2 * ℓ ^ s * ℓ ^ (-(s + 2)) := by
          have : 0 ≤ C' * t ^ 2 * ℓ ^ s := by positivity
          exact mul_le_mul_of_nonneg_left h1 this
      _ = C' * (t / ℓ) ^ 2 := by
          rw [mul_assoc (C' * t ^ 2), h2, div_pow]; ring
  · -- large times: `(ℓ/(ℓ+|t|))^s ≤ U^{-s}`
    have ha' : 0 < ℓ + |t| := by positivity
    have hsplit' : (ℓ + |t|) ^ (-(s + 2)) = (ℓ + |t|) ^ (-s) / (ℓ + |t|) ^ 2 := by
      rw [show -(s + 2) = -s + (-2 : ℝ) by ring, Real.rpow_add ha', Real.rpow_neg ha'.le (2 : ℝ),
        Real.rpow_two, div_eq_mul_inv]
    have hratio' : ℓ ^ s * (ℓ + |t|) ^ (-s) = (ℓ / (ℓ + |t|)) ^ s := by
      rw [Real.div_rpow hℓ.le ha'.le, Real.rpow_neg ha'.le, div_eq_mul_inv]
    have ht2' : t ^ 2 ≤ (ℓ + |t|) ^ 2 := by
      rw [← sq_abs t]; gcongr; linarith
    have hq : ℓ / (ℓ + |t|) ≤ U⁻¹ := by
      rw [div_le_iff₀ ha', inv_mul_eq_div, le_div_iff₀ hU0]
      nlinarith
    have hq0 : 0 ≤ ℓ / (ℓ + |t|) := by positivity
    have hpow : (ℓ / (ℓ + |t|)) ^ s ≤ (4 * C' + 1)⁻¹ := by
      calc (ℓ / (ℓ + |t|)) ^ s ≤ U⁻¹ ^ s := Real.rpow_le_rpow hq0 hq hs.le
        _ = (4 * C' + 1)⁻¹ := by rw [Real.inv_rpow hU0.le, hUs]
    have hX : t ^ 2 / (ℓ + |t|) ^ 2 ≤ 1 := by
      rw [div_le_one (by positivity)]; exact ht2'
    calc C' * t ^ 2 * ℓ ^ s * (ℓ + |t|) ^ (-(s + 2))
        = C' * (t ^ 2 / (ℓ + |t|) ^ 2) * (ℓ ^ s * (ℓ + |t|) ^ (-s)) := by
          rw [hsplit']; ring
      _ ≤ C' * 1 * (4 * C' + 1)⁻¹ := by
          rw [hratio']
          gcongr
      _ ≤ 1 / 4 := by
          rw [mul_one, ← div_eq_mul_inv, div_le_iff₀ (by linarith)]; linarith

/-- `s = 0`: if `ρ ≥ c r₀ (1+|u+u₀|) √log(2+|u+u₀|)` with `u = t/τ`, `|u₀| ≤ U₁`, `κ τ² = r₀²`,
then `24 κ t²/ρ² ≤ 1/4 + K t²τ²/(τ²+t²)²`, `K` depending only on `c, U₁`. -/
theorem barrier_ineq_log {c U₁ : ℝ} (hc : 0 < c) (hU₁ : 0 ≤ U₁) :
    ∃ K, 0 ≤ K ∧ ∀ κ r₀ τ u₀ : ℝ, 0 < κ → 0 < r₀ → 0 < τ → κ * τ ^ 2 = r₀ ^ 2 → |u₀| ≤ U₁ →
      ∀ (ρ : ℝ → ℝ), (∀ t, c * r₀ * ((1 + |t / τ + u₀|) *
          Real.sqrt (Real.log (2 + |t / τ + u₀|))) ≤ ρ t) →
      ∀ t, 24 * κ * t ^ 2 / ρ t ^ 2 ≤ 1 / 4 + K * t ^ 2 * τ ^ 2 / (τ ^ 2 + t ^ 2) ^ 2 := by
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set c₀ : ℝ := c * Real.sqrt (Real.log 2)
  have hc₀ : 0 < c₀ := by positivity
  set U : ℝ := max (2 * U₁ + 1) (2 * Real.exp (384 / c ^ 2))
  have hU : 0 ≤ U := le_trans (by linarith) (le_max_left _ _)
  refine ⟨24 / c₀ ^ 2 * (1 + U ^ 2) ^ 2, by positivity, ?_⟩
  intro κ r₀ τ u₀ hκ hr₀ hτ hκτ hu₀ ρ hρ t
  have hlow : ∀ t, c₀ * r₀ ≤ ρ t := by
    intro t
    refine le_trans ?_ (hρ t)
    have h1 : Real.sqrt (Real.log 2) ≤ Real.sqrt (Real.log (2 + |t / τ + u₀|)) :=
      Real.sqrt_le_sqrt (Real.log_le_log (by norm_num) (by linarith [abs_nonneg (t / τ + u₀)]))
    have h2 : Real.sqrt (Real.log 2) ≤ (1 + |t / τ + u₀|) * Real.sqrt (Real.log (2 + |t / τ + u₀|)) := by
      have := Real.sqrt_nonneg (Real.log (2 + |t / τ + u₀|))
      nlinarith [abs_nonneg (t / τ + u₀)]
    calc c₀ * r₀ = c * r₀ * Real.sqrt (Real.log 2) := by ring
      _ ≤ _ := by gcongr
  refine barrier_ineq_of_split (f := fun t => 24 * κ * t ^ 2 / ρ t ^ 2) hτ hU (by positivity)
    (fun t _ => ?_) (fun t ht => ?_) t
  · have hρ0 : 0 < c₀ * r₀ := by positivity
    have := hlow t
    calc 24 * κ * t ^ 2 / ρ t ^ 2 ≤ 24 * κ * t ^ 2 / (c₀ * r₀) ^ 2 := by
          gcongr
      _ = 24 / c₀ ^ 2 * (t / τ) ^ 2 := by
          rw [mul_pow, ← hκτ]; field_simp
  · have hu : U * τ ≤ |t| := ht
    set u := t / τ
    have hut : |u| = |t| / τ := by rw [abs_div, abs_of_pos hτ]
    have hUu : U ≤ |u| := by rw [hut, le_div_iff₀ hτ]; exact hu
    have hU1 : 2 * U₁ + 1 ≤ |u| := (le_max_left _ _).trans hUu
    have hUe : 2 * Real.exp (384 / c ^ 2) ≤ |u| := (le_max_right _ _).trans hUu
    have hv : |u| / 2 ≤ |u + u₀| := by
      have := abs_sub_abs_le_abs_sub u (-u₀)
      rw [sub_neg_eq_add, abs_neg] at this
      linarith
    have hlog : 384 / c ^ 2 ≤ Real.log (2 + |u + u₀|) := by
      rw [Real.le_log_iff_exp_le (by positivity)]
      linarith
    have hsq : Real.sqrt (Real.log (2 + |u + u₀|)) ^ 2 = Real.log (2 + |u + u₀|) :=
      Real.sq_sqrt (le_trans (by positivity) hlog)
    have hρt := hρ t
    have hpos : 0 < c * r₀ * ((1 + |u + u₀|) * Real.sqrt (Real.log (2 + |u + u₀|))) := by
      have : 0 < Real.sqrt (Real.log (2 + |u + u₀|)) :=
        Real.sqrt_pos.2 (lt_of_lt_of_le (by positivity) hlog)
      positivity
    have ht' : t = u * τ := by simp only [u]; field_simp
    calc 24 * κ * t ^ 2 / ρ t ^ 2
        ≤ 24 * κ * t ^ 2 / (c * r₀ * ((1 + |u + u₀|) * Real.sqrt (Real.log (2 + |u + u₀|)))) ^ 2 := by
          gcongr
      _ = 24 * u ^ 2 / (c ^ 2 * (1 + |u + u₀|) ^ 2 * Real.log (2 + |u + u₀|)) := by
          rw [ht']; simp only [mul_pow]; rw [hsq, ← hκτ]
          have : 0 < Real.log (2 + |u + u₀|) := lt_of_lt_of_le (by positivity) hlog
          field_simp
      _ ≤ 1 / 4 := by
          have hL : 0 < Real.log (2 + |u + u₀|) := lt_of_lt_of_le (by positivity) hlog
          rw [div_le_iff₀ (by positivity)]
          have h1 : u ^ 2 ≤ 4 * (1 + |u + u₀|) ^ 2 := by
            rw [← sq_abs u]; nlinarith [abs_nonneg (u + u₀)]
          have h2 : 384 ≤ c ^ 2 * Real.log (2 + |u + u₀|) := by
            rw [div_le_iff₀ (by positivity)] at hlog; linarith
          nlinarith [sq_nonneg (1 + |u + u₀|)]

end KineticRiesz.Impl.LaneG.Perturb
