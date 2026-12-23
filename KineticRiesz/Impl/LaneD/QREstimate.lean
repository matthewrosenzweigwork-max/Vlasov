module

public import KineticRiesz.Impl.LaneD.QInverse
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Topology.Order.Compact

/-!
# lem:local, node L2a: estimates for `Q_u = D_v X_{u,t}` and `R_u = D_v² X_{u,t}` (lane D)

Source: proof of lem:local, l.9681-9697. Twice integrating the characteristic equations gives
`Q_u = -τ I + λ ∫_u^t (r-u) ∇F_r(X_{r,t}) Q_r dr` and
`R_u = λ ∫_u^t (r-u) (∇F_r(X_{r,t}) R_r + ∇²F_r(X_{r,t})[Q_r,Q_r]) dr`, `τ = t - u`. If `C|λ|Mτ²` is small,
`‖Q_u⁻¹‖ ≤ 2/τ` and `‖D_v Q_u⁻¹‖ ≤ ‖Q_u⁻¹‖² ‖R_u‖ ≤ C|λ|Mτ²`.

Here the identities are hypotheses on arbitrary continuous functions (no flow is involved):

* `norm_Q_le`: if `|λ| M τ² ≤ 1/2`, then `‖Q_r‖ ≤ 2τ` on `[u,t]` and `‖Q_u + τ I‖ ≤ |λ| M τ³`;
* `norm_R_le`: if `|λ| M τ² ≤ 1/2` and `‖S_r‖ ≤ σ`, then `‖R_r‖ ≤ |λ| σ τ²` on `[u,t]`;
* `Q_inverse_bounds`: `Q_u` is invertible, `‖Q_u⁻¹‖ ≤ 2/τ`, and the derivative of `Q⁻¹` is at most
  `‖Q_u⁻¹‖² ‖DQ‖`.

The supremum is taken over `[u,t]` itself, which gives the powers of `τ` of the source.
Proof-internal helpers; no frozen statement.
-/

set_option autoImplicit false

public section

open MeasureTheory Set Filter Topology intervalIntegral

namespace KineticRiesz.Impl.LaneD.QREstimate

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- `∫_r^t (x - r) dx = (t - r)² / 2`. -/
theorem integral_sub_left (r t : ℝ) : ∫ x in r..t, (x - r) = (t - r) ^ 2 / 2 := by
  rw [intervalIntegral.integral_comp_sub_right (fun x => x) r, integral_id]
  ring

/-- The norm of a weighted integral `∫_r^t (x - r) • φ x` with `‖φ‖ ≤ c` on `(r, t]`. -/
theorem norm_integral_weight_le {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {r t c : ℝ} (hrt : r ≤ t) {φ : ℝ → G} (hφ : ∀ x ∈ Ioc r t, ‖φ x‖ ≤ c) :
    ‖∫ x in r..t, (x - r) • φ x‖ ≤ c * ((t - r) ^ 2 / 2) := by
  have hb : IntervalIntegrable (fun x => c * (x - r)) volume r t :=
    (continuous_const.mul (continuous_id.sub continuous_const)).intervalIntegrable _ _
  calc ‖∫ x in r..t, (x - r) • φ x‖ ≤ ∫ x in r..t, c * (x - r) := by
        refine norm_integral_le_of_norm_le hrt (ae_of_all _ fun x hx => ?_) hb
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by linarith [hx.1])]
        have := hφ x hx
        nlinarith [hx.1]
    _ = c * ((t - r) ^ 2 / 2) := by
        rw [intervalIntegral.integral_const_mul, integral_sub_left]

/-- A continuous function on `[u,t]` attains the maximum of its norm. -/
theorem exists_max_norm {G : Type*} [NormedAddCommGroup G] {u t : ℝ} (hut : u ≤ t)
    {W : ℝ → G} (hW : ContinuousOn W (Icc u t)) :
    ∃ P, 0 ≤ P ∧ ∀ r ∈ Icc u t, ‖W r‖ ≤ P ∧ ∃ r₀ ∈ Icc u t, ‖W r₀‖ = P := by
  obtain ⟨r₀, hr₀, hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.2 hut) hW.norm
  exact ⟨‖W r₀‖, norm_nonneg _, fun r hr => ⟨hmax hr, r₀, hr₀, rfl⟩⟩

/-- Bounds for `Q`. -/
theorem norm_Q_le {u t lam M : ℝ} (hut : u ≤ t) (hM : 0 ≤ M)
    (hsmall : |lam| * M * (t - u) ^ 2 ≤ 1 / 2)
    {Q N : ℝ → E →L[ℝ] E} (hQc : ContinuousOn Q (Icc u t)) (hN : ∀ r ∈ Icc u t, ‖N r‖ ≤ M)
    (hQ : ∀ r ∈ Icc u t, Q r = -((t - r) • (1 : E →L[ℝ] E)) +
      lam • ∫ x in r..t, (x - r) • ((N x).comp (Q x))) :
    (∀ r ∈ Icc u t, ‖Q r‖ ≤ 2 * (t - u)) ∧
      ‖Q u + (t - u) • (1 : E →L[ℝ] E)‖ ≤ |lam| * M * (t - u) ^ 3 := by
  set τ := t - u with hτ
  have hτ0 : 0 ≤ τ := by linarith
  obtain ⟨P, hP0, hP⟩ := exists_max_norm hut hQc
  have h1 : ‖(1 : E →L[ℝ] E)‖ ≤ 1 := ContinuousLinearMap.norm_id_le
  -- the deviation from `-(t-r) I` at a point `r`, given a sup bound `P'` on `[r,t]`
  have hdev : ∀ r ∈ Icc u t, ∀ P' : ℝ, (∀ x ∈ Icc r t, ‖Q x‖ ≤ P') →
      ‖Q r + (t - r) • (1 : E →L[ℝ] E)‖ ≤ |lam| * (M * P') * ((t - r) ^ 2 / 2) := by
    intro r hr P' hP'
    have hrt : r ≤ t := hr.2
    have e : Q r + (t - r) • (1 : E →L[ℝ] E) =
        lam • ∫ x in r..t, (x - r) • ((N x).comp (Q x)) := by
      rw [hQ r hr]; abel
    rw [e, norm_smul, Real.norm_eq_abs, mul_assoc]
    refine mul_le_mul_of_nonneg_left (norm_integral_weight_le hrt fun x hx => ?_) (abs_nonneg _)
    have hxI : x ∈ Icc u t := ⟨by linarith [hr.1, hx.1], hx.2⟩
    calc ‖(N x).comp (Q x)‖ ≤ ‖N x‖ * ‖Q x‖ := ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ M * P' := mul_le_mul (hN x hxI) (hP' x ⟨hx.1.le, hx.2⟩) (norm_nonneg _) hM
  -- the maximum is at most `τ + |λ| M P τ² / 2`, hence `P ≤ 2τ`
  have hPle : P ≤ 2 * τ := by
    obtain ⟨-, r₀, hr₀, hPr⟩ := hP u ⟨le_rfl, hut⟩
    have hd := hdev r₀ hr₀ P fun x hx => (hP x ⟨hr₀.1.trans hx.1, hx.2⟩).1
    have hq : ‖Q r₀‖ ≤ (t - r₀) + |lam| * (M * P) * ((t - r₀) ^ 2 / 2) := by
      have htri : ‖Q r₀‖ ≤ ‖Q r₀ + (t - r₀) • (1 : E →L[ℝ] E)‖ + ‖(t - r₀) • (1 : E →L[ℝ] E)‖ := by
        calc ‖Q r₀‖ = ‖(Q r₀ + (t - r₀) • (1 : E →L[ℝ] E)) - (t - r₀) • (1 : E →L[ℝ] E)‖ := by
              congr 1; abel
          _ ≤ _ := norm_sub_le _ _
      have hs : ‖(t - r₀) • (1 : E →L[ℝ] E)‖ ≤ t - r₀ := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by linarith [hr₀.2])]
        nlinarith [hr₀.2]
      linarith
    have hr1 : t - r₀ ≤ τ := by linarith [hr₀.1]
    have hr0 : 0 ≤ t - r₀ := by linarith [hr₀.2]
    have hsq : (t - r₀) ^ 2 ≤ τ ^ 2 := pow_le_pow_left₀ hr0 hr1 2
    have hK : 0 ≤ |lam| * M := mul_nonneg (abs_nonneg _) hM
    have : P ≤ τ + (|lam| * M * τ ^ 2) / 2 * P := by
      rw [← hPr]
      calc ‖Q r₀‖ ≤ (t - r₀) + |lam| * (M * P) * ((t - r₀) ^ 2 / 2) := hq
        _ ≤ τ + |lam| * (M * P) * (τ ^ 2 / 2) := by
            gcongr
        _ = τ + (|lam| * M * τ ^ 2) / 2 * (‖Q r₀‖) := by rw [hPr]; ring
    nlinarith
  refine ⟨fun r hr => (hP r hr).1.trans hPle, ?_⟩
  have hd := hdev u ⟨le_rfl, hut⟩ (2 * τ) fun x hx => (hP x hx).1.trans hPle
  calc ‖Q u + (t - u) • (1 : E →L[ℝ] E)‖ ≤ |lam| * (M * (2 * τ)) * ((t - u) ^ 2 / 2) := hd
    _ = |lam| * M * τ ^ 3 := by rw [← hτ]; ring

/-- Bounds for `R` (any normed space of values): `‖R_r‖ ≤ |λ| σ τ²` on `[u,t]`. -/
theorem norm_R_le {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] {u t lam M σ : ℝ}
    (hut : u ≤ t) (hM : 0 ≤ M) (hσ : 0 ≤ σ) (hsmall : |lam| * M * (t - u) ^ 2 ≤ 1 / 2)
    {R S : ℝ → G} {Aop : ℝ → G →L[ℝ] G} (hRc : ContinuousOn R (Icc u t))
    (hA : ∀ r ∈ Icc u t, ‖Aop r‖ ≤ M) (hS : ∀ r ∈ Icc u t, ‖S r‖ ≤ σ)
    (hR : ∀ r ∈ Icc u t, R r = lam • ∫ x in r..t, (x - r) • (Aop x (R x) + S x)) :
    ∀ r ∈ Icc u t, ‖R r‖ ≤ |lam| * σ * (t - u) ^ 2 := by
  set τ := t - u with hτ
  obtain ⟨P, hP0, hP⟩ := exists_max_norm hut hRc
  have hbound : ∀ r ∈ Icc u t, ‖R r‖ ≤ |lam| * (M * P + σ) * (τ ^ 2 / 2) := by
    intro r hr
    have hP0' : ∀ x ∈ Ioc r t, ‖Aop x (R x) + S x‖ ≤ M * P + σ := by
      intro x hx
      have hxI : x ∈ Icc u t := ⟨by linarith [hr.1, hx.1], hx.2⟩
      calc ‖Aop x (R x) + S x‖ ≤ ‖Aop x (R x)‖ + ‖S x‖ := norm_add_le _ _
        _ ≤ ‖Aop x‖ * ‖R x‖ + σ := add_le_add ((Aop x).le_opNorm _) (hS x hxI)
        _ ≤ M * P + σ := by
            have := hA x hxI
            have := (hP x hxI).1
            have := norm_nonneg (R x)
            nlinarith
    have hI := norm_integral_weight_le (G := G) (φ := fun x => Aop x (R x) + S x) hr.2 hP0'
    have hr0 : 0 ≤ t - r := by linarith [hr.2]
    have hsq : (t - r) ^ 2 ≤ τ ^ 2 := pow_le_pow_left₀ hr0 (by linarith [hr.1]) 2
    have hc0 : 0 ≤ M * P + σ := by positivity
    rw [hR r hr, norm_smul, Real.norm_eq_abs]
    calc |lam| * ‖∫ x in r..t, (x - r) • (Aop x (R x) + S x)‖
        ≤ |lam| * ((M * P + σ) * ((t - r) ^ 2 / 2)) := mul_le_mul_of_nonneg_left hI (abs_nonneg _)
      _ ≤ |lam| * ((M * P + σ) * (τ ^ 2 / 2)) := by gcongr
      _ = |lam| * (M * P + σ) * (τ ^ 2 / 2) := by ring
  have hPle : P ≤ |lam| * σ * τ ^ 2 := by
    obtain ⟨-, r₀, hr₀, hPr⟩ := hP u ⟨le_rfl, hut⟩
    have h := hbound r₀ hr₀
    rw [hPr] at h
    have hK : 0 ≤ |lam| * M := mul_nonneg (abs_nonneg _) hM
    nlinarith [abs_nonneg lam, sq_nonneg τ]
  exact fun r hr => (hP r hr).1.trans hPle

variable [CompleteSpace E]

/-- Inverse bounds for `Q_u`, `τ = t - u > 0`. -/
theorem Q_inverse_bounds {u t lam M : ℝ} (hut : u < t)
    (hsmall : |lam| * M * (t - u) ^ 2 ≤ 1 / 2) {Qu : E →L[ℝ] E}
    (hQu : ‖Qu + (t - u) • (1 : E →L[ℝ] E)‖ ≤ |lam| * M * (t - u) ^ 3) :
    IsUnit Qu ∧ ‖Ring.inverse Qu‖ ≤ 2 / (t - u) := by
  have hτ : 0 < t - u := by linarith
  refine QInverse.qinv_isUnit_norm_le hτ (hQu.trans ?_)
  have : |lam| * M * (t - u) ^ 3 = (|lam| * M * (t - u) ^ 2) * (t - u) := by ring
  rw [this]
  nlinarith

/-- `‖D(Q⁻¹)‖ ≤ ‖Q_u⁻¹‖² ‖DQ‖ ≤ (2/τ)² ‖DQ‖`. -/
theorem norm_fderiv_Q_inverse_le {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {Q : X → E →L[ℝ] E} {DQ : X →L[ℝ] E →L[ℝ] E} {x : X} {τ : ℝ}
    (hQ : HasFDerivAt Q DQ x) (hu : IsUnit (Q x)) (hinv : ‖Ring.inverse (Q x)‖ ≤ 2 / τ) :
    ∃ D : X →L[ℝ] E →L[ℝ] E, HasFDerivAt (fun y => Ring.inverse (Q y)) D x ∧
      ‖D‖ ≤ (2 / τ) ^ 2 * ‖DQ‖ := by
  obtain ⟨D, hD, hDn⟩ := QInverse.hasFDerivAt_inverse_comp_norm_le hQ hu
  refine ⟨D, hD, hDn.trans ?_⟩
  gcongr

end KineticRiesz.Impl.LaneD.QREstimate
