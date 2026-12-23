module

public import Mathlib.Analysis.Calculus.ContDiff.Bounds
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# lem:local, node L2d (part A): weighted derivatives of a transported density (lane D)

Source: proof of lem:local, l.9612-9614 (the norm `A` of phase derivatives through order `m - 1` with weight
`⟨z⟩^L`) and l.9732-9748 (homogeneous bounds from the initial derivatives, the variation system and weight
comparison). Route RD-L2 (PRD-28, accepted): `f_t = f₀ ∘ Z_{0,t}` and Faà di Bruno.

`norm_iteratedFDeriv_transport_le`: if `‖D^i f₀ y‖ ≤ A₀ (1 + ‖y‖)^{-L}` for `i ≤ n`,
`‖D^l Z z‖ ≤ D^l` for `1 ≤ l ≤ n` and `1 + ‖z‖ ≤ W (1 + ‖Z z‖)` (CharWeight), then
`‖D^n (f₀ ∘ Z) z‖ ≤ n! A₀ W^L D^n (1 + ‖z‖)^{-L}`.

Hypotheses on arbitrary functions; no frozen statement.
-/

set_option autoImplicit false

public section

namespace KineticRiesz.Impl.LaneD.ABound

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F]

/-- Weight transfer: `1 + ‖z‖ ≤ W (1 + ‖y‖)` gives `(1 + ‖y‖)^{-L} ≤ W^L (1 + ‖z‖)^{-L}`. -/
theorem weight_transfer {a b W L : ℝ} (ha : 0 < a) (hW : 0 < W) (hL : 0 ≤ L)
    (hab : a ≤ W * b) : b ^ (-L) ≤ W ^ L * a ^ (-L) := by
  have h1 : a / W ≤ b := by rw [div_le_iff₀ hW]; linarith
  have h2 : b ^ (-L) ≤ (a / W) ^ (-L) :=
    Real.rpow_le_rpow_of_nonpos (div_pos ha hW) h1 (by linarith)
  have h3 : (a / W) ^ (-L) = W ^ L * a ^ (-L) := by
    rw [Real.div_rpow ha.le hW.le, Real.rpow_neg hW.le, div_inv_eq_mul, mul_comm]
  linarith

/-- Weighted derivatives of `f₀ ∘ Z`. -/
theorem norm_iteratedFDeriv_transport_le {f₀ : F → ℝ} {Z : E → F}
    (hf₀ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f₀) (hZ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) Z)
    {n : ℕ} {A₀ D W L : ℝ} (hA₀ : 0 ≤ A₀) (hW : 0 < W) (hL : 0 ≤ L)
    (hf : ∀ i, i ≤ n → ∀ y, ‖iteratedFDeriv ℝ i f₀ y‖ ≤ A₀ * (1 + ‖y‖) ^ (-L))
    (hD : ∀ l, 1 ≤ l → l ≤ n → ∀ z, ‖iteratedFDeriv ℝ l Z z‖ ≤ D ^ l)
    (hwt : ∀ z, 1 + ‖z‖ ≤ W * (1 + ‖Z z‖)) (z : E) :
    ‖iteratedFDeriv ℝ n (f₀ ∘ Z) z‖ ≤
      n.factorial * (A₀ * W ^ L * (1 + ‖z‖) ^ (-L)) * D ^ n := by
  have hC : ∀ i, i ≤ n → ‖iteratedFDeriv ℝ i f₀ (Z z)‖ ≤ A₀ * W ^ L * (1 + ‖z‖) ^ (-L) := by
    intro i hi
    refine (hf i hi (Z z)).trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left
      (weight_transfer (by positivity) hW hL (hwt z)) hA₀
  exact norm_iteratedFDeriv_comp_le hf₀ hZ (WithTop.coe_le_coe.2 le_top) z hC
    (fun l h1 h2 => hD l h1 h2 z)

end KineticRiesz.Impl.LaneD.ABound
