module

public import KineticRiesz.Impl.Holtsmark.FlowGronwall
public import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# th:main approximation chain, C4.2 node H2.boot B3: slice algebra and Gronwall on the bootstrap interval (source l.5366-5373)

`slice_le`: the transport-gap part of C4Boot2.field_gap_c1_static, with C4Boot3.invFlow_gaps_at's `ζ ≤ e^{KT} ∫δ` and
`κ ≤ e^{KT} Λ (∫ω + Mζ T)`, is `≤ bootConst · (∫δ + ∫ω)`; `gap_gronwall`: `φ ≤ c + A ∫φ` on `[0, t₁]` gives `φ ≤ c e^{A t₁}`
(Holtsmark.gronwall_integral). All hypotheses are on the bootstrap interval only (Q4 condition C5).
-/

set_option autoImplicit false

@[expose] public section

namespace KineticRiesz.Impl.LaneE.C4

open Set

/-- B3 slice algebra: the transport-gap part of `field_gap_c1_static` (value `C₁ M₁ ζ`, derivative `C₁(M₂ ζ Λ + M₁ κ)`) with
`ζ ≤ E Iδ` and `κ ≤ E (Λ (Iω + M ζ T))` (C4Boot3.invFlow_gaps_at, `E = e^{KT}` bounding `e^{Ku}`, `u ≤ T`) is
`≤ bootConst · (Iδ + Iω)`. -/
noncomputable def bootConst (C₁ M₁ M₂ M Λ E T : ℝ) : ℝ :=
  C₁ * E * (M₁ + M₂ * Λ + M₁ * Λ + M₁ * Λ * M * T * E)

theorem slice_le {C₁ M₁ M₂ M Λ E T ζ κ Iδ Iω : ℝ} (hC₁ : 0 ≤ C₁) (hM₁ : 0 ≤ M₁) (hM₂ : 0 ≤ M₂) (hM : 0 ≤ M)
    (hΛ : 0 ≤ Λ) (hE : 0 ≤ E) (hT : 0 ≤ T) (hIδ : 0 ≤ Iδ) (hIω : 0 ≤ Iω)
    (hζ : ζ ≤ E * Iδ) (hκ : κ ≤ E * (Λ * (Iω + M * ζ * T))) :
    C₁ * (M₁ * ζ) + C₁ * (M₂ * ζ * Λ + M₁ * κ) ≤ bootConst C₁ M₁ M₂ M Λ E T * (Iδ + Iω) := by
  have hζ' : M * ζ * T ≤ M * (E * Iδ) * T :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hζ hM) hT
  have hκ' : κ ≤ E * (Λ * (Iω + M * (E * Iδ) * T)) :=
    hκ.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (by linarith) hΛ) hE)
  have h1 : C₁ * (M₁ * ζ) ≤ C₁ * (M₁ * (E * Iδ)) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hζ hM₁) hC₁
  have h2 : C₁ * (M₂ * ζ * Λ) ≤ C₁ * (M₂ * (E * Iδ) * Λ) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hζ hM₂) hΛ) hC₁
  have h3 : C₁ * (M₁ * κ) ≤ C₁ * (M₁ * (E * (Λ * (Iω + M * (E * Iδ) * T)))) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hκ' hM₁) hC₁
  have hsum : C₁ * (M₁ * (E * Iδ)) + C₁ * (M₂ * (E * Iδ) * Λ) + C₁ * (M₁ * (E * (Λ * (Iω + M * (E * Iδ) * T)))) ≤
      bootConst C₁ M₁ M₂ M Λ E T * (Iδ + Iω) := by
    simp only [bootConst]
    have a1 : 0 ≤ C₁ * E * M₁ * Iω := by positivity
    have a2 : 0 ≤ C₁ * E * M₂ * Λ * Iω := by positivity
    have a3 : 0 ≤ C₁ * E * M₁ * Λ * Iδ := by positivity
    have a4 : 0 ≤ C₁ * E * M₁ * Λ * M * T * E * Iω := by positivity
    nlinarith [a1, a2, a3, a4]
  calc C₁ * (M₁ * ζ) + C₁ * (M₂ * ζ * Λ + M₁ * κ) = C₁ * (M₁ * ζ) + C₁ * (M₂ * ζ * Λ) + C₁ * (M₁ * κ) := by ring
    _ ≤ _ := (add_le_add (add_le_add h1 h2) h3).trans hsum

/-- B3 Gronwall (source l.5366-5373, "Gronwall gives ... = O_T(δ)"): a continuous `C¹` gap `φ = δ + ω` on the bootstrap
interval `[0, t₁]` with `φ(u) ≤ c + A ∫₀ᵘ φ` is `≤ c e^{A t₁}`; hypotheses only on `[0, t₁]` (Q4 C5). -/
theorem gap_gronwall {φ : ℝ → ℝ} {t₁ A c : ℝ} (hA : 0 ≤ A) (hc : 0 ≤ c) (hφ : ContinuousOn φ (Icc 0 t₁))
    (h : ∀ u ∈ Icc (0 : ℝ) t₁, φ u ≤ c + A * ∫ r in (0 : ℝ)..u, φ r) :
    ∀ u ∈ Icc (0 : ℝ) t₁, φ u ≤ c * Real.exp (A * t₁) := fun u hu =>
  (Holtsmark.gronwall_integral hA hφ h u hu).trans
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hu.2 hA)) hc)

end KineticRiesz.Impl.LaneE.C4
