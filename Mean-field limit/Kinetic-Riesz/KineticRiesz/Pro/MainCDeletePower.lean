module
public import KineticRiesz.Pro.MainCDeleteC

/-! The three terms present in the third-range T estimate control
the first moment and the weighted Chebyshev cost. -/

set_option autoImplicit false
@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal
namespace KineticRiesz.Pro.MainC
open KineticRiesz.LaneC.Sec2 KineticRiesz.Impl.LaneC.PropGradientAux
open KineticRiesz.Impl.LaneM.Grad KineticRiesz.Impl.LaneB.Vacuum

open KineticRiesz.Impl.LaneE.Criterion KineticRiesz.Exponents
open KineticRiesz.Impl.LaneC.LemFieldderAux KineticRiesz.Impl.LaneC.LemPairAux
variable {d N : ℕ} {K : Pos d → Pos d} {w f₀ : Phase d → ℝ}
    {f : ℝ → Phase d → ℝ} {Φ : ℝ → Phase d → Phase d}
    {χ : Pos d → ℝ} {a₀ : Phase d → ℝ} {ψ : ℝ → ℝ}
    {r₀ M δ α r b h t u s CK Ca e : ℝ} {T : ℝ≥0}
    {Zf : Icc (0 : ℝ) T → Icc (0 : ℝ) T → Phase d → Phase d}

variable {γ c₁ c₂ ξ L C₀ C₁ C₂ C₃ C₄ : ℝ}

def markGamma (e γ c₁ c₂ ξ : ℝ) :=
  min (γ - 2*c₂*ξ) (c₁ * (2*xStar e - ξ))

theorem markGamma_pos (hc₁ : 0 < c₁) (hξ : ξ < xStar e)
    (hξ₀ : 0 < ξ) (hγ : 2*c₂*ξ < γ) : 0 < markGamma e γ c₁ c₂ ξ :=
  lt_min (by linarith) (mul_pos hc₁ (by linarith))

def markPowConst (C₀ C₁ C₂ C₃ C₄ : ℝ) :=
  2*C₀ + 4*C₁*C₂^2 + 2*C₃ + 2*C₄

theorem mark_rpow (hN : 1 ≤ (N:ℝ)) (hr : r ∈ Ioc (0:ℝ) 1)
    (hrb : (N:ℝ)^(-c₂) ≤ r) (hrt : r < (N:ℝ)^(-c₁))
    (hξ : 0 < ξ) (hξ' : ξ < xStar e) (γ : ℝ) :
    (N:ℝ)^(-γ) * (r^ξ)⁻¹ ^ 2 ≤ (N:ℝ)^(-markGamma e γ c₁ c₂ ξ) ∧
    r^(2*xStar e) * (r^ξ)⁻¹ ≤ (N:ℝ)^(-markGamma e γ c₁ c₂ ξ) := by
  have hN0 : 0 < (N:ℝ) := by linarith
  constructor
  · have hc : (r^ξ)⁻¹ ≤ (((N:ℝ)^(-c₂))^ξ)⁻¹ := by
      simp only [← one_div]
      exact one_div_le_one_div_of_le (by positivity)
        (Real.rpow_le_rpow (by positivity) hrb hξ.le)
    refine le_trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (inv_nonneg.mpr (Real.rpow_nonneg hr.1.le _)) hc 2) (by positivity)) ?_
    rw [← Real.rpow_mul hN0.le,← Real.rpow_neg hN0.le,← Real.rpow_mul_natCast hN0.le,
      ← Real.rpow_add hN0]
    apply Real.rpow_le_rpow_of_exponent_le hN
    push_cast
    unfold markGamma
    linarith [min_le_left (γ - 2*c₂*ξ) (c₁*(2*xStar e - ξ))]
  · rw [← div_eq_mul_inv,← Real.rpow_sub hr.1]
    refine le_trans (Real.rpow_le_rpow hr.1.le hrt.le (show 0 ≤ 2*xStar e-ξ by linarith)) ?_
    rw [← Real.rpow_mul hN0.le]
    apply Real.rpow_le_rpow_of_exponent_le hN
    unfold markGamma
    linarith [min_le_right (γ - 2*c₂*ξ) (c₁*(2*xStar e - ξ))]

lemma mark_rate_split (hN : 1 ≤ (N:ℝ)) (hr : 0 < r) (hh : 0 < h)
    (hb : 0 < b) (he :
      Acal d e N r * ((1 / (N*r^(((d:ℝ)-1)/2)*Real.sqrt h) + 1 / Real.sqrt N +
      Real.sqrt (h*h/(N*r))) + h^2 + b^(3/2:ℝ)) ≤ (N:ℝ)^(-γ)) :
    Real.sqrt N * r^rho d e ≤ (N:ℝ)^(-γ) ∧
    Acal d e N r * b^(3/2:ℝ) ≤ (N:ℝ)^(-γ) ∧ Acal d e N r * h^2 ≤ (N:ℝ)^(-γ) := by
  have hN0 : 0 < (N:ℝ) := by linarith
  have ha : 0 < Acal d e N r := by unfold Acal; positivity
  have hr' : Real.sqrt N * r^rho d e = Acal d e N r * (1 / Real.sqrt N) := by
    have hx : 0 < Real.sqrt N := Real.sqrt_pos.mpr hN0
    unfold Acal
    field_simp
    rw [Real.sq_sqrt hN0.le]
  rw [hr']
  have h₁ : 0 ≤ 1 / (N*r^(((d:ℝ)-1)/2)*Real.sqrt h) := by positivity
  have h₂ : 0 ≤ 1 / Real.sqrt N := by positivity
  have h₃ : 0 ≤ Real.sqrt (h*h/(N*r)) := by positivity
  have h₄ : 0 ≤ b^(3/2:ℝ) := by positivity
  exact ⟨(mul_le_mul_of_nonneg_left (by linarith [sq_nonneg h]) ha.le).trans he,
    (mul_le_mul_of_nonneg_left (by linarith [sq_nonneg h]) ha.le).trans he,
    (mul_le_mul_of_nonneg_left (by linarith) ha.le).trans he⟩

theorem mark_power (hN : 1 ≤ (N:ℝ)) (hr : r ∈ Ioc (0:ℝ) 1)
    (hrb : (N:ℝ)^(-c₂) ≤ r) (hrt : r < (N:ℝ)^(-c₁))
    (hξ : 0 < ξ) (hξ' : ξ < xStar e) (hγ : 0 < γ)
    (hL : r^ξ ≤ L) (hh : h ∈ Ioc (0:ℝ) 1)
    (hC₀ : 0 ≤ C₀) (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂) (hC₃ : 0 ≤ C₃) (hC₄ : 0 ≤ C₄)
    (h₁ : Real.sqrt N * r^rho d e ≤ (N:ℝ)^(-γ))
    (h₂ : Acal d e N r * b^(3/2:ℝ) ≤ (N:ℝ)^(-γ))
    (h₃ : Acal d e N r * h^2 ≤ (N:ℝ)^(-γ)) :
    C₀ * (Real.sqrt N * r^rho d e + Acal d e N r * b^(3/2:ℝ)) +
    ((N:ℝ) * (C₁ * r^rho d e * ((2/L)^2 * (h * C₂)^2)) +
      (2/L) * (C₃ * N * (r^rho d e)^2 * h + C₄ * r^(2*xStar e))) ≤
    markPowConst C₀ C₁ C₂ C₃ C₄ * (N:ℝ)^(-markGamma e γ c₁ c₂ ξ) := by
  have hp := hr.1
  have hp' := hh.1
  let X := (N:ℝ)^(-γ)
  let Y := (N:ℝ)^(-markGamma e γ c₁ c₂ ξ)
  let InvR := (r^ξ)⁻¹
  have hI : 1 ≤ InvR := one_le_inv₀ (by positivity : 0 < r^ξ) |>.mpr
    (Real.rpow_le_one hp.le hr.2 hξ.le)
  have hI0 : 0 ≤ InvR := by linarith
  have hX : X ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hN (by linarith)
  have hX0 : 0 ≤ X := by unfold X; positivity
  have hL' : 0 < L := lt_of_lt_of_le (by positivity : 0 < r^ξ) hL
  have hLI : L⁻¹ ≤ InvR := by
    simpa only [one_div] using one_div_le_one_div_of_le (by positivity : 0 < r^ξ) hL
  obtain ⟨hY,hY'⟩ := mark_rpow hN hr hrb hrt hξ hξ' γ
  have hXY : X ≤ Y := (le_mul_of_one_le_right hX0 (one_le_pow₀ hI (n:=2))).trans hY
  have hXI : X * InvR ≤ Y := (mul_le_mul_of_nonneg_left (by nlinarith : InvR ≤ InvR^2) hX0).trans hY
  have h₄ : (N:ℝ) * (r^rho d e)^2 * h ≤ X := by
    rw [show (N:ℝ) * (r^rho d e)^2 = (Real.sqrt N * r^rho d e)^2 by
      rw [mul_pow,Real.sq_sqrt (by positivity)]]
    exact (mul_le_mul (pow_le_pow_left₀ (by positivity) h₁ 2) hh.2 hh.1.le (sq_nonneg _)).trans
      (by change X^2 * 1 ≤ X; nlinarith)
  have h₀' : C₀ * (Real.sqrt N * r^rho d e + Acal d e N r * b^(3/2:ℝ)) ≤ 2*C₀*Y :=
    (mul_le_mul_of_nonneg_left (add_le_add (h₁.trans hXY) (h₂.trans hXY)) hC₀).trans_eq (by ring)
  have h₁' : (N:ℝ) * (C₁ * r^rho d e * ((2/L)^2 * (h * C₂)^2)) ≤ 4*C₁*C₂^2*Y := by
    have hu : Acal d e N r * h^2 * L⁻¹ ^2 ≤ Y :=
      (mul_le_mul h₃ (pow_le_pow_left₀ (by positivity) hLI 2) (sq_nonneg _) hX0).trans hY
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hu (by positivity))
    unfold Acal; exact le_of_eq (by simp only [div_eq_mul_inv];ring)
  have h₂' : (2/L) * (C₃ * N * (r^rho d e)^2 * h) ≤ 2*C₃*Y := by
    have hu : (N:ℝ) * (r^rho d e)^2 * h * L⁻¹ ≤ Y :=
      (mul_le_mul h₄ hLI (by positivity) hX0).trans hXI
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hu (by positivity))
    exact le_of_eq (by simp only [div_eq_mul_inv];ring)
  have h₃' : (2/L) * (C₄ * r^(2*xStar e)) ≤ 2*C₄*Y := by
    have hu : r^(2*xStar e) * L⁻¹ ≤ Y :=
      (mul_le_mul_of_nonneg_left hLI (by positivity)).trans hY'
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hu (by positivity))
    exact le_of_eq (by simp only [div_eq_mul_inv];ring)
  rw [mul_add (2/L)]
  unfold markPowConst
  exact le_trans (add_le_add h₀' (add_le_add h₁' (add_le_add h₂' h₃'))) (le_of_eq (by ring))

#print axioms mark_power

end KineticRiesz.Pro.MainC
