module

public import KineticRiesz.Pro.MainCSameCoeff
public import KineticRiesz.Impl.LaneC.LemPairDeriv

set_option autoImplicit false
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
namespace KineticRiesz.Pro.MainC


open Metric KineticRiesz.LaneC.Sec2 KineticRiesz.Impl.LaneC.PairFlow
open KineticRiesz.Impl.LaneC.LemPairAux
variable {d N : ℕ} {K : Pos d → Pos d} {χ : Pos d → ℝ} {f : ℝ → Phase d → ℝ}
  {R u₀ t h u : ℝ} {L LR : ℝ≥0} {P : Phase d × Phase d → ℝ → Phase d × Phase d}

variable {ψ : ℝ → ℝ} {a : ℝ → Phase d → ℝ} {cutoff : Bool}

def majorant (P : Phase d × Phase d → ℝ → Phase d × Phase d) (r t u : ℝ)
    (S : Phase d → ℝ) (ζ : Phase d × Phase d) : ℝ≥0∞ :=
  (closedBall (0:Pos d) (3*r)).indicator 1 ((P ζ u).1.1 - (P ζ u).2.1) *
    (ENNReal.ofReal (S ζ.1*((t-u)/r)+(S ζ.1)^2) +
     ENNReal.ofReal (S ζ.1)*‖(P ζ u).1.2 - (P ζ u).2.2‖ₑ⁻¹)

def SameMajorized (D : Phase d × Phase d → ℝ≥0∞)
    (P : Phase d × Phase d → ℝ → Phase d × Phase d) (u₀ t r α : ℝ)
    (S : Phase d → ℝ) (A : ℝ≥0∞) : Prop :=
  ∀ ζ, D ζ ≤ ENNReal.ofReal (r^(-α)) * A * ∫⁻ u in Icc u₀ t, majorant P r t u S ζ

theorem deriv_majorant {r b lam M Kc Lc CS C La k α s : ℝ}
    (hP : IsPairPath K χ f N R u₀ t P)
    (hF : ∀ v ∈ Icc u₀ t, LipschitzWith L (vlasovForce K (f v)))
    (hKR : LipschitzWith LR (KR K χ R)) (hN : 2 ≤ N) (htu : t - u₀ ≤ h)
    (hsmall : ((L : ℝ) + 2 * (((N : ℝ) - 1)⁻¹ * LR)) * h ^ 2 ≤ 1 / 32)
    (hut : u₀ ≤ t) (hh : 0 < h)
    (hh1 : h ≤ 1) (hr : 0 < r) (hr1 : r ≤ 1)
    (hχ : IsRadialCutoff χ)
    (hM0 : 0 ≤ M) (hdχ : ∀ x, HasFDerivAt χ (fderiv ℝ χ x) x) (hMχ : ∀ x, ‖fderiv ℝ χ x‖ ≤ M)
    (h2χ : ∀ x : Pos d, 2 < ‖x‖ → fderiv ℝ χ x = 0)
    (hKr0 : ∀ y, 2 * r < ‖y‖ → Kr K χ r y = 0) (hKmax : ∀ y, ‖Kr K χ r y‖ ≤ Kc*r^(-(1+s)))
    (hLr : ∀ y y', ‖Kr K χ r y' - Kr K χ r y‖ ≤ Lc*r^(-(2+s))*‖y' - y‖)
    (hKc : 0 ≤ Kc) (hLc : 0 ≤ Lc) (hCS : 0 ≤ CS) (hC : 0 ≤ C) (hLa0 : 0 ≤ La)
    (hb : 0 < b) (hb1 : b ≤ 1) (hlam : 0 < lam)
    (ha0 : ∀ u ∈ Icc u₀ t, ∀ z, 0 ≤ a u z)
    (haL : ∀ u ∈ Icc u₀ t, ∀ z z', |a u z' - a u z| ≤ La * ‖z' - z‖)
    (hS : ∀ u ∈ Icc u₀ t, ∀ z, ‖ψ (a u z / b) • velScore (f u) z‖ ≤ CS * (a u z + b)⁻¹)
    (hSl : ∀ u ∈ Icc u₀ t, ∀ z z', ‖z' - z‖ ≤ b →
      ‖ψ (a u z' / b) • velScore (f u) z' - ψ (a u z / b) • velScore (f u) z‖ ≤
        C * (a u z + b)⁻¹ ^ 2 * ‖z' - z‖)
    (hint : ∀ ζ, IntervalIntegrable (fun u => (1 - (t - u) / h) *
      pairG K χ ψ r b lam cutoff (f u) (a u) (P ζ u).1 (P ζ u).2) volume u₀ t)
    (hk : 0 ≤ k) (ha1 : ∀ z, a t z ≤ 1)
    (hcomp : ∀ ζ, ∀ u ∈ Icc u₀ t, (a u (P ζ u).1 + b)⁻¹ ≤ k * (a t ζ.1 + b)⁻¹)
    (hs : 0 ≤ s) (hα : 1+s ≤ α) :
    SameMajorized (fun ζ => ‖pairBVelDeriv K χ ψ f a r b lam h u₀ t cutoff P ζ‖ₑ)
      P u₀ t r α (fun w => (a t w + b)⁻¹) (ENNReal.ofReal (sameConstant CS C Kc M Lc La k)) := by
  intro ζ
  have h := pairBVelDeriv_enorm_le hP hF hKR hN hut htu hsmall hh hh1 hr hχ hM0 hdχ hMχ h2χ
    hKr0 hKmax hLr (by positivity) hCS hC hLa0 hb hlam ha0 haL hS hSl hint ζ
  refine h.trans ?_
  rw [← ENNReal.ofReal_mul (by positivity), mul_comm (r^(-α)), ← lintegral_const_mul' _ _
    ENNReal.ofReal_ne_top]
  refine setLIntegral_mono' measurableSet_Icc fun u hu => ?_
  have hσ : 0 < a t ζ.1 + b := by linarith [ha0 t ⟨hut,le_rfl⟩ ζ.1]
  have hB : 1 ≤ 2*(a t ζ.1+b)⁻¹ := by
    rw [← div_eq_mul_inv,one_le_div hσ]
    linarith [ha1 ζ.1]
  have hD := mul_nonneg (sameConstant_nonneg hCS hC hKc hM0 hLc hLa0 hk)
    (Real.rpow_nonneg hr.le (-α))
  obtain ⟨h₁,h₂⟩ := coeffs_le hCS hC hKc hM0 hLc hLa0 hk hr hr1 (sub_nonneg.mpr hu.2) hs hα
    (inv_nonneg.mpr (add_nonneg (ha0 u hu _) hb.le)) hB (hcomp ζ u hu)
  rw [majorant,mul_left_comm (ENNReal.ofReal (sameConstant _ _ _ _ _ _ _ * _)),mul_add
    (ENNReal.ofReal (sameConstant _ _ _ _ _ _ _ * _)),← mul_assoc
    (ENNReal.ofReal (sameConstant _ _ _ _ _ _ _ * _)),
    ← ENNReal.ofReal_mul hD, ← ENNReal.ofReal_mul hD]
  exact mul_le_mul' le_rfl (add_le_add (ENNReal.ofReal_le_ofReal h₁)
    (mul_le_mul' (ENNReal.ofReal_le_ofReal h₂) le_rfl))

#print axioms deriv_majorant

end KineticRiesz.Pro.MainC
