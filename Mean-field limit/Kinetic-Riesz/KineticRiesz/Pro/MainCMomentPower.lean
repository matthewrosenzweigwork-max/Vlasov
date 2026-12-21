module
public import KineticRiesz.Pro.MainCFixedAJ

set_option autoImplicit false
@[expose] public section
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal
namespace KineticRiesz.Pro.MainC
open KineticRiesz.LaneC.Sec2 KineticRiesz.Impl.LaneC.LemPairAux
open KineticRiesz.Impl.LaneB.Vacuum
variable {d N : ℕ} {K : Pos d → Pos d} {w f₀ : Phase d → ℝ}
    {f : ℝ → Phase d → ℝ} {Φ : ℝ → Phase d → Phase d}
    {χ : Pos d → ℝ}

variable {a : ℝ → Phase d → ℝ} {ψ : ℝ → ℝ} {r b R h t : ℝ} {c : Bool}
    {Q : ℝ → Phase d × Phase d → ℝ → Phase d × Phase d}
    {T L LR : ℝ≥0}

variable {M LG : ℝ≥0}


open KineticRiesz.Exponents KineticRiesz.Impl.LaneD.PairParams
open KineticRiesz.Impl.LaneE.Criterion KineticRiesz.Impl.LaneC.LemFieldderAux

open KineticRiesz.Impl.LaneC.ShiftsAux

open KineticRiesz.Impl.LaneB.LemStats

open KineticRiesz.Impl.LaneA.ForceC1

attribute [local instance] sigmaFinite_volume_pos isAddHaarMeasure_volume_pos isAddHaarMeasure_volume_phase

variable {U : ℝ × Phase d × Phase d → ℝ} {C : ℝ}

open KineticRiesz.Impl.LaneC.PairFlow
variable {Z : Icc (0 : ℝ) T → Icc (0 : ℝ) T → Phase d → Phase d}
    {P : ℕ → ℝ → Phase d × Phase d → ℝ → Phase d × Phase d}

variable {e a' c₀ c₁ c₂ κ p ξ γ s h₀ : ℝ} {Cp : ℝ → ℝ}

noncomputable def rootCost (C h₀ : ℝ) : ℝ := 4 * |C| * Real.sqrt h₀

theorem rootCost_nonneg : 0 ≤ rootCost C h₀ := by unfold rootCost; positivity

theorem root_eq (hh₀ : 0 < h₀) (hr : 0 < r) :
    4 * (|C| * r^xStar e * Real.sqrt (h₀ * r^a')) = rootCost C h₀ * r^(xStar e + a'/2) := by
  rw [Real.sqrt_mul hh₀.le,Real.sqrt_eq_rpow (r^a'),← Real.rpow_mul hr.le,Real.rpow_add hr]
  rw [show a' * (1 / 2) = a'/2 by ring]
  unfold rootCost
  ring

theorem allmom_neg (hN : 2 ≤ N) (hpow : FirstPowers d s e a' c₀ c₁ c₂ κ p ξ γ)
    (hr : 0 < r) (hr1 : r ≤ 1) (hNr : (N:ℝ)^(-c₀) ≤ r) :
    (N:ℝ)^(-(1/2:ℝ)) * (bb d e κ N r)⁻¹ * r^(xStar e + a'/2) ≤ r^(2*ξ) := by
  have hN1 : (1:ℝ) < N := by exact_mod_cast (show 1 < N by omega)
  have hN0 : (0:ℝ) < N := by linarith
  obtain ⟨c,hc,rfl⟩ := scale_exponent hN1 hr hr1 hNr
  have h := (hpow.hbound c ⟨hc.1,hc.2.trans hpow.hc1⟩).2
  rw [bb_eq_rpow hN1.le,Real.rpow_neg hN0.le (zExpK _ _ _ _),inv_inv]
  simp only [← Real.rpow_mul hN0.le,← Real.rpow_add hN0]
  apply Real.rpow_le_rpow_of_exponent_le hN1.le
  unfold allmomPowP at h
  linarith [hpow.hγ]

theorem allmom_costs (hN : 2 ≤ N) (hpow : FirstPowers d s e a' c₀ c₁ c₂ κ p ξ γ)
    (hh₀ : 0 < h₀) (hr : 0 < r) (hr1 : r ≤ 1) (hNr : (N:ℝ)^(-c₀) ≤ r) (C : ℝ) :
    let b := bb d e κ N r
    let l := lam d e κ N r
    let L := 4 * (|C| * r^xStar e * Real.sqrt (h₀ * r^a'))
    L ≤ rootCost C h₀ * r^(2*ξ) ∧
    (N:ℝ)^(-(1/2:ℝ)) * ((1+b⁻¹)*L) ≤ 2 * rootCost C h₀ * r^(2*ξ) ∧
    (N:ℝ)⁻¹ * (4 * (|C| * r^(1-alpha d e) / l)) ≤ (4 * |C|) * r^(2*ξ) := by
  intro b l L
  have hN1 : (1:ℝ) < N := by exact_mod_cast (show 1 < N by omega)
  have hN0 : (0:ℝ) < N := by linarith
  have hroot := rootCost_nonneg (C := C) (h₀ := h₀)
  have hL : L = rootCost C h₀ * r^(xStar e+a'/2) := root_eq hh₀ hr
  have hL' : L ≤ rootCost C h₀ * r^(2*ξ) := hL.trans_le
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge hr hr1 hpow.hxξ.le) hroot)
  refine ⟨hL',?_,?_⟩
  · have hleft : (N:ℝ)^(-(1/2:ℝ)) * L ≤ rootCost C h₀ * r^(2*ξ) := by
      exact (mul_le_of_le_one_left (by rw [hL]; positivity)
        (Real.rpow_le_one_of_one_le_of_nonpos hN1.le (by norm_num))).trans hL'
    have hright := mul_le_mul_of_nonneg_left (allmom_neg hN hpow hr hr1 hNr) hroot
    unfold b
    rw [hL] at hleft ⊢
    linarith
  · have he : (N:ℝ)⁻¹ * (4 * (|C| * r^(1-alpha d e) / l)) = 4 * |C| * r^κ := by
      unfold l lam
      rw [Real.rpow_sub hr (1-alpha d e) κ]
      field_simp
    rw [he]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge hr hr1 hpow.hξκ)
      (by positivity)

#print axioms allmom_costs
end KineticRiesz.Pro.MainC
