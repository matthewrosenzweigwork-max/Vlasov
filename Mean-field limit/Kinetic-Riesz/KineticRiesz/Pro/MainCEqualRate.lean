module
public import KineticRiesz.Pro.MainCAllPowers
public import KineticRiesz.Pro.MainCDecaySum
set_option autoImplicit false
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
namespace KineticRiesz.Pro.MainC.Equal
open KineticRiesz.LaneC.Sec2 KineticRiesz.Impl.LaneC.LemPairAux
open KineticRiesz.Impl.LaneB.Vacuum KineticRiesz.Impl.LaneB.LemStats
open KineticRiesz.Exponents KineticRiesz.Impl.LaneD.PairParams
open KineticRiesz.Impl.LaneE.Criterion KineticRiesz.Impl.LaneC.PairFlow

variable {d N : ℕ} {K : Pos d → Pos d} {w f₀ : Phase d → ℝ}
    {f : ℝ → Phase d → ℝ} {Φ : ℝ → Phase d → Phase d}
    {χ : Pos d → ℝ} {ψ : ℝ → ℝ} {r b l R h t : ℝ}
    {Q : ℝ → Phase d × Phase d → ℝ → Phase d × Phase d} {T : ℝ≥0}
    {U : ℝ × Phase d × Phase d → ℝ}

variable {e a c₀ c₁ c₂ κ p ξ γ h₀ s xs : ℝ}

theorem sqrt_ratio {M : ℝ} (hM : 2 ≤ M) :
    (M-1)⁻¹ * Real.sqrt M ≤ 2 * M^(-1/2:ℝ) := by
  have hm : 0 < M := by linarith
  have h1 : 0 < M-1 := by linarith
  rw [show (-1/2:ℝ) = -(1/2) by ring,Real.rpow_neg hm.le,← Real.sqrt_eq_rpow]
  have hp := Real.sqrt_pos.mpr hm
  rw [← div_eq_mul_inv,mul_comm,← div_eq_mul_inv,div_le_div_iff₀ h1 hp,
    ← sq,Real.sq_sqrt hm.le]
  linarith

theorem power_rate (hp : AllPowers 2 s xs e a c₀ c₁ c₂ κ p ξ γ)
    (hN : 2 ≤ N) (hh₀ : 0 < h₀)
    (hr : 0 < r) (hr1 : r ≤ 1) (hNr : (N:ℝ)^(-c₀) ≤ r) :
    let h := h₀ * r^a
    let b := bb 2 e κ N r
    let R := r^(0.46:ℝ)
    (N:ℝ)^(-1/2:ℝ) * R^(-alpha 2 e) * (h * r^(rho 2 e) * (b⁻¹+h/r)) ≤
      h₀*(1+h₀) * (N:ℝ)^(-γ) := by
  intro h b R
  have hM : (2:ℝ) ≤ N := by exact_mod_cast hN
  have hn : 0 < (N:ℝ) := by linarith
  have hn1 : 1 < (N:ℝ) := by linarith
  obtain ⟨c,hc,hcr⟩ := scale_exponent hn1 hr hr1 hNr
  let X := -1/2+(0.46 * alpha 2 e - rho 2 e - a) * c
  have hpow := (hp.htwo rfl).2 c hc
  have hb : b⁻¹ = (N:ℝ)^zExpK 2 e κ c := by
    unfold b
    rw [← hcr,bb_eq_rpow hn1.le,Real.rpow_neg hn.le,inv_inv]
  have hh : h/r = h₀ * (N:ℝ)^((1-a)*c) := by
    unfold h
    rw [← hcr,div_eq_mul_inv,← Real.rpow_neg hn.le,← Real.rpow_mul hn.le,
      mul_assoc,← Real.rpow_add hn]
    congr 2
    ring
  have he : (N:ℝ)^(-1/2:ℝ) * R^(-alpha 2 e) * (h * r^(rho 2 e)) = h₀ * (N:ℝ)^X := by
    unfold R h
    rw [← hcr]
    simp only [← Real.rpow_mul hn.le]
    rw [mul_assoc h₀,mul_left_comm _ h₀]
    simp only [← Real.rpow_add hn]
    congr 2
    unfold X
    ring
  have he₁ : (N:ℝ)^X * (N:ℝ)^zExpK 2 e κ c ≤ (N:ℝ)^(-γ) := by
    rw [← Real.rpow_add hn]
    exact Real.rpow_le_rpow_of_exponent_le hn1.le
      ((add_le_add le_rfl (le_max_right _ _)).trans hpow)
  have he₂ : (N:ℝ)^X * (N:ℝ)^((1-a)*c) ≤ (N:ℝ)^(-γ) := by
    rw [← Real.rpow_add hn]
    exact Real.rpow_le_rpow_of_exponent_le hn1.le
      ((add_le_add le_rfl (le_max_left _ _)).trans hpow)
  rw [← mul_assoc _ (h * _),he,hb,hh,mul_assoc,mul_assoc h₀,mul_add,mul_left_comm _ h₀,
    add_mul,one_mul]
  exact mul_le_mul_of_nonneg_left (add_le_add he₁ (mul_le_mul_of_nonneg_left he₂ hh₀.le)) hh₀.le

#print axioms power_rate
end KineticRiesz.Pro.MainC.Equal
