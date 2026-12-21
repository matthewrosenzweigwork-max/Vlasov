module
public import KineticRiesz.Pro.MainCClipParams

/-! Second-range analogue of PropGradientAux.tasm_regime. Combine the
thresholds as in LemFieldderCore, permitting the bound τ for both time
windows to be chosen after fixing the initial radius. -/
set_option autoImplicit false
@[expose] public section
noncomputable section
namespace KineticRiesz.Pro.MainC
open Filter Topology Set KineticRiesz.Exponents KineticRiesz.LaneC.Sec2
open KineticRiesz.Impl.LaneC.LemFieldderAux KineticRiesz.Impl.LaneC.ShiftsAux
open KineticRiesz.Impl.LaneC.PropGradientAux

theorem mid_regime {d : ℕ} {s e₂ xs ε e a c₀ c₁ c₂ : ℝ} (hd35 : 3 ≤ d ∧ d ≤ 5)
    (hrange : EqRange d s) (hx : 5 ≤ d → 0 < xs ∧ xs < 1 / 4 ∧ s ≤ ((d : ℝ) - 1) / 2 - xs)
    (hrow : IsTableRow d e₂ xs ε e a c₀ c₁ c₂) :
    ∃ κS : ℝ, 0 < κS ∧ ∃ δ₁ : ℝ, 0 < δ₁ ∧ δ₁ ≤ 1 ∧ ∀ δ : ℝ, 0 < δ → δ < δ₁ →
      ∀ h₀ : ℝ, h₀ ≤ 1 → ∀ r₀ : ℝ, 0 < r₀ → ∀ τ : ℝ, 0 < τ → ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      ∀ r : ℝ, (N : ℝ) ^ (-c₁) ≤ r → r < (N : ℝ) ^ (-c₀) →
      ∀ q m₀ : ℝ, IsParamsRow d xs c₀ c₁ (-Real.log r / Real.log N) q m₀ →
        ShiftRegime d e κS 1 r₀ δ (N : ℝ) ((N : ℝ)^(-q)) ((N : ℝ)^(-m₀)) ∧
        (N:ℝ)^(-1+δ) * ((N:ℝ)^(-q))^(-alpha d e) ≤ 1 ∧ (N:ℝ)^(-q) ≤ τ ∧ h₀ * r^a ≤ τ := by
  obtain ⟨-, -, -, -, -, -, hρ1, hρ2, ha, hc₀, -, -, -, κS, δ₁, mlo, -, hκS, hδ₁, hδ₁1, hmlo, -, hr2, -⟩ :=
    row_facts hd35 hrange hx hrow
  refine ⟨κS, hκS, δ₁, hδ₁, hδ₁1, fun δ hδ0 hδ1 h₀ hh₀ r₀ hr₀ τ hτ => ?_⟩
  obtain ⟨N₀,hN₀⟩ := eventually_atTop.1
    ((((eventually_rpow_neg_le hκS hτ).and (eventually_rpow_neg_le (mul_pos ha hc₀) hτ)).and
      (eventually_rpow_neg_le hmlo hr₀)).and (eventually_ge_atTop 2))
  refine ⟨N₀,fun N hN r hr1 hr0 q m₀ hp => ?_⟩
  obtain ⟨⟨⟨hNκ,hNa⟩,hNm⟩,hN2⟩ := hN₀ N hN
  have hN2r : (2:ℝ) ≤ N := by exact_mod_cast hN2
  have hN1 : (1:ℝ) < N := by linarith
  have hN0 : (0:ℝ) < N := by linarith
  have hrp : 0 < r := (Real.rpow_pos_of_pos hN0 _).trans_le hr1
  obtain ⟨-,hc⟩ := logdiv_third hN1 hr1 hr0
  obtain ⟨hm,hm1,hqm,hκq,hδq⟩ := hr2 _ q m₀ hp hc
  obtain ⟨h1,h2,h3,h4⟩ := hδq δ hδ0 hδ1
  obtain ⟨hR,hN4,hHτ⟩ := regime_range2 (by omega : 2 ≤ d) hN2r hρ1 hρ2 hδ0
    (hδ1.trans_le hδ₁1) hm hm1 hqm hκq h1 h2 h3 h4 hNm hNκ
  refine ⟨hR,hN4,hHτ,(mul_le_of_le_one_left (Real.rpow_nonneg hrp.le _) hh₀).trans (le_trans ?_ hNa)⟩
  rw [show -(a*c₀) = -c₀*a by ring,Real.rpow_mul hN0.le]
  exact Real.rpow_le_rpow hrp.le hr0.le ha.le

#print axioms mid_regime
end KineticRiesz.Pro.MainC
