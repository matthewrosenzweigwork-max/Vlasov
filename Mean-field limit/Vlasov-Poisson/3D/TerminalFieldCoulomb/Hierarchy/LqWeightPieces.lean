import Mathlib
import TerminalFieldCoulomb.Hierarchy.BarrierLevelData
import TerminalFieldCoulomb.Hierarchy.LqEpsFix
import TerminalFieldCoulomb.Cube.NewtonMultiplier
import TerminalFieldCoulomb.Hierarchy.AuxEnergyTailUniform

/-!
# Concrete weight and field bounds for the domination of `lqACast`/`lqBdCast` (the corresponding source passage)

* `norm_retField_le`: `‖retField‖ ≤ (1 + M_E + kK)(1 + ‖Z‖)`;
* `norm_fderiv_logWeight_le_lin`: `‖∇ log P_k‖ ≤ (32k + 32k²B_K)(1 + ‖Z‖)`;
* `abs_velLap_logWeight_le`: `|Δ_V log P_k| ≤ 48k`;
* `expWt_logWeight`: `e^{log P_k} H = P_k H`;
* `exists_norm_kLoc_le`: `K_L` bounded; `exists_pairPot_le`: `G_L ≤ B_G` (A55(a)).
-/

namespace TerminalFieldCoulomb.Hierarchy
open Set Function Filter Topology MeasureTheory
open TerminalFieldCoulomb.Potential TerminalFieldCoulomb.Existence TerminalFieldCoulomb.Glassey

variable {N k : ℕ} {Gp : Space → ℝ} {KG : Space → Space}

/-- `‖retField‖ ≤ (1 + M_E + k K)(1 + ‖Z‖)` for `‖E‖ ≤ M_E`, `‖K_L‖ ≤ K`. -/
theorem norm_retField_le {ψ : Space → ℝ} {ζ a : ℝ} {E : ℝ → Space → Space} {ME K : ℝ}
    (hEM : ∀ s x, ‖E s x‖ ≤ ME) (hK : ∀ x, ‖kLoc ψ ζ a x‖ ≤ K) (s : ℝ) (Z : Fin k → Phase1) :
    ‖retField ψ ζ a N E s Z‖ ≤ (1 + ME + k * K) * (1 + ‖Z‖) := by
  have hME : 0 ≤ ME := (norm_nonneg _).trans (hEM 0 0)
  have hK0 : 0 ≤ K := (norm_nonneg _).trans (hK 0)
  have hN : (N : ℝ)⁻¹ ≤ 1 := by
    rcases Nat.eq_zero_or_pos N with h | h
    · simp [h]
    · exact inv_le_one_of_one_le₀ (by exact_mod_cast h)
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => ?_
  simp only [retField]
  refine (norm_prod_le_iff).2 ⟨?_, ?_⟩
  · have := (norm_snd_le (Z i)).trans (norm_le_pi_norm Z i)
    nlinarith [norm_nonneg Z, mul_nonneg hK0 (Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
  · have hs : ‖∑ j ∈ Finset.univ.erase i, kLoc ψ ζ a ((Z i).1 - (Z j).1)‖ ≤ k * K := by
      refine (norm_sum_le _ _).trans ?_
      calc ∑ j ∈ Finset.univ.erase i, ‖kLoc ψ ζ a ((Z i).1 - (Z j).1)‖
          ≤ ∑ _j : Fin k, K := (Finset.sum_le_sum fun j _ => hK _).trans
            (Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _) fun _ _ _ => hK0)
        _ = k * K := by simp
    have h2 : ‖(N : ℝ)⁻¹ • ∑ j ∈ Finset.univ.erase i, kLoc ψ ζ a ((Z i).1 - (Z j).1)‖ ≤ k * K := by
      rw [norm_smul, Real.norm_of_nonneg (by positivity)]
      calc (N : ℝ)⁻¹ * _ ≤ 1 * (k * K) := mul_le_mul hN hs (norm_nonneg _) zero_le_one
        _ = k * K := one_mul _
    refine (norm_add_le _ _).trans ?_
    have := hEM s (Z i).1
    nlinarith [norm_nonneg Z, mul_nonneg hK0 (Nat.cast_nonneg k : (0 : ℝ) ≤ k)]

/-- `‖∇φ‖ ≤ L(1 + ‖Z‖)`, `L = 32k + 32k²B_K`, for `φ = log P_k`. -/
theorem norm_fderiv_logWeight_le_lin (hG : ContDiff ℝ 2 Gp)
    (hGK : ∀ x, HasFDerivAt Gp (-(innerSL ℝ (KG x))) x) (hG0 : ∀ x, 0 ≤ Gp x) {BK : ℝ}
    (hBK : ∀ x, ‖KG x‖ ≤ BK) (Z : Fin k → Phase1) :
    ‖fderiv ℝ (logWeight N Gp) Z‖ ≤ (32 * k + 32 * (k : ℝ) ^ 2 * BK) * (1 + ‖Z‖) := by
  have hBK0 : 0 ≤ BK := (norm_nonneg _).trans (hBK 0)
  refine (norm_fderiv_logWeight_le (N := N) hG hGK hG0 hBK Z).trans ?_
  have := norm_nonneg Z
  nlinarith [mul_nonneg (mul_nonneg (sq_nonneg (k : ℝ)) hBK0) this,
    mul_nonneg (Nat.cast_nonneg k : (0 : ℝ) ≤ k) this]

/-- `|Δ_V φ| ≤ 48 k` for `φ = log P_k`. -/
theorem abs_velLap_logWeight_le (hG : ContDiff ℝ 2 Gp)
    (hGK : ∀ x, HasFDerivAt Gp (-(innerSL ℝ (KG x))) x) (hG0 : ∀ x, 0 ≤ Gp x)
    (Z : Fin k → Phase1) :
    |∑ i, ∑ c, fderiv ℝ (fderiv ℝ (logWeight N Gp)) Z (velBasis i c) (velBasis i c)| ≤ 48 * k := by
  have h0 := velLap_logWeight_nonneg (N := N) hG hGK hG0 Z
  simp only [velBasis] at *
  rw [abs_of_nonneg h0]
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp
  rw [velLap_logWeight hG hGK hG0 hk]
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have he := retEnergy_nonneg (N := N) hG0 Z
  have hV : 0 ≤ ∑ i, ‖(Z i).2‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  set Q := (k : ℝ) + retEnergy N Gp Z
  have hQ : (k : ℝ) ≤ Q := by simp only [Q]; linarith
  have hQ0 : 0 < Q := by linarith
  have h1 : 3 * k / Q ≤ 3 := by rw [div_le_iff₀ hQ0]; linarith
  have h2 : 0 ≤ 2 * (∑ i, ‖(Z i).2‖ ^ 2) / Q ^ 2 := by positivity
  nlinarith

/-- `e^φ H = P_k H` as functions, `φ = log P_k`. -/
theorem expWt_logWeight (hG0 : ∀ x, 0 ≤ Gp x) (H : (Fin k → Phase1) → ℝ) :
    expWt (logWeight N Gp) H = fun Z => retWeight N Gp Z * H Z := by
  funext Z; simp only [expWt, exp_logWeight hG0]

/-- `K_L = K_ζ − K_a` is bounded (`norm_kernelSmooth_le`). -/
theorem exists_norm_kLoc_le {ψ : Space → ℝ} (hψ : IsRadialMollifier ψ) {ζ a : ℝ} (hζ : 0 < ζ)
    (ha : 0 < a) : ∃ K : ℝ, 0 ≤ K ∧ ∀ x, ‖kLoc ψ ζ a x‖ ≤ K := by
  obtain ⟨C1, hC1, h1⟩ := Cube.norm_kernelSmooth_le hψ hζ
  obtain ⟨C2, hC2, h2⟩ := Cube.norm_kernelSmooth_le hψ ha
  exact ⟨C1 + C2, by positivity, fun x => (norm_sub_le _ _).trans (add_le_add (h1 x) (h2 x))⟩

/-- `hGB` (A55(a)): `G_L = Φ_ζ − Φ_a ≤ B_G` (`abs_potentialSmooth_le`, `potentialSmooth_nonneg`). -/
theorem exists_pairPot_le {ψ : Space → ℝ} (hψ : IsRadialMollifier ψ) {ζ a : ℝ} (hζ : 0 < ζ)
    (ha : 0 < a) : ∃ BG : ℝ, ∀ x, potentialSmooth ψ ζ x - potentialSmooth ψ a x ≤ BG := by
  obtain ⟨C, hC⟩ := Cube.abs_potentialSmooth_le hψ hζ
  exact ⟨C, fun x => by
    have := potentialSmooth_nonneg hψ ha x
    linarith [le_abs_self (potentialSmooth ψ ζ x), hC x]⟩

end TerminalFieldCoulomb.Hierarchy
