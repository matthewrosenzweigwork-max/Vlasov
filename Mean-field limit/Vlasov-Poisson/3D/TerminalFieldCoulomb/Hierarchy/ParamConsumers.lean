import Mathlib
import TerminalFieldCoulomb.Hierarchy.AcceptanceDet
import TerminalFieldCoulomb.Hierarchy.AuxEnergyTailUniform
import TerminalFieldCoulomb.Prep.ParamHelpers

/-!
# Consumer helpers for the `aux_energy_tail` instance at the corresponding source passage (advisory A19, A17 (ii))

* `bParam_pos`, `continuous_bParam`: the threshold `b(s) = R a m³ e^{A s √m}` is positive and
  continuous in `s` (`N ≥ 1`, `0 < ν ≤ 1`).
* `eventually_bParam_le_one`: under the first limit of `eq:budget` and `ν_N → 0`, eventually
  `b(s) ≤ 1` for every `s ∈ [0, T]` (from `budget_consequences.1` and `bParam_mono`, `A ≥ 0`).
  This is the bound `B̄ = 1` consumed by `aux_energy_tail_uniform`.
* `pairEnergy_le_of_accept`, `pairEnergy_local_le_of_accept`: the uniform initial energy (A17 (ii)).
  On `{acceptFactor > 0}` with velocities bounded by `V`, `initial_bound` with `k = N` gives
  `H(0) ≤ (V² + L + 1)/2 + R/N`, hence `H(0) ≤ C₀/2 + 1` with `C₀ = 1 + V² + L + 1` whenever
  `R ≤ N`. The same bound holds for the local energy `H^a ≤ H` (`a > 0`).
* `pairEnergy_le_of_accept_RParam`: the instance `R = R_N = e^{Γ_N/100} ≤ N^{1/300} ≤ N`
  (`prep_R_bound`), so `M₀ = C₀/2 + 1` is independent of `N` and `ν`.
-/

namespace TerminalFieldCoulomb.Hierarchy

open Set Filter Topology
open TerminalFieldCoulomb.Potential TerminalFieldCoulomb.Existence TerminalFieldCoulomb.Prep

section Threshold

variable {N : ℕ} {ν : ℝ}

/-- `m = log (2/a) > 0` (`m ≥ log 2`). -/
theorem mParam_pos (hN : 1 ≤ N) (hν : 0 < ν) (hν1 : ν ≤ 1) : 0 < mParam N ν := by
  rw [mParam_eq hN hν]
  have hL : 0 ≤ Real.log N := Real.log_nonneg (by exact_mod_cast hN)
  have hl : 0 ≤ -Real.log ν := by linarith [Real.log_nonpos hν.le hν1]
  have h2 := Real.log_pos (show (1 : ℝ) < 2 by norm_num)
  have : 0 ≤ min (Real.log N / 3) (-Real.log ν) := le_min (by linarith) hl
  linarith

/-- **`b(s) > 0`** for `N ≥ 1`, `0 < ν ≤ 1` and every `A, s`. -/
theorem bParam_pos (A s : ℝ) (hN : 1 ≤ N) (hν : 0 < ν) (hν1 : ν ≤ 1) : 0 < bParam A N ν s := by
  have := aParam_pos hN hν
  have := mParam_pos hN hν hν1
  unfold bParam RParam
  positivity

/-- **`s ↦ b(s)` is continuous.** -/
theorem continuous_bParam (A : ℝ) (N : ℕ) (ν : ℝ) : Continuous (bParam A N ν) := by
  unfold bParam
  fun_prop

/-- **Eventually `b ≤ 1` on `[0, T]`** (A19), from `budget_consequences.1` and `bParam_mono`. -/
theorem eventually_bParam_le_one (A T : ℝ) (hA : 0 ≤ A) {ν : ℕ → ℝ}
    (hpos : ∀ N, 1 ≤ N → 0 < ν N) (hν0 : Tendsto ν atTop (𝓝 0))
    (hlim1 : Tendsto (fun N : ℕ => (qParam N (ν N) : ℝ) * bParam A N (ν N) T ^ 2 / ν N)
      atTop (𝓝 0)) :
    ∀ᶠ N : ℕ in atTop, ∀ s ∈ Icc (0 : ℝ) T, bParam A N (ν N) s ≤ 1 := by
  have h0 := (budget_consequences A T hA hpos hν0 hlim1).1
  filter_upwards [h0.eventually (Iic_mem_nhds one_pos), eventually_ge_atTop 1,
    hν0.eventually (Iic_mem_nhds one_pos)] with N hT hN hν1 s hs
  exact (bParam_mono hA hs.2 hN (hpos N hN) hν1).trans hT

end Threshold

section InitialEnergy

variable {χ η : ℝ → ℝ} {L R : ℝ} {N : ℕ}

/-- **Uniform initial energy on the acceptance support** (A17 (ii)), from `initial_bound` with
`k = N`: `H(0) ≤ (V² + L + 1)/2 + R/N`. -/
theorem pairEnergy_le_of_accept (hη : IsExcessCut η L) (hL : 0 ≤ L) (hχ : IsAcceptCut χ)
    (hR : 0 < R) (hN : 1 ≤ N) {V : ℝ} {y : PS N} (hv : ∀ i, ‖y.2 i‖ ≤ V)
    (hacc : 0 < acceptFactor χ η R N y.1) :
    pairEnergy coulombPotential N y ≤ (V ^ 2 + L + 1) / 2 + R / N := by
  have h := initial_bound hη hL hχ hR hN hv hacc N
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have e1 : Finset.univ.filter (fun i : Fin N => (i : ℕ) < N) = Finset.univ := by
    ext i; simp
  have e2 : ∀ i : Fin N, (∑ j : Fin N,
      (if i < j ∧ (j : ℕ) < N then coulombPotential (y.1 i - y.1 j) else 0)) =
      ∑ j ∈ Finset.Ioi i, coulombPotential (y.1 i - y.1 j) := by
    intro i
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero]
    congr 1; ext j; simp
  rw [e1] at h
  simp only [e2] at h
  unfold pairEnergy
  set S := ∑ i, ‖y.2 i‖ ^ 2
  set D := ∑ i, ∑ j ∈ Finset.Ioi i, coulombPotential (y.1 i - y.1 j)
  have eS : ∑ i, ‖y.2 i‖ ^ 2 / 2 = S / 2 := by rw [Finset.sum_div]
  rw [eS]
  have e3 : (N : ℝ)⁻¹ * (S / 2) + ((N : ℝ) ^ 2)⁻¹ * D = (S + (2 / N) * D) / (2 * N) := by
    field_simp
  rw [e3, div_le_iff₀ (by positivity)]
  have e4 : ((V ^ 2 + L + 1) / 2 + R / N) * (2 * N) = (V ^ 2 + L + 1) * N + 2 * R := by
    field_simp
  rw [e4]
  nlinarith

/-- The acceptance support lies in the collision-free set. -/
theorem mem_noColl_of_accept (hχ : IsAcceptCut χ) (hR : 0 < R) {y : PS N}
    (hacc : 0 < acceptFactor χ η R N y.1) : y ∈ noColl N :=
  fun i j hij => (acceptFactor_pos hχ hR hacc).1 i j hij

/-- `H^a ≤ H` everywhere, for `a > 0` (from `g_L ≤ g`). -/
theorem pairEnergy_local_le {ψ : Space → ℝ} (hψ : IsRadialMollifier ψ) {a : ℝ} (ha : 0 < a)
    (y : PS N) : pairEnergy (potentialLocal ψ a) N y ≤ pairEnergy coulombPotential N y := by
  unfold pairEnergy
  have h : ∑ i, ∑ j ∈ Finset.Ioi i, potentialLocal ψ a (y.1 i - y.1 j) ≤
      ∑ i, ∑ j ∈ Finset.Ioi i, coulombPotential (y.1 i - y.1 j) :=
    Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
      potentialLocal_le_coulombPotential hψ ha _
  have := mul_le_mul_of_nonneg_left h (by positivity : (0 : ℝ) ≤ ((N : ℝ) ^ 2)⁻¹)
  linarith

/-- **Uniform `M₀`** (A17 (ii)): for `R ≤ N`, `H(0) ≤ C₀/2 + 1` and `H^a(0) ≤ C₀/2 + 1` on the
acceptance support, `C₀ = 1 + V² + L + 1`. -/
theorem pairEnergy_le_M0_of_accept (hη : IsExcessCut η L) (hL : 0 ≤ L) (hχ : IsAcceptCut χ)
    (hR : 0 < R) (hN : 1 ≤ N) (hRN : R ≤ N) {V : ℝ} {y : PS N} (hv : ∀ i, ‖y.2 i‖ ≤ V)
    (hacc : 0 < acceptFactor χ η R N y.1) :
    pairEnergy coulombPotential N y ≤ (1 + V ^ 2 + L + 1) / 2 + 1 ∧
      ∀ (ψ : Space → ℝ), IsRadialMollifier ψ → ∀ a : ℝ, 0 < a →
        pairEnergy (potentialLocal ψ a) N y ≤ (1 + V ^ 2 + L + 1) / 2 + 1 := by
  have h := pairEnergy_le_of_accept hη hL hχ hR hN hv hacc
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have hRN' : R / N ≤ 1 := (div_le_one hN0).2 hRN
  have h1 : pairEnergy coulombPotential N y ≤ (1 + V ^ 2 + L + 1) / 2 + 1 := by linarith
  exact ⟨h1, fun ψ hψ a ha => (pairEnergy_local_le hψ ha y).trans h1⟩

/-- `R_N ≤ N` (from `prep_R_bound`: `R_N ≤ N^{1/300}`). -/
theorem RParam_le_natCast (hN : 1 ≤ N) {ν : ℝ} (hν : 0 < ν) : RParam N ν ≤ N := by
  have h := (prep_R_bound hN hν).2.2
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  refine h.trans ?_
  calc (N : ℝ) ^ (1 / 300 : ℝ) ≤ (N : ℝ) ^ (1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num)
    _ = N := Real.rpow_one _

/-- **Uniform `M₀` at `R = R_N`** (A17 (ii)): `M₀ = C₀/2 + 1` does not depend on `N`, `ν`. -/
theorem pairEnergy_le_M0_of_accept_RParam (hη : IsExcessCut η L) (hL : 0 ≤ L)
    (hχ : IsAcceptCut χ) (hN : 1 ≤ N) {ν : ℝ} (hν : 0 < ν) {V : ℝ} {y : PS N}
    (hv : ∀ i, ‖y.2 i‖ ≤ V) (hacc : 0 < acceptFactor χ η (RParam N ν) N y.1) :
    pairEnergy coulombPotential N y ≤ (1 + V ^ 2 + L + 1) / 2 + 1 ∧
      ∀ (ψ : Space → ℝ), IsRadialMollifier ψ → ∀ a : ℝ, 0 < a →
        pairEnergy (potentialLocal ψ a) N y ≤ (1 + V ^ 2 + L + 1) / 2 + 1 :=
  pairEnergy_le_M0_of_accept hη hL hχ (by unfold RParam; positivity) hN (RParam_le_natCast hN hν)
    hv hacc

end InitialEnergy

end TerminalFieldCoulomb.Hierarchy
