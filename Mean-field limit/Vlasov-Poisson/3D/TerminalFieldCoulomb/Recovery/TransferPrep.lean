import Mathlib
import TerminalFieldCoulomb.Hierarchy.AcceptanceDet
import TerminalFieldCoulomb.Hierarchy.EnergyIdentity
import TerminalFieldCoulomb.Hierarchy.EnlargedLaunch

/-!
# `rec_transfer_generic` (the corresponding source passage): reusable pieces

* `fullEnergy_eq_pairEnergy`: the energy of `acceptance_prep` (via `tagPotential`) is the
  `pairEnergy coulombPotential` of `energycond`.
* `norm_vel_sq_le_two_mul_pairEnergy`: `|vᵢ|² ≤ 2 N H_N` (used in `D_N^* ≤ C_T N (1 + sup H_N)`).
* `lintegral_reject_le`: on the product extension, a bound valid conditionally on every
  `ℱ₀`-measurable level event `{a(X₀) ≤ u}` integrates to the rejection event
  `{ξ ≥ a(X₀)}` (the use of `eq:energycond` on `𝒜ᶜ`).
-/

namespace TerminalFieldCoulomb.Recovery

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal
open TerminalFieldCoulomb TerminalFieldCoulomb.Potential TerminalFieldCoulomb.Hierarchy
  TerminalFieldCoulomb.Prep TerminalFieldCoulomb.Existence

section Energy

variable {N : ℕ}

/-- The symmetric double sum over `j ≠ i` is twice the sum over `i < j`. -/
theorem sum_erase_eq_two_sum_Ioi (g : Space → ℝ) (hg : ∀ x, g (-x) = g x) (x : Fin N → Space) :
    ∑ i, ∑ j ∈ Finset.univ.erase i, g (x i - x j) = 2 * ∑ i, ∑ j ∈ Finset.Ioi i, g (x i - x j) := by
  have h1 : ∀ i : Fin N, ∑ j ∈ Finset.univ.erase i, g (x i - x j) =
      ∑ j ∈ Finset.Ioi i, g (x i - x j) + ∑ j ∈ Finset.Iio i, g (x i - x j) := by
    intro i
    have : Finset.univ.erase i = Finset.Iio i ∪ Finset.Ioi i := by
      ext j
      simp only [Finset.mem_erase, Finset.mem_univ, Finset.mem_union, Finset.mem_Iio,
        Finset.mem_Ioi, and_true]
      exact ⟨fun h => lt_or_gt_of_ne h, fun h => h.elim ne_of_lt ne_of_gt⟩
    rw [this, Finset.sum_union (by
      rw [Finset.disjoint_left]; intro a ha hb
      exact lt_asymm (Finset.mem_Iio.1 ha) (Finset.mem_Ioi.1 hb)), add_comm]
  simp only [h1, Finset.sum_add_distrib]
  have h2 : ∑ i : Fin N, ∑ j ∈ Finset.Iio i, g (x i - x j) =
      ∑ i : Fin N, ∑ j ∈ Finset.Ioi i, g (x i - x j) := by
    rw [Finset.sum_sigma', Finset.sum_sigma']
    refine Finset.sum_bij' (fun p _ => ⟨p.2, p.1⟩) (fun p _ => ⟨p.2, p.1⟩) ?_ ?_ ?_ ?_ ?_
    · intro p hp; simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_Iio, true_and,
        Finset.mem_Ioi] at hp ⊢; exact hp
    · intro p hp; simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_Iio, true_and,
        Finset.mem_Ioi] at hp ⊢; exact hp
    · intro p _; rfl
    · intro p _; rfl
    · intro p _
      show g (x p.1 - x p.2) = g (x p.2 - x p.1)
      rw [← hg (x p.2 - x p.1), neg_sub]
  rw [h2]; ring

theorem coulombPotential_neg (x : Space) : coulombPotential (-x) = coulombPotential x := by
  simp [coulombPotential]

/-- **`fullEnergy` is `pairEnergy`** of the Coulomb potential. -/
theorem fullEnergy_eq_pairEnergy (x v : Fin N → Space) :
    fullEnergy N x v = pairEnergy coulombPotential N (x, v) := by
  unfold fullEnergy pairEnergy tagPotential
  have h := sum_erase_eq_two_sum_Ioi coulombPotential coulombPotential_neg x
  rw [← Finset.mul_sum]
  dsimp only
  rw [h]
  by_cases hN : N = 0
  · subst hN; simp
  · have : (N : ℝ) ≠ 0 := by exact_mod_cast hN
    field_simp

/-- **`|vᵢ|² ≤ 2 N H_N`** (the corresponding source passage). -/
theorem norm_vel_sq_le_two_mul_pairEnergy (hN : 1 ≤ N) (y : PS N) (i : Fin N) :
    ‖y.2 i‖ ^ 2 ≤ 2 * N * pairEnergy coulombPotential N y := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  unfold pairEnergy
  have h2 : 0 ≤ ((N : ℝ) ^ 2)⁻¹ * ∑ i, ∑ j ∈ Finset.Ioi i, coulombPotential (y.1 i - y.1 j) :=
    mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
      coulombPotential_nonneg _)
  have h1 : ‖y.2 i‖ ^ 2 / 2 ≤ ∑ j, ‖y.2 j‖ ^ 2 / 2 :=
    Finset.single_le_sum (f := fun j => ‖y.2 j‖ ^ 2 / 2) (fun j _ => by positivity)
      (Finset.mem_univ i)
  have h3 : (N : ℝ)⁻¹ * (‖y.2 i‖ ^ 2 / 2) ≤ (N : ℝ)⁻¹ * ∑ j, ‖y.2 j‖ ^ 2 / 2 :=
    mul_le_mul_of_nonneg_left h1 (by positivity)
  have h4 : ‖y.2 i‖ ^ 2 = 2 * N * ((N : ℝ)⁻¹ * (‖y.2 i‖ ^ 2 / 2)) := by field_simp
  rw [h4]
  have := mul_le_mul_of_nonneg_left (h3.trans (le_add_of_nonneg_right h2))
    (by positivity : (0 : ℝ) ≤ 2 * N)
  linarith

end Energy

section Reject

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- **Rejection event on the product extension** (use of `eq:energycond` on `𝒜ᶜ`, the corresponding source passage):
if `∫_{a ≤ u} G ≤ ∫_{a ≤ u} H` for every level `u` (the level sets of the `ℱ₀`-measurable
acceptance factor `a = acceptFactor(X₀)`), then the same bound holds on the rejection event
`{ξ ≥ a(X₀)}` of `P ⊗ Unif[0,1]`, with `ξ = Prod.snd`. -/
theorem lintegral_reject_le {a : Ω → ℝ} (ha : Measurable a) {G H : Ω → ℝ≥0∞}
    (hG : AEMeasurable G P) (hH : AEMeasurable H P)
    (h : ∀ u : ℝ, ∫⁻ ω in {ω | a ω ≤ u}, G ω ∂P ≤ ∫⁻ ω in {ω | a ω ≤ u}, H ω ∂P) :
    ∫⁻ ω', {ω' : Ω × ℝ | a ω'.1 ≤ ω'.2}.indicator (fun ω' => G ω'.1) ω'
        ∂(P.prod (volume.restrict (Icc (0 : ℝ) 1))) ≤
      ∫⁻ ω', {ω' : Ω × ℝ | a ω'.1 ≤ ω'.2}.indicator (fun ω' => H ω'.1) ω'
        ∂(P.prod (volume.restrict (Icc (0 : ℝ) 1))) := by
  have hU := isProbabilityMeasure_unif
  have hS : MeasurableSet {ω' : Ω × ℝ | a ω'.1 ≤ ω'.2} :=
    measurableSet_le (ha.comp measurable_fst) measurable_snd
  have hq := (measurePreserving_fst (μ := P) (ν := volume.restrict (Icc (0 : ℝ) 1))).quasiMeasurePreserving
  have hfm : ∀ {K : Ω → ℝ≥0∞}, AEMeasurable K P →
      AEMeasurable ({ω' : Ω × ℝ | a ω'.1 ≤ ω'.2}.indicator fun ω' => K ω'.1)
        (P.prod (volume.restrict (Icc (0 : ℝ) 1))) := fun hK =>
    (hK.comp_quasiMeasurePreserving hq).indicator hS
  rw [lintegral_prod_symm _ (hfm hG), lintegral_prod_symm _ (hfm hH)]
  refine lintegral_mono fun u => ?_
  have e : ∀ {K : Ω → ℝ≥0∞}, (∫⁻ ω, {ω' : Ω × ℝ | a ω'.1 ≤ ω'.2}.indicator
      (fun ω' => K ω'.1) (ω, u) ∂P) = ∫⁻ ω in {ω | a ω ≤ u}, K ω ∂P := by
    intro K
    have hms : MeasurableSet {ω | a ω ≤ u} := measurableSet_le ha measurable_const
    rw [← lintegral_indicator hms]
    refine lintegral_congr fun ω => ?_
    simp only [Set.indicator, Set.mem_ofPred_eq]
  rw [e, e]
  exact h u

end Reject

end TerminalFieldCoulomb.Recovery
