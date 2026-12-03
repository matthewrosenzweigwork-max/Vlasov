import Mathlib
import TerminalFieldCoulomb.Hierarchy.AuxEnergyTailUniform
import TerminalFieldCoulomb.Hierarchy.MarkedEqExists
import TerminalFieldCoulomb.Hierarchy.AcceptanceDet

/-!
# Gap A: the a.s. initial-energy bound from the prepared law (the corresponding source passage--the corresponding source passage, `initial_bound`, advisory A17 (ii))

If `Y₀` has the prepared law `volume.withDensity (preparedDensityPS χ η R p f₀)` then, a.s.,
`pairEnergy (potentialLocal ψ a) N (Y₀) ≤ (1 + V² + L + 1)/2 + R/N`, where `V` bounds the velocities on the
support of `f₀` (depends on `f₀` only).  The proof: the density is `> 0` a.s. under the law; where it is
positive all velocities are `≤ V` and the acceptance factor is positive, so `initial_bound` with `k = N`
applies; and `potentialLocal ≤ coulombPotential`.
-/

namespace TerminalFieldCoulomb.Cube

open Set Function MeasureTheory Finset
open scoped ENNReal
open TerminalFieldCoulomb.Hierarchy TerminalFieldCoulomb.Potential TerminalFieldCoulomb.Existence

/-- Velocity radius of the support of `f₀`. -/
theorem occ_vel_radius {f₀ : Phase → ℝ} (hf₀ : IsAdmissibleDatum f₀) :
    ∃ V : ℝ, 0 ≤ V ∧ ∀ z, f₀ z ≠ 0 → ‖z.vel‖ ≤ V := by
  obtain ⟨r, hr⟩ := hf₀.2.2.1.isCompact.isBounded.exists_norm_le
  refine ⟨max r 0, le_max_right _ _, fun z hz => ?_⟩
  have hzs : z ∈ tsupport f₀ := subset_tsupport _ (mem_support.2 hz)
  have h1 := hr z hzs
  have h2 : ‖z.vel‖ ≤ ‖z‖ := by
    have := WithLp.norm_snd_le (p := 2) (α := Space) (β := Space) z
    simpa [Phase.vel] using this
  exact (h2.trans h1).trans (le_max_left _ _)

theorem occ_initial_energy {f₀ : Phase → ℝ} (hf₀ : IsAdmissibleDatum f₀) {V : ℝ}
    (hV : ∀ z, f₀ z ≠ 0 → ‖z.vel‖ ≤ V) {η χ : ℝ → ℝ} {L R p : ℝ} (hη : IsExcessCut η L)
    (hL : 0 ≤ L) (hχ : IsAcceptCut χ) (hR : 0 < R) {N : ℕ} (hN : 1 ≤ N) {ψ : Space → ℝ}
    (hψ : IsRadialMollifier ψ) {a : ℝ} (ha : 0 < a) {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {Y₀ : Ω → PS N} (hY₀ : Measurable Y₀)
    (hlaw : P.map Y₀ =
      volume.withDensity fun y => ENNReal.ofReal (preparedDensityPS χ η R p f₀ y)) :
    ∀ᵐ ω ∂P, pairEnergy (potentialLocal ψ a) N (Y₀ ω) ≤ (1 + V ^ 2 + L + 1) / 2 + R / N := by
  have hρm : Measurable (preparedDensityPS (N := N) χ η R p f₀) :=
    (continuous_preparedDensityPS hf₀ hη hL hχ hR hN).measurable
  set A : Set (PS N) := {y | preparedDensityPS χ η R p f₀ y ≤ 0} with hA
  have hAm : MeasurableSet A := measurableSet_le hρm measurable_const
  have hA0 : P (Y₀ ⁻¹' A) = 0 := by
    rw [← Measure.map_apply hY₀ hAm, hlaw, withDensity_apply _ hAm]
    rw [setLIntegral_congr_fun hAm (g := fun _ => 0) (fun y hy => ?_)]
    · simp
    · exact ENNReal.ofReal_eq_zero.2 hy
  have hae : ∀ᵐ ω ∂P, ω ∉ Y₀ ⁻¹' A := by exact measure_eq_zero_iff_ae_notMem.1 hA0
  filter_upwards [hae] with ω hω
  have hpos : 0 < preparedDensityPS χ η R p f₀ (Y₀ ω) := by
    simpa [hA] using hω
  set y := Y₀ ω with hy
  have hprod : (∏ i, f₀ (phase (y.1 i) (y.2 i))) ≠ 0 ∧ acceptFactor χ η R N y.1 ≠ 0 := by
    unfold preparedDensityPS at hpos
    refine ⟨fun h => ?_, fun h => ?_⟩ <;> simp [h] at hpos
  have hv : ∀ i, ‖y.2 i‖ ≤ V := fun i => by
    have h1 : f₀ (phase (y.1 i) (y.2 i)) ≠ 0 := Finset.prod_ne_zero_iff.1 hprod.1 i (mem_univ _)
    have := hV _ h1
    simpa [Phase.vel, phase] using this
  have hacc0 : 0 ≤ acceptFactor χ η R N y.1 := by
    unfold acceptFactor
    split_ifs
    · exact hχ.nonneg _
    · exact le_rfl
  have hacc : 0 < acceptFactor χ η R N y.1 := lt_of_le_of_ne hacc0 (Ne.symm hprod.2)
  have hb := initial_bound hη hL hχ hR hN hv hacc N
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have hfil : (Finset.univ.filter (fun i : Fin N => (i : ℕ) < N)) = Finset.univ :=
    Finset.filter_true_of_mem fun i _ => i.2
  rw [hfil] at hb
  have hsum : ∀ i : Fin N, ∑ j : Fin N, (if i < j ∧ (j : ℕ) < N then
      coulombPotential (y.1 i - y.1 j) else 0) =
      ∑ j ∈ Finset.Ioi i, coulombPotential (y.1 i - y.1 j) := by
    intro i
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext j; simp [j.2]
  simp only [hsum] at hb
  have hle : ∑ i : Fin N, ∑ j ∈ Finset.Ioi i, potentialLocal ψ a (y.1 i - y.1 j) ≤
      ∑ i : Fin N, ∑ j ∈ Finset.Ioi i, coulombPotential (y.1 i - y.1 j) :=
    Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
      potentialLocal_le_coulombPotential hψ ha _
  unfold pairEnergy
  have h2 : ((N : ℝ) ^ 2)⁻¹ * ∑ i : Fin N, ∑ j ∈ Finset.Ioi i, potentialLocal ψ a (y.1 i - y.1 j) ≤
      ((N : ℝ) ^ 2)⁻¹ * ∑ i : Fin N, ∑ j ∈ Finset.Ioi i, coulombPotential (y.1 i - y.1 j) :=
    mul_le_mul_of_nonneg_left hle (by positivity)
  have hfin : (N : ℝ)⁻¹ * ∑ i, ‖y.2 i‖ ^ 2 / 2 +
      ((N : ℝ) ^ 2)⁻¹ * ∑ i : Fin N, ∑ j ∈ Finset.Ioi i, coulombPotential (y.1 i - y.1 j) ≤
      (1 + V ^ 2 + L + 1) / 2 + R / N := by
    have e1 : (N : ℝ)⁻¹ * ∑ i, ‖y.2 i‖ ^ 2 / 2 = (N : ℝ)⁻¹ * (∑ i, ‖y.2 i‖ ^ 2) / 2 := by
      rw [← Finset.sum_div]; ring
    have e2 : (2 / (N : ℝ)) * ∑ i : Fin N, ∑ j ∈ Finset.Ioi i, coulombPotential (y.1 i - y.1 j) =
        2 * (N : ℝ) * (((N : ℝ) ^ 2)⁻¹ * ∑ i : Fin N, ∑ j ∈ Finset.Ioi i,
          coulombPotential (y.1 i - y.1 j)) := by field_simp
    have hK : (0 : ℝ) ≤ ((N : ℝ) ^ 2)⁻¹ * ∑ i : Fin N, ∑ j ∈ Finset.Ioi i,
        coulombPotential (y.1 i - y.1 j) := by
      refine mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
        coulombPotential_nonneg _)
    set K := ((N : ℝ) ^ 2)⁻¹ * ∑ i : Fin N, ∑ j ∈ Finset.Ioi i, coulombPotential (y.1 i - y.1 j)
    set S := ∑ i, ‖y.2 i‖ ^ 2
    rw [e2] at hb
    rw [e1]
    have : (N : ℝ) + S + 2 * N * K ≤ (1 + V ^ 2 + L + 1) * N + 2 * R := hb
    have h3 : (N : ℝ)⁻¹ * S / 2 + K ≤ (1 + V ^ 2 + L + 1) / 2 + R / N := by
      have hI : S + 2 * N * K ≤ (V ^ 2 + L + 1) * N + 2 * R := by linarith
      have h4 : (N : ℝ)⁻¹ * S / 2 + K = (S + 2 * N * K) / (2 * N) := by field_simp
      rw [h4, div_le_iff₀ (by positivity)]
      have hE : (1 + V ^ 2 + L + 1) / 2 + R / N = ((V ^ 2 + L + 1) * N + 2 * R + N) / (2 * N) := by
        field_simp; ring
      rw [hE, div_mul_cancel₀ _ (by positivity)]
      linarith
    exact h3
  linarith

end TerminalFieldCoulomb.Cube
