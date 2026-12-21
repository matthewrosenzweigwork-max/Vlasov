module

public import KineticRiesz.Impl.IntFlow

/-!
# Lipschitz inverse flows (item 2b, B2) — LANE B

For the integral-form characteristic flow of `KineticRiesz.Impl.IntFlow`, each time-`t` map
`Φ t` (`t ∈ [0,T]`) is a bijection of phase space whose inverse is Lipschitz with constant
`e^{max 1 L · T}`.

Surjectivity: `Φ t` is antilipschitz (backward Gronwall `dist_le_rev`) and Lipschitz, so its range
is closed; it is measure preserving and injective (B1), so the complement of the range is
Lebesgue-null (`LaneA.ae_mem_range_of_mp`); an open null set is empty.
-/

set_option autoImplicit false

public section

namespace KineticRiesz.Impl.IntFlow

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

variable {d : ℕ} {T : ℝ} {F : ℝ → Pos d → Pos d} {Φ : ℝ → Phase d → Phase d}

/-- `Φ t` is surjective for `t ∈ [0,T]`. -/
theorem intFlow_surjective {L B : ℝ≥0}
    (hLip : ∀ t ∈ Icc (0 : ℝ) T, LipschitzWith L (F t))
    (hB : ∀ t ∈ Icc (0 : ℝ) T, ∀ x, ‖F t x‖ ≤ B)
    (hmeas : ∀ x, AEStronglyMeasurable (fun t => F t x) (volume.restrict (Icc (0 : ℝ) T)))
    (hint : ∀ z, ∀ t ∈ Icc (0 : ℝ) T,
      IntervalIntegrable (fun u => ((Φ u z).2, F u (Φ u z).1)) volume 0 t)
    (heq : ∀ z, ∀ t ∈ Icc (0 : ℝ) T, Φ t z = z + ∫ u in (0 : ℝ)..t, ((Φ u z).2, F u (Φ u z).1))
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T) : Function.Surjective (Φ t) := by
  obtain ⟨hc, hinj, hmp⟩ := intFlow_measurePreserving hLip hB hmeas hint heq t ht
  have hanti : AntilipschitzWith ⟨Real.exp ((max 1 L : ℝ≥0) * t), (Real.exp_pos _).le⟩ (Φ t) :=
    AntilipschitzWith.of_le_mul_dist fun z z' => by
      rw [mul_comm]; exact dist_le_rev hint heq hLip hB z z' ht
  have hlip : LipschitzWith ⟨Real.exp ((max 1 L : ℝ≥0) * t), (Real.exp_pos _).le⟩ (Φ t) :=
    LipschitzWith.of_dist_le_mul fun z z' => by
      rw [mul_comm]; exact dist_le hint heq hLip hB z z' ht
  have hclosed : IsClosed (range (Φ t)) := hanti.isClosed_range hlip.uniformContinuous
  have hnull : volume (range (Φ t))ᶜ = 0 :=
    ae_iff.1 (KineticRiesz.LaneA.ae_mem_range_of_mp hc hinj hmp)
  have hempty : (range (Φ t))ᶜ = ∅ := hclosed.isOpen_compl.eq_empty_of_measure_zero hnull
  exact range_eq_univ.1 (compl_empty_iff.1 hempty)

/-- (B2) Lipschitz inverse flows: for `t ∈ [0,T]`, `Φ t` has a two-sided inverse which is
Lipschitz with constant `e^{max 1 L · T}`. -/
theorem intFlow_lipschitz_inverse {L B : ℝ≥0}
    (hLip : ∀ t ∈ Icc (0 : ℝ) T, LipschitzWith L (F t))
    (hB : ∀ t ∈ Icc (0 : ℝ) T, ∀ x, ‖F t x‖ ≤ B)
    (hmeas : ∀ x, AEStronglyMeasurable (fun t => F t x) (volume.restrict (Icc (0 : ℝ) T)))
    (hint : ∀ z, ∀ t ∈ Icc (0 : ℝ) T,
      IntervalIntegrable (fun u => ((Φ u z).2, F u (Φ u z).1)) volume 0 t)
    (heq : ∀ z, ∀ t ∈ Icc (0 : ℝ) T, Φ t z = z + ∫ u in (0 : ℝ)..t, ((Φ u z).2, F u (Φ u z).1)) :
    ∀ t ∈ Icc (0 : ℝ) T, ∃ Ψ : Phase d → Phase d, Function.LeftInverse Ψ (Φ t) ∧
      Function.RightInverse Ψ (Φ t) ∧
      LipschitzWith ⟨Real.exp ((max 1 L : ℝ≥0) * T), (Real.exp_pos _).le⟩ Ψ := by
  intro t ht
  have hinj := flow_injective hint heq hLip hB ht
  have hsurj := intFlow_surjective hLip hB hmeas hint heq ht
  let e := Equiv.ofBijective (Φ t) ⟨hinj, hsurj⟩
  refine ⟨e.symm, fun z => e.symm_apply_apply z, fun y => e.apply_symm_apply y, ?_⟩
  refine LipschitzWith.of_dist_le_mul fun y y' => ?_
  have h1 := dist_le_rev hint heq hLip hB (e.symm y) (e.symm y') ht
  have h2 : Φ t (e.symm y) = y := e.apply_symm_apply y
  have h3 : Φ t (e.symm y') = y' := e.apply_symm_apply y'
  rw [h2, h3] at h1
  have hK : (0 : ℝ) ≤ ((max 1 L : ℝ≥0) : ℝ) := NNReal.coe_nonneg _
  have hexp : Real.exp ((max 1 L : ℝ≥0) * t) ≤ Real.exp ((max 1 L : ℝ≥0) * T) :=
    Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left ht.2 hK)
  calc dist (e.symm y) (e.symm y') ≤ dist y y' * Real.exp ((max 1 L : ℝ≥0) * t) := h1
    _ ≤ dist y y' * Real.exp ((max 1 L : ℝ≥0) * T) :=
        mul_le_mul_of_nonneg_left hexp dist_nonneg
    _ = _ := by rw [mul_comm]; rfl

end KineticRiesz.Impl.IntFlow
