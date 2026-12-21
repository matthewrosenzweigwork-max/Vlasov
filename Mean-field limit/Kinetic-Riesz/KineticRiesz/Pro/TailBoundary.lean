module

public import KineticRiesz.Pro.TailAverage
public import KineticRiesz.Impl.LaneN.Packet.ZOverRC2
public import KineticRiesz.Impl.LaneP.InvMatrixC2S0

/-!
# The averaging estimate on the boundary map

Use the quantitative inverse theorem on (τ-u)⁻¹ D Z rather than D Z.
The constant needed for the coefficient and the inverse is the maximum
of two fixed constants and is independent of the distance to τ.
-/

set_option autoImplicit false
public section
namespace KineticRiesz.Pro.Packet

open Set MeasureTheory Filter Metric KineticRiesz
open KineticRiesz.Impl.LaneN.Packet KineticRiesz.Impl.LaneP.InvMatrixC2S0
open scoped ContDiff

variable {d m k j : ℕ} {s σ : ℝ}

theorem packet_boundary_inverse (d : ℕ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (Z : Pos d → Pos d) (r : ℝ), 0 < r →
      CkB 2 72 (fun ξ => r⁻¹ • fderiv ℝ Z ξ) →
      (∀ ξ, IsUnit (r⁻¹ • fderiv ℝ Z ξ) ∧ ‖Ring.inverse (r⁻¹ • fderiv ℝ Z ξ)‖ ≤ 72) →
      ∃ B : Pos d → Pos d →L[ℝ] Pos d,
        (∀ x, (fderiv ℝ Z x).comp (B x) = 1) ∧ (∀ x, (B x).comp (fderiv ℝ Z x) = 1) ∧
        (∀ l i : Fin d, CkB 2 (K / r) (Bent B l i)) := by
  obtain ⟨K, -, hK⟩ := inv_matrix_C2 (d := d) 72
  refine ⟨|K|, abs_nonneg _, ?_⟩
  intro Z r hr hQ hu
  let Q := fun ξ => r⁻¹ • fderiv ℝ Z ξ
  have he : ∀ ξ, fderiv ℝ Z ξ = r • Q ξ :=
    fun ξ => (smul_inv_smul₀ hr.ne' _).symm
  have hi (ξ : Pos d) : IsUnit (fderiv ℝ Z ξ) := by
    rw [he ξ]
    exact (ringInverse_smul_of_isUnit (hu ξ).1 hr.ne').1
  refine ⟨fun x => Ring.inverse (fderiv ℝ Z x), fun x => Ring.mul_inverse_cancel _ (hi x),
    fun x => Ring.inverse_mul_cancel _ (hi x), ?_⟩
  intro l i
  have h := hK Z Q r hr hQ hu he l i
  exact ⟨h.1, fun j hj x => (h.2 j hj x).trans (div_le_div_of_nonneg_right (le_abs_self K) hr.le)⟩

theorem packet_boundary_average (hs : 0 < s) (hsd : s < d) (hσ : 0 < σ)
    (hσs : s + 2 - d ≤ σ) (R : ℝ) (hk : k = 1 ∨ k = 2)
    (R₀ : ℝ) (hR₀ : 0 ≤ R₀) (K : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (τ δ κ M : ℝ), 1 / 2 ≤ τ → τ < 1 → δ < s →
      12 * |κ| * M / (s - δ) ≤ 1 → ∀ (y : Pos d) (Z E : ℝ → Pos d → Pos d),
      ContDiffOn ℝ 3 (fun p : ℝ × Pos d => Z p.1 p.2) (Icc 0 τ ×ˢ univ) →
      ContDiffOn ℝ 3 (fun p : ℝ × Pos d => E p.1 p.2) (Icc 0 τ ×ˢ univ) →
      (∀ ξ : Pos d, ∀ u ∈ Icc (0 : ℝ) τ,
        derivWithin (derivWithin (fun w => Z w ξ) (Icc 0 τ)) (Icc 0 τ) u =
          (κ * (1 - u) ^ (s - 2)) • E u (Z u ξ)) →
      (∀ ξ, Z 0 ξ = ξ) → (∀ ξ, Z τ ξ = y) →
      (∀ v ∈ Icc (0 : ℝ) τ, ∀ i : ℕ, 1 ≤ i → i ≤ 3 → ∀ x : Pos d,
        ‖iteratedFDeriv ℝ i (E v) x‖ ≤ M * (1 - v) ^ (-δ)) →
      ∀ u ∈ Ico (0 : ℝ) τ, ∀ (N : ℝ) (m j : ℕ), j + 1 = m + k →
      ∀ q : Phase d → ℝ, ContDiff ℝ ∞ q →
      (∀ a b : ℕ, ∃ D : ℝ, ∀ z : Phase d, ‖z‖ ^ b * ‖iteratedFDeriv ℝ a q z‖ ≤ D) →
      CkB m N (spatialDensity q) → tsupport (spatialDensity q) ⊆ closedBall 0 R →
      E u = rieszFieldSmooth s q →
      ∀ A : Pos d → ℝ, CkB 2 K A → (∀ ξ : Pos d, R₀ < ‖ξ‖ → A ξ = 0) →
      ∀ (c : Fin d) (cs : Fin j → Fin d), Integrable (fun ξ => A ξ *
        inner ℝ (eV c) (iteratedFDeriv ℝ j (E u) (Z u ξ) (fun p => eV (cs p)))) ∧
        |∫ ξ, A ξ * inner ℝ (eV c)
          (iteratedFDeriv ℝ j (E u) (Z u ξ) (fun p => eV (cs p)))| ≤
          C * N * (τ - u) ^ (-σ) := by
  obtain ⟨L,hL,hinv⟩ := packet_boundary_inverse d
  obtain ⟨C,hC,havg⟩ := packet_field_average hs hsd hσ hσs R hk R₀ hR₀ (max K L)
    (le_max_of_le_right hL)
  refine ⟨C,hC,?_⟩
  intro τ δ κ M hτ hτ1 hδ hsmall y Z E hZ hE hode h0 hy hEb u hu N m j hj q hq hdec hρ hR he A hA hAs c cs
  have hu' : u ∈ Icc (0 : ℝ) τ := ⟨hu.1, hu.2.le⟩
  obtain ⟨hQ, hQi⟩ := z_over_r_C2 hτ hτ1 hδ hsmall hZ hE hode h0 hy hEb hu' hu.2
  have hr := sub_pos.mpr hu.2
  obtain ⟨B,hBR,hBL,hBk⟩ := hinv (Z u) (τ-u) hr hQ hQi
  have hk2 : k ≤ 2 := by omega
  have hz : ContDiff ℝ ((k : WithTop ℕ∞) + 1) (Z u) :=
    (contDiff_slice hZ hu').of_le (by exact_mod_cast (show k + 1 ≤ 3 by omega))
  have ha : CkB 2 (max K L) A :=
    ⟨hA.1, fun i hi x => (hA.2 i hi x).trans (le_max_left _ _)⟩
  have hb (l i : Fin d) : CkB 2 (max K L / (τ-u)) (Bent B l i) :=
    ⟨(hBk l i).1, fun a ha x => ((hBk l i).2 a ha x).trans
      (div_le_div_of_nonneg_right (le_max_right _ _) hr.le)⟩
  rw [he]
  exact havg (τ-u) hr (by linarith [hu.1]) N m j hj q hq hdec hρ hR (Z u) B hz
    hBR hBL A (CkB_mono hk2 ha) hAs (fun l i => CkB_mono hk2 (hb l i)) c cs

#print axioms packet_boundary_inverse
#print axioms packet_boundary_average
end KineticRiesz.Pro.Packet
end
