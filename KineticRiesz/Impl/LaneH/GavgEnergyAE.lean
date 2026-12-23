module

public import KineticRiesz.Impl.LaneH.GavgEnergyG
public import KineticRiesz.Impl.LaneH.GavgBlockD

/-! # Lane H checked helper: lem:gavg chain, node G11 (energy finiteness of the samples)
Author: worker-H (Claude Opus 5.5), 2026-12-14. Checked-helper candidate, not an anchor.
`ae_vlasovEnergyFinite_gBr`: a.s. the branch densities `g` (bounded smooth solutions supported in the
compact `K_η`) have finite energy (anchor clause `∀ᵐ ϖ ∂PL, VlasovEnergyFinite s (g ϖ)`). -/

set_option autoImplicit false

public section

namespace KineticRiesz.Impl.LaneH

open Set MeasureTheory Filter
open KineticRiesz KineticRiesz.LaneH

variable {d : ℕ}

theorem abs_le_of_isUniqueSmoothSol {s : ℝ} {f₀ : Phase d → ℝ} {a b : ℝ} {f : ℝ → Phase d → ℝ}
    (hf : IsUniqueSmoothSol s f₀ a b f) : ∃ C : ℝ, ∀ t ∈ Icc a b, ∀ z, |f t z| ≤ C := by
  obtain ⟨C, hC⟩ := hf.1.decay 0 0
  refine ⟨C, fun t ht z => ?_⟩
  have := hC t ht z 0 le_rfl
  rwa [pow_zero, one_mul, norm_iteratedFDeriv_zero, Real.norm_eq_abs] at this

theorem ae_vlasovEnergyFinite_gBr (hd : 2 ≤ d) {s : ℝ} (hs : 0 < s) (hsd : s < d) {L : ℕ}
    (π : Measure (Fin L → Pos d × Pos d)) [SFinite π] {sol : (Fin L → Pos d × Pos d) → ℝ → Phase d → ℝ}
    {h : ℝ} (hh : 0 ≤ h) {f₀ : (Fin L → Pos d × Pos d) → Phase d → ℝ}
    (hsol : ∀ᵐ ϖ ∂π, IsUniqueSmoothSol s (f₀ ϖ) (-h) h (sol ϖ)) {K : Set (Phase d)} (hK : IsCompact K)
    (hsupp : ∀ᵐ ϖ ∂π, tsupport (sol ϖ (-h)) ⊆ K ∧ tsupport (fun z => sol ϖ h (swapPhase hd z)) ⊆ K) :
    ∀ᵐ q ∂(π.prod (ProbabilityTheory.uniformOn (Set.univ : Set Bool))),
      VlasovEnergyFinite s (gBr hd sol h q) := by
  obtain ⟨RK, hRK⟩ := isBounded_iff_forall_norm_le.1 hK.isBounded
  refine ae_prodBool π ?_
  filter_upwards [hsol, hsupp] with ϖ hϖ hS b
  obtain ⟨C, hC⟩ := abs_le_of_isUniqueSmoothSol hϖ
  have hbox : ∀ z ∈ K, ‖z.1‖ ≤ RK ∧ ‖z.2‖ ≤ RK := fun z hz =>
    ⟨(norm_fst_le z).trans (hRK z hz), (norm_snd_le z).trans (hRK z hz)⟩
  cases b
  · refine vlasovEnergyFinite_of_bdd_box (by omega) hs hsd (B := C) (R := RK)
      (fun z => (le_abs_self _).trans (hC _ ⟨le_rfl, by linarith⟩ z)) (fun z hz => ?_)
    exact hbox z (hS.1 (subset_tsupport _ hz))
  · refine vlasovEnergyFinite_of_bdd_box (by omega) hs hsd (B := C) (R := RK)
      (fun z => (le_abs_self _).trans (hC _ ⟨by linarith, le_rfl⟩ _)) (fun z hz => ?_)
    exact hbox z (hS.2 (subset_tsupport (fun z => sol ϖ h (swapPhase hd z)) hz))

end KineticRiesz.Impl.LaneH
