module

public import KineticRiesz.Impl.LaneH.SlowUltra.CompactBranchTime
public import KineticRiesz.Impl.LaneH.SlowUltra.PositionDrift

set_option autoImplicit false
@[expose] public section
noncomputable section

namespace KineticRiesz.Impl.LaneH.SlowUltra

open MeasureTheory Set Filter KineticRiesz KineticRiesz.LaneH
open KineticRiesz.Impl.LaneH KineticRiesz.Impl.LaneD
open scoped ENNReal NNReal

variable {d : ℕ}

theorem integral_sol_comp_flow {s B : ℝ} (hs : 0 < s) (hsd : s < d) (hB : 0 < B)
    {g : Phase d → ℝ} {F : ℝ → Phase d → ℝ} (hF : IsSmoothRieszSol s 1 g 0 B F)
    {Φ : ℝ → Phase d → Phase d} (hΦ : IsSmoothCharFlow s 1 F 0 B Φ)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) B) (ψ : Phase d → ℝ) :
    (∫ z, ψ z * F t z) = ∫ z, ψ (Φ t z) * g z := by
  obtain ⟨Y,Yi,hYc,hYic,hinv,hconst,hΦY,hmp⟩ :=
    charFlow_eq_flow_mp (Or.inl ⟨hs,hsd⟩) hB le_rfl hB.le hF hΦ
  let e : Phase d ≃ₜ Phase d :=
    { toFun := Y t, invFun := Yi t, left_inv := (hinv t).1, right_inv := (hinv t).2,
      continuous_toFun := hYc.comp (continuous_const.prodMk continuous_id),
      continuous_invFun := hYic.comp (continuous_const.prodMk continuous_id) }
  calc
    _ = ∫ z, ψ (Y t z) * F t (Y t z) :=
      ((hmp t).integral_comp e.measurableEmbedding (fun z => ψ z * F t z)).symm
    _ = _ := integral_congr_ae (ae_of_all _ (fun z => by simp only [hconst t ht z, hΦY t ht z]))

theorem swap_integral_neg (hd : 2 ≤ d) (ψ : Pos d → ℝ) {f : Phase d → ℝ}
    (hodd : ∀ x, ψ (swapFirstTwo hd x) = -ψ x) :
    (∫ z, ψ z.1 * f (swapPhase hd z)) = -(∫ z, ψ z.1 * f z) := by
  let e := (phaseIso (swapIso hd)).toHomeomorph
  have he : MeasurableEmbedding (swapPhase hd) := e.measurableEmbedding
  calc
    _ = ∫ z, -((ψ (swapPhase hd z).1) * f (swapPhase hd z)) :=
      integral_congr_ae (ae_of_all _ (fun z => by
        change ψ z.1 * f (swapPhase hd z) = -(ψ (swapFirstTwo hd z.1) * f (swapPhase hd z))
        rw [hodd,neg_mul,neg_neg]))
    _ = _ := by
      rw [integral_neg]
      exact congrArg Neg.neg ((swapPhase_measurePreserving hd).integral_comp he (fun z => ψ z.1 * f z))

/-- The actual endpoint families constructed by lem:gavg have a small
averaged continuum prediction for an antisymmetric position test. -/
theorem compact_branch_cancellation (hd : 3 ≤ d) {s h : ℝ} (hs : 0 < s) (hlife : EqLifeRange d s)
    (hh : 0 < h) {g₀ : Phase d → ℝ} (hg₀ : IsProbDensity g₀)
    {u : ℝ → Phase d → ℝ} (hu : IsSmoothRieszSol s 1 g₀ (-h) h u)
    (hK : HasCompactSupport (u (-h))) {L : ℝ≥0} {ψ : Pos d → ℝ} (hψ : LipschitzWith L ψ)
    (hodd : ∀ x, ψ (swapFirstTwo (by omega : 2 ≤ d) x) = -ψ x) :
    ∃ Fminus Fplus : ℝ → Phase d → ℝ,
      IsUniqueSmoothSol s (u (-h)) 0 1 Fminus ∧
      IsUniqueSmoothSol s (fun z => u h (swapPhase (by omega : 2 ≤ d) z)) 0 1 Fplus ∧
      |((∫ z, ψ z.1 * Fminus 1 z) + (∫ z, ψ z.1 * Fplus 1 z)) / 2| ≤
        (L : ℝ) * h * (1 + (∫ z, ‖z.2‖ ^ 2 * u (-h) z) +
          ∫ q : Phase d × Phase d, rieszPotential s (q.1.1 - q.2.1) * (u (-h) q.1 * u (-h) q.2)) := by
  have hsd' : s + 1 < d := by linarith [hlife.2.trans (min_le_left _ _)]
  have hsd : s < d := by linarith
  have hB : 0 < 1 + 2*h := by linarith
  obtain ⟨F,hF,hm,hp⟩ := compact_branch_time hd hs hsd hlife hh hg₀ hu hK
  obtain ⟨Φ,hΦ⟩ := G4b.exists_smoothCharFlow (Or.inl ⟨hs,hsd⟩) hF.1 le_rfl hB.le
  have hL : -h ∈ Icc (-h) h := ⟨le_rfl,by linarith⟩
  have hprob := smooth_slice_probability (Or.inl ⟨hs,hsd⟩) hg₀ (by linarith) (by linarith) hh.le hu (-h) hL
  let h₂ : 2 ≤ d := by omega
  refine ⟨F,fun t z => F (t+2*h) (swapPhase h₂ z),hm,hp,?_⟩
  have h1 : (1 : ℝ) ∈ Icc 0 (1+2*h) := ⟨zero_le_one,by linarith⟩
  have h2 : 1+2*h ∈ Icc (0 : ℝ) (1+2*h) := ⟨hB.le,le_rfl⟩
  have hb := position_drift_of_energy hs hsd' hB zero_le_one h1.2 le_rfl hprob hK hF.1 hΦ hψ
  change |((∫ z, ψ z.1 * F 1 z) + (∫ z, ψ z.1 * F (1+2*h) (swapPhase h₂ z))) / 2| ≤ _
  rw [swap_integral_neg h₂ ψ hodd,← sub_eq_add_neg,
    integral_sol_comp_flow hs hsd hB hF.1 hΦ h1 (fun z => ψ z.1),
    integral_sol_comp_flow hs hsd hB hF.1 hΦ h2 (fun z => ψ z.1)]
  rw [abs_div,abs_of_pos (by norm_num : (0 : ℝ) < 2), div_le_iff₀ (by norm_num : (0 : ℝ) < 2),
    abs_sub_comm]
  exact hb.trans (by ring_nf; exact le_rfl)

end KineticRiesz.Impl.LaneH.SlowUltra
