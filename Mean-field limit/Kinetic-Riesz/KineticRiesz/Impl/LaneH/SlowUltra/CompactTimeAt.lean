module

public import KineticRiesz.Impl.LaneH.SlowUltra.CompactCancellation

set_option autoImplicit false
@[expose] public section
noncomputable section

namespace KineticRiesz.Impl.LaneH.SlowUltra

open MeasureTheory Set Filter KineticRiesz KineticRiesz.LaneH
open KineticRiesz.Impl.LaneH KineticRiesz.Impl.LaneD
open KineticRiesz.Impl.LaneD.LocalCont
open scoped ENNReal NNReal ContDiff

variable {d : ℕ}

/-- Both fixed smooth conditional data are endpoints of one global physical
trajectory. Advancing each by time T yields its respective slice at times
T and T plus twice the original half-window, with the actual phase swap.
The continuation starts from the left endpoint, avoiding synthetic gluing. -/
theorem compact_branch_time_at (hd : 3 ≤ d) {s h T : ℝ} (hs : 0 < s) (hsd : s < d)
    (hlife : EqLifeRange d s) (hh : 0 < h) (hobs : 0 < T) {g₀ : Phase d → ℝ} (hg₀ : IsProbDensity g₀)
    {u : ℝ → Phase d → ℝ} (hu : IsSmoothRieszSol s 1 g₀ (-h) h u)
    (hK : HasCompactSupport (u (-h))) :
    ∃ F : ℝ → Phase d → ℝ,
      IsUniqueSmoothSol s (u (-h)) 0 (T + 2 * h) F ∧
      IsUniqueSmoothSol s (u (-h)) 0 T F ∧
      IsUniqueSmoothSol s (fun z => u h (swapPhase (by omega : 2 ≤ d) z)) 0 T
        (fun t z => F (t + 2 * h) (swapPhase (by omega : 2 ≤ d) z)) := by
  let hd₂ : 2 ≤ d := by omega
  have hL : -h ∈ Icc (-h) h := ⟨le_rfl,by linarith⟩
  have hR : h ∈ Icc (-h) h := ⟨by linarith,le_rfl⟩
  have hprob := smooth_slice_probability (Or.inl ⟨hs,hsd⟩) hg₀ (by linarith) (by linarith) hh.le hu (-h) hL
  have hprobr := smooth_slice_probability (Or.inl ⟨hs,hsd⟩) hg₀ (by linarith) (by linarith) hh.le hu h hR
  have hsl := SpatialDecay.contDiff_slice hL hu.smooth
  have hsR := SpatialDecay.contDiff_slice hR hu.smooth
  have hsR' : ContDiff ℝ ∞ (fun z => u h (swapPhase hd₂ z)) :=
    hsR.comp (phaseIso (swapIso hd₂)).contDiff
  have h2h : (0 : ℝ) ≤ 2 * h := by linarith
  have hT : (0 : ℝ) ≤ T + 2 * h := by linarith
  have ht := KineticRiesz.Impl.LaneF.ContinuumUltra.X7g0_lifespan_top d s hd hs hlife _ hprob hsl hK
  obtain ⟨F,hF⟩ := exists_sol_of_lt_fwd (b := T + 2 * h) (by rw [ht]; exact ENNReal.ofReal_lt_top)
  have hFshort : IsSmoothRieszSol s 1 (u (-h)) 0 (2 * h) F :=
    sol_mono hF le_rfl (by linarith)
  have huShift : IsSmoothRieszSol s 1 (u (-h)) 0 (2 * h) (fun t => u (t-h)) := by
    have h := sol_shift h hu
    convert h using 2 <;> linarith
  have hEnd : F (2 * h) = u h := by
    have he := (unique_of_compact_sol hs hsd h2h hprob hsl hK hFshort).2
      _ huShift (2*h) ⟨h2h,le_rfl⟩
    have hh' : 2 * h - h = h := by ring
    rw [hh'] at he
    exact he.symm
  have hFright : IsSmoothRieszSol s 1 (u h) 0 T (fun t => F (t + 2 * h)) := by
    have hh' : T + 2 * h + -(2 * h) = T := by ring
    have hshift := sol_shift (-(2 * h)) hF
    rw [zero_sub, neg_neg, hEnd, hh'] at hshift
    simpa [sub_neg_eq_add] using (sol_mono hshift (by linarith) le_rfl)
  have hKright : HasCompactSupport (u h) := by
    obtain ⟨R,hR⟩ := (KineticRiesz.Impl.LaneA.lem_local s (Or.inl ⟨hs,hsd⟩) _ hprob
      (Or.inl ⟨hsl,hK⟩)).2.1 hK 1 0 (T + 2 * h) le_rfl hT F hF
    rw [← hEnd]
    exact (isCompact_closedBall (0 : Phase d) R).of_isClosed_subset isClosed_closure
      (hR (2 * h) ⟨h2h,by linarith⟩)
  refine ⟨F, unique_of_compact_sol hs hsd hT hprob hsl hK hF,
    unique_of_compact_sol hs hsd hobs.le hprob hsl hK (sol_mono hF le_rfl (by linarith)), ?_⟩
  have hKright' : HasCompactSupport (fun z => u h (swapPhase hd₂ z)) :=
    hKright.comp_homeomorph (phaseIso (swapIso hd₂)).toHomeomorph
  exact unique_of_compact_sol hs hsd hobs.le (isProbDensity_swap hd₂ hprobr) hsR' hKright'
    (smoothSol_swap hd₂ hFright)

/-- The actual endpoint families constructed by lem:gavg have a small
averaged continuum prediction for an antisymmetric position test. -/
theorem compact_branch_cancellation_at (hd : 3 ≤ d) {s h T : ℝ} (hs : 0 < s) (hlife : EqLifeRange d s)
    (hh : 0 < h) (hobs : 0 < T) {g₀ : Phase d → ℝ} (hg₀ : IsProbDensity g₀)
    {u : ℝ → Phase d → ℝ} (hu : IsSmoothRieszSol s 1 g₀ (-h) h u)
    (hK : HasCompactSupport (u (-h))) {L : ℝ≥0} {ψ : Pos d → ℝ} (hψ : LipschitzWith L ψ)
    (hodd : ∀ x, ψ (swapFirstTwo (by omega : 2 ≤ d) x) = -ψ x) :
    ∃ Fminus Fplus : ℝ → Phase d → ℝ,
      IsUniqueSmoothSol s (u (-h)) 0 T Fminus ∧
      IsUniqueSmoothSol s (fun z => u h (swapPhase (by omega : 2 ≤ d) z)) 0 T Fplus ∧
      |((∫ z, ψ z.1 * Fminus T z) + (∫ z, ψ z.1 * Fplus T z)) / 2| ≤
        (L : ℝ) * h * (1 + (∫ z, ‖z.2‖ ^ 2 * u (-h) z) +
          ∫ q : Phase d × Phase d, rieszPotential s (q.1.1 - q.2.1) * (u (-h) q.1 * u (-h) q.2)) := by
  have hsd' : s + 1 < d := by linarith [hlife.2.trans (min_le_left _ _)]
  have hsd : s < d := by linarith
  have hB : 0 < T + 2*h := by linarith
  obtain ⟨F,hF,hm,hp⟩ := compact_branch_time_at hd hs hsd hlife hh hobs hg₀ hu hK
  obtain ⟨Φ,hΦ⟩ := G4b.exists_smoothCharFlow (Or.inl ⟨hs,hsd⟩) hF.1 le_rfl hB.le
  have hL : -h ∈ Icc (-h) h := ⟨le_rfl,by linarith⟩
  have hprob := smooth_slice_probability (Or.inl ⟨hs,hsd⟩) hg₀ (by linarith) (by linarith) hh.le hu (-h) hL
  let h₂ : 2 ≤ d := by omega
  refine ⟨F,fun t z => F (t+2*h) (swapPhase h₂ z),hm,hp,?_⟩
  have h1 : T ∈ Icc 0 (T+2*h) := ⟨hobs.le,by linarith⟩
  have h2 : T+2*h ∈ Icc (0 : ℝ) (T+2*h) := ⟨hB.le,le_rfl⟩
  have hb := position_drift_of_energy hs hsd' hB hobs.le h1.2 le_rfl hprob hK hF.1 hΦ hψ
  change |((∫ z, ψ z.1 * F T z) + (∫ z, ψ z.1 * F (T+2*h) (swapPhase h₂ z))) / 2| ≤ _
  rw [swap_integral_neg h₂ ψ hodd,← sub_eq_add_neg,
    integral_sol_comp_flow hs hsd hB hF.1 hΦ h1 (fun z => ψ z.1),
    integral_sol_comp_flow hs hsd hB hF.1 hΦ h2 (fun z => ψ z.1)]
  rw [abs_div,abs_of_pos (by norm_num : (0 : ℝ) < 2), div_le_iff₀ (by norm_num : (0 : ℝ) < 2),
    abs_sub_comm]
  exact hb.trans (by ring_nf; exact le_rfl)

end KineticRiesz.Impl.LaneH.SlowUltra
