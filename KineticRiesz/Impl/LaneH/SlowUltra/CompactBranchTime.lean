module

public import KineticRiesz.Impl.LaneH.SlowUltra.EndpointFamily
public import KineticRiesz.Impl.LaneH.SlowUltra.IsometryFlow
public import KineticRiesz.Impl.LaneF.ContinuumUltra.GlobalSmooth

set_option autoImplicit false
@[expose] public section
noncomputable section

namespace KineticRiesz.Impl.LaneH.SlowUltra

open MeasureTheory Set Filter KineticRiesz KineticRiesz.LaneH
open KineticRiesz.Impl.LaneH KineticRiesz.Impl.LaneD KineticRiesz.Impl.LaneD.LocalCont
open scoped ENNReal ContDiff

variable {d : ℕ}

def swapIso (hd : 2 ≤ d) : Pos d ≃ₗᵢ[ℝ] Pos d := by
  have hS := swapFirstTwo_isometry hd
  have hiso : Isometry (swapFirstTwo hd) := Isometry.of_dist_eq fun a b => by
    rw [dist_eq_norm, dist_eq_norm, ← hS.2.1, hS.1]
  let e : Pos d ≃ᵢ Pos d :=
    { toFun := swapFirstTwo hd, invFun := swapFirstTwo hd, left_inv := hS.2.2.1,
      right_inv := hS.2.2.1, isometry_toFun := hiso }
  have h0 : e 0 = 0 := by
    have := hS.2.1 0 0
    simp only [sub_self] at this
    exact this
  exact e.toRealLinearIsometryEquivOfMapZero h0

theorem swapIso_apply (hd : 2 ≤ d) (x : Pos d) : swapIso hd x = swapFirstTwo hd x :=
  rfl

theorem smoothSol_swap (hd : 2 ≤ d) {s κ a b : ℝ} {g : Phase d → ℝ} {f : ℝ → Phase d → ℝ}
    (hf : IsSmoothRieszSol s κ g a b f) :
    IsSmoothRieszSol s κ (fun z => g (swapPhase hd z)) a b (fun t z => f t (swapPhase hd z)) :=
  smoothSol_iso (swapIso hd) hf

theorem unique_of_compact_sol {s b : ℝ} (hs : 0 < s) (hsd : s < d)
    (hb : 0 ≤ b) {g : Phase d → ℝ} (hg : IsProbDensity g)
    (hgs : ContDiff ℝ ∞ g) (hgc : HasCompactSupport g)
    {F : ℝ → Phase d → ℝ} (hF : IsSmoothRieszSol s 1 g 0 b F) :
    IsUniqueSmoothSol s g 0 b F := by
  refine ⟨hF, fun F' hF' => ?_⟩
  exact ((KineticRiesz.Impl.LaneA.lem_local s (Or.inl ⟨hs,hsd⟩) g hg
    (Or.inl ⟨hgs,hgc⟩)).1 1).2 0 b le_rfl hb F' F hF' hF

/-- Both fixed smooth conditional data are endpoints of one global physical
trajectory. Advancing each by time one yields its respective slice at times
one and one plus twice the original half-window, with the actual phase swap.
The continuation starts from the left endpoint, avoiding synthetic gluing. -/
theorem compact_branch_time (hd : 3 ≤ d) {s h : ℝ} (hs : 0 < s) (hsd : s < d)
    (hlife : EqLifeRange d s) (hh : 0 < h) {g₀ : Phase d → ℝ} (hg₀ : IsProbDensity g₀)
    {u : ℝ → Phase d → ℝ} (hu : IsSmoothRieszSol s 1 g₀ (-h) h u)
    (hK : HasCompactSupport (u (-h))) :
    ∃ F : ℝ → Phase d → ℝ,
      IsUniqueSmoothSol s (u (-h)) 0 (1 + 2 * h) F ∧
      IsUniqueSmoothSol s (u (-h)) 0 1 F ∧
      IsUniqueSmoothSol s (fun z => u h (swapPhase (by omega : 2 ≤ d) z)) 0 1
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
  have hT : (0 : ℝ) ≤ 1 + 2 * h := by linarith
  have ht := KineticRiesz.Impl.LaneF.ContinuumUltra.X7g0_lifespan_top d s hd hs hlife _ hprob hsl hK
  obtain ⟨F,hF⟩ := exists_sol_of_lt_fwd (b := 1 + 2 * h) (by rw [ht]; exact ENNReal.ofReal_lt_top)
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
  have hFright : IsSmoothRieszSol s 1 (u h) 0 1 (fun t => F (t + 2 * h)) := by
    have hh' : 1 + 2 * h + -(2 * h) = 1 := by ring
    have hshift := sol_shift (-(2 * h)) hF
    rw [zero_sub, neg_neg, hEnd, hh'] at hshift
    simpa [sub_neg_eq_add] using (sol_mono hshift (by linarith) le_rfl)
  have hKright : HasCompactSupport (u h) := by
    obtain ⟨R,hR⟩ := (KineticRiesz.Impl.LaneA.lem_local s (Or.inl ⟨hs,hsd⟩) _ hprob
      (Or.inl ⟨hsl,hK⟩)).2.1 hK 1 0 (1 + 2 * h) le_rfl hT F hF
    rw [← hEnd]
    exact (isCompact_closedBall (0 : Phase d) R).of_isClosed_subset isClosed_closure
      (hR (2 * h) ⟨h2h,by linarith⟩)
  refine ⟨F, unique_of_compact_sol hs hsd hT hprob hsl hK hF,
    unique_of_compact_sol hs hsd zero_le_one hprob hsl hK (sol_mono hF le_rfl (by linarith)), ?_⟩
  have hKright' : HasCompactSupport (fun z => u h (swapPhase hd₂ z)) :=
    hKright.comp_homeomorph (phaseIso (swapIso hd₂)).toHomeomorph
  exact unique_of_compact_sol hs hsd zero_le_one (isProbDensity_swap hd₂ hprobr) hsR' hKright'
    (smoothSol_swap hd₂ hFright)

end KineticRiesz.Impl.LaneH.SlowUltra
