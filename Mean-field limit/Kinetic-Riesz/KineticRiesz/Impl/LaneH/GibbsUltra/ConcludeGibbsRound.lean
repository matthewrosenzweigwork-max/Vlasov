module
public import KineticRiesz.Ext.KRFinal.Build
public import KineticRiesz.Impl.LaneH.GibbsUltra.FinishGibbsRound
public import KineticRiesz.Ext.KRFinal.Continuum
public import KineticRiesz.Ext.KRRec.Energy
public import KineticRiesz.Ext.KRRec.Fixed
public import KineticRiesz.Ext.KRRec.Time
set_option autoImplicit false
@[expose] public section
noncomputable section
namespace KineticRiesz.Impl.LaneH.GibbsUltra
open MeasureTheory Set Metric Filter Topology KineticRiesz.LaneG
  KineticRiesz.Impl.LaneG.Failure KineticRiesz.Impl.LaneC.FailIII KineticRiesz.Impl.LaneG.FailEnt
open scoped ENNReal
variable {d : ℕ}
open KineticRiesz.LaneH
open KRCycles KineticRiesz.Impl.LaneG.Round
variable {n : ℕ}

variable {δ : FailData d} {s a b c u V R lam : ℝ} {j : ℕ}
open KineticRiesz.Pro.Round KineticRiesz.Pro.Round.Recovery
variable {η W r K U : ℝ} {E : ℕ → ℕ → ℝ}
    {X : ℕ → (n : ℕ) → (Fin n → Param d) → Config d (2*n)}
    {M σ : ℕ → ℝ}

open scoped ContDiff
open KineticRiesz.LaneG.Scaling KineticRiesz.LaneF
theorem conclude_gibbs_round (P : Population δ s lam a b c η u E V R r K U X M σ)
    {φ : Pos d → ℝ} (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ)
    (hφb : ∀ x, 0 ≤ φ x ∧ φ x ≤ 1) (hφS : ∀ x, φ x + φ (srcS d x) ≤ 1)
    (hu : 0 < u) (hr : lam * 1 ^ 2 * u ^ (s + 2) = 1)
    (hx : ∀ᶠ j in atTop, ∀ o, ∀ t : ℝ, 0 < t → ∀ᶠ n in atTop,
      Precise s lam a R (σ (2*n)) t o (X j n) (event δ j a b c u (E j) V R n))
    (hg : GoodDom (failF δ s) (fun j n => mixed δ s lam (stepH a (2*n)) j
      (event δ j a b c u (E j) V R n) (X j n))) :
    let f0 := pushDens (phaseScale d hu.ne' hu.ne') (failF δ s)
        ∃ Q : (N : ℕ) → Config d N → ℝ,
          (∀ N, ContDiff ℝ ∞ (Q N) ∧ IsProbDens (Q N) ∧ IsSymmetric (densLaw (Q N))) ∧
          InitCond f0 (lawSeq Q) ∧ EnergyCond s f0 (lawSeq Q) ∧
          (∀ N, AEMeasurable (phaseAtOne (d := d) (N := N) s) (lawSeq Q N)) ∧
          (∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop, Even N → ∀ h : 0 < N,
            ∫ Z, φ (u⁻¹ • (phaseAtOne s Z ⟨0, h⟩).1) ∂(lawSeq Q N) ≤ 1 / 2 + ε) ∧
          (∃ C : ℝ, ∀ᶠ N : ℕ in atTop, InformationTheory.klDiv (lawSeq Q N) (prodLaw f0 N) ≤
            ENNReal.ofReal (C * N * Real.log N)) ∧
          (∀ Iplus : Finset (Fin d), ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop,
            observedEntropy (roundX Iplus ((N : ℝ) ^ (-b))) (lawSeq Q N) f0 ≤ ENNReal.ofReal (ε * N) ∧
            observedEntropy (roundV Iplus ((N : ℝ) ^ (a - b))) (lawSeq Q N) f0 ≤ ENNReal.ofReal (ε * N)) ∧
          (∀ B : ℝ, EqGibbs s f0 (lawSeq Q) B) ∧
          ∀ B : ℝ, ∀ Iplus : Finset (Fin d), ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop,
            ∀ β ∈ Set.Icc (0 : ℝ) B,
            observedGibbsEntropy s (roundX Iplus ((N : ℝ)^(-b))) (lawSeq Q N) f0 β ≤ ENNReal.ofReal (ε*N) ∧
            observedGibbsEntropy s (roundV Iplus ((N : ℝ)^(a-b))) (lawSeq Q N) f0 β ≤ ENNReal.ofReal (ε*N) := by
  intro f0
  have T := P.toSetup
  have ho := observed T P.bar P.bound P.zero P.pos hx
  obtain ⟨hd,hk⟩ := T.hDK hg
  obtain ⟨L,hL⟩ := hφ.lipschitzWith_of_hasCompactSupport hc (by simp)
  exact finish_gibbs_round T.H.hd T.H.hs T.H.hsd (isCcProbDensity_failF T.H.hd T.hD)
    hu hr hφ.continuous hφb a b (P := raw δ s lam a b c u E V R X)
    (fun j n => isSymmetric_roundLawGen _ _ _ _ _ _) T.hprob T.hS hd hk
    (growth d s lam r) (growth_nonneg T.H.hs T.hlam T.hr) T.hfull ho (T.hE_out hk)
    (setup_fill_roundPotential T hg hu (fun n => ((2*n:ℕ):ℝ)^(-b))) (T.hT hφb hφS hL)

end KineticRiesz.Impl.LaneH.GibbsUltra
