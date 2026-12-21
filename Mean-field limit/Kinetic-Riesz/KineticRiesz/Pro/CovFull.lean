module

public import KineticRiesz.Pro.CovNonPlane
public import KineticRiesz.Pro.CovPlaneEnergy
public import KineticRiesz.Pro.CovPlaneRotations
public import KineticRiesz.Pro.CovPlaneRestoration
public import KineticRiesz.Impl.LaneA.LemLocal

set_option autoImplicit false
public section
noncomputable section

namespace KineticRiesz.Pro.Cov
open MeasureTheory Set Filter Topology KineticRiesz KineticRiesz.LaneF KineticRiesz.LaneG
open KineticRiesz.Impl.LaneA.LemEst KineticRiesz.Impl.LaneG.Failure
open KineticRiesz.LaneG.Scaling
open scoped ENNReal NNReal BoundedContinuousFunction

/-- When every spatial coordinate rotates, the negative launch uses the invariant
band around the final plane, not the axial cap used when a fixed coordinate exists. -/
theorem full_plane_cov (d q : ℕ) (hd : 2 ≤ d) (s : ℝ) (hs0 : 0 ≤ s)
    (hd₄ : 4 ≤ d) (hspos : 0 < s) (hq : 2*q = d)
    (hp : 2 ≤ d-q) (horb : orbitExp d s q < 1/4)
    (hextra : 4 ≤ d-q → Extra d s q) :
    HorizonCov d s := by
  have hs := orbit_lt hp horb
  have hss : 0 < s ∧ s < d := ⟨hspos, by linarith⟩
  have hR : (0 < s ∧ s < d) ∨ (s = 0 ∧ 2 ≤ d) := Or.inl hss
  obtain ⟨g, hcap, hcc, hrot, hdisj⟩ := CovPlane.plane_witness_data hd₄ hss
  let δ := CovPlane.data hd₄ s g
  let fc := failF δ s
  have hfcc : IsCcProbDensity fc := hcc
  have hfProb := isProbDensity_of_isCcProbDensity hfcc
  obtain ⟨φ₀, hφs, hφcc, hφb, hφS, lam₀, hlam₀, htest⟩ :=
    CovPlane.failure_cont_of_lemLocal_iso (planeS d) (isSec5Symmetry_planeS d)
      (@KineticRiesz.Impl.LaneA.lem_local) hR hfProb hfcc.1 hfcc.2.1 hdisj
  set lam : ℝ := lam₀ / 2 with hlamdef
  have hlam : 0 < lam := by rw [hlamdef]; positivity
  have hlamlt : lam < lam₀ := by rw [hlamdef]; linarith
  let a : ℝ := (lam * 1 ^ 2) ^ (-1 / (s+2))
  have ha : 0 < a := scale_pos (s := s) hlam (T := 1) one_pos
  have hrel : lam * 1 ^ 2 * a ^ (s+2) = 1 := scale_rel hs0 hlam (T := 1) one_pos
  let f₀ := pushDens (phaseScale d ha.ne' ha.ne') fc
  let φ : Pos d → ℝ := fun x => φ₀ (a⁻¹ • x)
  let es : Pos d ≃ₜ Pos d :=
    { toFun := fun x => a⁻¹ • x
      invFun := fun x => a • x
      left_inv := fun x => by simp only [smul_smul, mul_inv_cancel₀ ha.ne', one_smul]
      right_inv := fun x => by simp only [smul_smul, inv_mul_cancel₀ ha.ne', one_smul]
      continuous_toFun := continuous_const_smul (a⁻¹)
      continuous_invFun := continuous_const_smul a }
  have hφ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ ∧ HasCompactSupport φ ∧
      ∀ x, 0 ≤ φ x ∧ φ x ≤ 1 :=
    ⟨hφs.comp (contDiff_const_smul a⁻¹), hφcc.comp_homeomorph es, fun x => hφb _⟩
  have hPair : grpSize d = 2 := by simp [grpSize, hd]
  have hm : 0 < grpSize d := by rw [hPair]; norm_num
  let P := fun j n => CovPlane.planeLaunch hd₄ δ s j lam n
  have hsym : ∀ j n, IsSymmetric (P j n) := fun j n => by
    change IsSymmetric (CovPlane.planeLaunch hd₄ δ s j lam n)
    rw [CovPlane.planeLaunch_eq_symmLaw hd₄ hss hlam]
    exact isSymmetric_symmLaw _
  have hprob : ∀ j, ∀ᶠ n : ℕ in atTop, IsProbabilityMeasure (P j n) := by
    intro j
    obtain ⟨_, _, -, -, hev⟩ := CovPlane.exists_planeMix_le_pair hd₄ hspos hss.2 hlam hcap j
    filter_upwards [hev] with n hn
    change IsProbabilityMeasure (CovPlane.planeLaunch hd₄ δ s j lam n)
    rw [CovPlane.planeLaunch_eq_symmLaw hd₄ hss hlam]
    letI := hn.1
    exact isProbabilityMeasure_symmLaw _
  obtain ⟨Qm, hQm, him, hem, hsurv, -, hgap⟩ :=
    CovPlane.failure_cov_assembly (P := P) hR hfcc ha hrel hφs.continuous hφb hm hsym hprob
      (fun j => CovPlane.actual_plane_I3S hd₄ hss hcap j lam hlam)
      (CovPlane.actual_plane_I3D hd₄ hss hcap lam hlam)
      (CovPlane.actual_plane_I4K hd₄ hss hcap lam hlam)
      (CovPlane.actual_plane_I5E hd₄ hss hcap lam hlam)
      (CovPlane.actual_plane_time hd₄ hss hcap lam hlam φ₀ hφs hφcc hφb hφS)
  have hcc₀ : IsCcProbDensity f₀ := isCcProbDensity_f₀ ha hfcc
  have hf₀ : IsProbDensity f₀ ∧ ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f₀ ∧ HasCompactSupport f₀ :=
    ⟨isProbDensity_of_isCcProbDensity hcc₀, hcc₀.1, hcc₀.2.1⟩
  have hr : ∀ α z, f₀ (phaseRotation q hq.le α z) = f₀ z := by
    intro α z
    have hA := CovPlane.full_rot_bandGroup hq.le hq α
    simpa only [phaseRotation, rotLIE_apply] using
      (pushDens_phaseScale_rot ha (KineticRiesz.Impl.LaneE.X5a.rotLIE q hq.le α) (hrot _ hA) z.1 z.2)
  obtain ⟨ho, he⟩ := strict_orbit_to_F d q s (by omega) horb hextra
  refine cov_of_rotation_failure d q hd s hs0 hs hq.le hp ho he f₀ φ Qm hf₀ hr hφ hQm him hem hsurv
    (htest lam hlam hlamlt a ha hrel) ?_
  intro ε hε
  filter_upwards [hgap ε hε] with n hn
  let L : ℕ → Prop := fun M => expectFirstAtOne s φ (densLaw (Qm (M+1))) ≤ 1/2+ε
  change L (grpSize d * (n+1) - 1) at hn
  change L (2*n+1)
  have hIndex : grpSize d * (n+1) - 1 = 2*n+1 := by rw [hPair]; omega
  exact (congrArg L hIndex).mp hn

/-- Single witness selection for the full rotation regime. The full-plane-only regime outside
the equality range has positive exponent and is covered by the separate band construction. -/
theorem horizon_all (d : ℕ) (hd : 2 ≤ d) (s : ℝ) (hs0 : 0 ≤ s) (h : RotationHyp d s) :
    HorizonCov d s := by
  by_cases heq : EqRange d s
  · exact horizon_of_reselect d hd s hs0 heq h
  obtain ⟨q, hq1, hq2, hp, horb, hextra⟩ := h
  have hq : 2*q ≤ d := by omega
  rcases lt_or_eq_of_le hq with hstrict | hfull
  · exact axial_cov d q hd s hs0 hstrict hp horb hextra
  have hd₄ : 4 ≤ d := by omega
  have hspos : 0 < s := lt_of_le_of_ne hs0 (by
    intro hzero
    have hs' : s = 0 := hzero.symm
    subst s
    apply heq
    by_cases h4 : d = 4
    · exact Or.inr (Or.inr (Or.inl ⟨h4, by norm_num⟩))
    · have h5 : 5 ≤ d := by omega
      have h5' : (5 : ℝ) ≤ d := by exact_mod_cast h5
      exact Or.inr (Or.inr (Or.inr ⟨h5, by linarith⟩)))
  exact full_plane_cov d q hd s hs0 hd₄ hspos hfull hp horb hextra

theorem cov_all (d : ℕ) (hd : 2 ≤ d) (s : ℝ) (hs0 : 0 ≤ s)
    (h : EqRange d s ∨ RotationHyp d s) :
    UnitCov d s ∧ (EqRange d s → ProductCov d s) ∧ (RotationHyp d s → HorizonCov d s) := by
  have hP : EqRange d s → ProductCov d s := cor_cov_iid d hd s hs0
  have hG : RotationHyp d s → HorizonCov d s := horizon_all d hd s hs0
  refine ⟨?_, hP, hG⟩
  rcases h with hEq | hRot
  · exact unit_of_product (hP hEq)
  · exact unit_of_horizon (hG hRot)

end KineticRiesz.Pro.Cov
