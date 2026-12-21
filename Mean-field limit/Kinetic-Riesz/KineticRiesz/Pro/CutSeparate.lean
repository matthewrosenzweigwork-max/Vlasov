module
public import KineticRiesz.Pro.CutProfile
public import KineticRiesz.Pro.AngLife
set_option autoImplicit false
@[expose] public section
namespace KineticRiesz.Impl.LaneE.C4
open MeasureTheory Set Metric Filter Topology KineticRiesz.LaneF
open LaneA.LemEst
open scoped ENNReal NNReal
variable {d q : ℕ}

theorem smooth_from_life {s T : ℝ} (hs0 : 0 ≤ s) (hsd : s + 1 < d) (hT : 0 < T)
    {F : Phase d → ℝ} (hl : ENNReal.ofReal T < smoothLifespanFwd s 1 F) :
    ∃ f Φ, IsSmoothRieszSol s 1 F 0 T f ∧ IsSmoothCharFlow s 1 f 0 T Φ := by
  obtain ⟨b,hb⟩ := lt_iSup_iff.1 hl
  obtain ⟨⟨f,hf⟩,hx⟩ := lt_iSup_iff.1 hb
  have hTb : T ≤ b := by
    by_contra h
    have h1 := ENNReal.ofReal_le_ofReal (not_le.1 h).le
    rw [ENNReal.ofReal_coe_nnreal] at h1
    exact absurd hx (not_lt.2 h1)
  have hf' := LaneH.G4b.IsSmoothRieszSol.restrict hf le_rfl hTb
  obtain ⟨Φ,hΦ⟩ := X5b.exists_charFlow (X5b.lemRange_of hs0 hsd) hT hf'
  exact ⟨f,Φ,hf',hΦ⟩

theorem transverse_paths {s T δ : ℝ} (hs0 : 0 ≤ s) (hsd : s + 1 < d)
    (hq : 2 * q ≤ d) (hT : 0 < T) {F : Phase d → ℝ} (hp : IsProbDensity F)
    (hF : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) F) (hFc : HasCompactSupport F)
    (hi : ∀ α z, F (phaseRotation q hq α z) = F z)
    {f : ℝ → Phase d → ℝ} (hf : IsSmoothRieszSol s 1 F 0 T f)
    {Φ : ℝ → Phase d → Phase d} (hΦ : IsSmoothCharFlow s 1 f 0 T Φ) (hδ : 0 < δ)
    (hsep : ∀ z ∈ tsupport F, ∀ k : Fin q, δ ^ 2 ≤ planeSq hq k z) :
    ∃ c : ℝ, 0 < c ∧ ∀ t ∈ Icc 0 T, ∀ z, F z ≠ 0 → ∀ k : Fin q,
      4*c ≤ max ‖pvec hq k (Φ t z).1‖ ‖pvec hq k (Φ t z).2‖ := by
  have hs := X5b.lemRange_of hs0 hsd
  obtain ⟨K,hK⟩ := phaseField_lip_of_smooth hs hf
  obtain ⟨Y,Yi,-,-,hYinv,hΦY,-,-,-⟩ := flow_rep hs hT hf hΦ
  have hleft : ∀ t ∈ Icc 0 T, ∀ z, Yi t (Φ t z) = z := fun t ht z => by
    rw [hΦY t ht]; exact (hYinv t).1 z
  have hright : ∀ t ∈ Icc 0 T, ∀ z, Φ t (Yi t z) = z := fun t ht z => by
    rw [hΦY t ht]; exact (hYinv t).2 z
  have hrot := smoothSol_rot_invariant hs hp hF hFc hi hT.le hf
  refine ⟨δ / (16 * Real.exp (K * T)), by positivity, ?_⟩
  intro t ht z hz k
  have hh := (flow_plane_dist hs hf hrot hΦ hK hleft hright k t ht (Φ t z)).2
  rw [hleft t ht] at hh
  simp only [Prod.norm_def] at hh
  have hz' := hsep z (subset_tsupport _ hz) k
  unfold planeSq at hz'
  let A := max ‖pvec hq k (Φ t z).1‖ ‖pvec hq k (Φ t z).2‖
  have hA : 0 ≤ A := (norm_nonneg _).trans (le_max_left _ _)
  have he : δ ≤ 4 * (A * Real.exp (K*t)) := by
    have h1 := pow_le_pow_left₀ (norm_nonneg _) hh.1 2
    have h2 := pow_le_pow_left₀ (norm_nonneg _) hh.2 2
    apply le_of_sq_le_sq _ (by positivity)
    dsimp [A]
    nlinarith [sq_nonneg (A * Real.exp (K*t))]
  have hh' := he.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht.2 K.2)) hA) (by norm_num : (0:ℝ) ≤ 4))
  rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
  change 4 * δ ≤ A * _
  linarith only [hh']

#print axioms transverse_paths
end KineticRiesz.Impl.LaneE.C4
