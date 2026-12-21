module

public import KineticRiesz.Impl.LaneF.ContinuumUltra.RoughAboveBoot
public import KineticRiesz.Impl.LaneE.X5sFacts

set_option autoImplicit false
@[expose] public section
namespace KineticRiesz.Impl.LaneF.ContinuumUltra
open Set MeasureTheory Topology Metric Filter
open KineticRiesz KineticRiesz.LaneA KineticRiesz.Impl.LaneE KineticRiesz.Impl.LaneE.X5d
open scoped ENNReal NNReal
variable {d : ℕ}

theorem lifespan_gt_of_vel_lip (_hd : 2 ≤ d) {s : ℝ} (hs0 : 0 ≤ s) (hsd : s + 1 < d)
    {μ : Phase d → ℝ} (hp : IsProbDensity μ)
    (hsm : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) μ) (hcs : HasCompactSupport μ)
    {T P : ℝ} (L : ℝ≥0) (hT : 0 ≤ T) (hPv : 0 ≤ P)
    (hP : ∀ b : ℝ, 0 < b → b ≤ T → ∀ f : ℝ → Phase d → ℝ,
      IsSmoothRieszSol s 1 μ 0 b f → ∀ Φ : ℝ → Phase d → Phase d, IsSmoothCharFlow s 1 f 0 b Φ →
        (∀ t ∈ Icc (0 : ℝ) b, ∀ z, ‖(Φ t z).2 - z.2‖ ≤ P) ∧
        (∀ t ∈ Icc (0 : ℝ) b, LipschitzWith L (rieszField s ((pushDensity μ Φ t).map Prod.fst)))) :
    ENNReal.ofReal T < smoothLifespanFwd s 1 μ := by
  have hs1 := hsd
  have hs0' := X5b.lemRange_of hs0 hs1
  obtain ⟨R1, hR1⟩ := hcs.isCompact.isBounded.subset_closedBall (0 : Phase d)
  let R0 : ℝ := max R1 0
  have hR0 : ∀ z, μ z ≠ 0 → ‖z‖ ≤ R0 := fun z hz =>
    (mem_closedBall_zero_iff.1 (hR1 (subset_tsupport _ hz))).trans (le_max_left _ _)
  have hR00 : 0 ≤ R0 := le_max_right _ _
  obtain ⟨M1, hM1⟩ := hsm.continuous.bddAbove_range_of_hasCompactSupport hcs
  let M0 : ℝ := max M1 0
  have hM0 : ∀ z, μ z ≤ M0 := fun z => (hM1 ⟨z,rfl⟩).trans (le_max_left _ _)
  have hM00 : 0 ≤ M0 := le_max_right _ _
  let R : ℝ := R0 + (R0 + P) * T + (R0 + P)
  let B : ℝ := volume.real (closedBall (0 : Pos d) (R0 + P)) * M0
  have hR : 0 ≤ R := by dsimp [R]; positivity
  have hB : 0 ≤ B := by dsimp [B]; positivity
  refine C4.lifespan_gt_of_facts hs0 (by linarith) hp hsm hcs hR hB (L := (L : ℝ)) ?_
  intro b hb hbT f hf t ht
  obtain ⟨Φ,hΦ⟩ := X5b.exists_charFlow hs0' hb hf
  have hbound := hP b hb hbT f hf Φ hΦ
  obtain ⟨hRb,hBb⟩ := KineticRiesz.Impl.LaneD.X7g.facts_of_velBound hs0' hp.1
    hPv hR0 hM0 hM00 hb hf hΦ hbound.1 t ht
  refine ⟨fun z hz => (hRb z hz).trans ?_, hBb, fun _ x => ?_⟩
  · dsimp [R]
    gcongr
  · obtain ⟨Rf,hRf⟩ := X5b.sol_nonneg_and_support hs0' hp.1 hcs hb hf hΦ
    rw [← X5b.rieszField_marginal_eq hs0 hs1 hb hf hΦ hRf ht]
    refine X5s.norm_fderiv_le_of_unit L.coe_nonneg (fun x y _ => ?_) x
    have htL := (hbound.2 t ht).dist_le_mul x y
    simpa only [dist_eq_norm] using htL

end KineticRiesz.Impl.LaneF.ContinuumUltra
