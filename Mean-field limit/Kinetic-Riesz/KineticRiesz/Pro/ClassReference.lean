module

public import KineticRiesz.Impl.LaneA.LemEstC1Ref
public import KineticRiesz.Impl.LaneE.C4Equiv

/-!
Uniform Lipschitz continuity and equivariance of the particular reference
flow on the full time interval. We use the smooth continuation of bump data
in LemEstAngMom and identify it with the given rough solution by uniqueness.
-/
set_option autoImplicit false
@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
namespace KineticRiesz.Pro.Class
open KineticRiesz.LaneF KineticRiesz.Impl.LaneA
open KineticRiesz.Impl.LaneF KineticRiesz.Impl.LaneA.LemEst
variable {d q : ℕ}

theorem reference_equivariant (hd : 2 ≤ d) {s : ℝ} (hs0 : 0 ≤ s) (hsd : s < (d : ℝ) - 1)
    {hq : 2 * q ≤ d} {c : ℝ} {h f₀ : Phase d → ℝ} (hbump : BumpWith q hq c h f₀) {Tst : ℝ}
    {Φ : ℝ → Phase d → Phase d} (hΦ : IsRieszCharSol s f₀ Tst Φ) :
    ∀ t ∈ Icc (0 : ℝ) Tst, ∀ α z, Φ t (phaseRotation q hq α z) = phaseRotation q hq α (Φ t z) := by
  intro t ht
  have hTst0 : 0 ≤ Tst := ht.1.trans ht.2
  have hsd1 : s + 1 < d := by linarith
  have hs := KineticRiesz.Impl.LaneE.X5b.lemRange_of hs0 hsd1
  have hf0 : ∀ z, 0 ≤ f₀ z := LaneA.bumpWith_nonneg hbump
  have hcs : HasCompactSupport f₀ := LaneA.bumpWith_hasCompactSupport hbump
  have hsm : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f₀ := LaneA.bumpWith_contDiff hbump
  have hint : Integrable f₀ := LaneA.bumpWith_integrable hbump
  have hprob : IsProbDensity f₀ := ⟨hf0, hint, by
    rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hf0) hint.aestronglyMeasurable,
      hbump.2.2.2.2.2.2, ENNReal.toReal_one]⟩
  have hL := ofReal_lt_smoothLifespanFwd hd hs0 hsd hbump hΦ
  obtain ⟨b, hb⟩ := lt_iSup_iff.1 hL
  obtain ⟨⟨f, hf⟩, hb'⟩ := lt_iSup_iff.1 hb
  have hTb : Tst < (b : ℝ) := by
    rw [← ENNReal.ofReal_coe_nnreal] at hb'
    exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg hTst0).1 hb'
  have hb0 : 0 < (b : ℝ) := lt_of_le_of_lt hTst0 hTb
  obtain ⟨Φ', hΦ'⟩ := KineticRiesz.Impl.LaneE.X5b.exists_charFlow hs hb0 hf
  have hΦ'b := KineticRiesz.Impl.LaneE.X5b.isRieszCharSol_of_smooth hs0 hsd1 hf0 hcs hb0 hf hΦ'
  have heq := LaneA.rieszCharSol_eqOn_of_bump hd hs0 hsd hbump hΦ (LaneA.rieszCharSol_mono hΦ'b hTb.le)
  have htb : t ∈ Icc (0 : ℝ) b := ⟨ht.1, ht.2.trans hTb.le⟩
  have hinv := smoothSol_rot_invariant hs hprob hsm hcs (bump_invariant hbump) hb0.le hf
  rw [heq t ht]
  exact Impl.LaneE.C4.flow_rot_equivariant hs hf hinv hΦ' t htb

theorem reference_lipschitz (hd : 2 ≤ d) {s : ℝ} (hs0 : 0 ≤ s) (hsd : s < (d : ℝ) - 1)
    {hq : 2 * q ≤ d} {c : ℝ} {h f₀ : Phase d → ℝ} (hbump : BumpWith q hq c h f₀) {T : ℝ}
    (hT0 : 0 < T) (hT : ENNReal.ofReal T < rieszTMax s f₀)
    {Φ : ℝ → Phase d → Phase d} (hΦ : IsRieszCharSol s f₀ T Φ) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ t ∈ Icc (0 : ℝ) T, ∀ z w, ‖Φ t z - Φ t w‖ ≤ L * ‖z - w‖ := by
  obtain ⟨_, L, _, _, _, _, hLip, -⟩ := LemEstCloseRef.ref_data hd hs0 hsd hbump hT hΦ
  have hzero : ∀ z, Φ 0 z = z := by
    intro z
    simpa using hΦ.flow_eq z 0 ⟨le_rfl, hT0.le⟩
  refine ⟨Real.exp ((1 + (L : ℝ)) * T), (Real.exp_pos _).le, fun t ht z w => ?_⟩
  exact (LemEstC1Ref.ref_lip L.coe_nonneg hzero
    (LemEstCloseRef.ref_hasDeriv hd hs0 hsd hbump hΦ)
    (fun u hu x y => (hLip u hu).norm_sub_le x y) t ht z w).1

end KineticRiesz.Pro.Class
