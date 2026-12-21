module

public import KineticRiesz.Impl.LaneF.ContinuumUltra.RoughLog
public import KineticRiesz.Impl.LaneE.X5b
public import KineticRiesz.Impl.LaneE.C4Life
public import KineticRiesz.Impl.LaneD.X7gCont

set_option autoImplicit false
@[expose] public section
namespace KineticRiesz.Impl.LaneF.ContinuumUltra

open Set MeasureTheory Topology Metric Filter
open KineticRiesz KineticRiesz.LaneA KineticRiesz.Impl.LaneE KineticRiesz.Impl.LaneE.X5d
open scoped ENNReal NNReal

variable {d : ℕ}

/-- A uniform short-time velocity increment bound follows already from the slab sup sum,
over every smooth positive-radius evolution up to the chosen time. -/
theorem short_smooth_increment (hd : 2 ≤ d) {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s + 1 < d)
    {g : Phase d → ℝ} (hS : slabHeight g < ⊤) {c : ℝ} (hc : 0 ≤ c) :
    ∃ T : ℝ, 0 < T ∧ ∀ (μ : Phase d → ℝ), IsProbDensity μ → Measurable μ →
      (∀ z, μ z ≤ c * g z) → ∀ {b : ℝ}, 0 ≤ b → b ≤ T →
      ∀ {Φ : ℝ → Phase d → Phase d}, IsRieszCharSol s μ b Φ →
      (∃ L : ℝ≥0, ∀ t ∈ Icc (0 : ℝ) b,
        LipschitzWith L (rieszField s ((pushDensity μ Φ t).map Prod.fst))) →
      ∀ t ∈ Icc (0 : ℝ) b, ∀ z, ‖(Φ t z).2 - z.2‖ ≤ 1 / 2 := by
  have hd1 : 1 ≤ d := by omega
  let R := densPConst g c 1
  let B : ℝ≥0 := ⟨superB d s R 1, superB_nonneg hs1 R 1⟩
  let T : ℝ := 1 / (2 * (B + 1))
  have hT : 0 < T := by dsimp [T]; positivity
  refine ⟨T,hT,fun μ hp hμm hμg b hb hbT Φ hΦ hLip => ?_⟩
  obtain ⟨L,hLip⟩ := hLip
  obtain ⟨R',hR'⟩ := hΦ.density_bound
  have hB' := field_bound_sol hd1 hs0 hs1 hΦ (X5c.mass_le_one hp) hR'
  let I := fun (P t : ℝ) => ∀ z, ‖(Φ t z).2 - z.2‖ ≤ P
  let η : ℝ := 1 / (2 * (superB d s R' 1 + 1))
  have hη : 0 < η := by
    have := superB_nonneg hs1 R' 1
    dsimp [η]
    positivity
  have hs : ∀ t, I (1 / 2) t → I 1 t := fun t ht z => (ht z).trans (by norm_num)
  have heq0 := KineticRiesz.Impl.IntFlow.flow_zero hΦ.field_integrable hΦ.flow_eq
  have h0 : I (1 / 2) 0 := fun z => by rw [heq0 z hb,sub_self,norm_zero]; norm_num
  have hstep : ∀ a ∈ Icc (0 : ℝ) b, I (1 / 2) a → ∀ t ∈ Icc (0 : ℝ) b,
      a ≤ t → t ≤ a + η → I 1 t := by
    intro a ha hIa t ht hat hta z
    have hvel := X5c.snd_sub_le hΦ hB' z ha.1 hat ht.2
    have hBη : superB d s R' 1 * (t - a) ≤ (1 / 2 : ℝ) := by
      calc
        _ ≤ superB d s R' 1 * η :=
          mul_le_mul_of_nonneg_left (by linarith) (superB_nonneg hs1 R' 1)
        _ ≤ _ := by
          dsimp [η]
          rw [mul_div_assoc', div_le_iff₀ (by have := superB_nonneg hs1 R' 1; positivity)]
          ring_nf
          linarith
    calc
      ‖(Φ t z).2 - z.2‖ ≤ ‖(Φ t z).2 - (Φ a z).2‖ + ‖(Φ a z).2 - z.2‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ superB d s R' 1 * (t - a) + 1 / 2 := add_le_add hvel (hIa z)
      _ ≤ _ := by linarith
  have himp : ∀ τ ∈ Icc (0 : ℝ) b, (∀ t ∈ Icc (0 : ℝ) τ, I 1 t) →
      ∀ t ∈ Icc (0 : ℝ) τ, I (1 / 2) t := by
    intro τ hτ hI t ht z
    have hΦτ : IsRieszCharSol s μ τ Φ := X5c.isRieszCharSol_mono hΦ hτ.2
    have hR : ∀ u ∈ Icc (0 : ℝ) τ, (pushDensity μ Φ u).map Prod.fst ≤ (R : ℝ≥0∞) • volume :=
      fun u hu => X5c.map_fst_le_densP_gen hΦ hLip hB' hc hS hμm hμg
        ⟨hu.1,hu.2.trans hτ.2⟩ (hI u hu)
    have hV := X5c.snd_sub_self_le hΦτ (field_bound_sol hd1 hs0 hs1 hΦτ (X5c.mass_le_one hp) hR) z ht
    have hbt : t ≤ T := ht.2.trans (hτ.2.trans hbT)
    have hBT : (B : ℝ) * T ≤ 1 / 2 := by
      dsimp [T]
      rw [mul_div_assoc', div_le_iff₀ (by positivity)]
      ring_nf
      linarith
    exact hV.trans ((mul_le_mul_of_nonneg_left hbt B.coe_nonneg).trans hBT)
  exact X5c.boot_induct hb hη (I (1 / 2)) (I 1) hs h0 hstep himp

/-- Lift an original smooth characteristic to the integral formulation with its actual
globally Lipschitz field on the compact time horizon. -/
theorem char_and_lip_of_smooth {s : ℝ} (hs : 0 ≤ s) (hsd : s + 1 < d)
    {μ : Phase d → ℝ} (hμ0 : ∀ z, 0 ≤ μ z) (hμc : HasCompactSupport μ)
    {b : ℝ} (hb : 0 < b) {f : ℝ → Phase d → ℝ} (hf : IsSmoothRieszSol s 1 μ 0 b f)
    {Φ : ℝ → Phase d → Phase d} (hΦ : IsSmoothCharFlow s 1 f 0 b Φ) :
    IsRieszCharSol s μ b Φ ∧
    ∃ L : ℝ≥0, ∀ t ∈ Icc (0 : ℝ) b, LipschitzWith L (rieszField s ((pushDensity μ Φ t).map Prod.fst)) := by
  have hsr := X5b.lemRange_of hs hsd
  obtain ⟨Rf,hRf⟩ := X5b.sol_nonneg_and_support hsr hμ0 hμc hb hf hΦ
  exact ⟨X5b.isRieszCharSol_of_smooth hs hsd hμ0 hμc hb hf hΦ,
    X5b.lip_force_of hs hsd hb hf hΦ hRf⟩

/-- At or below Coulomb, a velocity bound on all positive horizons up to T provides
smooth existence strictly past T. This formulation keeps s=0 and d=2. -/
theorem lifespan_gt_of_below_vel (_hd : 2 ≤ d) {s : ℝ} (hs0 : 0 ≤ s) (hsd : s ≤ (d : ℝ) - 2)
    {μ : Phase d → ℝ} (hp : IsProbDensity μ)
    (hsm : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) μ) (hcs : HasCompactSupport μ)
    {T P : ℝ} (hT : 0 ≤ T) (hPv : 0 ≤ P)
    (hP : ∀ b : ℝ, 0 < b → b ≤ T → ∀ f : ℝ → Phase d → ℝ,
      IsSmoothRieszSol s 1 μ 0 b f → ∀ Φ : ℝ → Phase d → Phase d, IsSmoothCharFlow s 1 f 0 b Φ →
        ∀ t ∈ Icc (0 : ℝ) b, ∀ z, ‖(Φ t z).2 - z.2‖ ≤ P) :
    ENNReal.ofReal T < smoothLifespanFwd s 1 μ := by
  have hs1 : s + 1 < d := by linarith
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
  refine C4.lifespan_gt_of_facts hs0 (by linarith) hp hsm hcs hR hB (L := 0) ?_
  intro b hb hbT f hf t ht
  obtain ⟨Φ,hΦ⟩ := X5b.exists_charFlow hs0' hb hf
  obtain ⟨hRb,hBb⟩ := KineticRiesz.Impl.LaneD.X7g.facts_of_velBound hs0' hp.1
    hPv hR0 hM0 hM00 hb hf hΦ (hP b hb hbT f hf Φ hΦ) t ht
  refine ⟨fun z hz => (hRb z hz).trans ?_, hBb, fun h => (not_lt_of_ge hsd h).elim⟩
  dsimp [R]
  gcongr

end KineticRiesz.Impl.LaneF.ContinuumUltra
