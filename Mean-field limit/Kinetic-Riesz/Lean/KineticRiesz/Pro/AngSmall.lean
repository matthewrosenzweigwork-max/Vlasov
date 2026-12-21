module

public import KineticRiesz.Pro.AngSlab

/-! Choice of the small angular cutoff from the mass and derivative budgets. -/
set_option autoImplicit false

@[expose] public section
noncomputable section
namespace KineticRiesz.Impl.LaneE.C4

open Set MeasureTheory Metric Filter Topology KineticRiesz.Impl.LaneA.LemEst
open scoped ENNReal NNReal
open SingIBP N6Log

variable {d q : ℕ} {s ε M : ℝ}

theorem ang_small (hq : 2*q ≤ d) {F : Phase d → ℝ}
    (hp : IsProbDensity F) (hf : Continuous F)
    {c η : ℝ} (hc : 0 < c) (hη : 0 < η) (G : ℝ) :
    ∀ᶠ n : ℕ in atTop,
      let ε := ((n:ℝ) + 1)⁻¹
      let B := angCut q hq ε
      let m := ∫ z, B z * F z
      1/2 ≤ m ∧ (∫ z, |B z * F z / m - F z| ≤ η) ∧
      0 < ε ∧ ε ≤ 1 ∧ 2*ε ≤ c/2 ∧ Real.sqrt ε ≤ c/2 ∧ ε*G ≤ 1 := by
  let u := fun n : ℕ => ((n:ℝ) + 1)⁻¹
  have hu : Tendsto u atTop (𝓝 0) := by
    simpa only [u,one_div] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  have hmc : Tendsto (fun n => ∫ z, angCut q hq (u n) z * F z) atTop (𝓝 1) := by
    have hh := tendsto_integral_of_dominated_convergence F
      (F := fun n z => angCut q hq (u n) z * F z) (f := F)
      (fun n => ((contDiff_angCut q hq _).continuous.mul hf).aestronglyMeasurable)
      hp.2.1 (fun n => ae_of_all _ fun z => by
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (angCut_nonneg _ _ _ _) (hp.1 z))]
        exact mul_le_of_le_one_left (hp.1 z) (angCut_le_one _ _ _ _)) (by
        filter_upwards [ae_tendsto_angCut q hq] with z hz
        simpa only [one_mul] using hz.mul_const (F z))
    rwa [hp.2.2] at hh
  have hs : Tendsto (fun n => Real.sqrt (u n)) atTop (𝓝 0) := by simpa using hu.sqrt
  have hG : Tendsto (fun n => u n * G) atTop (𝓝 0) := by simpa using hu.mul_const G
  filter_upwards [hmc.eventually (lt_mem_nhds (by norm_num : (1:ℝ)/2 < 1)),
    hmc.eventually (lt_mem_nhds (by linarith : 1 - η/2 < 1)),
    hu.eventually (gt_mem_nhds (by positivity : 0 < c/4)), hu.eventually (gt_mem_nhds zero_lt_one),
    hs.eventually (gt_mem_nhds (half_pos hc)), hG.eventually (gt_mem_nhds zero_lt_one)]
    with n hm hmass hεc hε1 hεs hg
  have hm0 := lt_trans (by norm_num : (0:ℝ)<1/2) hm
  exact ⟨hm.le, (cut_L1_le hp.1 hp.2.1 hp.2.2 (angCut_nonneg q hq (u n))
    (angCut_le_one q hq (u n)) (contDiff_angCut q hq (u n)).continuous.measurable rfl hm0).trans
    (by linarith), by positivity, hε1.le, by change 2 * u n ≤ _; linarith, hεs.le, hg.le⟩


theorem ang_reference {T : ℝ} (hs0 : 0 ≤ s) (hs : s+1 < d)
    {F : Phase d → ℝ} {f : ℝ → Phase d → ℝ} (hf : IsSmoothRieszSol s 1 F 0 T f) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ t ∈ Icc 0 T,
      (∀ z, ‖fderiv ℝ (f t) z‖ ≤ L) ∧ (∀ x, ‖rieszFieldSmooth s (f t) x‖ ≤ L) ∧
      (∀ x, ‖fderiv ℝ (rieszFieldSmooth s (f t)) x‖ ≤ L) := by
  obtain ⟨A,hA,hfA⟩ := sol_field_c11 (X5b.lemRange_of hs0 hs) hf
  have hf' : IsSmoothRieszSolExt s 1 (fun _ _ => 0) F 0 T f := hf
  obtain ⟨B,hB⟩ := hf'.decay 1 0
  refine ⟨max A B,le_max_of_le_left hA,fun t ht => ⟨fun z => le_max_of_le_right ?_,
    fun x => le_max_of_le_left ((hfA t ht).2.1 x), fun x => le_max_of_le_left ((hfA t ht).2.2.1 x)⟩⟩
  have h : ‖iteratedFDeriv ℝ 1 (f t) z‖ ≤ B := by simpa using hB t ht z 1 le_rfl
  rwa [norm_iteratedFDeriv_one] at h

end KineticRiesz.Impl.LaneE.C4
