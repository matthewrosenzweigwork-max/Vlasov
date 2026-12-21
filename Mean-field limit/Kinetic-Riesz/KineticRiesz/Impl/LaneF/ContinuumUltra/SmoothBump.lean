module
public import KineticRiesz.Pro.CutGlobal
public import KineticRiesz.Pro.CutSequence
public import KineticRiesz.Pro.ThMainSelect

/-! Compare the final profile to the smooth data in a single application of the
field estimate, uniformly on the whole phase space. -/
set_option autoImplicit false
@[expose] public section
namespace KineticRiesz.Impl.LaneE.C4
open MeasureTheory Set Metric Filter Topology KineticRiesz.LaneF
open LaneA.LemEst
open scoped ENNReal NNReal
variable {d q : ℕ}

/-- Strengthened CutBelow.smooth_bump: expose the lifespan witness already constructed in the proof. -/
theorem smooth_bump_with_lifespan {s : ℝ} (hd : 2 ≤ d) (hs0 : 0 ≤ s) (hs : s < (d : ℝ) - 1)
    (hq : 2*q ≤ d) (hp : 2 ≤ d - q)
    (horb : orbitExcess d q s < 1 / 4) (hgt : (d : ℝ) - 2 < s)
    {F : Phase d → ℝ} (hF₀ : IsProbDensity F)
    (hF : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) F) (hFc : HasCompactSupport F)
    (hi : ∀ α z, F (phaseRotation q hq α z) = F z)
    {T ε r : ℝ} (hT : 0 < T) (hε : 0 < ε) (hr : r < 1)
    {f : ℝ → Phase d → ℝ} (hf : IsSmoothRieszSol s 1 F 0 T f)
    {Φ : ℝ → Phase d → Phase d} (hΦ : IsSmoothCharFlow s 1 f 0 T Φ) :
    ∃ u : Phase d → ℝ, BumpForm q hq u ∧ (∀ z, r * u z ≤ F z) ∧
      ENNReal.ofReal T < smoothLifespanFwd s 1 u ∧
      ∃ Ψ, IsRieszCharSol s u T Ψ ∧ ∀ t ∈ Icc (0:ℝ) T, ∀ z, ‖Φ t z - Ψ t z‖ ≤ ε := by
  have hsd : s + 1 < d := by linarith
  have hs' := X5b.lemRange_of hs0 hsd
  obtain ⟨Y,-,hYc,-,-,hY,-,-,-⟩ := flow_rep hs' hT hf hΦ
  obtain ⟨S,hS⟩ := (isCompact_Icc.prod (show IsCompact (tsupport F) from hFc) :
    IsCompact (Icc (0:ℝ) T ×ˢ tsupport F)).exists_bound_of_continuousOn hYc.continuousOn
  let R := max S 0
  have hR0 : 0 ≤ R := le_max_right _ _
  have hR : ∀ t ∈ Icc 0 T, ∀ z ∈ tsupport F, ‖Φ t z‖ ≤ R := by
    intro t ht z hz
    rw [hY t ht]
    exact (hS (t,z) ⟨ht,hz⟩).trans (le_max_left _ _)
  obtain ⟨K,hK⟩ := phaseField_lip_of_smooth hs' hf
  obtain ⟨J,hJ⟩ := hF.lipschitzWith_of_hasCompactSupport hFc (by simp)
  obtain ⟨M,hM⟩ := hFc.exists_bound_of_continuous hF.continuous
  have hM' : ∀ z, F z ≤ M := fun z => (le_abs_self _).trans (hM z)
  obtain ⟨η,hη,hcmp⟩ := all_compare hs0 hsd hF₀.1 hFc hJ hM' hT hf hΦ hK hR0 hR hε
  obtain ⟨a,ha,ha1⟩ := exists_between (max_lt (max_lt (by norm_num : (1:ℝ)/2 < 1) hr)
    (show 1 - η/2 < 1 by linarith))
  obtain ⟨⟨ha2,hra⟩,haη⟩ := And.imp_left max_lt_iff.mp (max_lt_iff.mp ha)
  have ha0 : 0 < a := by linarith
  obtain ⟨u,hb,hu,hl⟩ := bump_below_smooth hd hs0 hs hq hp horb hgt hF₀ hF hFc hi hT ha0 ha1 hf
  obtain ⟨hup,hus,huc⟩ := KineticRiesz.Pro.ThMain.bump_props hb
  obtain ⟨g,Ψ,hg,hΨ⟩ := smooth_from_life hs0 hsd hT hl
  refine ⟨u,hb,fun z => (mul_le_mul_of_nonneg_right hra.le (hup.1 z)).trans (hu z),hl,Ψ,
    X5b.isRieszCharSol_of_smooth hs0 hsd hup.1 huc hT hg hΨ,?_⟩
  let B := fun z => a * u z / F z
  have hB : Measurable B := (measurable_const.mul hus.continuous.measurable).div hF.continuous.measurable
  have hB0 : ∀ z, 0 ≤ B z := fun z => div_nonneg (mul_nonneg ha0.le (hup.1 z)) (hF₀.1 z)
  have hB1 : ∀ z, B z ≤ 1 := by
    intro z
    by_cases hz : F z = 0
    · simp [B,hz]
    exact (div_le_one (lt_of_le_of_ne (hF₀.1 z) (Ne.symm hz))).2 (hu z)
  have he : ∀ z, B z * F z = a * u z := by
    intro z
    by_cases hz : F z = 0
    · rw [hz,mul_zero]
      exact le_antisymm (mul_nonneg ha0.le (hup.1 z)) ((hu z).trans hz.le)
    exact div_mul_cancel₀ _ hz
  have hint : a = ∫ z, B z * F z := by
    simp only [he, integral_const_mul, hup.2.2, mul_one]
  have hu' : (fun z => B z * F z / a) = u := by
    funext z
    rw [he, mul_div_cancel_left₀ _ ha0.ne']
  have hη' := (cut_L1_le hF₀.1 hF₀.2.1 hF₀.2.2 hB0 hB1 hB hint ha0).trans
    (show 2 * (1 - a) ≤ η by linarith)
  have hcmp' := hcmp B hB0 hB1 a ha2.le hη' T hT le_rfl g
  rw [hu'] at hcmp'
  intro t ht z
  rw [norm_sub_rev]
  exact ((hcmp' hg Ψ hΨ t ht).1 z).1

#print axioms smooth_bump_with_lifespan
end KineticRiesz.Impl.LaneE.C4
