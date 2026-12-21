module
public import KineticRiesz.Pro.CutSeparate
/-! Preserve an arbitrary mass fraction through all three approximations. -/
set_option autoImplicit false
@[expose] public section
namespace KineticRiesz.Impl.LaneE.C4
open MeasureTheory Set Metric Filter Topology KineticRiesz.LaneF
open LaneA.LemEst
open scoped ENNReal NNReal
variable {d q : ℕ}

theorem trans_mass_close (hq : 2*q ≤ d) {F : Phase d → ℝ} (hp : IsProbDensity F)
    (hF : Continuous F) (hc : HasCompactSupport F) {r δ₀ : ℝ} (hr : r < 1) (hδ₀ : 0 < δ₀) :
    ∃ δ, 0 < δ ∧ δ ≤ δ₀ ∧ r < ∫ z, transCut q hq δ z * F z := by
  obtain ⟨R,hR⟩ := hc.isBounded.subset_closedBall 0
  have hR' : ∀ z, F z ≠ 0 → ‖z‖ ≤ max R 0 :=
    fun z hz => (mem_closedBall_zero_iff.mp (hR (subset_tsupport _ hz))).trans (le_max_left _ _)
  obtain ⟨M,hM⟩ := hc.exists_bound_of_continuous hF
  have hM' : ∀ z, F z ≤ M := fun z => (le_abs_self _).trans (hM z)
  let C := M * q * (16 * (2 * max R 0) ^ (d - 2)) ^ 2
  have ht : Tendsto (fun x : ℝ => C * x^4) (𝓝[>] 0) (𝓝 0) := by
    have h : Continuous (fun x : ℝ => C * x^4) := by fun_prop
    simpa using (h.continuousWithinAt (s := Ioi 0) (x := 0)).tendsto
  have he : ∀ᶠ x in 𝓝[>] (0:ℝ), 0 < x := self_mem_nhdsWithin
  have he2 : ∀ᶠ x in 𝓝[>] (0:ℝ), x < δ₀ := mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hδ₀)
  obtain ⟨δ,hδ,hδ',hδ''⟩ := (he.and (he2.and (ht.eventually (gt_mem_nhds (sub_pos.mpr hr))))).exists
  have h := (transCut_mass hq (le_max_right R 0) hp.1 hM' hR' hp.2.1 hp.2.2 hδ).2
  exact ⟨δ,hδ,hδ'.le,by linarith [(lt_of_le_of_lt h hδ'')]⟩

theorem ang_mass_close (hq : 2*q ≤ d) {F : Phase d → ℝ}
    (hp : IsProbDensity F) (hf : Continuous F) {r : ℝ} (hr : r < 1) :
    ∀ᶠ n : ℕ in atTop, r < ∫ z, angCut q hq ((n : ℝ)+1)⁻¹ z * F z := by
  let u := fun n : ℕ => ((n:ℝ) + 1)⁻¹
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
  exact hmc.eventually (lt_mem_nhds hr)
theorem bump_below_smooth {s : ℝ} (hd : 2 ≤ d) (hs0 : 0 ≤ s) (hs : s < (d : ℝ) - 1)
    (hq : 2*q ≤ d) (hp : 2 ≤ d - q)
    (horb : orbitExcess d q s < 1 / 4) (hgt : (d : ℝ) - 2 < s)
    {F : Phase d → ℝ} (hF₀ : IsProbDensity F)
    (hF : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) F) (hFc : HasCompactSupport F)
    (hi : ∀ α z, F (phaseRotation q hq α z) = F z)
    {T a : ℝ} (hT : 0 < T) (ha0 : 0 < a) (ha : a < 1)
    {f : ℝ → Phase d → ℝ} (hf : IsSmoothRieszSol s 1 F 0 T f) :
    ∃ u : Phase d → ℝ, BumpForm q hq u ∧ (∀ z, a * u z ≤ F z) ∧
      ENNReal.ofReal T < smoothLifespanFwd s 1 u := by
  have hsd : s + 1 < d := by linarith
  have hγ : s + 2 - (d : ℝ) < 1/2 := by
    have h1 : (q:ℝ) + 2 ≤ d := by exact_mod_cast (show q + 2 ≤ d by omega)
    unfold orbitExcess at horb
    linarith [(max_lt_iff.mp horb).1]
  let r := 1 - (1-a)/4
  have hr : r < 1 := by unfold r; linarith
  have hr0 : 0 < r := by unfold r; linarith
  have hr3 : a ≤ r * (r * r) := by
    have h : 3 * r - 2 ≥ a := by unfold r; linarith
    nlinarith [mul_nonneg (sq_nonneg (1-r)) (by linarith : 0 ≤ r+2)]
  obtain ⟨δ₀,hδ₀,ht⟩ := transCut_life hs0 hsd hq hT hF₀ hF hFc hi hf
  obtain ⟨δ,hδ,hδ',hm⟩ := trans_mass_close hq hF₀ hF.continuous hFc hr hδ₀
  let m := ∫ z, transCut q hq δ z * F z
  let G := fun z => transCut q hq δ z * F z / m
  obtain ⟨-,-,hg,hgs,hgc,hgi,hgl,hgp⟩ := ht δ hδ hδ'
  obtain ⟨g,Φ,hg',hΦ⟩ := smooth_from_life hs0 hsd hT hgl
  obtain ⟨c,hc,htr⟩ := transverse_paths hs0 hsd hq hT hg hgs hgc hgi hg' hΦ hδ hgp
  obtain ⟨n,⟨hb,hl,-⟩,hb'⟩ := ((angular_life hs0 hsd (by linarith) hγ hq hg hgs hgc hgi hT
    hg' hΦ hc htr 1 one_pos).and (ang_mass_close hq hg hgs.continuous hr)).exists
  let B := angCut q hq ((n : ℝ)+1)⁻¹
  let b := ∫ z, B z * G z
  let H := fun z => B z * G z / b
  obtain ⟨hh,hhs,hhc⟩ := normalized_cut hg hgs hgc (contDiff_angCut q hq ((n : ℝ)+1)⁻¹)
    (angCut_nonneg _ _ _) hb rfl
  have hhi : ∀ α z, H (phaseRotation q hq α z) = H z := by
    intro α z
    unfold H B
    rw [angCut_phaseRotation, (show G (phaseRotation q hq α z) = G z from hgi α z)]
  have hhn : ∀ z, H z ≠ 0 → ∀ k, angMom q hq k z ≠ 0 := by
    intro z hz
    apply angMom_ne_zero_of_angCut_pos (ε := ((n:ℝ)+1)⁻¹)
    exact lt_of_le_of_ne (angCut_nonneg _ _ _ _) (fun e => hz (by simp [H,B,← e]))
  obtain ⟨u,-,-,-,hu0,hu,hv,hv0,hbump,huL⟩ := profile_life hd hs0 hs hq hh hhs hhc hhi hhn hl hr
  refine ⟨_,hbump,fun z => ?_,huL⟩
  have h1 : r * (u z / ∫ y, u y) ≤ H z := by
    refine (mul_le_mul_of_nonneg_right hv.le (div_nonneg (hu0 z) hv0.le)).trans ?_
    rw [mul_div_cancel₀ _ hv0.ne']
    exact hu z
  have h2 : r * H z ≤ G z := by
    refine (mul_le_mul_of_nonneg_right (show r ≤ b from hb'.le) (hh.1 z)).trans ?_
    change b * (B z * G z / b) ≤ G z
    rw [mul_div_cancel₀ _ (show b ≠ 0 from hb.ne')]
    exact mul_le_of_le_one_left (hg.1 z) (angCut_le_one _ _ _ _)
  have h3 : r * G z ≤ F z := by
    refine (mul_le_mul_of_nonneg_right hm.le (hg.1 z)).trans ?_
    change m * (transCut q hq δ z * F z / m) ≤ F z
    rw [mul_div_cancel₀ _ (show m ≠ 0 from (hr0.trans hm).ne')]
    exact mul_le_of_le_one_left (hF₀.1 z) (transCut_le_one hq δ z)
  refine (mul_le_mul_of_nonneg_right hr3 (div_nonneg (hu0 z) hv0.le)).trans ?_
  rw [mul_assoc, mul_assoc]
  exact (mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left h1 hr0.le).trans h2) hr0.le).trans h3

#print axioms bump_below_smooth
end KineticRiesz.Impl.LaneE.C4
