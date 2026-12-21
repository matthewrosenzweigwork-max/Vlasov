module

public import KineticRiesz.Impl.LaneF.ContinuumUltra.RoughSmoothVelocity
public import KineticRiesz.Impl.LaneF.ContinuumUltra.RoughUniform

set_option autoImplicit false
@[expose] public section
namespace KineticRiesz.Impl.LaneF.ContinuumUltra
open MeasureTheory Set Filter Topology
open KineticRiesz KineticRiesz.Impl.LaneE
open scoped ENNReal NNReal

variable {d : ℕ}

/-- The normalized smooth minorants are chosen once before all observation horizons. -/
theorem rough_approx (q : ℕ) (hq : 2 * q ≤ d) {s : ℝ} {f : Phase d → ℝ}
    (hf : IsRotationAdmissible s q hq f) :
    ∃ (g : Phase d → ℝ) (F : ℕ → Phase d → ℝ),
      Measurable g ∧ g =ᵐ[volume] f ∧ slabHeight g < ⊤ ∧
      (∀ᶠ j in atTop, IsProbDensity (F j) ∧ ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (F j) ∧
        HasCompactSupport (F j) ∧ ∀ z, F j z ≤ 2 * g z) ∧
      Tendsto (fun j => ∫ z, |f z - F j z|) atTop (𝓝 0) := by
  obtain ⟨g,u,hgc,hgf,hg0,_,hS,hu,_,ha,_⟩ := X5a.x5a_approx hq hf
  let F : ℕ → Phase d → ℝ := fun j z => u j z / ∫ w, u j w
  have he := X5c.eventually_mu hf.1 hgf (fun j => ⟨(hu j).1,(hu j).2.1⟩)
    (fun j => (hu j).2.2.2.1) (fun j => (hu j).2.2.2.2) ha
  refine ⟨g,F,hgc.measurable,hgf,hS,he.mono (fun j hj => ⟨hj.2.2.1,
    (hu j).1.div_const _, (hu j).2.1.comp_left (g := fun x : ℝ => x / ∫ w, u j w) (zero_div _), hj.2.1⟩),?_⟩
  have h2 : Tendsto (fun j => 2 * |(∫ z, u j z) - 1|) atTop (𝓝 0) := by
    simpa only [sub_self, abs_zero, mul_zero] using ((ha.sub_const 1).abs).const_mul 2
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h2
    (Eventually.of_forall fun _ => integral_nonneg fun _ => abs_nonneg _) (he.mono fun _ hj => hj.2.2.2.2.2)

theorem rieszTMax_lower_bound {s : ℝ} {T : ℝ≥0} {f : Phase d → ℝ}
    (h : ∃ Φ, IsRieszCharSol s f T Φ) :
    (T : ℝ≥0∞) ≤ rieszTMax s f := by
  obtain ⟨Φ,hΦ⟩ := h
  unfold rieszTMax
  exact le_iSup₂_of_le T ⟨Φ,hΦ⟩ le_rfl

/-- First frozen clause in the at/below-Coulomb range, by a common lifetime
rather than lifetimes depending on the compact minorant. -/
theorem pos_rieszTMax_below (hd : 2 ≤ d) {s : ℝ} (hs0 : 0 ≤ s) (hsd : s ≤ (d : ℝ) - 2)
    {q : ℕ} {hq : 2 * q ≤ d} {f : Phase d → ℝ} (hf : IsRotationAdmissible s q hq f) :
    0 < rieszTMax s f := by
  have hs1 : s + 1 < d := by linarith
  obtain ⟨g,F,hgm,hgf,hS,hF,hL1⟩ := rough_approx q hq hf
  obtain ⟨T,hT,hshort⟩ := short_smooth_increment hd hs0 hs1 hS (c := 2) (by norm_num)
  have hvel : ∀ᶠ j in atTop, ∀ b : ℝ, 0 < b → b ≤ T → ∀ f' : ℝ → Phase d → ℝ,
      IsSmoothRieszSol s 1 (F j) 0 b f' → ∀ Φ : ℝ → Phase d → Phase d,
      IsSmoothCharFlow s 1 f' 0 b Φ → ∀ t ∈ Icc (0 : ℝ) b, ∀ z, ‖(Φ t z).2 - z.2‖ ≤ 1 / 2 := by
    filter_upwards [hF] with j hj b hb hbT f' hf' Φ hΦ
    have h := char_and_lip_of_smooth hs0 hs1 hj.1.1 hj.2.2.1 hb hf' hΦ
    exact hshort (F j) hj.1 hj.2.1.continuous.measurable hj.2.2.2 hb.le hbT h.1 h.2
  have hlife : ∀ᶠ j in atTop, ENNReal.ofReal T < smoothLifespanFwd s 1 (F j) :=
    (hF.and hvel).mono fun j hj => lifespan_gt_of_below_vel hd hs0 hsd hj.1.1 hj.1.2.1 hj.1.2.2.1
      hT.le (by norm_num : 0 ≤ (1 / 2 : ℝ)) hj.2
  have hj := rough_below_of_smooth hd hs0 hsd hT hf.1 hgm hgf hS hF hL1 hlife hvel
  let τ : ℝ≥0 := ⟨T,hT.le⟩
  have hLower := rieszTMax_lower_bound (T := τ) hj
  exact (ENNReal.coe_pos.mpr (NNReal.coe_pos.mp (show 0 < (τ : ℝ) from hT))).trans_le hLower

/-- Global rough logarithmic existence with the exact compact-velocity-slab condition.
No spatial moment is imposed. -/
theorem rieszTMax_log (hd : 2 ≤ d) {q : ℕ} {hq : 2 * q ≤ d} {f : Phase d → ℝ}
    (hf : IsRotationAdmissible 0 q hq f) :
    rieszTMax 0 f = ⊤ := by
  have hdR : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hs1 : 0 + 1 < (d : ℝ) := by linarith
  have hbelow : 0 ≤ (d : ℝ) - 2 := by linarith
  obtain ⟨g,F,hgm,hgf,hS,hF,hL1⟩ := rough_approx q hq hf
  have hgA : 0 ≤ slabVolumeConst g 2 := by unfold slabVolumeConst; positivity
  have hd1 : (1 : ℝ) < d := by linarith
  have hbC := KineticRiesz.LaneA.ballConst_nonneg d
  let K := slabVolumeConst g 2 * KineticRiesz.LaneA.ballConst d / ((d : ℝ) - 1) + 1
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hAll : ∀ T : ℝ, 0 < T → ∃ Φ, IsRieszCharSol 0 f T Φ := by
    intro T hT
    let P := Real.exp (K * T) - 1
    have hP : 0 ≤ P := sub_nonneg.2 (Real.one_le_exp (mul_nonneg hK hT.le))
    have hvel : ∀ᶠ j in atTop, ∀ b : ℝ, 0 < b → b ≤ T → ∀ f' : ℝ → Phase d → ℝ,
        IsSmoothRieszSol 0 1 (F j) 0 b f' → ∀ Φ : ℝ → Phase d → Phase d,
        IsSmoothCharFlow 0 1 f' 0 b Φ → ∀ t ∈ Icc (0 : ℝ) b, ∀ z, ‖(Φ t z).2 - z.2‖ ≤ P := by
      filter_upwards [hF] with j hj b hb hbT f' hf' Φ hΦ t ht z
      have hc := char_and_lip_of_smooth le_rfl hs1 hj.1.1 hj.2.2.1 hb hf' hΦ
      obtain ⟨L,hL⟩ := hc.2
      have h := log_vel_bound hd hb.le hj.1 hj.2.1.continuous.measurable
        (by norm_num : (0 : ℝ) ≤ 2) hj.2.2.2 hS hc.1 hL t ht z
      exact h.trans (sub_le_sub_right (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hbT hK)) 1)
    have hlife : ∀ᶠ j in atTop, ENNReal.ofReal T < smoothLifespanFwd 0 1 (F j) :=
      (hF.and hvel).mono fun j hj => lifespan_gt_of_below_vel hd le_rfl hbelow
        hj.1.1 hj.1.2.1 hj.1.2.2.1 hT.le hP hj.2
    exact rough_below_of_smooth hd le_rfl hbelow hT hf.1 hgm hgf hS hF hL1 hlife hvel
  by_contra h
  let T := (rieszTMax 0 f).toReal + 1
  have hT : 0 < T := by dsimp [T]; positivity
  let τ : ℝ≥0 := ⟨T,hT.le⟩
  have hτ := rieszTMax_lower_bound (T := τ) (hAll T hT)
  have hcontra := (ENNReal.toReal_le_toReal ENNReal.coe_ne_top h).2 hτ
  change T ≤ (rieszTMax 0 f).toReal at hcontra
  dsimp [T] at hcontra
  linarith

end KineticRiesz.Impl.LaneF.ContinuumUltra
