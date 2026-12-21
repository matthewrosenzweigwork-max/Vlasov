module

public import KineticRiesz.Impl.LaneF.ContinuumUltra.RoughAboveLife
public import KineticRiesz.Impl.LaneF.ContinuumUltra.RoughExistAbove
public import KineticRiesz.Impl.LaneF.ContinuumUltra.RoughLogAndLocal
public import KineticRiesz.Impl.LaneE.X5cMu

set_option autoImplicit false
@[expose] public section
namespace KineticRiesz.Impl.LaneF.ContinuumUltra

open Set MeasureTheory Filter Topology Metric
open KineticRiesz KineticRiesz.Impl.LaneE KineticRiesz.Impl.LaneE.X5d
open scoped ENNReal NNReal

variable {d : ℕ}

/-- Positive lifespan above Coulomb on the original admissible law. The
normalized compact minorants retain a common slab-Lipschitz bound. -/
theorem pos_rieszTMax_above (hd : 2 ≤ d) {s : ℝ} (hs0 : 0 ≤ s) (hs : s < (d : ℝ) - 1)
    (hsa : (d : ℝ) - 2 < s) {q : ℕ} {hq : 2 * q ≤ d} {f : Phase d → ℝ}
    (hf : IsRotationAdmissible s q hq f) :
    0 < rieszTMax s f := by
  classical
  have hs1 : s + 1 < d := by linarith
  obtain ⟨g,u,hgc,hgf,_hg0,_,hS,hu,_,ha,hlip⟩ := X5a.x5a_approx hq hf
  obtain ⟨⟨Λ,hΛ,hΛu⟩,hΛg⟩ := hlip hsa
  let F : ℕ → Phase d → ℝ := fun j z => u j z / ∫ w, u j w
  have he := X5c.eventually_mu hf.1 hgf (fun j => ⟨(hu j).1,(hu j).2.1⟩)
    (fun j => (hu j).2.2.2.1) (fun j => (hu j).2.2.2.2) ha
  let ΛF := ENNReal.ofReal 2 * Λ
  have hΛF : ΛF ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top hΛ.ne
  have hF : ∀ᶠ j in atTop, IsProbDensity (F j) ∧ ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (F j) ∧
      HasCompactSupport (F j) ∧ (∀ z, F j z ≤ 2 * g z) ∧
      (∑' ν, KineticRiesz.Impl.IntFlow.slabLip (F j) ν) ≤ ΛF := by
    filter_upwards [he,hΛu] with j hj hjΛ
    refine ⟨hj.2.2.1,(hu j).1.div_const _, (hu j).2.1.comp_left (g := fun x : ℝ => x / ∫ w, u j w) (zero_div _), hj.2.1,?_⟩
    have ha0 : 0 < ∫ z, u j z := by linarith [hj.1]
    have hainv : (∫ z, u j z)⁻¹ ≤ 2 := by
      have h := one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 1 / 2) hj.1
      simpa using h
    change (∑' ν : Fin d → ℤ, ⨆ z ∈ velocitySlab ν, ⨆ z' ∈ velocitySlab ν,
      ⨆ (_ : z ≠ z'), edist (u j z / ∫ z, u j z) (u j z' / ∫ z, u j z) / edist z z') ≤ ΛF
    rw [X5c.slabLip_div ha0]
    exact mul_le_mul' (ENNReal.ofReal_le_ofReal hainv) hjΛ
  have hL1 : Tendsto (fun j => ∫ z, |f z - F j z|) atTop (𝓝 0) := by
    have h2 : Tendsto (fun j => 2 * |(∫ z, u j z) - 1|) atTop (𝓝 0) := by
      simpa only [sub_self, abs_zero, mul_zero] using ((ha.sub_const 1).abs).const_mul 2
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h2
      (Eventually.of_forall fun _ => integral_nonneg fun _ => abs_nonneg _) (he.mono fun _ hj => hj.2.2.2.2.2)
  obtain ⟨T,L,hT,hbound⟩ := short_above hd hs0 hs hsa hS hΛF
  have hLife : ∀ᶠ j in atTop, ENNReal.ofReal T < smoothLifespanFwd s 1 (F j) :=
    hF.mono fun j hj => lifespan_gt_of_vel_lip hd hs0 hs1 hj.1 hj.2.1 hj.2.2.1 L hT.le
      (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (hbound (F j) hj.1 hj.2.2.2.1 hj.2.2.2.2 hj.2.1 hj.2.2.1)
  let Good := fun (j : ℕ) (Φ : ℝ → Phase d → Phase d) => IsRieszCharSol s (F j) T Φ ∧
    (∀ t ∈ Icc (0 : ℝ) T, ∀ z, ‖(Φ t z).2 - z.2‖ ≤ 1 / 2) ∧
    (∀ t ∈ Icc (0 : ℝ) T, LipschitzWith L (rieszField s ((pushDensity (F j) Φ t).map Prod.fst)))
  have hsol : ∀ᶠ j in atTop, ∃ Φ, Good j Φ := by
    filter_upwards [hF,hLife] with j hj hLife
    obtain ⟨b,hb⟩ := lt_iSup_iff.1 hLife
    obtain ⟨⟨f',hf'⟩,hlt⟩ := lt_iSup_iff.1 hb
    have hTb : T ≤ b := by
      rw [← ENNReal.ofReal_coe_nnreal] at hlt
      exact ((ENNReal.ofReal_lt_ofReal_iff_of_nonneg hT.le).1 hlt).le
    have hfT : IsSmoothRieszSol s 1 (F j) 0 T f' :=
      KineticRiesz.Impl.LaneH.G4b.IsSmoothRieszSol.restrict hf' le_rfl hTb
    obtain ⟨Φ,hΦ⟩ := X5b.exists_charFlow (X5b.lemRange_of hs0 hs1) hT hfT
    exact ⟨Φ,(char_and_lip_of_smooth hs0 hs1 hj.1.1 hj.2.2.1 hT hfT hΦ).1,
      hbound (F j) hj.1 hj.2.2.2.1 hj.2.2.2.2 hj.2.1 hj.2.2.1 T hT le_rfl f' hfT Φ hΦ⟩
  let Φj : ℕ → ℝ → Phase d → Phase d := fun j =>
    if h : ∃ Φ, Good j Φ then Classical.choose h else fun _ z => z
  have hj' : ∀ᶠ j in atTop, Good j (Φj j) := hsol.mono fun j hj => by
    have h : ∃ Φ, Good j Φ := hj
    simp only [Φj,dite_eq_left h]
    exact Classical.choose_spec h
  have hj := rough_exists_above_from_uniform hd hs0 hs1 hT.le hf.1 hgc.measurable hgf hS hΛg (Φj := Φj)
    (hF.mono fun _ hj => ⟨hj.1,hj.2.1.continuous.measurable,hj.2.2.2.1⟩) hL1
    (hj'.mono fun _ h => h.1) (hj'.mono fun _ h => h.2.2) (hj'.mono fun _ h => h.2.1)
  let τ : ℝ≥0 := ⟨T,hT.le⟩
  exact (ENNReal.coe_pos.mpr (NNReal.coe_pos.mp (show 0 < (τ : ℝ) from hT))).trans_le (rieszTMax_lower_bound (T := τ) hj)

end KineticRiesz.Impl.LaneF.ContinuumUltra
