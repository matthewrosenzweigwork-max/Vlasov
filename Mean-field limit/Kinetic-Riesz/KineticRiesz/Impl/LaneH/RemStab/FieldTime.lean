module

public import KineticRiesz.Impl.LaneD.LocalLimitField
public import KineticRiesz.Impl.LaneD.LocalLimitDeriv
public import KineticRiesz.Frozen.Shared.IsPerturbedRieszSol

/-! # Lane H checked helper: rem:stability node RS3b-i (the self-field of a perturbed solution)
Author: worker-H (Claude Opus 5.5), 2026-12-14. Consumer: RS3b-ii (characteristics of the perturbed field through any
`(t, z)`), and from there RS9 (`rem_stability_cutoff_support`).
A perturbed solution is only jointly continuous in `(t, z)`, with uniform bounds on all spatial derivatives. In that case:
* `continuousOn_iteratedFDeriv_of_bdd`: every `(t, z) ↦ D^m (F t) z` is continuous on `Icc a b × univ`. Proof: interpolation,
  through lane D's staged `LocalLimit.tendstoUniformlyOn_iteratedFDeriv` along sequences;
* `perturbed_field_continuous`: `(t, x) ↦ D^j (rieszFieldSmooth s (F t)) x` is continuous on `Icc a b × Pos d`
  (lane D's staged `LocalLimit.continuous_iteratedFDeriv_rieszFieldSmooth_family`);
* `perturbed_field_continuousOn_time`: `t ↦ rieszFieldSmooth s (F t) x` is continuous on `Icc a b`;
* `perturbed_field_bdd`: `D^j (rieszFieldSmooth s (F t))` is bounded uniformly in `t ∈ Icc a b`
  (lane D's staged `FieldPackage.bdd_iteratedFDeriv_rieszFieldSmooth`).
Reuse provenance: KineticRiesz.Impl.LaneD.{LocalLimitDeriv, LocalLimitField, FieldPackage} (staged, lanes D/F). -/

set_option autoImplicit false

public section

namespace KineticRiesz.Impl.LaneH.RemStab

open Set Filter Topology Metric KineticRiesz

section Interp

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]

/-- Joint continuity of every spatial derivative, from joint continuity and uniform derivative bounds. -/
theorem continuousOn_iteratedFDeriv_of_bdd {a b : ℝ} {F : ℝ → E → ℝ}
    (hsm : ∀ t ∈ Icc a b, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (F t))
    (hcont : ContinuousOn (Function.uncurry F) (Icc a b ×ˢ univ))
    (hb : ∀ j : ℕ, ∃ C : ℝ, ∀ t ∈ Icc a b, ∀ z, ‖iteratedFDeriv ℝ j (F t) z‖ ≤ C) (m : ℕ) :
    ContinuousOn (fun p : ℝ × E => iteratedFDeriv ℝ m (F p.1) p.2) (Icc a b ×ˢ univ) := by
  intro p hp
  have hab : a ≤ b := hp.1.1.trans hp.1.2
  set π : ℝ → ℝ := fun t => (projIcc a b hab t : ℝ) with hπ
  have hπc : Continuous π := continuous_subtype_val.comp continuous_projIcc
  have hπI : ∀ t, π t ∈ Icc a b := fun t => (projIcc a b hab t).2
  have hπid : ∀ t ∈ Icc a b, π t = t := fun t ht => by simp [hπ, projIcc_of_mem hab ht]
  rw [ContinuousWithinAt, tendsto_iff_seq_tendsto]
  intro x hx
  rw [tendsto_nhdsWithin_iff] at hx
  obtain ⟨hxp, hxs⟩ := hx
  set tn : ℕ → ℝ := fun n => π (x n).1 with htn
  have htn_t : Tendsto tn atTop (𝓝 p.1) := by
    have := (hπc.tendsto p.1).comp ((continuous_fst.tendsto p).comp hxp)
    rwa [hπid p.1 hp.1] at this
  -- uniform convergence of the slices on balls
  have h0 : ∀ R : ℝ, TendstoUniformlyOn (fun n (q : ℝ × E) => F (tn n) q.2)
      (fun q => (fun _ : ℝ => F p.1) q.1 q.2) atTop (univ ×ˢ closedBall 0 R) := by
    intro R
    have hK : IsCompact (Icc a b ×ˢ closedBall (0 : E) R) := isCompact_Icc.prod (isCompact_closedBall 0 R)
    have huc := hK.uniformContinuousOn_of_continuous
      (hcont.mono (prod_mono subset_rfl (subset_univ _)))
    rw [Metric.uniformContinuousOn_iff] at huc
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    obtain ⟨δ, hδ, hδ'⟩ := huc ε hε
    filter_upwards [Metric.tendsto_nhds.1 htn_t δ hδ] with n hn q hq
    have := hδ' (p.1, q.2) ⟨hp.1, hq.2⟩ (tn n, q.2) ⟨hπI _, hq.2⟩
      (by rw [Prod.dist_eq, dist_self, dist_comm]; simpa using hn)
    simpa using this
  have hU := (KineticRiesz.Impl.LaneD.LocalLimit.tendstoUniformlyOn_iteratedFDeriv
    (I := univ) (f := fun n _ => F (tn n)) (w := fun _ => F p.1)
    (fun n t _ => hsm _ (hπI _))
    (fun j => by obtain ⟨C, hC⟩ := hb j; exact ⟨C, fun n t _ z => hC _ (hπI _) z⟩) h0).2 m
      (‖p.2‖ + 1)
  have hwc : ContinuousWithinAt (fun q : ℝ × E => iteratedFDeriv ℝ m ((fun _ : ℝ => F p.1) q.1) q.2)
      (univ ×ˢ closedBall 0 (‖p.2‖ + 1)) p :=
    (((hsm p.1 hp.1).continuous_iteratedFDeriv
      (by exact_mod_cast WithTop.coe_le_coe.2 (le_top : ((m : ℕ) : ℕ∞) ≤ ⊤))).comp
        continuous_snd).continuousWithinAt
  have hg : Tendsto (fun n => (tn n, (x n).2)) atTop
      (𝓝[univ ×ˢ closedBall 0 (‖p.2‖ + 1)] p) := by
    rw [tendsto_nhdsWithin_iff]
    have h2 : Tendsto (fun n => (x n).2) atTop (𝓝 p.2) := (continuous_snd.tendsto p).comp hxp
    refine ⟨htn_t.prodMk_nhds h2, ?_⟩
    have := (continuous_norm.tendsto p.2).comp h2
    filter_upwards [this.eventually (gt_mem_nhds (lt_add_one ‖p.2‖))] with n hn
    exact ⟨mem_univ _, by simpa [mem_closedBall, dist_zero_right] using hn.le⟩
  have key := hU.tendsto_comp hwc hg
  refine key.congr' ?_
  filter_upwards [hxs] with n hn
  simp only [Function.comp_apply, htn, hπid _ hn.1]

end Interp

variable {d : ℕ}

theorem perturbed_iteratedFDeriv_continuous {s κ : ℝ} {G : ℝ → Pos d → Pos d} {f₀ : Phase d → ℝ}
    {a b : ℝ} {F : ℝ → Phase d → ℝ} (hF : IsPerturbedRieszSol s κ G f₀ a b F) (m : ℕ) :
    Continuous (fun p : Icc a b × Phase d => iteratedFDeriv ℝ m (F p.1.1) p.2) := by
  have h := continuousOn_iteratedFDeriv_of_bdd hF.smooth_space hF.continuous
    (fun j => by
      obtain ⟨C, hC⟩ := hF.decay j 0
      exact ⟨C, fun t ht z => by simpa using hC t ht z j le_rfl⟩) m
  exact h.comp_continuous ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)
    fun p => ⟨p.1.2, mem_univ _⟩

theorem perturbed_decay_subtype {s κ : ℝ} {G : ℝ → Pos d → Pos d} {f₀ : Phase d → ℝ}
    {a b : ℝ} {F : ℝ → Phase d → ℝ} (hF : IsPerturbedRieszSol s κ G f₀ a b F) :
    ∀ k L : ℕ, ∃ C : ℝ, ∀ (i : Icc a b) z, ‖z‖ ^ L * ‖iteratedFDeriv ℝ k (F i.1) z‖ ≤ C :=
  fun k L => by
    obtain ⟨C, hC⟩ := hF.decay k L
    exact ⟨C, fun i z => hC i.1 i.2 z k le_rfl⟩

/-- RS3b-i: joint continuity of every derivative of the self-field on `Icc a b × Pos d`. -/
theorem perturbed_field_continuous {s κ : ℝ} (hs : (0 < s ∧ s < d) ∨ (s = 0 ∧ 2 ≤ d))
    {G : ℝ → Pos d → Pos d} {f₀ : Phase d → ℝ} {a b : ℝ} {F : ℝ → Phase d → ℝ}
    (hF : IsPerturbedRieszSol s κ G f₀ a b F) (j : ℕ) :
    Continuous (fun p : Icc a b × Pos d => iteratedFDeriv ℝ j (rieszFieldSmooth s (F p.1.1)) p.2) :=
  KineticRiesz.Impl.LaneD.LocalLimit.continuous_iteratedFDeriv_rieszFieldSmooth_family
    (φ := fun i : Icc a b => F i.1) hs (fun i => hF.smooth_space i.1 i.2)
    (perturbed_decay_subtype hF) (perturbed_iteratedFDeriv_continuous hF) j

/-- RS3b-i: continuity in time of the self-field at each point. -/
theorem perturbed_field_continuousOn_time {s κ : ℝ} (hs : (0 < s ∧ s < d) ∨ (s = 0 ∧ 2 ≤ d))
    {G : ℝ → Pos d → Pos d} {f₀ : Phase d → ℝ} {a b : ℝ} {F : ℝ → Phase d → ℝ}
    (hF : IsPerturbedRieszSol s κ G f₀ a b F) (x : Pos d) :
    ContinuousOn (fun t => rieszFieldSmooth s (F t) x) (Icc a b) := by
  rw [continuousOn_iff_continuous_domRestrict]
  show Continuous fun i : Icc a b => rieszFieldSmooth s (F i.1) x
  have h := KineticRiesz.Impl.LaneD.LocalLimit.continuous_rieszFieldSmooth_family
    (φ := fun i : Icc a b => F i.1) hs (fun i => hF.smooth_space i.1 i.2)
    (perturbed_decay_subtype hF) (perturbed_iteratedFDeriv_continuous hF)
  exact h.comp (g := fun p : Icc a b × Pos d => rieszFieldSmooth s (F p.1.1) p.2)
    (f := fun i : Icc a b => (i, x)) (continuous_id.prodMk continuous_const)

/-- RS3b-i: uniform bounds on every derivative of the self-field over `t ∈ Icc a b`. -/
theorem perturbed_field_bdd {s κ : ℝ} (hs : (0 < s ∧ s < d) ∨ (s = 0 ∧ 2 ≤ d))
    {G : ℝ → Pos d → Pos d} {f₀ : Phase d → ℝ} {a b : ℝ} {F : ℝ → Phase d → ℝ}
    (hF : IsPerturbedRieszSol s κ G f₀ a b F) (j : ℕ) :
    ∃ B : ℝ, ∀ t ∈ Icc a b, ∀ x, ‖iteratedFDeriv ℝ j (rieszFieldSmooth s (F t)) x‖ ≤ B := by
  obtain ⟨B, hB⟩ := KineticRiesz.Impl.LaneD.FieldPackage.bdd_iteratedFDeriv_rieszFieldSmooth
    (φ := fun i : Icc a b => F i.1) hs (fun i => hF.smooth_space i.1 i.2)
    (perturbed_decay_subtype hF) j
  exact ⟨B, fun t ht x => hB ⟨t, ht⟩ x⟩

end KineticRiesz.Impl.LaneH.RemStab
