module

public import KineticRiesz.LaneG.FailureE1
public import KineticRiesz.LaneG.FailureProb
public import KineticRiesz.Impl.LaneC.FailIII.CondRatio

/-!
# th:failure (iii), node Fiii5 (E1): the picked endpoint mixture as an event of the group data

FIII5E_DESIGN E1. `failMix` is the equal mixture of the pushforwards of `centralLaw` under the
`-h` endpoint `E₋` and the `S`-image of the `+h` endpoint `E₊`. For a measurable read-out `F` of the
endpoint configuration (e.g. the picked particles `Z ↦ (i ↦ Z (σ i))`) and a measurable `B`:
`(failMix).map F B = ½ (π[|allowed]{ω | F (E₋ (G ω)) ∈ B} + π[|allowed]{ω | F (S E₊ (G ω)) ∈ B})`,
with `G ω` the time-`0` group configuration. This is an identity (no loss).

* `centralLaw_map_apply`: the generic identity for one pushforward of `centralLaw`;
* `failMix_map_apply`: the mixture identity;
* `failMix_map_le_sepOff` (E1 + E2): eventually in `n`, for every selection `sel` of at most `k`
  groups, `(1-ε)·(failMix).map F B ≤ ½(π[|sepOff sel]{E₋-event} + π[|sepOff sel]{S E₊-event})`,
  from the staged Fiii1 `fiii1_cond_le` applied with `θ = internalLaw` (G's
  `isProbabilityMeasure_internalLaw`). The events on the right are intersected with the allowed
  event (needed by the section bounds `section_cp_le_*`, whose `B` lies in the allowed set).

Provenance: G's staged `measurable_grpConfig_zero` (FailureE1), `measurable_exactFlowAt`
(FailEntLower), `groupOrbitOf_zero` (FailEntInternal). Author C (sub-chain (iii)), reviewer B.
-/

set_option autoImplicit false

public section
noncomputable section

namespace KineticRiesz.Impl.LaneC.FailIII

open MeasureTheory ProbabilityTheory Set Filter KineticRiesz KineticRiesz.LaneG KineticRiesz.Impl.LaneG.Failure
open KineticRiesz.Impl.LaneG.FailEnt
open scoped ENNReal

variable {d : ℕ}

/-- E1, one branch: a pushforward of `centralLaw` evaluated on a measurable set. -/
theorem centralLaw_map_apply {m n : ℕ} (cp : Measure (Pos d × Pos d)) (θ : Measure (Config d m))
    (allowed : (Fin n → Pos d) → (Fin n → Pos d) → Prop) (W : Config d m → ℝ → Config d m)
    (hW0 : ∀ X, W X 0 = X) {α : Type*} [MeasurableSpace α] {F : Config d (m * n) → α}
    (hF : Measurable F) {B : Set α} (hB : MeasurableSet B) :
    (centralLaw cp θ allowed W).map F B =
      ((Measure.pi fun _ : Fin n => cp.prod θ)[|{ω | allowed (fun i => (ω i).1.1)
          (fun i => (ω i).1.2)}])
        {ω | F (grpConfig (fun i => (ω i).1.1) (fun i => (ω i).1.2) (fun i => W (ω i).2) 0) ∈ B} := by
  have hg := measurable_grpConfig_zero (n := n) W hW0
  unfold centralLaw
  rw [Measure.map_map hF hg, Measure.map_apply (hF.comp hg) hB]
  rfl

/-- E1: the picked endpoint mixture as the average of two events of the group data. -/
theorem failMix_map_apply {s : ℝ} (hs : (0 < s ∧ s < d) ∨ (s = 0 ∧ 2 ≤ d)) {lam : ℝ}
    (hlam : 0 < lam) (δ : FailData d) (j n : ℕ) {α : Type*} [MeasurableSpace α]
    {F : Config d (grpSize d * n) → α} (hF : Measurable F) {B : Set α} (hB : MeasurableSet B) :
    (failMix δ s j lam n).map F B =
      (2 : ℝ≥0∞)⁻¹ *
        (((Measure.pi fun _ : Fin n => (cpLaw δ j).prod (internalLaw δ s lam (grpSize d * n)))[|
            {ω | IsAllowedCenters d s δ.D δ.ρC δ.ρP δ.C₀ δ.R₀ δ.r δ.ρ₄ δ.c₄ (grpSize d) n
              (fun i => (ω i).1.1) (fun i => (ω i).1.2)}])
          {ω | F (exactFlowAt (odeField s lam) (-stepH δ.H (grpSize d * n))
              (stepH δ.H (grpSize d * n)) (-stepH δ.H (grpSize d * n))
              (grpConfig (fun i => (ω i).1.1) (fun i => (ω i).1.2)
                (fun i => groupOrbitOf s (lam / (grpSize d * n : ℕ)) (ω i).2) 0)) ∈ B} +
        ((Measure.pi fun _ : Fin n => (cpLaw δ j).prod (internalLaw δ s lam (grpSize d * n)))[|
            {ω | IsAllowedCenters d s δ.D δ.ρC δ.ρP δ.C₀ δ.R₀ δ.r δ.ρ₄ δ.c₄ (grpSize d) n
              (fun i => (ω i).1.1) (fun i => (ω i).1.2)}])
          {ω | F (fun i =>
              (srcS d (exactFlowAt (odeField s lam) (-stepH δ.H (grpSize d * n))
                (stepH δ.H (grpSize d * n)) (stepH δ.H (grpSize d * n))
                (grpConfig (fun i => (ω i).1.1) (fun i => (ω i).1.2)
                  (fun i => groupOrbitOf s (lam / (grpSize d * n : ℕ)) (ω i).2) 0) i).1,
              srcS d (exactFlowAt (odeField s lam) (-stepH δ.H (grpSize d * n))
                (stepH δ.H (grpSize d * n)) (stepH δ.H (grpSize d * n))
                (grpConfig (fun i => (ω i).1.1) (fun i => (ω i).1.2)
                  (fun i => groupOrbitOf s (lam / (grpSize d * n : ℕ)) (ω i).2) 0) i).2)) ∈ B}) := by
  set h := stepH δ.H (grpSize d * n) with hhdef
  have hh : 0 ≤ h := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hEm : Measurable (exactFlowAt (odeField s lam) (-h) h (-h) :
      Config d (grpSize d * n) → Config d (grpSize d * n)) :=
    measurable_exactFlowAt hs hlam hh ⟨le_rfl, by linarith⟩
  have hEp : Measurable (exactFlowAt (odeField s lam) (-h) h h :
      Config d (grpSize d * n) → Config d (grpSize d * n)) :=
    measurable_exactFlowAt hs hlam hh ⟨by linarith, le_rfl⟩
  have hSc : Continuous (srcS d) := (srcS d).continuous
  have hSp : Measurable (fun Z : Config d (grpSize d * n) => fun i =>
      (srcS d (exactFlowAt (odeField s lam) (-h) h h Z i).1,
        srcS d (exactFlowAt (odeField s lam) (-h) h h Z i).2)) := by
    refine measurable_pi_iff.2 fun i => ?_
    have hi : Measurable fun Z : Config d (grpSize d * n) => exactFlowAt (odeField s lam) (-h) h h Z i :=
      (measurable_pi_apply i).comp hEp
    exact (hSc.measurable.comp (measurable_fst.comp hi)).prodMk
      (hSc.measurable.comp (measurable_snd.comp hi))
  have hW0 : ∀ X : Config d (grpSize d), groupOrbitOf s (lam / (grpSize d * n : ℕ)) X 0 = X :=
    fun X => groupOrbitOf_zero _ _ X
  unfold failMix mixLaw
  rw [Measure.map_smul, Measure.map_add _ _ hF, Measure.smul_apply, Measure.add_apply,
    Measure.map_map hF hEm, Measure.map_map hF hSp, smul_eq_mul,
    centralLaw_map_apply _ _ _ _ hW0 (hF.comp hEm) hB,
    centralLaw_map_apply _ _ _ _ hW0 (hF.comp hSp) hB]
  all_goals first | rfl | exact hF.aemeasurable

/-- Conditioning trick for E2: a measure bound `c • μ[|A] ≤ ν` gives `c μ[|A] E ≤ ν (A ∩ E)`. -/
theorem cond_le_inter {X : Type*} [MeasurableSpace X] {μ ν : Measure X} {A : Set X}
    (hA : MeasurableSet A) {c : ℝ≥0∞} (h : c • μ[|A] ≤ ν) (E : Set X) :
    c * μ[|A] E ≤ ν (A ∩ E) := by
  rw [← ProbabilityTheory.cond_inter_self hA E]
  simpa only [Measure.smul_apply, smul_eq_mul] using Measure.le_iff'.1 h (A ∩ E)

/-- E1 + E2: the picked endpoint mixture is dominated, up to `1-ε`, by the same two events (inside
the allowed event) under the group law conditioned on the separation of the unselected centres. -/
theorem failMix_map_le_sepOff {s : ℝ} (hs : (0 < s ∧ s < d) ∨ (s = 0 ∧ 2 ≤ d)) {δ : FailData d}
    (hδ : IsFailData d s δ) {lam : ℝ} (hlam : 0 < lam) (j k : ℕ) {ε : ℝ} (hε : 0 < ε)
    {α : Type*} [MeasurableSpace α] :
    ∀ᶠ n : ℕ in atTop, ∀ (sel : Fin n → Prop) [DecidablePred sel], Fintype.card {i // sel i} ≤ k →
      ∀ {F : Config d (grpSize d * n) → α}, Measurable F → ∀ {B : Set α}, MeasurableSet B →
      ENNReal.ofReal (1 - ε) * (failMix δ s j lam n).map F B ≤
        (2 : ℝ≥0∞)⁻¹ *
          (((Measure.pi fun _ : Fin n => (cpLaw δ j).prod (internalLaw δ s lam (grpSize d * n)))[|
              sepOff (fun x : (Pos d × Pos d) × Config d (grpSize d) => x.1.1)
                (8 * sepB δ.D (grpSize d * n)) sel])
            {ω | IsAllowedCenters d s δ.D δ.ρC δ.ρP δ.C₀ δ.R₀ δ.r δ.ρ₄ δ.c₄ (grpSize d) n
                (fun i => (ω i).1.1) (fun i => (ω i).1.2) ∧
              F (exactFlowAt (odeField s lam) (-stepH δ.H (grpSize d * n))
                (stepH δ.H (grpSize d * n)) (-stepH δ.H (grpSize d * n))
                (grpConfig (fun i => (ω i).1.1) (fun i => (ω i).1.2)
                  (fun i => groupOrbitOf s (lam / (grpSize d * n : ℕ)) (ω i).2) 0)) ∈ B} +
          ((Measure.pi fun _ : Fin n => (cpLaw δ j).prod (internalLaw δ s lam (grpSize d * n)))[|
              sepOff (fun x : (Pos d × Pos d) × Config d (grpSize d) => x.1.1)
                (8 * sepB δ.D (grpSize d * n)) sel])
            {ω | IsAllowedCenters d s δ.D δ.ρC δ.ρP δ.C₀ δ.R₀ δ.r δ.ρ₄ δ.c₄ (grpSize d) n
                (fun i => (ω i).1.1) (fun i => (ω i).1.2) ∧
              F (fun i =>
                (srcS d (exactFlowAt (odeField s lam) (-stepH δ.H (grpSize d * n))
                  (stepH δ.H (grpSize d * n)) (stepH δ.H (grpSize d * n))
                  (grpConfig (fun i => (ω i).1.1) (fun i => (ω i).1.2)
                    (fun i => groupOrbitOf s (lam / (grpSize d * n : ℕ)) (ω i).2) 0) i).1,
                srcS d (exactFlowAt (odeField s lam) (-stepH δ.H (grpSize d * n))
                  (stepH δ.H (grpSize d * n)) (stepH δ.H (grpSize d * n))
                  (grpConfig (fun i => (ω i).1.1) (fun i => (ω i).1.2)
                    (fun i => groupOrbitOf s (lam / (grpSize d * n : ℕ)) (ω i).2) 0) i).2)) ∈ B}) := by
  filter_upwards [fiii1_cond_le hs hδ j k hε] with n hn sel _ hsel F hF B hB
  have := isProbabilityMeasure_internalLaw hs hδ lam (grpSize d * n)
  have h := hn (internalLaw δ s lam (grpSize d * n)) sel hsel
  have hA := measurableSet_allowed_fst (Θ := Config d (grpSize d)) (hs.imp id And.left) δ.D δ.ρC δ.ρP
    δ.C₀ δ.R₀ δ.r δ.ρ₄ δ.c₄ (grpSize d) n
  rw [failMix_map_apply hs hlam δ j n hF hB, mul_left_comm, mul_add]
  gcongr
  · exact cond_le_inter hA h _
  · exact cond_le_inter hA h _

end KineticRiesz.Impl.LaneC.FailIII
