module

public import KineticRiesz.LaneG.Separation
public import KineticRiesz.LaneG.FailureContSupport
public import KineticRiesz.LaneG.FailureContScale
public import KineticRiesz.Frozen.Shared.smoothLifespanBwd
public import KineticRiesz.Frozen.Shared.smoothLifespanFwd
public import Mathlib.Analysis.Distribution.SchwartzSpace.Basic

/-!
# th:failure, node F19c: the continuum solution and the test (CONDITIONAL on lem:local)

Source l.6152-6158 ("Fix a small `λ > 0`. By the local existence argument in Section sec:local, for
sufficiently small `λ` the continuum solution from eq:fixed at time one is supported in position in a
fixed small neighborhood of the first set, still disjoint from its image. Choose `φ ∈ C_c^∞` with
values in `[0,1]`, equal to one there and with support disjoint from its image."), l.6806-6809
("Rescale by eq:scale with `T = 1` ... The continuum expectation is one by the choice following
eq:fixed").

CONDITIONAL helper (distinct name `failure_cont_of_lemLocal`): its only extra hypothesis `hLL` is the
frozen `KineticRiesz.lem_local` proposition, copied byte-for-byte from
`KineticRiesz/Frozen/LaneA/LemLocal.lean` (binders turned into `∀`, conclusion unchanged). It is never
a provider and is not counted. After lem:local is sealed, the th:failure provider applies it to
`KineticRiesz.lem_local` itself; no other stand-in is used.

Helper hypotheses on `fc` (discharged by F20 for `fc = failF δ s`): `C_c^∞` probability density, and
the free-flight time-one position support `{x + v : (x, v) ∈ tsupport fc}` does not meet its
`S`-image (IsFailData's disjointness clause, l.6146-6150).
-/

set_option autoImplicit false

public section
noncomputable section

namespace KineticRiesz.Impl.LaneG.Failure

open MeasureTheory Set Filter Topology Metric
open scoped ENNReal NNReal SchwartzMap
open KineticRiesz KineticRiesz.LaneG

variable {d : ℕ}

/-- Uniform separation of the compact free-flight position set from its `S`-image. -/
theorem exists_sep_of_ne {A : Set (Pos d)} (hA : IsCompact A)
    (hne : ∀ x ∈ A, ∀ y ∈ A, x ≠ srcS d y) :
    ∃ δ > 0, ∀ x ∈ A, ∀ y ∈ A, δ ≤ ‖x - srcS d y‖ := by
  rcases A.eq_empty_or_nonempty with hAe | hAn
  · exact ⟨1, one_pos, fun x hx => by rw [hAe] at hx; exact absurd hx (notMem_empty x)⟩
  have hK : IsCompact (A ×ˢ A) := hA.prod hA
  have hc : Continuous fun p : Pos d × Pos d => ‖p.1 - srcS d p.2‖ :=
    (continuous_fst.sub ((srcS d).continuous.comp continuous_snd)).norm
  obtain ⟨p₀, hp₀, hmin⟩ := hK.exists_isMinOn (hAn.prod hAn) hc.continuousOn
  refine ⟨‖p₀.1 - srcS d p₀.2‖, norm_pos_iff.2 (sub_ne_zero.2 (hne _ hp₀.1 _ hp₀.2)),
    fun x hx y hy => isMinOn_iff.1 hmin (x, y) (mk_mem_prod hx hy)⟩

/-- F19c (CONDITIONAL on the frozen lem:local proposition `hLL`): the test `φ₀` and, for every small
coupling `λ` and `a = λ^{-1/(s+2)}`, the unique coupling-one solution on `[0,1]` from `D_♯ fc` with
`∫ φ₀(·/a) ρ₁ = 1`. -/
theorem failure_cont_of_lemLocal
    (hLL : ∀ {d : ℕ} (s : ℝ) (hs : (0 < s ∧ s < d) ∨ (s = 0 ∧ 2 ≤ d))
    (f₀ : Phase d → ℝ) (hf₀ : IsProbDensity f₀)
    (hreg : (ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f₀ ∧ HasCompactSupport f₀) ∨
      ∃ φ : 𝓢(Phase d, ℝ), ⇑φ = f₀),
    -- (1) unique local smooth rapidly decreasing solution, every fixed coupling
    (∀ κ : ℝ, (∃ τ : ℝ, 0 < τ ∧ ∃ f, IsSmoothRieszSol s κ f₀ (-τ) τ f ∧
        ∀ f', IsSmoothRieszSol s κ f₀ (-τ) τ f' → ∀ t ∈ Icc (-τ) τ, f' t = f t) ∧
      ∀ (a b : ℝ), a ≤ 0 → 0 ≤ b → ∀ (f f' : ℝ → Phase d → ℝ), IsSmoothRieszSol s κ f₀ a b f →
        IsSmoothRieszSol s κ f₀ a b f' → ∀ t ∈ Icc a b, f t = f' t) ∧
    -- (2) compact support locally uniformly in time
    (HasCompactSupport f₀ → ∀ (κ a b : ℝ), a ≤ 0 → 0 ≤ b →
      ∀ (f : ℝ → Phase d → ℝ), IsSmoothRieszSol s κ f₀ a b f → ∃ R : ℝ, ∀ t ∈ Icc a b, tsupport (f t) ⊆ Metric.closedBall 0 R) ∧
    -- (3),(4) any fixed finite interval [a,b] ∋ 0, small coupling
    (∀ a b : ℝ, a ≤ 0 → 0 ≤ b →
      (∃ κ₀ : ℝ, 0 < κ₀ ∧ ∀ κ : ℝ, |κ| < κ₀ → ∃ f, IsSmoothRieszSol s κ f₀ a b f) ∧
      (∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ κ : ℝ, |κ| < δ →
        ∃ (f : ℝ → Phase d → ℝ) (Φ : ℝ → Phase d → Phase d),
          IsSmoothRieszSol s κ f₀ a b f ∧ IsSmoothCharFlow s κ f a b Φ ∧
          (∀ (f' : ℝ → Phase d → ℝ) (Φ' : ℝ → Phase d → Phase d), IsSmoothRieszSol s κ f₀ a b f' →
            IsSmoothCharFlow s κ f' a b Φ' → ∀ t ∈ Icc a b, f' t = f t ∧ Φ' t = Φ t) ∧
          ∀ t ∈ Icc a b, ∀ z, ‖Φ t z - freeFlow t z‖ < ε) ∧
      (∀ (k : ℕ) (C : Set (Phase d)), IsCompact C → ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
        ∀ κ : ℝ, |κ| < δ → ∃ f : ℝ → Phase d → ℝ, IsSmoothRieszSol s κ f₀ a b f ∧
          (∀ f' : ℝ → Phase d → ℝ, IsSmoothRieszSol s κ f₀ a b f' → ∀ t ∈ Icc a b, f' t = f t) ∧
          ∀ t ∈ Icc a b, ∀ z ∈ C, ∀ j ≤ k,
            ‖iteratedFDeriv ℝ j (f t) z -
              iteratedFDeriv ℝ j (fun z' => f₀ (freeFlow (-t) z')) z‖ < ε)) ∧
    -- (5) continuation criterion at a finite endpoint (forward and backward); "divergence" read as
    -- unboundedness on [0, lifespan) (R-A13), not as tending to infinity
    (HasCompactSupport f₀ → ∀ κ : ℝ,
      (smoothLifespanFwd s κ f₀ < ⊤ →
        ¬ ∃ R B : ℝ, ∀ b : ℝ≥0, (b : ℝ≥0∞) < smoothLifespanFwd s κ f₀ →
          ∀ f : ℝ → Phase d → ℝ, IsSmoothRieszSol s κ f₀ 0 b f → ∀ t ∈ Icc 0 (b : ℝ),
            tsupport (f t) ⊆ Metric.closedBall 0 R ∧
            ∀ j ≤ 6, ∀ x, ‖iteratedFDeriv ℝ j (rieszFieldSmooth s (f t)) x‖ ≤ B) ∧
      (smoothLifespanBwd s κ f₀ < ⊤ →
        ¬ ∃ R B : ℝ, ∀ a : ℝ≥0, (a : ℝ≥0∞) < smoothLifespanBwd s κ f₀ →
          ∀ f : ℝ → Phase d → ℝ, IsSmoothRieszSol s κ f₀ (-(a : ℝ)) 0 f →
            ∀ t ∈ Icc (-(a : ℝ)) 0,
            tsupport (f t) ⊆ Metric.closedBall 0 R ∧
            ∀ j ≤ 6, ∀ x, ‖iteratedFDeriv ℝ j (rieszFieldSmooth s (f t)) x‖ ≤ B)))
    {s : ℝ} (hs : (0 < s ∧ s < d) ∨ (s = 0 ∧ 2 ≤ d))
    {fc : Phase d → ℝ} (hfc : IsProbDensity fc)
    (hfcs : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) fc) (hfcc : HasCompactSupport fc)
    (hdisj : ∀ z ∈ tsupport fc, ∀ z' ∈ tsupport fc, z.1 + z.2 ≠ srcS d (z'.1 + z'.2)) :
    ∃ φ₀ : Pos d → ℝ, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ₀ ∧ HasCompactSupport φ₀ ∧
      (∀ x, 0 ≤ φ₀ x ∧ φ₀ x ≤ 1) ∧ (∀ x, φ₀ x + φ₀ (srcS d x) ≤ 1) ∧
      ∃ lam₀ : ℝ, 0 < lam₀ ∧ ∀ lam : ℝ, 0 < lam → lam < lam₀ → ∀ (a : ℝ) (ha : 0 < a),
        lam * 1 ^ 2 * a ^ (s + 2) = 1 →
        ∃ f : ℝ → Phase d → ℝ,
          IsSmoothRieszSol s 1 (pushDens (phaseScale d ha.ne' ha.ne') fc) 0 1 f ∧
          (∀ f', IsSmoothRieszSol s 1 (pushDens (phaseScale d ha.ne' ha.ne') fc) 0 1 f' →
            ∀ t ∈ Icc (0 : ℝ) 1, f' t = f t) ∧
          ∫ x, φ₀ (a⁻¹ • x) * spatialDensity (f 1) x = 1 := by
  -- the test
  set A : Set (Pos d) := (fun z : Phase d => z.1 + z.2) '' tsupport fc with hAdef
  have hA : IsCompact A := hfcc.isCompact.image (continuous_fst.add continuous_snd)
  obtain ⟨δ, hδ, hsepA⟩ := exists_sep_of_ne hA (by
    rintro _ ⟨z, hz, rfl⟩ _ ⟨z', hz', rfl⟩
    exact hdisj z hz z' hz')
  obtain ⟨δ', hδ', φ₀, hφs, hφc, hφr, hφ1, hφd⟩ := exists_sec5_bump (srcS d) hA hδ hsepA
  refine ⟨φ₀, hφs, hφc, fun x => ⟨(hφr x).1, (hφr x).2⟩,
    sec5_bump_add_le_one (isSec5Symmetry_srcS d) hφr hφd, ?_⟩
  -- lem:local at `fc`, clause (3b) on `[0,1]` with `ε = δ'`
  have hL := hLL s hs fc hfc (Or.inl ⟨hfcs, hfcc⟩)
  obtain ⟨δ0, hδ0, hcl⟩ := (hL.2.2.1 0 1 le_rfl zero_le_one).2.1 δ' hδ'
  refine ⟨δ0, hδ0, fun lam hlam0 hlam a ha hrel => ?_⟩
  obtain ⟨f, Φ, hf, hΦ, -, hclose⟩ := hcl lam (by rw [abs_of_pos hlam0]; exact hlam)
  -- the rescaled solution
  have hg := isSmoothRieszSol_pushDens hs ha hrel hf
  have : (volume : Measure (Phase d)).IsAddHaarMeasure :=
    Measure.prod.instIsAddHaarMeasure volume volume
  have hcc : IsCcProbDensity (pushDens (phaseScale d ha.ne' ha.ne') fc) :=
    isCcProbDensity_pushDens _ ⟨hfcs, hfcc, hfc.1, hfc.2.2⟩
  have hL' := hLL s hs (pushDens (phaseScale d ha.ne' ha.ne') fc)
    ⟨hcc.2.2.1, hcc.1.continuous.integrable_of_hasCompactSupport hcc.2.1, hcc.2.2.2⟩
    (Or.inl ⟨hcc.1, hcc.2.1⟩)
  refine ⟨_, hg, fun f' hf' t ht => (hL'.1 1).2 0 1 le_rfl zero_le_one f' _ hf' hg t ht, ?_⟩
  -- the test integral
  have h1 : ∫ x, φ₀ x * spatialDensity (f 1) x = 1 := by
    refine integral_test_spatialDensity_eq_one hs hfc hf hΦ
      (fun z => hclose 1 ⟨zero_le_one, le_rfl⟩ z) hφs.continuous.measurable
      (fun x => abs_le.2 ⟨by linarith [(hφr x).1], (hφr x).2⟩) (fun z hz x hx => hφ1 x ?_)
    have hzA : z.1 + z.2 ∈ A := ⟨z, subset_tsupport _ hz, rfl⟩
    exact mem_cthickening_of_dist_le x (z.1 + z.2) δ' A hzA
      (by rw [dist_eq_norm]; exact hx.le)
  have e : ∀ x : Pos d, φ₀ (a⁻¹ • x) * spatialDensity (pushDens (phaseScale d ha.ne' ha.ne') (f 1)) x =
      (a ^ d)⁻¹ * (φ₀ (a⁻¹ • x) * spatialDensity (f 1) (a⁻¹ • x)) := fun x => by
    rw [spatialDensity_pushDens ha]; ring
  show ∫ x, φ₀ (a⁻¹ • x) * spatialDensity (pushDens (phaseScale d ha.ne' ha.ne') (f 1)) x = 1
  simp_rw [e]
  rw [integral_const_mul, Measure.integral_comp_inv_smul_of_nonneg (volume : Measure (Pos d))
    (fun x => φ₀ x * spatialDensity (f 1) x) ha.le, finrank_euclideanSpace_fin, smul_eq_mul, h1,
    mul_one, inv_mul_cancel₀ (pow_ne_zero _ ha.ne')]

end KineticRiesz.Impl.LaneG.Failure
