module

public import KineticRiesz.LaneG.FailureContCond
public import KineticRiesz.LaneG.FailureDataAdm
public import KineticRiesz.LaneG.FailureRestoreKL
public import KineticRiesz.Frozen.Shared.EnergyCond
public import KineticRiesz.Frozen.Shared.InitCond
public import KineticRiesz.Frozen.Shared.IsSymmetric
public import KineticRiesz.Frozen.LaneG.IsCcProbDensity
public import KineticRiesz.Frozen.LaneG.DensLaw
public import KineticRiesz.Frozen.LaneG.ExpectFirstAtOne
public import KineticRiesz.Frozen.LaneG.TimeOne
public import KineticRiesz.Frozen.LaneG.SrcS
public import KineticRiesz.Frozen.Shared.SurvivesUniquelyOn
public import KineticRiesz.Frozen.Shared.odeField
public import KineticRiesz.Frozen.Shared.particlePath
public import KineticRiesz.Frozen.Shared.prodLaw
public import KineticRiesz.Frozen.Shared.spatialDensity
public import KineticRiesz.Frozen.Shared.kineticPart
public import KineticRiesz.Frozen.Shared.interactionPos
public import KineticRiesz.Frozen.Shared.interactionNeg
public import KineticRiesz.Frozen.Shared.margLE
public import KineticRiesz.LaneG.FailureAssemblyGen
public import KineticRiesz.LaneG.FailureFcircGen
public import KineticRiesz.LaneG.FailureProb
public import KineticRiesz.LaneG.FailureDisjoint
public import KineticRiesz.LaneG.Scaling

/-!
# th:failure, F20-main (CondB-5): `th_failure_pairs_of_subchains` (CONDITIONAL, `d ≥ 2`)

Implements the statement text `Workers/G/shared/FailureAssemblyCond_stmt.lean.txt` (sha 8eae8a17,
B ACCEPT, `Workers/B/REVIEW_FailAsmCond_stmt.md`). Binders and conclusion are byte-copied from it by
`Workers/G/tools/mk_asmcond_thm.py` (round trip asserted). Distinct name; CONDITIONAL on `hLL` (the
frozen lem_local proposition) and on the sub-chain interfaces I3-S, I3-D, I4-K, I4-J+, I5-E, I5-T and
I4-J0 v2 at `(failF δ s, failLaw δ s)`; never a provider and never counted as a closure.

Proof: `fc = failF δ s` is `C_c^∞` (CondB-0); F19c (`failure_cont_of_lemLocal`, with `failF_hdisj`)
gives `φ₀` and `lam₀`; take `lam = lam₀/2`, `a = lam^{-1/(s+2)}`; F6c gives the probability of
`failLaw`; the generic assembly (CondB-4) gives `Q`; C10 from `failF_invariant` under `D`.
-/

set_option autoImplicit false

public section
noncomputable section

namespace KineticRiesz.Impl.LaneG.FailureSplit

open MeasureTheory Set Filter Topology KineticRiesz KineticRiesz.LaneG KineticRiesz.Impl.LaneG.Failure
open scoped ENNReal NNReal BoundedContinuousFunction SchwartzMap

theorem th_failure_pairs_of_subchains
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
    {d : ℕ} (hd : 2 ≤ d) (s : ℝ) (hs : (0 < s ∧ s < d) ∨ (s = 0 ∧ 2 ≤ d))
    {δ : FailData d} (hδ : IsFailData d s δ)
    -- I3-S, byte-copied from FAILURE_SPLIT.md
    (hI3S : (fun (d m : ℕ) (fc : Phase d → ℝ) (P : ℕ → ℝ → (n : ℕ) → Measure (Config d (m * n))) =>
  ∀ j : ℕ, ∀ lam : ℝ, 0 < lam → ∀ᶠ n : ℕ in atTop,
    ∃ g : Config d (m * n) → ℝ, Measurable g ∧ (∃ C : ℝ, ∀ Z, g Z ∈ Icc 0 C) ∧
      P j lam n = (prodLaw fc (m * n)).withDensity fun Z => ENNReal.ofReal (g Z))
      d (grpSize d) (failF δ s) (failLaw δ s))
    -- I3-D, byte-copied from FAILURE_SPLIT.md
    (hI3D : (fun (d m : ℕ) (fc : Phase d → ℝ) (P : ℕ → ℝ → (n : ℕ) → Measure (Config d (m * n))) =>
  ∀ lam : ℝ, 0 < lam → ∀ ε : ℝ, 0 < ε → ∀ᶠ j : ℕ in atTop, ∀ᶠ n : ℕ in atTop,
    ∀ h1 : 1 ≤ m * n,
      (ENNReal.ofReal (1 - ε) • P j lam n).map (fun Z => Z ⟨0, h1⟩) ≤ densMeas fc)
      d (grpSize d) (failF δ s) (failLaw δ s))
    -- I4-K, byte-copied from FAILURE_SPLIT.md
    (hI4K : (fun (d m : ℕ) (fc : Phase d → ℝ) (P : ℕ → ℝ → (n : ℕ) → Measure (Config d (m * n))) =>
  ∀ lam : ℝ, 0 < lam → ∀ k : ℕ, 1 ≤ k → ∀ ε : ℝ, 0 < ε → ∀ᶠ j : ℕ in atTop, ∀ᶠ n : ℕ in atTop,
    ∀ hk : k ≤ m * n,
      InformationTheory.klDiv (margLE k hk (P j lam n)) (prodLaw fc k) ≤ ENNReal.ofReal ε)
      d (grpSize d) (failF δ s) (failLaw δ s))
    -- I4-J+, byte-copied from FAILURE_SPLIT.md
    (hI4Jp : (fun (d m : ℕ) (s : ℝ) (fc : Phase d → ℝ) (P : ℕ → ℝ → (n : ℕ) → Measure (Config d (m * n))) =>
  0 < s → ∀ lam : ℝ, 0 < lam → ∀ ε : ℝ, 0 < ε → ∀ᶠ j : ℕ in atTop, ∀ᶠ n : ℕ in atTop,
    ENNReal.ofReal ((((m : ℝ) - 1) / m * ((d : ℝ) / s - 1) - ε) *
        (((m * n : ℕ) : ℝ) * Real.log ((m * n : ℕ) : ℝ))) ≤
      InformationTheory.klDiv (P j lam n) (prodLaw fc (m * n)) ∧
    InformationTheory.klDiv (P j lam n) (prodLaw fc (m * n)) ≤
      ENNReal.ofReal ((((m : ℝ) - 1) / m * ((d : ℝ) / s - 1) + ε) *
        (((m * n : ℕ) : ℝ) * Real.log ((m * n : ℕ) : ℝ))))
      d (grpSize d) s (failF δ s) (failLaw δ s))
    -- I5-E, byte-copied from FAILURE_SPLIT.md
    (hI5E : (fun (d m : ℕ) (s : ℝ) (fc : Phase d → ℝ) (P : ℕ → ℝ → (n : ℕ) → Measure (Config d (m * n))) =>
  ∀ lam : ℝ, 0 < lam → ∀ ε : ℝ, 0 < ε → ∀ᶠ j : ℕ in atTop, ∀ᶠ n : ℕ in atTop,
    ∫⁻ Z, ENNReal.ofReal |(2 * ((m * n : ℕ) : ℝ))⁻¹ * ∑ i, ‖(Z i).2‖ ^ 2 - (kineticPart fc).toReal / 2|
        ∂(P j lam n) ≤ ENNReal.ofReal ε ∧
    ∫⁻ Z, ENNReal.ofReal |(((m * n : ℕ) : ℝ) ^ 2)⁻¹ *
          ∑ p ∈ (Finset.univ : Finset (Fin (m * n) × Fin (m * n))).filter (fun p => p.1 < p.2),
            rieszPotential s ((Z p.1).1 - (Z p.2).1) -
          ((interactionPos s fc).toReal - (interactionNeg s fc).toReal) / 2|
        ∂(P j lam n) ≤ ENNReal.ofReal ε)
      d (grpSize d) s (failF δ s) (failLaw δ s))
    -- I5-T, byte-copied from FAILURE_SPLIT.md
    (hI5T : (fun (d m : ℕ) (s : ℝ) (P : ℕ → ℝ → (n : ℕ) → Measure (Config d (m * n))) =>
  ∀ lam : ℝ, 0 < lam → ∀ φ : Pos d → ℝ, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ → HasCompactSupport φ →
    (∀ x, 0 ≤ φ x ∧ φ x ≤ 1) → (∀ x, φ x + φ (srcS d x) ≤ 1) →
    ∀ ε : ℝ, 0 < ε → ∀ j : ℕ, ∀ᶠ n : ℕ in atTop,
      (∀ᵐ Z ∂(P j lam n), SurvivesUniquelyOn (odeField s lam) 1 Z) ∧
      AEMeasurable (fun Z => particlePath (odeField s lam) 1 Z timeOne) (P j lam n) ∧
      ∀ i : Fin (m * n), ∫ Z, φ ((particlePath (odeField s lam) 1 Z timeOne) i).1 ∂(P j lam n) ≤ 1 / 2 + ε)
      d (grpSize d) s (failLaw δ s))
    -- I4-J0 v2, byte-copied from shared/I4J0_v2.lean.txt (used only at s = 0)
    (hI4J0 : s = 0 → (fun (d m : ℕ) (fc : Phase d → ℝ) (P : ℕ → ℝ → (n : ℕ) → Measure (Config d (m * n))) =>
  ∀ lam : ℝ, 0 < lam → ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ᶠ j : ℕ in atTop, ∀ᶠ n : ℕ in atTop,
    ENNReal.ofReal (c * ((m * n : ℕ) : ℝ) ^ 2) ≤ InformationTheory.klDiv (P j lam n) (prodLaw fc (m * n)) ∧
    InformationTheory.klDiv (P j lam n) (prodLaw fc (m * n)) ≤ ENNReal.ofReal (C * ((m * n : ℕ) : ℝ) ^ 2))
      d (grpSize d) (failF δ s) (failLaw δ s)) :
    let m : ℕ := if 2 ≤ d then 2 else 3
    ∃ (f₀ : Phase d → ℝ) (φ : Pos d → ℝ) (Q : (N : ℕ) → Config d N → ℝ),
      (IsProbDensity f₀ ∧ ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f₀ ∧ HasCompactSupport f₀) ∧
      (ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ ∧ HasCompactSupport φ ∧ ∀ x, 0 ≤ φ x ∧ φ x ≤ 1) ∧
      (∀ N, IsCcProbDensity (Q N) ∧ IsSymmetric (densLaw (Q N))) ∧
      InitCond f₀ (fun N => densLaw (Q N)) ∧ EnergyCond s f₀ (fun N => densLaw (Q N)) ∧
      (∀ N, ∀ᵐ Z ∂(densLaw (Q N)), SurvivesUniquelyOn (odeField s 1) 1 Z) ∧
      (∀ N, AEMeasurable (fun Z : Config d N => particlePath (odeField s 1) 1 Z timeOne) (densLaw (Q N))) ∧
      (∃ f : ℝ → Phase d → ℝ, IsSmoothRieszSol s 1 f₀ 0 1 f ∧
        (∀ f', IsSmoothRieszSol s 1 f₀ 0 1 f' → ∀ t ∈ Icc (0 : ℝ) 1, f' t = f t) ∧
        ∫ x, φ x * spatialDensity (f 1) x = 1) ∧
      (∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
        expectFirstAtOne s φ (densLaw (Q (m * (n + 1) - 1 + 1))) ≤ 1 / 2 + ε) ∧
      (∀ hd : 2 ≤ d, ∀ A : Pos d ≃ₗᵢ[ℝ] Pos d,
        A (EuclideanSpace.single (⟨d - 1, by omega⟩ : Fin d) 1) =
            EuclideanSpace.single (⟨d - 1, by omega⟩ : Fin d) 1 →
          ∀ x v, f₀ (A x, A v) = f₀ (x, v)) ∧
      (0 < s → Tendsto (fun n : ℕ =>
          InformationTheory.klDiv (densLaw (Q (m * n))) (prodLaw f₀ (m * n)) /
            ENNReal.ofReal (((m * n : ℕ) : ℝ) * Real.log ((m * n : ℕ) : ℝ)))
          atTop (𝓝 (ENNReal.ofReal (((m : ℝ) - 1) / m * ((d : ℝ) / s - 1))))) ∧
      (s = 0 → ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ᶠ n : ℕ in atTop,
          ENNReal.ofReal (c * ((2 * n : ℕ) : ℝ) ^ 2) ≤
            InformationTheory.klDiv (densLaw (Q (2 * n))) (prodLaw f₀ (2 * n)) ∧
          InformationTheory.klDiv (densLaw (Q (2 * n))) (prodLaw f₀ (2 * n)) ≤
            ENNReal.ofReal (C * ((2 * n : ℕ) : ℝ) ^ 2)) := by
  intro m
  beta_reduce at hI3S hI3D hI4K hI4Jp hI5E hI5T hI4J0
  have hm2 : grpSize d = 2 := by simp [grpSize, hd]
  have hmpos : 0 < grpSize d := by rw [hm2]; norm_num
  have hs0 : 0 ≤ s := by rcases hs with ⟨h, -⟩ | ⟨h, -⟩ <;> [exact h.le; exact h.ge]
  have hfc : IsCcProbDensity (failF δ s) := isCcProbDensity_failF hd hδ
  obtain ⟨φ₀, hφs, hφcs, hφb, hφS, lam₀, hlam₀, hcont⟩ :=
    failure_cont_of_lemLocal hLL hs (isProbDensity_of_isCcProbDensity hfc) hfc.1 hfc.2.1
      (failF_hdisj hd hδ)
  have hlam : 0 < lam₀ / 2 := by positivity
  have hlamlt : lam₀ / 2 < lam₀ := by linarith
  obtain ⟨a, ha, hrel⟩ : ∃ a : ℝ, 0 < a ∧ lam₀ / 2 * 1 ^ 2 * a ^ (s + 2) = 1 :=
    ⟨_, Scaling.scale_pos hlam one_pos, Scaling.scale_rel hs0 hlam one_pos⟩
  obtain ⟨f, hf, hfu, hint⟩ := hcont (lam₀ / 2) hlam hlamlt a ha hrel
  have hL : 0 < s → (0 : ℝ) ≤
      (((grpSize d : ℕ) : ℝ) - 1) / ((grpSize d : ℕ) : ℝ) * ((d : ℝ) / s - 1) := by
    intro hsp
    have hsd : s < d := by
      rcases hs with ⟨-, h⟩ | ⟨h, -⟩
      · exact h
      · exact absurd h hsp.ne'
    have h1 : 1 ≤ (d : ℝ) / s := by rw [le_div_iff₀ hsp]; linarith
    rw [hm2]
    apply mul_nonneg
    · norm_num
    · linarith
  obtain ⟨Q, hQ, hInit, hEn, hSurv, hMeas, hC9, hJp, hJ0⟩ :=
    failure_assembly_generic hs hfc ha hrel hφs.continuous hφb hmpos
      (P := fun j n => failLaw δ s j (lam₀ / 2) n)
      (fun j n => isSymmetric_failLaw δ s j (lam₀ / 2) n)
      (fun j => eventually_isProbabilityMeasure_failLaw hs hδ j (lam₀ / 2))
      (fun j => hI3S j (lam₀ / 2) hlam)
      (fun ε hε => hI3D (lam₀ / 2) hlam ε hε)
      (fun k hk ε hε => hI4K (lam₀ / 2) hlam k hk ε hε)
      ((((grpSize d : ℕ) : ℝ) - 1) / ((grpSize d : ℕ) : ℝ) * ((d : ℝ) / s - 1)) hL
      (fun hsp ε hε => hI4Jp hsp (lam₀ / 2) hlam ε hε)
      (fun hsz => hI4J0 hsz (lam₀ / 2) hlam)
      (fun ε hε => hI5E (lam₀ / 2) hlam ε hε)
      (fun ε hε => hI5T (lam₀ / 2) hlam φ₀ hφs hφcs hφb hφS ε hε)
  have hf₀ := isCcProbDensity_f₀ ha hfc
  refine ⟨pushDens (phaseScale d ha.ne' ha.ne') (failF δ s), fun x => φ₀ (a⁻¹ • x), Q,
    ⟨isProbDensity_of_isCcProbDensity hf₀, hf₀.1, hf₀.2.1⟩,
    ⟨hφs.comp (contDiff_const_smul _), hφcs.comp_smul (inv_ne_zero ha.ne'), fun x => hφb _⟩,
    hQ, hInit, hEn, hSurv, hMeas, ⟨f, hf, hfu, hint⟩, hC9,
    fun _ A hA x v => pushDens_phaseScale_rot ha A (failF_invariant hd hδ A hA) x v, hJp, ?_⟩
  intro hsz
  obtain ⟨c, C, hc, hC, h⟩ := hJ0 hsz
  refine ⟨c, C, hc, hC, ?_⟩
  rw [hm2] at h
  exact h

end KineticRiesz.Impl.LaneG.FailureSplit
