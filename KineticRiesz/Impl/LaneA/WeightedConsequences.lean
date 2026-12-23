module

public import Mathlib.Topology.MetricSpace.Holder
public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import Mathlib.MeasureTheory.Measure.TotalVariation.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.Analysis.Normed.Lp.PiLp
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Topology.ContinuousMap.Bounded.Basic
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Topology.EMetricSpace.Lipschitz
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.MeasureTheory.Function.LpSeminorm.Defs
public import Mathlib.Topology.Order.ProjIcc
public import KineticRiesz.Frozen.Shared.Config
public import KineticRiesz.Frozen.Shared.ContiguousTo
public import KineticRiesz.Frozen.Shared.EqRange
public import KineticRiesz.Frozen.Shared.IsAdmissibleWeight
public import KineticRiesz.Frozen.Shared.IsLengthAdmissible
public import KineticRiesz.Frozen.Shared.IsSymmetric
public import KineticRiesz.Frozen.Shared.IsWeightedCharSol
public import KineticRiesz.Frozen.Shared.KernelBounds
public import KineticRiesz.Frozen.Shared.Phase
public import KineticRiesz.Frozen.Shared.Pos
public import KineticRiesz.Frozen.Shared.SurvivesOn
public import KineticRiesz.Frozen.Shared.lawAt
public import KineticRiesz.Frozen.Shared.margLE
public import KineticRiesz.Frozen.Shared.pairField
public import KineticRiesz.Frozen.Shared.particlePath
public import KineticRiesz.Frozen.Shared.prodLaw
public import KineticRiesz.Frozen.Shared.vlasovTStar
public import KineticRiesz.Frozen.Shared.rieszForce
public import KineticRiesz.Frozen.Shared.ForceL1W1Inf
public import KineticRiesz.Frozen.Shared.IsDistribSolution
public import KineticRiesz.Frozen.Shared.IsForceOf
public import KineticRiesz.Frozen.Shared.SpatialL2Lp
public import KineticRiesz.LaneG.FailureKernel
public import KineticRiesz.Impl.LaneE.CriterionR0
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum


set_option autoImplicit false
@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal
namespace KineticRiesz.Impl.LaneA.Consequences
open KineticRiesz.Impl.LaneG.Failure

/-- The frozen line-233 type, independent of the state of its draft anchor. -/
abbrev Main233 : Prop :=
  ∀ {d : ℕ} (hd : 2 ≤ d) (K : Pos d → Pos d) (s : ℝ) (hs0 : 0 ≤ s)
    (hKreg : ContDiffOn ℝ 2 K {0}ᶜ) (CK : ℝ) (hK : KernelBounds s CK K) (hrange : EqRange d s)
    (w f₀ : Phase d → ℝ) (hw : IsAdmissibleWeight w) (hf₀ : IsLengthAdmissible w f₀)
    (T : ℝ) (hT0 : 0 < T) (hT : ENNReal.ofReal T < vlasovTStar K w f₀)
    (Q : (N : ℕ) → Measure (Config d N)) (hQ1 : ∀ N, IsProbabilityMeasure (Q N))
    (hQ : ContiguousTo Q (prodLaw f₀)),
    ∃ f : ℝ → Phase d → ℝ, ∃ Φ : ℝ → Phase d → Phase d,
      IsWeightedCharSol K w f₀ T f Φ ∧
      (∀ f' Φ', IsWeightedCharSol K w f₀ T f' Φ' →
        ∀ t ∈ Set.Icc (0 : ℝ) T, f' t = f t ∧ Φ' t = Φ t) ∧
      ∀ κ : ℕ → ℝ, ((κ = fun N : ℕ => ((N : ℝ) - 1)⁻¹) ∨ (κ = fun N : ℕ => (N : ℝ)⁻¹)) →
        Tendsto (fun N => Q N {Z | ¬ SurvivesOn (pairField (κ N) K) T Z}) atTop (𝓝 0) ∧
        (∀ ε : ℝ≥0∞, 0 < ε → Tendsto (fun N => Q N {Z | ε ≤ (N : ℝ≥0∞)⁻¹ * ∑ i : Fin N,
            ⨆ t : Icc (0 : ℝ) T, edist (particlePath (pairField (κ N) K) T Z t i)
              (Φ t (Z i))}) atTop (𝓝 0)) ∧
        ((∀ N : ℕ, ∀ t : Icc (0 : ℝ) T,
            AEMeasurable (fun Z => particlePath (pairField (κ N) K) T Z t) (Q N)) ∧
          ∀ tN : ℕ → Icc (0 : ℝ) T,
          ContiguousTo (fun N => lawAt (pairField (κ N) K) T (Q N) (tN N))
            (fun N => prodLaw (f (tN N)) N)) ∧
        ((∀ N, IsSymmetric (Q N)) → ∀ k : ℕ → ℕ, (∀ N, 1 ≤ k N) →
          Tendsto (fun N => (k N : ℝ) / N) atTop (𝓝 0) →
          ∀ ε : ℝ≥0∞, 0 < ε → ∀ᶠ N in atTop, ∀ hk : k N ≤ N, ∀ t : Icc (0 : ℝ) T,
            etvDist (margLE (k N) hk (lawAt (pairField (κ N) K) T (Q N) t))
              (prodLaw (f t) (k N)) ≤ ε)

/-- All three derivative bounds, including the sign of the coefficient and j=0. -/
theorem scaled_force {d : ℕ} {s : ℝ} (hs0 : 0 ≤ s) (c : ℝ) :
    ContDiffOn ℝ 2 (fun x : Pos d => c • rieszForce s x) {0}ᶜ ∧
    ∃ C : ℝ, KernelBounds s C (fun x : Pos d => c • rieszForce s x) := by
  refine ⟨(show ContDiffOn ℝ 2 (fun _ : Pos d => c) {0}ᶜ from contDiffOn_const).smul (contDiffOn_rieszForce (d := d) (n := 2) s), ?_⟩
  obtain ⟨C, _, hC⟩ := kernelBounds_rieszForce (d := d) hs0
  refine ⟨‖c‖ * C, fun j hj => ?_⟩
  have heq (x : Pos d) (hx : 0 < ‖x‖) :
      ‖iteratedFDeriv ℝ j (fun y : Pos d => c • rieszForce s y) x‖ =
        ‖c‖ * ‖iteratedFDeriv ℝ j (rieszForce s) x‖ := by
    rw [iteratedFDeriv_const_smul_apply'
      (contDiffAt_rieszForce_top s (norm_pos_iff.mp hx)), norm_smul]
  constructor
  · intro x hx hx'
    rw [heq x hx, mul_assoc]
    exact mul_le_mul_of_nonneg_left ((hC j hj).1 x hx hx') (norm_nonneg _)
  · intro x hx
    rw [heq x (lt_of_lt_of_le zero_lt_one hx)]
    exact mul_le_mul_of_nonneg_left ((hC j hj).2 x hx) (norm_nonneg _)

/-- The analytical part of cor:global. No finite upper endpoint is allowed. -/
abbrev GlobalLifespan : Prop :=
  ∀ {d : ℕ} (s : ℝ) (hs0 : 0 ≤ s) (c : ℝ) (hc : c ≠ 0)
    (hs : EqRange d s)
    (hcase : (d = 3 ∨ d = 4) ∨ (2 ≤ d ∧ s = 0) ∨
      (5 ≤ d ∧ 0 < s ∧ s ≤ 3 * ((d : ℝ) - 1) / ((d : ℝ) + 2) ∧ (c < 0 → s < 2)))
    (w f₀ : Phase d → ℝ) (hw : IsAdmissibleWeight w) (hlen : IsLengthAdmissible w f₀),
    vlasovTStar (fun x => c • rieszForce s x) w f₀ = ⊤

theorem global_of_lifespan (hm : Main233) (hl : GlobalLifespan)
    {d : ℕ} (s : ℝ) (hs0 : 0 ≤ s) (c : ℝ) (hc : c ≠ 0)
    (hs : EqRange d s)
    (hcase : (d = 3 ∨ d = 4) ∨ (2 ≤ d ∧ s = 0) ∨
      (5 ≤ d ∧ 0 < s ∧ s ≤ 3 * ((d : ℝ) - 1) / ((d : ℝ) + 2) ∧ (c < 0 → s < 2)))
    (w f₀ : Phase d → ℝ) (hw : IsAdmissibleWeight w) (hlen : IsLengthAdmissible w f₀) :
    let K : Pos d → Pos d := fun x => c • rieszForce s x
    vlasovTStar K w f₀ = ⊤ ∧
    ∀ (T : ℝ), 0 < T →
      ∀ (Q : (N : ℕ) → Measure (Config d N)), (∀ N, IsProbabilityMeasure (Q N)) →
      ContiguousTo Q (prodLaw f₀) →
    ∃ f : ℝ → Phase d → ℝ, ∃ Φ : ℝ → Phase d → Phase d,
      IsWeightedCharSol K w f₀ T f Φ ∧
      (∀ f' Φ', IsWeightedCharSol K w f₀ T f' Φ' →
        ∀ t ∈ Set.Icc (0 : ℝ) T, f' t = f t ∧ Φ' t = Φ t) ∧
      ∀ κ : ℕ → ℝ, ((κ = fun N : ℕ => ((N : ℝ) - 1)⁻¹) ∨ (κ = fun N : ℕ => (N : ℝ)⁻¹)) →
        Tendsto (fun N => Q N {Z | ¬ SurvivesOn (pairField (κ N) K) T Z}) atTop (𝓝 0) ∧
        (∀ ε : ℝ≥0∞, 0 < ε → Tendsto (fun N => Q N {Z | ε ≤ (N : ℝ≥0∞)⁻¹ * ∑ i : Fin N,
            ⨆ t : Icc (0 : ℝ) T, edist (particlePath (pairField (κ N) K) T Z t i)
              (Φ t (Z i))}) atTop (𝓝 0)) ∧
        ((∀ N : ℕ, ∀ t : Icc (0 : ℝ) T,
            AEMeasurable (fun Z => particlePath (pairField (κ N) K) T Z t) (Q N)) ∧
          ∀ tN : ℕ → Icc (0 : ℝ) T,
          ContiguousTo (fun N => lawAt (pairField (κ N) K) T (Q N) (tN N))
            (fun N => prodLaw (f (tN N)) N)) ∧
        ((∀ N, IsSymmetric (Q N)) → ∀ k : ℕ → ℕ, (∀ N, 1 ≤ k N) →
          Tendsto (fun N => (k N : ℝ) / N) atTop (𝓝 0) →
          ∀ ε : ℝ≥0∞, 0 < ε → ∀ᶠ N in atTop, ∀ hk : k N ≤ N, ∀ t : Icc (0 : ℝ) T,
            etvDist (margLE (k N) hk (lawAt (pairField (κ N) K) T (Q N) t))
              (prodLaw (f t) (k N)) ≤ ε) := by
  have htop := hl s hs0 c hc hs hcase w f₀ hw hlen
  have hd : 2 ≤ d := by
    rcases hcase with (h|h) | ⟨h,_⟩ | ⟨h,_⟩ <;> omega
  obtain ⟨hreg, C, hb⟩ := scaled_force (d := d) hs0 c
  refine ⟨htop, ?_⟩
  intro T hT Q hQ hct
  exact hm hd _ s hs0 hreg C hb hs w f₀ hw hlen T hT
    (by rw [htop]; exact ENNReal.ofReal_lt_top) Q hQ hct

/-- Both thresholds in the spatial branch are met at p = 2. -/
theorem two_admissible {d : ℕ} (hd : 3 ≤ d) {s : ℝ} (hs : EqRange d s) :
    1 < (2 : ℝ) ∧ (2 : ℝ) ≤ 2 ∧ 2 * (d : ℝ) / (2 * d - s - 2) < 2 ∧
      ((d : ℝ) - 1) / (d - 1 - s) ≤ 2 := by
  have h3 : (3 : ℝ) ≤ d := by exact_mod_cast hd
  have he : 2 * s < (d : ℝ) - 1 := by
    rcases hs with ⟨h,_⟩ | ⟨rfl,h⟩ | ⟨rfl,h⟩ | ⟨_,h⟩
    · omega
    · norm_num at h ⊢; linarith
    · norm_num at h ⊢; linarith
    · linarith
  refine ⟨by norm_num, le_rfl, ?_, ?_⟩
  · rw [div_lt_iff₀ (by linarith : 0 < 2 * (d : ℝ) - s - 2)]
    linarith
  · rw [div_le_iff₀ (by linarith : 0 < (d : ℝ) - 1 - s)]
    linarith

abbrev Weak : Prop :=
  ∀ {d : ℕ} (hd : 2 ≤ d) (s : ℝ) (hs0 : 0 ≤ s) (hs : EqRange d s)
    (K : Pos d → Pos d) (hKreg : ContDiffOn ℝ 2 K {0}ᶜ) (CK : ℝ) (hK : KernelBounds s CK K)
    (w f₀ : Phase d → ℝ) (hw : IsAdmissibleWeight w) (hlen : IsLengthAdmissible w f₀)
    (T : ℝ≥0) (g : ℝ → ProbabilityMeasure (Phase d)) (G : ℝ → Pos d → Pos d)
    (hg : IsDistribSolution f₀ T g G) (hG : IsForceOf K T g G)
    (hρ : (3 ≤ d ∧ ∃ p : ℝ, (1 < p ∧ p ≤ 2 ∧ 2 * (d : ℝ) / (2 * d - s - 2) < p ∧
        ((d : ℝ) - 1) / (d - 1 - s) ≤ p) ∧ SpatialL2Lp T g p) ∨
      (d = 2 ∧ ForceL1W1Inf T G)),
    ∃ _hT : (T : ℝ≥0∞) < vlasovTStar K w f₀,
      ∃ (f : ℝ → Phase d → ℝ) (Φ : ℝ → Phase d → Phase d), IsWeightedCharSol K w f₀ T f Φ ∧
        (∀ (f' : ℝ → Phase d → ℝ) (Φ' : ℝ → Phase d → Phase d),
          IsWeightedCharSol K w f₀ T f' Φ' → ∀ t ∈ Icc (0 : ℝ) T, f' t = f t ∧ Φ' t = Φ t) ∧
        ∀ t ∈ Icc (0 : ℝ) T,
          (g t : Measure (Phase d)) = volume.withDensity (fun z => ENNReal.ofReal (f t z))

theorem weak_L2_of_weak (hwk : Weak)
    {d : ℕ} (hd : 2 ≤ d) (s : ℝ) (hs0 : 0 ≤ s) (hs : EqRange d s)
    (K : Pos d → Pos d) (hKreg : ContDiffOn ℝ 2 K {0}ᶜ) (CK : ℝ) (hK : KernelBounds s CK K)
    (w f₀ : Phase d → ℝ) (hw : IsAdmissibleWeight w) (hlen : IsLengthAdmissible w f₀)
    (T : ℝ≥0) (g : ℝ → ProbabilityMeasure (Phase d)) (G : ℝ → Pos d → Pos d)
    (hg : IsDistribSolution f₀ T g G) (hG : IsForceOf K T g G)
    (hρ : (3 ≤ d ∧ SpatialL2Lp T g 2) ∨ (d = 2 ∧ ForceL1W1Inf T G)) :
    ∃ _hT : (T : ℝ≥0∞) < vlasovTStar K w f₀,
      ∃ (f : ℝ → Phase d → ℝ) (Φ : ℝ → Phase d → Phase d), IsWeightedCharSol K w f₀ T f Φ ∧
        (∀ (f' : ℝ → Phase d → ℝ) (Φ' : ℝ → Phase d → Phase d),
          IsWeightedCharSol K w f₀ T f' Φ' → ∀ t ∈ Icc (0 : ℝ) T, f' t = f t ∧ Φ' t = Φ t) ∧
        ∀ t ∈ Icc (0 : ℝ) T,
          (g t : Measure (Phase d)) = volume.withDensity (fun z => ENNReal.ofReal (f t z)) := by
  apply hwk hd s hs0 hs K hKreg CK hK w f₀ hw hlen T g G hg hG
  rcases hρ with ⟨hd3,h2⟩ | h2
  · exact Or.inl ⟨hd3, 2, two_admissible hd3 hs, h2⟩
  · exact Or.inr h2

/-- Bootstrap without an extra common-interval premise. The only new analytic
input is a uniform extension past T and identification on existing intervals:
we isolate these as private proof obligations; the source-facing type has neither. -/
theorem weak_of_extension_and_identification
    {d : ℕ} (hd : 2 ≤ d) (s : ℝ) (hs0 : 0 ≤ s) (hs : EqRange d s)
    (K : Pos d → Pos d) (hKreg : ContDiffOn ℝ 2 K {0}ᶜ) (CK : ℝ) (hK : KernelBounds s CK K)
    (w f₀ : Phase d → ℝ) (hw : IsAdmissibleWeight w)
    (T : ℝ≥0) (g : ℝ → ProbabilityMeasure (Phase d))
    (hext : ∃ b : ℝ≥0, T < b ∧ ∃ f Φ, IsWeightedCharSol K w f₀ b f Φ)
    (hid : ∀ f Φ, IsWeightedCharSol K w f₀ T f Φ →
        ∀ t ∈ Icc (0 : ℝ) T, (g t : Measure (Phase d)) =
          volume.withDensity (fun z => ENNReal.ofReal (f t z))) :
    ∃ _hT : (T : ℝ≥0∞) < vlasovTStar K w f₀,
      ∃ (f : ℝ → Phase d → ℝ) (Φ : ℝ → Phase d → Phase d), IsWeightedCharSol K w f₀ T f Φ ∧
        (∀ (f' : ℝ → Phase d → ℝ) (Φ' : ℝ → Phase d → Phase d),
          IsWeightedCharSol K w f₀ T f' Φ' → ∀ t ∈ Icc (0 : ℝ) T, f' t = f t ∧ Φ' t = Φ t) ∧
        ∀ t ∈ Icc (0 : ℝ) T,
          (g t : Measure (Phase d)) = volume.withDensity (fun z => ENNReal.ofReal (f t z)) := by
  obtain ⟨b, hb, f, Φ, hf⟩ := hext
  have hlt : (T : ℝ≥0∞) < vlasovTStar K w f₀ :=
    (show (T : ℝ≥0∞) < (b : ℝ≥0∞) by exact_mod_cast hb).trans_le
      (le_iSup_of_le b (le_iSup_of_le ⟨f, Φ, hf⟩ le_rfl))
  obtain ⟨u, Ψ, hu, huq⟩ :=
    KineticRiesz.Impl.LaneE.Criterion.criterion_R0 hd K s hs0 hKreg CK hK hs w f₀ hw T
      (by rw [ENNReal.ofReal_coe_nnreal]; exact hlt)
  exact ⟨hlt, u, Ψ, hu, huq, hid u Ψ hu⟩

theorem weak_conclusions_of_weak (hm : Main233) (hwk : Weak)
    {d : ℕ} (hd : 2 ≤ d) (s : ℝ) (hs0 : 0 ≤ s) (hs : EqRange d s)
    (K : Pos d → Pos d) (hKreg : ContDiffOn ℝ 2 K {0}ᶜ) (CK : ℝ) (hK : KernelBounds s CK K)
    (w f₀ : Phase d → ℝ) (hw : IsAdmissibleWeight w) (hlen : IsLengthAdmissible w f₀)
    (T : ℝ≥0) (g : ℝ → ProbabilityMeasure (Phase d)) (G : ℝ → Pos d → Pos d)
    (hg : IsDistribSolution f₀ T g G) (hG : IsForceOf K T g G)
    (hρ : (3 ≤ d ∧ ∃ p : ℝ, (1 < p ∧ p ≤ 2 ∧ 2 * (d : ℝ) / (2 * d - s - 2) < p ∧
        ((d : ℝ) - 1) / (d - 1 - s) ≤ p) ∧ SpatialL2Lp T g p) ∨
      (d = 2 ∧ ForceL1W1Inf T G)) :
    0 < (T : ℝ) →
    ∀ (Q : (N : ℕ) → Measure (Config d N)), (∀ N, IsProbabilityMeasure (Q N)) →
      ContiguousTo Q (prodLaw f₀) →
    ∃ f : ℝ → Phase d → ℝ, ∃ Φ : ℝ → Phase d → Phase d,
      IsWeightedCharSol K w f₀ T f Φ ∧
      (∀ f' Φ', IsWeightedCharSol K w f₀ T f' Φ' →
        ∀ t ∈ Set.Icc (0 : ℝ) T, f' t = f t ∧ Φ' t = Φ t) ∧
      (∀ t ∈ Icc (0 : ℝ) T, (g t : Measure (Phase d)) =
        volume.withDensity (fun z => ENNReal.ofReal (f t z))) ∧
      ∀ κ : ℕ → ℝ, ((κ = fun N : ℕ => ((N : ℝ) - 1)⁻¹) ∨ (κ = fun N : ℕ => (N : ℝ)⁻¹)) →
        Tendsto (fun N => Q N {Z | ¬ SurvivesOn (pairField (κ N) K) T Z}) atTop (𝓝 0) ∧
        (∀ ε : ℝ≥0∞, 0 < ε → Tendsto (fun N => Q N {Z | ε ≤ (N : ℝ≥0∞)⁻¹ * ∑ i : Fin N,
            ⨆ t : Icc (0 : ℝ) T, edist (particlePath (pairField (κ N) K) T Z t i)
              (Φ t (Z i))}) atTop (𝓝 0)) ∧
        ((∀ N : ℕ, ∀ t : Icc (0 : ℝ) T,
            AEMeasurable (fun Z => particlePath (pairField (κ N) K) T Z t) (Q N)) ∧
          ∀ tN : ℕ → Icc (0 : ℝ) T,
          ContiguousTo (fun N => lawAt (pairField (κ N) K) T (Q N) (tN N))
            (fun N => prodLaw (f (tN N)) N)) ∧
        ((∀ N, IsSymmetric (Q N)) → ∀ k : ℕ → ℕ, (∀ N, 1 ≤ k N) →
          Tendsto (fun N => (k N : ℝ) / N) atTop (𝓝 0) →
          ∀ ε : ℝ≥0∞, 0 < ε → ∀ᶠ N in atTop, ∀ hk : k N ≤ N, ∀ t : Icc (0 : ℝ) T,
            etvDist (margLE (k N) hk (lawAt (pairField (κ N) K) T (Q N) t))
              (prodLaw (f t) (k N)) ≤ ε) := by
  intro hpos Q hQ hct
  obtain ⟨hlt, f, Φ, _, hu, hid⟩ := hwk hd s hs0 hs K hKreg CK hK w f₀ hw hlen T g G hg hG hρ
  obtain ⟨u, Ψ, hsol, huniq, hcon⟩ := hm hd K s hs0 hKreg CK hK hs w f₀ hw hlen T hpos
    (by rw [ENNReal.ofReal_coe_nnreal]; exact hlt) Q hQ hct
  refine ⟨u, Ψ, hsol, huniq, ?_, hcon⟩
  intro t ht
  rw [(hu u Ψ hsol t ht).1]
  exact hid t ht

end KineticRiesz.Impl.LaneA.Consequences
