module

public import Mathlib.Probability.Moments.Covariance
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.Analysis.Normed.Lp.PiLp
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.MeasureTheory.Function.LpSeminorm.Defs
public import Mathlib.Topology.EMetricSpace.Lipschitz
public import Mathlib.Topology.Order.ProjIcc
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.TotalVariation.Defs
public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import Mathlib.Topology.ContinuousMap.Bounded.Basic
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import KineticRiesz.Frozen.Shared.Config
public import KineticRiesz.Frozen.Shared.EnergyCond
public import KineticRiesz.Frozen.Shared.EqRange
public import KineticRiesz.Frozen.Shared.InitCond
public import KineticRiesz.Frozen.Shared.IsProbDensity
public import KineticRiesz.Frozen.Shared.IsRieszCharSol
public import KineticRiesz.Frozen.Shared.IsSmoothCharFlow
public import KineticRiesz.Frozen.Shared.IsSmoothRieszSol
public import KineticRiesz.Frozen.Shared.IsSymmetric
public import KineticRiesz.Frozen.LaneG.Extra
public import KineticRiesz.Frozen.LaneG.IsCcProbDensity
public import KineticRiesz.Frozen.LaneG.CovFirstTwoAtOne
public import KineticRiesz.Frozen.LaneG.DensLaw
public import KineticRiesz.Frozen.LaneG.ExpectFirstAtOne
public import KineticRiesz.Frozen.LaneG.FirstK
public import KineticRiesz.Frozen.LaneG.MixLaw
public import KineticRiesz.Frozen.LaneG.OrbitExp
public import KineticRiesz.Frozen.LaneG.TimeOne
public import KineticRiesz.Frozen.Shared.Phase
public import KineticRiesz.Frozen.Shared.Pos
public import KineticRiesz.Frozen.Shared.SurvivesUniquelyOn
public import KineticRiesz.Frozen.Shared.odeField
public import KineticRiesz.Frozen.Shared.particlePath
public import KineticRiesz.Frozen.Shared.particlePathC
public import KineticRiesz.Frozen.Shared.prodLaw
public import KineticRiesz.Frozen.Shared.rieszTMax
public import KineticRiesz.Frozen.Shared.spatialDensity
public import KineticRiesz.Frozen.LaneA.LemLocal
public import KineticRiesz.Frozen.LaneH.EqLifeRange
public import KineticRiesz.Impl.LaneE.X5b
public import KineticRiesz.Impl.LaneH.G4b.ExitBasic
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Linarith

set_option autoImplicit false
@[expose] public section
noncomputable section
namespace KineticRiesz.Impl.LaneG.Contrast
open KineticRiesz.LaneG KineticRiesz.Impl.LaneE.X5b MeasureTheory Filter Topology Set
open scoped ENNReal NNReal BoundedContinuousFunction

/-- Rotation alternative of cor:cov, without any change to the witnesses or horizon. -/
def RotationCase (d : ℕ) (s : ℝ) : Prop :=
    ∃ q : ℕ, 1 ≤ q ∧ q ≤ d / 2 ∧ 2 ≤ d - q ∧ orbitExp d s q < 1 / 4 ∧
      (4 ≤ d - q → Extra d s q)

def Horizon (d : ℕ) (s : ℝ) : Prop :=
      ∃ (f₀ : Phase d → ℝ) (φ : Pos d → ℝ) (Qp Qm : (N : ℕ) → Config d N → ℝ),
      (IsProbDensity f₀ ∧ ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f₀ ∧ HasCompactSupport f₀) ∧
      (ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ ∧ HasCompactSupport φ ∧ ∀ x, 0 ≤ φ x ∧ φ x ≤ 1) ∧
      (∀ N, IsCcProbDensity (Qp N) ∧ IsSymmetric (densLaw (Qp N))) ∧
      (∀ N, IsCcProbDensity (Qm N) ∧ IsSymmetric (densLaw (Qm N))) ∧
      InitCond f₀ (fun N => densLaw (Qp N)) ∧ EnergyCond s f₀ (fun N => densLaw (Qp N)) ∧
      InitCond f₀ (fun N => densLaw (Qm N)) ∧ EnergyCond s f₀ (fun N => densLaw (Qm N)) ∧
      (∀ T : ℝ, 0 < T → ∀ N, ∀ᵐ Z ∂(densLaw (Qp N)), SurvivesUniquelyOn (odeField s 1) T Z) ∧
      (∀ N, ∀ᵐ Z ∂(densLaw (Qm N)), SurvivesUniquelyOn (odeField s 1) 1 Z) ∧
      (∀ N, AEMeasurable (fun Z : Config d N => particlePath (odeField s 1) 1 Z timeOne) (densLaw (Qp N))) ∧
      (∀ N, AEMeasurable (fun Z : Config d N => particlePath (odeField s 1) 1 Z timeOne) (densLaw (Qm N))) ∧
      (∀ N, AEMeasurable (fun Z : Config d N => particlePath (odeField s 1) 1 Z timeOne) (mixLaw (densLaw (Qp N)) (densLaw (Qm N)))) ∧
      (∃ f : ℝ → Phase d → ℝ, IsSmoothRieszSol s 1 f₀ 0 1 f ∧
        (∀ f', IsSmoothRieszSol s 1 f₀ 0 1 f' → ∀ t ∈ Icc (0 : ℝ) 1, f' t = f t) ∧
        (∫ x, φ x * spatialDensity (f 1) x = 1) ∧
        ∃ Φ : ℝ → Phase d → Phase d, IsSmoothCharFlow s 1 f 0 1 Φ ∧
          (∀ Φ', IsSmoothCharFlow s 1 f 0 1 Φ' → ∀ t ∈ Icc (0 : ℝ) 1, Φ' t = Φ t) ∧
          ∀ k : ℕ, 1 ≤ k → ∃ Ψ : Config d k → C(Icc (0 : ℝ) 1, Config d k), Continuous Ψ ∧
            (∀ z (t : Icc (0 : ℝ) 1) i, Ψ z t i = Φ t (z i)) ∧
            (∀ n : ℕ, AEMeasurable (fun Z => (firstK k n).comp (particlePathC (odeField s 1) 1 Z))
                (densLaw (Qp (k + n)))) ∧
            ∀ F : C(Icc (0 : ℝ) 1, Config d k) →ᵇ ℝ,
              Tendsto (fun n : ℕ => ∫ Z, F ((firstK k n).comp (particlePathC (odeField s 1) 1 Z))
                  ∂(densLaw (Qp (k + n))))
                atTop (𝓝 (∫ z, F (Ψ z) ∂(prodLaw f₀ k)))) ∧
      (∀ T : ℝ, 0 < T → ENNReal.ofReal T < rieszTMax s f₀ →
        ∃ Φ : ℝ → Phase d → Phase d, IsRieszCharSol s f₀ T Φ ∧
          (∀ Φ', IsRieszCharSol s f₀ T Φ' → ∀ t ∈ Icc (0 : ℝ) T, Φ' t = Φ t) ∧
          ∀ k : ℕ, 1 ≤ k → ∃ Ψ : Config d k → C(Icc (0 : ℝ) T, Config d k), Continuous Ψ ∧
            (∀ z (t : Icc (0 : ℝ) T) i, Ψ z t i = Φ t (z i)) ∧
              (∀ n : ℕ, AEMeasurable (fun Z => (firstK k n).comp (particlePathC (odeField s 1) T Z))
                  (densLaw (Qp (k + n)))) ∧
            ∀ F : C(Icc (0 : ℝ) T, Config d k) →ᵇ ℝ,
              Tendsto (fun n : ℕ => ∫ Z, F ((firstK k n).comp (particlePathC (odeField s 1) T Z))
                  ∂(densLaw (Qp (k + n))))
                atTop (𝓝 (∫ z, F (Ψ z) ∂(prodLaw f₀ k)))) ∧
      Tendsto (fun n : ℕ => expectFirstAtOne s φ (densLaw (Qp (n + 1)))) atTop (𝓝 1) ∧
      (∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
        expectFirstAtOne s φ (densLaw (Qm (2 * n + 1 + 1))) ≤ 1 / 2 + ε) ∧
      InitCond f₀ (fun N => mixLaw (densLaw (Qp N)) (densLaw (Qm N))) ∧
      EnergyCond s f₀ (fun N => mixLaw (densLaw (Qp N)) (densLaw (Qm N))) ∧
      (∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
        1 / 16 - ε ≤ covFirstTwoAtOne s φ
          (mixLaw (densLaw (Qp (2 * n + 2))) (densLaw (Qm (2 * n + 2)))))

/-- This is the exact smooth lifespan producer, not the weighted T-star contract. -/
abbrev Life : Prop :=
  ∀ (d : ℕ) (s : ℝ), 3 ≤ d → 0 < s → KineticRiesz.LaneH.EqLifeRange d s →
    ∀ (f₀ : Phase d → ℝ), IsProbDensity f₀ →
      ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f₀ → HasCompactSupport f₀ →
      smoothLifespanFwd s 1 f₀ = ⊤

theorem rotation (d : ℕ) (hd : d = 3 ∨ d = 4) : RotationCase d ((d : ℝ) - 2) := by
  rcases hd with rfl | rfl
  · refine ⟨1, by decide, by decide, by decide, ?_, fun h => by omega⟩
    norm_num [orbitExp, max_def]
  · refine ⟨2, by decide, by decide, by decide, ?_, fun h => by omega⟩
    norm_num [orbitExp, max_def]

/-- Upgrade the one common law pair, not a separate datum or sequence for each T.
Only the K2 consequence and X7g.0 are parameters of this *internal* assembly. -/
theorem assemble (d : ℕ) (hd : d = 3 ∨ d = 4)
    (hlife : Life) (hcov : Horizon d ((d : ℝ) - 2)) :
    let s : ℝ := (d : ℝ) - 2
    ∃ (f₀ : Phase d → ℝ) (φ : Pos d → ℝ) (Qp Qm : (N : ℕ) → Config d N → ℝ),
      (IsProbDensity f₀ ∧ ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f₀ ∧ HasCompactSupport f₀) ∧
      (ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ ∧ HasCompactSupport φ ∧ ∀ x, 0 ≤ φ x ∧ φ x ≤ 1) ∧
      (∀ N, IsCcProbDensity (Qp N) ∧ IsSymmetric (densLaw (Qp N))) ∧
      (∀ N, IsCcProbDensity (Qm N) ∧ IsSymmetric (densLaw (Qm N))) ∧
      InitCond f₀ (fun N => densLaw (Qp N)) ∧ EnergyCond s f₀ (fun N => densLaw (Qp N)) ∧
      InitCond f₀ (fun N => densLaw (Qm N)) ∧ EnergyCond s f₀ (fun N => densLaw (Qm N)) ∧
      (∀ T : ℝ, 0 < T → ∀ N, ∀ᵐ Z ∂(densLaw (Qp N)), SurvivesUniquelyOn (odeField s 1) T Z) ∧
      (∀ N, ∀ᵐ Z ∂(densLaw (Qm N)), SurvivesUniquelyOn (odeField s 1) 1 Z) ∧
      (∀ N, AEMeasurable (fun Z : Config d N => particlePath (odeField s 1) 1 Z timeOne) (densLaw (Qp N))) ∧
      (∀ N, AEMeasurable (fun Z : Config d N => particlePath (odeField s 1) 1 Z timeOne) (densLaw (Qm N))) ∧
      (∀ N, AEMeasurable (fun Z : Config d N => particlePath (odeField s 1) 1 Z timeOne) (mixLaw (densLaw (Qp N)) (densLaw (Qm N)))) ∧
      -- (1)
      (∀ T : ℝ, 0 < T →
        ∃ f : ℝ → Phase d → ℝ, IsSmoothRieszSol s 1 f₀ 0 T f ∧
          (∀ f', IsSmoothRieszSol s 1 f₀ 0 T f' → ∀ t ∈ Icc (0 : ℝ) T, f' t = f t) ∧
          ∃ Φ : ℝ → Phase d → Phase d, IsSmoothCharFlow s 1 f 0 T Φ ∧
            (∀ Φ', IsSmoothCharFlow s 1 f 0 T Φ' → ∀ t ∈ Icc (0 : ℝ) T, Φ' t = Φ t) ∧
            ∀ k : ℕ, 1 ≤ k → ∃ Ψ : Config d k → C(Icc (0 : ℝ) T, Config d k), Continuous Ψ ∧
              (∀ z (t : Icc (0 : ℝ) T) i, Ψ z t i = Φ t (z i)) ∧
              (∀ n : ℕ, AEMeasurable (fun Z => (firstK k n).comp (particlePathC (odeField s 1) T Z))
                  (densLaw (Qp (k + n)))) ∧
              ∀ F : C(Icc (0 : ℝ) T, Config d k) →ᵇ ℝ,
                Tendsto (fun n : ℕ => ∫ Z, F ((firstK k n).comp (particlePathC (odeField s 1) T Z))
                    ∂(densLaw (Qp (k + n))))
                  atTop (𝓝 (∫ z, F (Ψ z) ∂(prodLaw f₀ k)))) ∧
      -- (2)
      (∃ f : ℝ → Phase d → ℝ, IsSmoothRieszSol s 1 f₀ 0 1 f ∧
        (∀ f', IsSmoothRieszSol s 1 f₀ 0 1 f' → ∀ t ∈ Icc (0 : ℝ) 1, f' t = f t) ∧
        ∫ x, φ x * spatialDensity (f 1) x = 1) ∧
      Tendsto (fun n : ℕ => expectFirstAtOne s φ (densLaw (Qp (n + 1)))) atTop (𝓝 1) ∧
      (∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
        expectFirstAtOne s φ (densLaw (Qm (2 * n + 1 + 1))) ≤ 1 / 2 + ε) ∧
      -- (3)
      InitCond f₀ (fun N => mixLaw (densLaw (Qp N)) (densLaw (Qm N))) ∧
      EnergyCond s f₀ (fun N => mixLaw (densLaw (Qp N)) (densLaw (Qm N))) ∧
      (∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
        1 / 16 - ε ≤ covFirstTwoAtOne s φ
          (mixLaw (densLaw (Qp (2 * n + 2))) (densLaw (Qm (2 * n + 2))))) := by
  let s := (d : ℝ) - 2
  have h3 : 3 ≤ d := by omega
  have hdR : (3 : ℝ) ≤ d := by exact_mod_cast h3
  have h4 : (d : ℝ) ≤ 4 := by exact_mod_cast (show d ≤ 4 by omega)
  have hs : 0 < s := by dsimp [s]; linarith
  have hs1 : s + 1 < d := by dsimp [s]; linarith
  have hL : KineticRiesz.LaneH.EqLifeRange d s :=
    ⟨hs.le, le_min le_rfl (le_max_of_le_left (by dsimp [s]; linarith))⟩
  obtain ⟨f₀, φ, Qp, Qm, h₀, hφ, hp, hm, hip, hep, him, hem,
    hsp, hsm, hmp, hmm, hmix, hunit, hpaths, hplus, hminus, hinit, henergy, hbound⟩ := hcov
  obtain ⟨f₁, hf₁, hu₁, hmass, _⟩ := hunit
  refine ⟨f₀, φ, Qp, Qm, h₀, hφ, hp, hm, hip, hep, him, hem,
    hsp, hsm, hmp, hmm, hmix, ?_, ⟨f₁, hf₁, hu₁, hmass⟩,
    hplus, hminus, hinit, henergy, hbound⟩
  intro T hT
  have htop := hlife d s h3 hs hL f₀ h₀.1 h₀.2.1 h₀.2.2
  have hlt : ENNReal.ofReal T < smoothLifespanFwd s 1 f₀ := by
    rw [htop]; exact ENNReal.ofReal_lt_top
  obtain ⟨b, hb⟩ := lt_iSup_iff.mp hlt
  obtain ⟨⟨f, hf⟩, hTb⟩ := lt_iSup_iff.mp hb
  have hTb' : T < (b : ℝ) := by
    rw [← ENNReal.ofReal_coe_nnreal] at hTb
    exact lt_of_not_ge (fun h => (not_le.mpr hTb) (ENNReal.ofReal_le_ofReal h))
  have hr := lemRange_of hs.le hs1
  obtain ⟨Φ, hΦ⟩ := exists_charFlow hr (hT.trans hTb') hf
  have hR := isRieszCharSol_of_smooth hs.le hs1 h₀.1.1 h₀.2.2 (hT.trans hTb') hf hΦ
  have hmax : ENNReal.ofReal T < rieszTMax s f₀ :=
    hTb.trans_le (le_iSup_of_le b (le_iSup_of_le ⟨Φ,hR⟩ le_rfl))
  obtain ⟨Y, _, hYu, hpathsY⟩ := hpaths T hT hmax
  have hfT := KineticRiesz.Impl.LaneH.G4b.IsSmoothRieszSol.restrict hf le_rfl hTb'.le
  have hΦT := KineticRiesz.Impl.LaneH.G4b.IsSmoothCharFlow.restrict hΦ le_rfl hTb'.le
  have hsame := hYu Φ (isRieszCharSol_of_smooth hs.le hs1 h₀.1.1 h₀.2.2 hT hfT hΦT)
  have huniq := ((KineticRiesz.lem_local s hr f₀ h₀.1 (.inl h₀.2)).1 1).2
  refine ⟨f, hfT, fun g hg => huniq 0 T le_rfl hT.le g f hg hfT, Φ, hΦT, ?_, ?_⟩
  · intro Ψ hΨ t ht
    have hu := hYu Ψ (isRieszCharSol_of_smooth hs.le hs1 h₀.1.1 h₀.2.2 hT hfT hΨ)
    exact (hu t ht).trans (hsame t ht).symm
  · intro k hk
    obtain ⟨Ψ, hcont, hval, hmeas, hconv⟩ := hpathsY k hk
    refine ⟨Ψ, hcont, ?_, hmeas, hconv⟩
    intro z t i
    exact (hval z t i).trans (congrFun (hsame t t.2).symm (z i))

end KineticRiesz.Impl.LaneG.Contrast
