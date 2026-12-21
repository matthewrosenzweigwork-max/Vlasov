module

public import KineticRiesz.Frozen.LaneG.DensLaw
public import KineticRiesz.Frozen.LaneG.ExpectFirstAtOne
public import KineticRiesz.Frozen.LaneG.IsCcProbDensity
public import KineticRiesz.Frozen.LaneG.TimeOne
public import KineticRiesz.Frozen.LaneH.EqGibbs
public import KineticRiesz.Frozen.LaneH.EqLifeRange
public import KineticRiesz.Frozen.LaneH.GibbsRef
public import KineticRiesz.Frozen.LaneH.InitEntropyCond
public import KineticRiesz.Frozen.LaneH.IsSmoothSymCompactLaw
public import KineticRiesz.Frozen.LaneH.IsUniqueSmoothSol
public import KineticRiesz.Frozen.LaneH.LawSeq
public import KineticRiesz.Frozen.LaneH.PhaseAtOne
public import KineticRiesz.Frozen.Shared.Config
public import KineticRiesz.Frozen.Shared.EnergyCond
public import KineticRiesz.Frozen.Shared.EqRange
public import KineticRiesz.Frozen.Shared.InitCond
public import KineticRiesz.Frozen.Shared.IsProbDensity
public import KineticRiesz.Frozen.Shared.Phase
public import KineticRiesz.Frozen.Shared.Pos
public import KineticRiesz.Frozen.Shared.prodDensity
public import KineticRiesz.Frozen.Shared.prodLaw
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.PiLp
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Function.LpSeminorm.Defs
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.GiryMonad
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.MeasureTheory.Measure.TotalVariation.Defs
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.Probability.ConditionalProbability
public import Mathlib.Topology.ContinuousMap.Bounded.Basic
public import Mathlib.Topology.EMetricSpace.Lipschitz
public import Mathlib.Topology.Order.ProjIcc

set_option autoImplicit false
@[expose] public section
namespace KineticRiesz.Impl.LaneH.GibbsUltra
open MeasureTheory Filter Topology InformationTheory KineticRiesz KineticRiesz.LaneH
open KineticRiesz.LaneG (densLaw IsCcProbDensity timeOne expectFirstAtOne)
open scoped ENNReal NNReal ContDiff

def th_slow_stmt (d : ℕ) (_hd : 2 ≤ d) (s : ℝ) (_hs : 0 < s) (_hsd : s < d) : Prop :=
    ∃ f0 : Phase d → ℝ, ∃ f : ℝ → Phase d → ℝ, ∃ φ : Phase d → ℝ,
      ContDiff ℝ ∞ f0 ∧ IsProbDensity f0 ∧ IsUniqueSmoothSol s f0 0 1 f ∧
      ContDiff ℝ ∞ φ ∧ (∀ z, 0 ≤ φ z ∧ φ z ≤ 1) ∧
      ∀ b : ℕ → ℝ, Tendsto b atTop atTop →
        ∃ Q : (N : ℕ) → Config d N → ℝ,
          (∀ N, IsSmoothSymCompactLaw (Q N)) ∧
          InitEntropyCond f0 (lawSeq Q) ∧
          EnergyCond s f0 (lawSeq Q) ∧
          (∀ᶠ N : ℕ in atTop, klDiv (lawSeq Q N) (prodLaw f0 N) ≤ ENNReal.ofReal ((N : ℝ) * b N)) ∧
          (∀ N, AEMeasurable (phaseAtOne (d := d) (N := N) s) (lawSeq Q N)) ∧
          ∃ δ : ℝ, 0 < δ ∧ ∃ᶠ N : ℕ in atTop, ∃ h : 0 < N,
            δ ≤ |(∫ Z, φ (phaseAtOne s Z ⟨0, h⟩) ∂(lawSeq Q N)) - ∫ z, φ z * f 1 z|

def th_slow_part1_stmt (d : ℕ) (_hd : 2 ≤ d) (s : ℝ) (_hs : 0 < s) (_hsd : s < d)
    (_hcase : EqRange d s ∨ (3 ≤ d ∧ EqLifeRange d s)) : Prop :=
    ∃ f0 : Phase d → ℝ, ∃ f : ℝ → Phase d → ℝ, ∃ φ : Phase d → ℝ,
      ContDiff ℝ ∞ f0 ∧ HasCompactSupport f0 ∧ IsProbDensity f0 ∧ IsUniqueSmoothSol s f0 0 1 f ∧
      ContDiff ℝ ∞ φ ∧ (∀ z, 0 ≤ φ z ∧ φ z ≤ 1) ∧
      (∃ ψ : Pos d → ℝ, ContDiff ℝ ∞ ψ ∧ HasCompactSupport ψ ∧ φ = fun z => ψ z.1) ∧
      ∀ b : ℕ → ℝ, Tendsto b atTop atTop →
        ∃ Q : (N : ℕ) → Config d N → ℝ,
          (∀ N, IsSmoothSymCompactLaw (Q N)) ∧
          InitCond f0 (lawSeq Q) ∧
          EnergyCond s f0 (lawSeq Q) ∧
          (∀ᶠ N : ℕ in atTop, klDiv (lawSeq Q N) (prodLaw f0 N) ≤ ENNReal.ofReal ((N : ℝ) * b N)) ∧
          (∀ N, AEMeasurable (phaseAtOne (d := d) (N := N) s) (lawSeq Q N)) ∧
          ∃ δ : ℝ, 0 < δ ∧ ∃ᶠ N : ℕ in atTop, ∃ h : 0 < N,
            δ ≤ |(∫ Z, φ (phaseAtOne s Z ⟨0, h⟩) ∂(lawSeq Q N)) - ∫ z, φ z * f 1 z|

def th_slow_part2_stmt (d : ℕ) (_hd : 2 ≤ d) (s : ℝ) (_hs : 0 < s) (_hsd : s < d)
    (_hcase : ¬ (EqRange d s ∨ (3 ≤ d ∧ EqLifeRange d s))) : Prop :=
    (∃ f0 : Phase d → ℝ, ∃ f : ℝ → Phase d → ℝ, ∃ φ : Phase d → ℝ,
       ContDiff ℝ ∞ f0 ∧ HasCompactSupport f0 ∧ IsProbDensity f0 ∧ IsUniqueSmoothSol s f0 0 1 f ∧
       ContDiff ℝ ∞ φ ∧ (∀ z, 0 ≤ φ z ∧ φ z ≤ 1) ∧
       ∀ b : ℕ → ℝ, Tendsto b atTop atTop →
         ∃ Q : (N : ℕ) → Config d N → ℝ,
           (∀ N, Q N = prodDensity f0) ∧
           (∀ N, IsSmoothSymCompactLaw (Q N)) ∧
           InitEntropyCond f0 (lawSeq Q) ∧
           EnergyCond s f0 (lawSeq Q) ∧
           (∀ᶠ N : ℕ in atTop, klDiv (lawSeq Q N) (prodLaw f0 N) ≤ ENNReal.ofReal ((N : ℝ) * b N)) ∧
           (∀ N, AEMeasurable (phaseAtOne (d := d) (N := N) s) (lawSeq Q N)) ∧
           ∃ δ : ℝ, 0 < δ ∧ ∃ᶠ N : ℕ in atTop, ∃ h : 0 < N,
             δ ≤ |(∫ Z, φ (phaseAtOne s Z ⟨0, h⟩) ∂(lawSeq Q N)) - ∫ z, φ z * f 1 z|) ∨
    (∃ f0 : Phase d → ℝ, ∃ f : ℝ → Phase d → ℝ, ∃ φ : Phase d → ℝ,
       ContDiff ℝ ∞ f0 ∧ (∃ F : SchwartzMap (Phase d) ℝ, ⇑F = f0) ∧ (∀ z, 0 < f0 z) ∧
       IsProbDensity f0 ∧ IsUniqueSmoothSol s f0 0 1 f ∧
       ContDiff ℝ ∞ φ ∧ (∀ z, 0 ≤ φ z ∧ φ z ≤ 1) ∧
       (∃ ψ : Pos d → ℝ, ContDiff ℝ ∞ ψ ∧ HasCompactSupport ψ ∧ φ = fun z => ψ z.1) ∧
       ∀ b : ℕ → ℝ, Tendsto b atTop atTop →
         ∃ Q : (N : ℕ) → Config d N → ℝ,
           (∀ N, IsSmoothSymCompactLaw (Q N)) ∧
           InitEntropyCond f0 (lawSeq Q) ∧
           EnergyCond s f0 (lawSeq Q) ∧
           (∀ᶠ N : ℕ in atTop, klDiv (lawSeq Q N) (prodLaw f0 N) ≤ ENNReal.ofReal ((N : ℝ) * b N)) ∧
           (∀ N, AEMeasurable (phaseAtOne (d := d) (N := N) s) (lawSeq Q N)) ∧
           ∃ δ : ℝ, 0 < δ ∧ ∃ᶠ N : ℕ in atTop, ∃ h : 0 < N,
             δ ≤ |(∫ Z, φ (phaseAtOne s Z ⟨0, h⟩) ∂(lawSeq Q N)) - ∫ z, φ z * f 1 z|)

def pr_gibbs_slow_stmt (d : ℕ) (_hd : 2 ≤ d) (s : ℝ) (_hs : 0 < s) (_hsd : s < d) : Prop :=
    ∃ f0 : Phase d → ℝ, ∃ f : ℝ → Phase d → ℝ, ∃ φ : Phase d → ℝ,
      ContDiff ℝ ∞ f0 ∧ IsProbDensity f0 ∧ IsUniqueSmoothSol s f0 0 1 f ∧
      ContDiff ℝ ∞ φ ∧ (∀ z, 0 ≤ φ z ∧ φ z ≤ 1) ∧
      ∀ b : ℕ → ℝ, Tendsto b atTop atTop →
        ∃ Q : (N : ℕ) → Config d N → ℝ,
          (∀ N, IsSmoothSymCompactLaw (Q N)) ∧
          InitEntropyCond f0 (lawSeq Q) ∧
          EnergyCond s f0 (lawSeq Q) ∧
          (∀ᶠ N : ℕ in atTop, klDiv (lawSeq Q N) (prodLaw f0 N) ≤ ENNReal.ofReal ((N : ℝ) * b N)) ∧
          (∀ B : ℝ, EqGibbs s f0 (lawSeq Q) B) ∧
          (∀ N, AEMeasurable (phaseAtOne (d := d) (N := N) s) (lawSeq Q N)) ∧
          ∃ δ : ℝ, 0 < δ ∧ ∃ᶠ N : ℕ in atTop, ∃ h : 0 < N,
            δ ≤ |(∫ Z, φ (phaseAtOne s Z ⟨0, h⟩) ∂(lawSeq Q N)) - ∫ z, φ z * f 1 z|

def pr_gibbs_slow_part1_stmt (d : ℕ) (_hd : 2 ≤ d) (s : ℝ) (_hs : 0 < s) (_hsd : s < d)
    (_hcase : EqRange d s ∨ (3 ≤ d ∧ EqLifeRange d s)) : Prop :=
    ∃ f0 : Phase d → ℝ, ∃ f : ℝ → Phase d → ℝ, ∃ φ : Phase d → ℝ,
      ContDiff ℝ ∞ f0 ∧ HasCompactSupport f0 ∧ IsProbDensity f0 ∧ IsUniqueSmoothSol s f0 0 1 f ∧
      ContDiff ℝ ∞ φ ∧ (∀ z, 0 ≤ φ z ∧ φ z ≤ 1) ∧
      (∃ ψ : Pos d → ℝ, ContDiff ℝ ∞ ψ ∧ HasCompactSupport ψ ∧ φ = fun z => ψ z.1) ∧
      ∀ b : ℕ → ℝ, Tendsto b atTop atTop →
        ∃ Q : (N : ℕ) → Config d N → ℝ,
          (∀ N, IsSmoothSymCompactLaw (Q N)) ∧
          InitCond f0 (lawSeq Q) ∧
          EnergyCond s f0 (lawSeq Q) ∧
          (∀ᶠ N : ℕ in atTop, klDiv (lawSeq Q N) (prodLaw f0 N) ≤ ENNReal.ofReal ((N : ℝ) * b N)) ∧
          (∀ B : ℝ, EqGibbs s f0 (lawSeq Q) B) ∧
          (∀ N, AEMeasurable (phaseAtOne (d := d) (N := N) s) (lawSeq Q N)) ∧
          ∃ δ : ℝ, 0 < δ ∧ ∃ᶠ N : ℕ in atTop, ∃ h : 0 < N,
            δ ≤ |(∫ Z, φ (phaseAtOne s Z ⟨0, h⟩) ∂(lawSeq Q N)) - ∫ z, φ z * f 1 z|

def pr_gibbs_slow_part2_stmt (d : ℕ) (_hd : 2 ≤ d) (s : ℝ) (_hs : 0 < s) (_hsd : s < d)
    (_hcase : ¬ (EqRange d s ∨ (3 ≤ d ∧ EqLifeRange d s))) : Prop :=
    (∃ f0 : Phase d → ℝ, ∃ f : ℝ → Phase d → ℝ, ∃ φ : Phase d → ℝ,
       ContDiff ℝ ∞ f0 ∧ HasCompactSupport f0 ∧ IsProbDensity f0 ∧ IsUniqueSmoothSol s f0 0 1 f ∧
       ContDiff ℝ ∞ φ ∧ (∀ z, 0 ≤ φ z ∧ φ z ≤ 1) ∧
       ∀ b : ℕ → ℝ, Tendsto b atTop atTop →
         ∃ Q : (N : ℕ) → Config d N → ℝ,
           (∀ N, Q N = prodDensity f0) ∧
           (∀ N, IsSmoothSymCompactLaw (Q N)) ∧
           InitEntropyCond f0 (lawSeq Q) ∧
           EnergyCond s f0 (lawSeq Q) ∧
           (∀ᶠ N : ℕ in atTop, klDiv (lawSeq Q N) (prodLaw f0 N) ≤ ENNReal.ofReal ((N : ℝ) * b N)) ∧
           (∀ B : ℝ, EqGibbs s f0 (lawSeq Q) B) ∧
           (∀ N, AEMeasurable (phaseAtOne (d := d) (N := N) s) (lawSeq Q N)) ∧
           ∃ δ : ℝ, 0 < δ ∧ ∃ᶠ N : ℕ in atTop, ∃ h : 0 < N,
             δ ≤ |(∫ Z, φ (phaseAtOne s Z ⟨0, h⟩) ∂(lawSeq Q N)) - ∫ z, φ z * f 1 z|) ∨
    (∃ f0 : Phase d → ℝ, ∃ f : ℝ → Phase d → ℝ, ∃ φ : Phase d → ℝ,
       ContDiff ℝ ∞ f0 ∧ (∃ F : SchwartzMap (Phase d) ℝ, ⇑F = f0) ∧ (∀ z, 0 < f0 z) ∧
       IsProbDensity f0 ∧ IsUniqueSmoothSol s f0 0 1 f ∧
       ContDiff ℝ ∞ φ ∧ (∀ z, 0 ≤ φ z ∧ φ z ≤ 1) ∧
       (∃ ψ : Pos d → ℝ, ContDiff ℝ ∞ ψ ∧ HasCompactSupport ψ ∧ φ = fun z => ψ z.1) ∧
       ∀ b : ℕ → ℝ, Tendsto b atTop atTop →
         ∃ Q : (N : ℕ) → Config d N → ℝ,
           (∀ N, IsSmoothSymCompactLaw (Q N)) ∧
           InitEntropyCond f0 (lawSeq Q) ∧
           EnergyCond s f0 (lawSeq Q) ∧
           (∀ᶠ N : ℕ in atTop, klDiv (lawSeq Q N) (prodLaw f0 N) ≤ ENNReal.ofReal ((N : ℝ) * b N)) ∧
           (∀ B : ℝ, EqGibbs s f0 (lawSeq Q) B) ∧
           (∀ N, AEMeasurable (phaseAtOne (d := d) (N := N) s) (lawSeq Q N)) ∧
           ∃ δ : ℝ, 0 < δ ∧ ∃ᶠ N : ℕ in atTop, ∃ h : 0 < N,
             δ ≤ |(∫ Z, φ (phaseAtOne s Z ⟨0, h⟩) ∂(lawSeq Q N)) - ∫ z, φ z * f 1 z|)

def pr_gibbs_slow_budget_stmt (d : ℕ) (_hd : 2 ≤ d) (s : ℝ) (_hs : 0 < s) (_hsd : s < d) : Prop :=
    ∃ f0 : Phase d → ℝ, ∃ f : ℝ → Phase d → ℝ, ∃ φ : Phase d → ℝ,
      ContDiff ℝ ∞ f0 ∧ IsProbDensity f0 ∧ IsUniqueSmoothSol s f0 0 1 f ∧
      ContDiff ℝ ∞ φ ∧ (∀ z, 0 ≤ φ z ∧ φ z ≤ 1) ∧
      ∀ B : ℝ, ∀ b : ℕ → ℝ, Tendsto b atTop atTop →
        ∃ Q : (N : ℕ) → Config d N → ℝ,
          (∀ N, IsSmoothSymCompactLaw (Q N)) ∧
          InitEntropyCond f0 (lawSeq Q) ∧
          EnergyCond s f0 (lawSeq Q) ∧
          (∀ᶠ N : ℕ in atTop, klDiv (lawSeq Q N) (prodLaw f0 N) ≤ ENNReal.ofReal ((N : ℝ) * b N)) ∧
          (∀ᶠ N : ℕ in atTop, ∀ β ∈ Set.Icc (0 : ℝ) B,
            klDiv (lawSeq Q N) (gibbsRef s N f0 β) ≤ ENNReal.ofReal ((N : ℝ) * b N)) ∧
          (∀ N, AEMeasurable (phaseAtOne (d := d) (N := N) s) (lawSeq Q N)) ∧
          ∃ δ : ℝ, 0 < δ ∧ ∃ᶠ N : ℕ in atTop, ∃ h : 0 < N,
            δ ≤ |(∫ Z, φ (phaseAtOne s Z ⟨0, h⟩) ∂(lawSeq Q N)) - ∫ z, φ z * f 1 z|

def pr_gibbs_slow_budget_part1_stmt (d : ℕ) (_hd : 2 ≤ d) (s : ℝ) (_hs : 0 < s) (_hsd : s < d)
    (_hcase : EqRange d s ∨ (3 ≤ d ∧ EqLifeRange d s)) : Prop :=
    ∃ f0 : Phase d → ℝ, ∃ f : ℝ → Phase d → ℝ, ∃ φ : Phase d → ℝ,
      ContDiff ℝ ∞ f0 ∧ HasCompactSupport f0 ∧ IsProbDensity f0 ∧ IsUniqueSmoothSol s f0 0 1 f ∧
      ContDiff ℝ ∞ φ ∧ (∀ z, 0 ≤ φ z ∧ φ z ≤ 1) ∧
      (∃ ψ : Pos d → ℝ, ContDiff ℝ ∞ ψ ∧ HasCompactSupport ψ ∧ φ = fun z => ψ z.1) ∧
      ∀ B : ℝ, ∀ b : ℕ → ℝ, Tendsto b atTop atTop →
        ∃ Q : (N : ℕ) → Config d N → ℝ,
          (∀ N, IsSmoothSymCompactLaw (Q N)) ∧
          InitCond f0 (lawSeq Q) ∧
          EnergyCond s f0 (lawSeq Q) ∧
          (∀ᶠ N : ℕ in atTop, klDiv (lawSeq Q N) (prodLaw f0 N) ≤ ENNReal.ofReal ((N : ℝ) * b N)) ∧
          (∀ᶠ N : ℕ in atTop, ∀ β ∈ Set.Icc (0 : ℝ) B,
            klDiv (lawSeq Q N) (gibbsRef s N f0 β) ≤ ENNReal.ofReal ((N : ℝ) * b N)) ∧
          (∀ N, AEMeasurable (phaseAtOne (d := d) (N := N) s) (lawSeq Q N)) ∧
          ∃ δ : ℝ, 0 < δ ∧ ∃ᶠ N : ℕ in atTop, ∃ h : 0 < N,
            δ ≤ |(∫ Z, φ (phaseAtOne s Z ⟨0, h⟩) ∂(lawSeq Q N)) - ∫ z, φ z * f 1 z|

def pr_gibbs_slow_budget_part2_stmt (d : ℕ) (_hd : 2 ≤ d) (s : ℝ) (_hs : 0 < s) (_hsd : s < d)
    (_hcase : ¬ (EqRange d s ∨ (3 ≤ d ∧ EqLifeRange d s))) : Prop :=
    (∃ f0 : Phase d → ℝ, ∃ f : ℝ → Phase d → ℝ, ∃ φ : Phase d → ℝ,
       ContDiff ℝ ∞ f0 ∧ HasCompactSupport f0 ∧ IsProbDensity f0 ∧ IsUniqueSmoothSol s f0 0 1 f ∧
       ContDiff ℝ ∞ φ ∧ (∀ z, 0 ≤ φ z ∧ φ z ≤ 1) ∧
       ∀ B : ℝ, ∀ b : ℕ → ℝ, Tendsto b atTop atTop →
         ∃ Q : (N : ℕ) → Config d N → ℝ,
           (∀ N, Q N = prodDensity f0) ∧
           (∀ N, IsSmoothSymCompactLaw (Q N)) ∧
           InitEntropyCond f0 (lawSeq Q) ∧
           EnergyCond s f0 (lawSeq Q) ∧
           (∀ᶠ N : ℕ in atTop, klDiv (lawSeq Q N) (prodLaw f0 N) ≤ ENNReal.ofReal ((N : ℝ) * b N)) ∧
           (∀ᶠ N : ℕ in atTop, ∀ β ∈ Set.Icc (0 : ℝ) B,
             klDiv (lawSeq Q N) (gibbsRef s N f0 β) ≤ ENNReal.ofReal ((N : ℝ) * b N)) ∧
           (∀ N, AEMeasurable (phaseAtOne (d := d) (N := N) s) (lawSeq Q N)) ∧
           ∃ δ : ℝ, 0 < δ ∧ ∃ᶠ N : ℕ in atTop, ∃ h : 0 < N,
             δ ≤ |(∫ Z, φ (phaseAtOne s Z ⟨0, h⟩) ∂(lawSeq Q N)) - ∫ z, φ z * f 1 z|) ∨
    (∃ f0 : Phase d → ℝ, ∃ f : ℝ → Phase d → ℝ, ∃ φ : Phase d → ℝ,
       ContDiff ℝ ∞ f0 ∧ (∃ F : SchwartzMap (Phase d) ℝ, ⇑F = f0) ∧ (∀ z, 0 < f0 z) ∧
       IsProbDensity f0 ∧ IsUniqueSmoothSol s f0 0 1 f ∧
       ContDiff ℝ ∞ φ ∧ (∀ z, 0 ≤ φ z ∧ φ z ≤ 1) ∧
       (∃ ψ : Pos d → ℝ, ContDiff ℝ ∞ ψ ∧ HasCompactSupport ψ ∧ φ = fun z => ψ z.1) ∧
       ∀ B : ℝ, ∀ b : ℕ → ℝ, Tendsto b atTop atTop →
         ∃ Q : (N : ℕ) → Config d N → ℝ,
           (∀ N, IsSmoothSymCompactLaw (Q N)) ∧
           InitEntropyCond f0 (lawSeq Q) ∧
           EnergyCond s f0 (lawSeq Q) ∧
           (∀ᶠ N : ℕ in atTop, klDiv (lawSeq Q N) (prodLaw f0 N) ≤ ENNReal.ofReal ((N : ℝ) * b N)) ∧
           (∀ᶠ N : ℕ in atTop, ∀ β ∈ Set.Icc (0 : ℝ) B,
             klDiv (lawSeq Q N) (gibbsRef s N f0 β) ≤ ENNReal.ofReal ((N : ℝ) * b N)) ∧
           (∀ N, AEMeasurable (phaseAtOne (d := d) (N := N) s) (lawSeq Q N)) ∧
           ∃ δ : ℝ, 0 < δ ∧ ∃ᶠ N : ℕ in atTop, ∃ h : 0 < N,
             δ ≤ |(∫ Z, φ (phaseAtOne s Z ⟨0, h⟩) ∂(lawSeq Q N)) - ∫ z, φ z * f 1 z|)

end KineticRiesz.Impl.LaneH.GibbsUltra
