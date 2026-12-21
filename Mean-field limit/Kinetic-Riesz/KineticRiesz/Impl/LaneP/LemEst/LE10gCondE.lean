module

public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Topology.MetricSpace.Holder
public import Mathlib.Topology.Semicontinuity.Defs
public import Mathlib.Topology.Algebra.Support
public import Mathlib.Data.Fintype.Perm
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
public import Mathlib.MeasureTheory.Measure.TotalVariation.Defs
public import Mathlib.InformationTheory.KullbackLeibler.Basic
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
public import KineticRiesz.Frozen.LaneF.BumpWith
public import KineticRiesz.Frozen.LaneF.ExtraCond
public import KineticRiesz.Frozen.LaneF.IsCompCutoff
public import KineticRiesz.Frozen.LaneF.IsCompFlow
public import KineticRiesz.Frozen.LaneF.IsDyadicPartition
public import KineticRiesz.Frozen.LaneF.IsGridFamily
public import KineticRiesz.Frozen.LaneF.PowersCond
public import KineticRiesz.Frozen.LaneF.AngAvgForce
public import KineticRiesz.Frozen.LaneF.AvgU
public import KineticRiesz.Frozen.LaneF.AvgV
public import KineticRiesz.Frozen.LaneF.CenteredKernel
public import KineticRiesz.Frozen.LaneF.CompDens
public import KineticRiesz.Frozen.LaneF.DyadicPiece
public import KineticRiesz.Frozen.LaneF.GradL
public import KineticRiesz.Frozen.LaneF.GridDist
public import KineticRiesz.Frozen.LaneF.OrbitExcess
public import KineticRiesz.Frozen.LaneF.TransKernel
public import KineticRiesz.Frozen.Shared.Phase
public import KineticRiesz.Frozen.Shared.Pos
public import KineticRiesz.Frozen.Shared.densMeas
public import KineticRiesz.Frozen.Shared.planeRotation
public import KineticRiesz.Frozen.Shared.rieszForce
public import KineticRiesz.Frozen.Shared.rieszTMax
public import KineticRiesz.Impl.LaneA.LemEstTC2
public import KineticRiesz.Impl.LaneA.LemEstPair
public import KineticRiesz.Impl.LaneF.ScoreBounds
public import KineticRiesz.Impl.LaneP.LemEst.LE10f
public import KineticRiesz.Impl.LaneP.LemEst.LE10Diff
public import KineticRiesz.Impl.LaneP.LemEst.CondPropsE
public import KineticRiesz.Impl.LaneT.LemEst.PairDer

/-!
# lem:est node 10g, conditional helper `le10g_of_17b` (lane P, helper S3 for lane A), source l.4109-4121, l.4170-4180

Statement of record: `Workers/P/notes/LE10g_STATEMENT.lean.txt` (sha256 2a4a1f6c...): `v ↦ avgU ... (z.1, v) z'` is differentiable at `z.2`
at positivity points (conjunct of D-E1). CONDITIONAL helper (never a closure): it takes T's still-unstaged nodes LE-17b-flow
(`Le17bFlowStmtE`, statement sha cd766a18) and LE-17b-score (`Le17bScoreStmtE`, 888f01a6) as premises, in exactly their statement texts.
Route: positivity of `μ_{i,t}(z.1, ·)` near `z.2` (continuity); LE-10f gives interval integrability and measurability in `u`
at all the nearby phases; T's staged-queue `PairDer.pairKernel_fderiv_bound` (LE-17b v2) with the C_n forms of 17b-score
(`Gχ = cχ (2 H log n)²`, `G1 = cG ((2 H log n)² + (2 H log n)³)`) and 17b-flow (`Cx`, `Cv`) gives a bound on `‖∂_v H‖` uniform in
`u ∈ (0, √b]` and `v` near `z.2`; `LE10Diff.hasFDerivAt_avgU_of_uniform` differentiates under `∫ (1 - u/√b) · du`.
-/

set_option autoImplicit false

public section

open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal

namespace KineticRiesz.Impl.LaneP.LemEst

open KineticRiesz KineticRiesz.LaneF KineticRiesz.Impl.LaneF KineticRiesz.Impl.LaneT.LemEst

open Classical in
theorem le10g_of_17b (d q : ℕ) (s : ℝ) (hd : 2 ≤ d) (hs0 : 0 ≤ s) (hs : s < (d : ℝ) - 1)
    (hq : 2 * q ≤ d) (hp : 2 ≤ d - q) (horb : orbitExcess d q s < 1 / 4)
    (hextra : 0 < q → 4 ≤ d - q → ExtraCond (d - q) (orbitExcess d q s))
    (β η lam A A' A'' R θ : ℝ) (nG : ℕ → ℕ) (side : (N : ℕ) → Fin (nG N) → Fin q → ℕ)
    (hgrid : 0 < q → PowersCond (d - q) q s (orbitExcess d q s) β η lam A A' A'' R θ ∧
      ∃ m, IsGridFamily q β η lam nG m side)
    (hgrid0 : q = 0 → ∀ N, nG N = N)
    (f₀ : Phase d → ℝ) (c : ℝ) (h : Phase d → ℝ) (hbump : BumpWith q hq c h f₀)
    (T : ℝ) (hT : ENNReal.ofReal T < rieszTMax s f₀)
    (hflow : Le17bFlowStmtE d q s hd hs0 hs hq hp horb hextra β η lam A A' A'' R θ nG side hgrid hgrid0 f₀ c h hbump T hT)
    (hscore : Le17bScoreStmtE d q s hd hs0 hs hq hp horb hextra β η lam A A' A'' R θ nG side hgrid hgrid0 f₀ c h hbump T hT) :
    ∀ Tst : ℝ, T < Tst → ENNReal.ofReal Tst < rieszTMax s f₀ →
    ∀ ζ : Pos d → ℝ, IsCompCutoff s q hq f₀ Tst ζ →
    ∀ χ : ℝ → ℝ, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) χ → (∀ r : ℝ, r ≤ 1 / 2 → χ r = 0) →
      (∀ r : ℝ, 1 ≤ r → χ r = 1) →
    ∃ H₀ b₀ : ℝ, 0 < b₀ ∧ ∀ H : ℝ, H₀ ≤ H → ∀ bst : ℝ, 0 < bst → bst ≤ b₀ →
    ∀ φ φfar : ℝ → ℝ, IsDyadicPartition bst φ φfar →
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      ∀ Ψ : Fin (nG N) → ℝ → ℝ → Phase d → Phase d, IsCompFlow s q hq f₀ ζ N (side N) Tst Ψ →
      ∀ i j : Fin (nG N), i ≠ j → ∀ t ∈ Icc (0 : ℝ) T, ∀ k : ℕ,
        (∀ z z' : Phase d, 0 < compDens f₀ Ψ i t z → 0 < compDens f₀ Ψ j t z' →
          DifferentiableAt ℝ (fun v : Pos d =>
            avgU s hq f₀ h χ H φ N (side N) Ψ (bst / 2 ^ k) i j t (z.1, v) z') z.2) := by
  intro Tst hTT hTst ζ hζ χ hχs hχ0 hχ1
  obtain ⟨H₁, b₁, hb₁, h10f⟩ := le10f d q s hd hs0 hs hq hp horb hextra β η lam A A' A'' R θ nG side hgrid hgrid0
    f₀ c h hbump T hT Tst hTT hTst ζ hζ χ hχs hχ0 hχ1
  obtain ⟨K, δ, Rb, Mb, B, e, N₀, hK, hδ, hKζ, he, hN⟩ :=
    KineticRiesz.Impl.LaneA.LemEstTC2.compFlow_tc2 d q s hd hs0 hs hq hp horb hextra β η lam A A' A'' R θ
      nG side hgrid hgrid0 f₀ c h hbump T hT Tst hTT hTst ζ hζ
  obtain ⟨W, N₁, hW⟩ := exists_gridW s q β η lam A A' A'' R θ nG side hgrid hgrid0
  obtain ⟨Cx, Cv, hCx, hCv, N₂, hfl⟩ := hflow Tst hTT hTst ζ hζ
  obtain ⟨cχ, cG, hcχ, hcG, N₃, hsc⟩ := hscore Tst hTT hTst ζ hζ χ hχs hχ0 hχ1
  have hTT' : 0 < Tst - T := by linarith
  have hb0pos : 0 < min b₁ (min (1 / 2 : ℝ) ((Tst - T) ^ 2)) :=
    lt_min hb₁ (lt_min (by norm_num) (by positivity))
  refine ⟨max H₁ 0, min b₁ (min (1 / 2 : ℝ) ((Tst - T) ^ 2)), hb0pos,
    fun H hH bst hbst hbstle φ φfar hφ => ?_⟩
  have hH1 : H₁ ≤ H := (le_max_left _ _).trans hH
  have hH0 : 0 ≤ H := (le_max_right _ _).trans hH
  obtain ⟨N₄, h10fN⟩ := h10f H hH1 bst hbst (hbstle.trans (min_le_left _ _)) φ φfar hφ
  obtain ⟨C, hC0, hC⟩ := pairKernel_fderiv_bound d q s hs0 hq hp K hK δ hδ
    (hφ.1.of_le (by exact_mod_cast le_top)) hφ.2.1 Rb
  refine ⟨max (max (max N₀ N₁) (max N₂ N₃)) N₄, fun N hN0 Ψ hΨ i j hij t ht k z z' hz hz' => ?_⟩
  have hN0' : N₀ ≤ N := ((le_max_left _ _).trans ((le_max_left _ _).trans (le_max_left _ _))).trans hN0
  have hN1' : N₁ ≤ N := ((le_max_right _ _).trans ((le_max_left _ _).trans (le_max_left _ _))).trans hN0
  have hN2' : N₂ ≤ N := ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_left _ _))).trans hN0
  have hN3' : N₃ ≤ N := ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_left _ _))).trans hN0
  have hN4' : N₄ ≤ N := (le_max_right _ _).trans hN0
  have htT : t ∈ Icc (0 : ℝ) Tst := ⟨ht.1, ht.2.trans hTT.le⟩
  have hTst0 : 0 ≤ Tst := htT.1.trans htT.2
  set b : ℝ := bst / 2 ^ k with hbdef
  have hb0 : 0 < b := by positivity
  have hbbst : b ≤ bst := div_le_self hbst.le (one_le_pow₀ (by norm_num))
  have hbhalf : b ≤ 1 / 2 := hbbst.trans (hbstle.trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hbsq : b ≤ (Tst - T) ^ 2 := hbbst.trans (hbstle.trans ((min_le_right _ _).trans (min_le_right _ _)))
  set L : ℝ := Real.sqrt b with hLdef
  have hL0 : 0 < L := Real.sqrt_pos.2 hb0
  have hLle : L ≤ Tst - T := by
    calc Real.sqrt b ≤ Real.sqrt ((Tst - T) ^ 2) := Real.sqrt_le_sqrt hbsq
      _ = Tst - T := Real.sqrt_sq hTT'.le
  have hLb : L ≤ 1 :=
    (Real.sqrt_le_sqrt (hbhalf.trans (by norm_num : (1 / 2 : ℝ) ≤ 1))).trans_eq Real.sqrt_one
  have tc2 := fun (l : Fin (nG N)) (τ : ℝ) (hτ : τ ∈ Icc (0 : ℝ) Tst) => (hN N hN0' Ψ hΨ l).1 τ hτ
  obtain ⟨_, _, hreg⟩ := hΨ.regular
  have hWN := hW N hN1'
  have hM0 : 0 ≤ Mb := (bump_nonneg hbump _).trans ((tc2 i t htT).2.1 0)
  have hWnn : 0 ≤ W := ((mul_nonneg (Nat.cast_nonneg _)
      (KineticRiesz.Impl.LaneA.LemEst.gridWeight_nonneg N (side N) i))).trans (hWN i)
  -- positivity of the density at `(z.1, v)` for `v` near `z.2`
  have hopen : IsOpen {v : Pos d | 0 < compDens f₀ Ψ i t (z.1, v)} :=
    isOpen_lt continuous_const ((hreg i t htT).1.continuous.comp (Continuous.prodMk continuous_const continuous_id))
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hopen z.2 (show 0 < compDens f₀ Ψ i t (z.1, z.2) from hz)
  have hlog0 : 0 ≤ Real.log (nG N) := Real.log_natCast_nonneg _
  set Gχ : ℝ := cχ * (2 * (H * Real.log (nG N))) ^ 2 with hGχ
  set G1 : ℝ := cG * ((2 * (H * Real.log (nG N))) ^ 2 + (2 * (H * Real.log (nG N))) ^ 3) with hG1
  have hGχ0 : 0 ≤ Gχ := by positivity
  have hG10 : 0 ≤ G1 := by positivity
  set Cb : ℝ := C * W * b ^ (-(((d - q : ℕ) : ℝ) / 2 + orbitExcess d q s)) * (1 + L / b) *
    (1 + Mb * b ^ (((d - q : ℕ) : ℝ))) * (Gχ * (1 + Cx) + G1 * Cv) with hCb
  have hkey : ∀ u ∈ Ioc 0 L, ∀ v ∈ ball z.2 ε,
      DifferentiableAt ℝ (fun v' => transKernel s hq f₀ h χ H φ N (side N) Ψ b i j t u (z.1, v') z') v ∧
      ‖fderiv ℝ (fun v' => transKernel s hq f₀ h χ H φ N (side N) Ψ b i j t u (z.1, v') z') v‖ ≤ Cb := by
    intro u hu v hv
    have hu0 : 0 ≤ u := hu.1.le
    have htu : t + u ≤ Tst := by linarith [ht.2, hu.2, hLle]
    have hτ : t + u ∈ Icc (0 : ℝ) Tst := ⟨by linarith [ht.1], htu⟩
    have hzv : 0 < compDens f₀ Ψ i t (z.1, v) := hball hv
    have hposi : 0 < compDens f₀ Ψ i (t + u) (Ψ i t (t + u) (z.1, v)) :=
      (compDens_transport hΨ i htT hτ (z.1, v)) ▸ hzv
    have hposj : 0 < compDens f₀ Ψ j (t + u) (Ψ j t (t + u) z') :=
      (compDens_transport hΨ j htT hτ z') ▸ hz'
    have hsi := hsc N hN3' Ψ hΨ i (t + u) hτ H hH0 _ hposi
    have hsj := hsc N hN3' Ψ hΨ j (t + u) hτ H hH0 _ hposj
    obtain ⟨DA, hDA, -, hDAn⟩ := hsi.2
    obtain ⟨DY, hDY, hDYx, hDYv⟩ := hfl N hN2' Ψ hΨ i t htT u hu0 htu (z.1, v)
    have h17 := hC b hb0 hbhalf f₀ h χ H N (side N) Ψ i j t u (z.1, v) z' Mb W Gχ G1 Cx Cv hu0 hM0 hGχ0 hG10
      hCx hCv hWN (fun l => (hreg l (t + u) hτ).1.continuous.measurable) (fun l y => (tc2 l (t + u) hτ).2.1 y)
      (fun l y hy => ⟨((tc2 l (t + u) hτ).1 y hy).1, (hKζ y.1 ((tc2 l (t + u) hτ).1 y hy).1).2,
        (norm_snd_le y).trans ((tc2 l (t + u) hτ).1 y hy).2⟩)
      hposi hposj hsi.1.2 hsj.1.2 DA hDA hDAn DY hDY hDYx hDYv
    refine ⟨h17.1, h17.2.trans ?_⟩
    have hind : ((if gridDist q hq (Ψ i t (t + u) (z.1, v)).1 (Ψ j t (t + u) z').1 ≤ 2 * b then (1 : ℝ) else 0) +
        Mb * b ^ (((d - q : ℕ) : ℝ))) ≤ 1 + Mb * b ^ (((d - q : ℕ) : ℝ)) := by
      split_ifs <;> simp
    have hGnn : 0 ≤ Gχ * (1 + Cx) + G1 * Cv := by positivity
    have hu1 : 1 + u / b ≤ 1 + L / b := by
      have : u / b ≤ L / b := div_le_div_of_nonneg_right hu.2 hb0.le
      linarith
    have hbp : 0 ≤ C * W * b ^ (-(((d - q : ℕ) : ℝ) / 2 + orbitExcess d q s)) := by positivity
    rw [hCb]
    gcongr
  have hmeas : ∀ v ∈ ball z.2 ε, AEStronglyMeasurable
      (fun u => transKernel s hq f₀ h χ H φ N (side N) Ψ b i j t u (z.1, v) z')
      (volume.restrict (Ioc 0 (Real.sqrt b))) := fun v hv =>
    (h10fN N hN4' Ψ hΨ i j hij t ht k (z.1, v) z' (hball hv) hz').1.aestronglyMeasurable
  have hint := h10fN N hN4' Ψ hΨ i j hij t ht k z z' hz hz'
  have hfd := (hasFDerivAt_avgU_of_uniform s hq f₀ h χ H φ N (side N) Ψ hb0 i j t z z' hε hmeas hint
    (fun u hu v hv => (hkey u hu v hv).1) (fun u hu v hv => (hkey u hu v hv).2)).1
  exact hfd.differentiableAt

end KineticRiesz.Impl.LaneP.LemEst
