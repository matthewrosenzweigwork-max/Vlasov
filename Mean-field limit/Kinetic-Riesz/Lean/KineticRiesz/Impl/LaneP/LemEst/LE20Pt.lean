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
public import KineticRiesz.Impl.LaneP.LemEst.LE20Geom
public import KineticRiesz.Impl.LaneP.LemEst.CondPropsE
public import KineticRiesz.Impl.LaneT.LemEst.PairDer

/-!
# lem:est LE-20, pointwise bound for `gradL` (conditional helper `le20_pt_of_17b`, lane P, helper S3 for lane A), source l.4170-4176

Conditional on T's still-unstaged nodes LE-17b-flow (`Le17bFlowStmtE`, cd766a18) and LE-17b-score (`Le17bScoreStmtE`, 888f01a6)
(never a closure). At positivity points `z, z'` and for `H ≥ H₀`, `b = bst / 2^k ≤ b₀`:
`‖gradL(z,z')‖ ≤ ∫_0^{√b} Cg b^{-a} (1 + h_i⁻³ + h_j⁻³) (1 + u/b) (I_u + b^p) du`, `I_u = 1{D(X_u, X'_u) ≤ 2b}`, `h_i = h(Ψ_{i,t,0} z)`
(the weight form of 17b-score, `Gχ = cχ (h_i⁻² + h_j⁻²)`, `G1 = cG (h_i⁻² + h_i⁻³)`, enters LE-17b v2 at the centre `v = z.2`;
the `C_n` form gives the uniform bound near `z.2` that `LE10Diff.hasFDerivAt_avgU_of_uniform` needs for the formula
`gradL = ∫ (1 - u/√b) ∂_v transKernel du`).
-/

set_option autoImplicit false

public section

open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal

namespace KineticRiesz.Impl.LaneP.LemEst

open KineticRiesz KineticRiesz.LaneF KineticRiesz.Impl.LaneF KineticRiesz.Impl.LaneT.LemEst

theorem weight_arith {x y cχ cG Cx Cv : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hcχ : 0 ≤ cχ) (hcG : 0 ≤ cG)
    (hCx : 0 ≤ Cx) (hCv : 0 ≤ Cv) :
    cχ * (x ^ 2 + y ^ 2) * (1 + Cx) + cG * (x ^ 2 + x ^ 3) * Cv ≤
      (2 * (cχ * (1 + Cx) + cG * Cv)) * (1 + x ^ 3 + y ^ 3) := by
  have h1 : ∀ w : ℝ, 0 ≤ w → w ^ 2 ≤ 1 + w ^ 3 := by
    intro w hw
    rcases le_total w 1 with h | h
    · nlinarith [pow_nonneg hw 3]
    · nlinarith [pow_nonneg hw 2]
  have hx3 := pow_nonneg hx 3
  have hy3 := pow_nonneg hy 3
  have hA : cχ * (1 + Cx) ≥ 0 := by positivity
  have hB : cG * Cv ≥ 0 := by positivity
  have e1 : x ^ 2 + y ^ 2 ≤ 2 * (1 + x ^ 3 + y ^ 3) := by nlinarith [h1 x hx, h1 y hy]
  have e2 : x ^ 2 + x ^ 3 ≤ 2 * (1 + x ^ 3 + y ^ 3) := by nlinarith [h1 x hx]
  calc cχ * (x ^ 2 + y ^ 2) * (1 + Cx) + cG * (x ^ 2 + x ^ 3) * Cv
      = (cχ * (1 + Cx)) * (x ^ 2 + y ^ 2) + (cG * Cv) * (x ^ 2 + x ^ 3) := by ring
    _ ≤ (cχ * (1 + Cx)) * (2 * (1 + x ^ 3 + y ^ 3)) + (cG * Cv) * (2 * (1 + x ^ 3 + y ^ 3)) :=
        add_le_add (mul_le_mul_of_nonneg_left e1 hA) (mul_le_mul_of_nonneg_left e2 hB)
    _ = _ := by ring

theorem center_arith {C W Mb b u Ind x y cχ cG Cx Cv e p : ℝ} (hC : 0 ≤ C) (hW : 0 ≤ W) (hb : 0 < b) (hu : 0 ≤ u)
    (hInd : 0 ≤ Ind) (hx : 0 ≤ x) (hy : 0 ≤ y) (hcχ : 0 ≤ cχ) (hcG : 0 ≤ cG) (hCx : 0 ≤ Cx) (hCv : 0 ≤ Cv) :
    C * W * b ^ e * (1 + u / b) * (Ind + Mb * b ^ p) *
        (cχ * (x ^ 2 + y ^ 2) * (1 + Cx) + cG * (x ^ 2 + x ^ 3) * Cv) ≤
      (C * |W| * max 1 Mb * (2 * (cχ * (1 + Cx) + cG * Cv))) * b ^ e * (1 + x ^ 3 + y ^ 3) *
        ((1 + u / b) * (Ind + b ^ p)) := by
  have hw := weight_arith hx hy hcχ hcG hCx hCv
  have hbp0 : 0 ≤ b ^ p := Real.rpow_nonneg hb.le _
  have hbe : 0 ≤ b ^ e := Real.rpow_nonneg hb.le _
  have hMmax : Ind + Mb * b ^ p ≤ max 1 Mb * (Ind + b ^ p) := by
    have h1 : Ind ≤ max 1 Mb * Ind := le_mul_of_one_le_left hInd (le_max_left _ _)
    have h2 : Mb * b ^ p ≤ max 1 Mb * b ^ p := mul_le_mul_of_nonneg_right (le_max_right _ _) hbp0
    linarith
  have hu1 : 0 ≤ 1 + u / b := by positivity
  have hC0' : 0 ≤ C * W * b ^ e * (1 + u / b) := by positivity
  have hY : 0 ≤ b ^ e * (1 + u / b) * (Ind + b ^ p) * (1 + x ^ 3 + y ^ 3) := by positivity
  have hcoef : C * W * max 1 Mb * (2 * (cχ * (1 + Cx) + cG * Cv)) ≤ C * |W| * max 1 Mb * (2 * (cχ * (1 + Cx) + cG * Cv)) := by
    have : W ≤ |W| := le_abs_self W
    gcongr
  calc C * W * b ^ e * (1 + u / b) * (Ind + Mb * b ^ p) *
        (cχ * (x ^ 2 + y ^ 2) * (1 + Cx) + cG * (x ^ 2 + x ^ 3) * Cv)
      ≤ C * W * b ^ e * (1 + u / b) * (max 1 Mb * (Ind + b ^ p)) *
        ((2 * (cχ * (1 + Cx) + cG * Cv)) * (1 + x ^ 3 + y ^ 3)) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hMmax hC0') hw (by positivity) (by positivity)
    _ = (C * W * max 1 Mb * (2 * (cχ * (1 + Cx) + cG * Cv))) *
        (b ^ e * (1 + u / b) * (Ind + b ^ p) * (1 + x ^ 3 + y ^ 3)) := by ring
    _ ≤ (C * |W| * max 1 Mb * (2 * (cχ * (1 + Cx) + cG * Cv))) *
        (b ^ e * (1 + u / b) * (Ind + b ^ p) * (1 + x ^ 3 + y ^ 3)) :=
        mul_le_mul_of_nonneg_right hcoef hY
    _ = _ := by ring

theorem cb_arith {C W Mb b u L Ind G e p : ℝ} (hC : 0 ≤ C) (hW : 0 ≤ W) (hb : 0 < b) (hu : 0 ≤ u) (huL : u ≤ L)
    (hInd0 : 0 ≤ Ind) (hInd : Ind ≤ 1) (hMb : 0 ≤ Mb) (hG : 0 ≤ G) :
    C * W * b ^ e * (1 + u / b) * (Ind + Mb * b ^ p) * G ≤
      C * W * b ^ e * (1 + L / b) * (1 + Mb * b ^ p) * G := by
  have hu1 : 1 + u / b ≤ 1 + L / b := by
    have : u / b ≤ L / b := div_le_div_of_nonneg_right huL hb.le
    linarith
  have hbp0 : 0 ≤ b ^ p := Real.rpow_nonneg hb.le _
  have hbe : 0 ≤ b ^ e := Real.rpow_nonneg hb.le _
  have hL : 0 ≤ L := hu.trans huL
  gcongr

theorem ofReal_norm_avg_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (F : ℝ → E) {L : ℝ}
    (hL : 0 < L) (g : ℝ → ℝ) (hF : ∀ u ∈ Ioc 0 L, ‖F u‖ ≤ g u) :
    ENNReal.ofReal ‖∫ u in (0 : ℝ)..L, (1 - u / L) • F u‖ ≤ ∫⁻ u in Ioc 0 L, ENNReal.ofReal (g u) := by
  have h1 : ‖∫ u in (0 : ℝ)..L, (1 - u / L) • F u‖ ≤
      (∫⁻ u in Ioc 0 L, ENNReal.ofReal ‖(1 - u / L) • F u‖).toReal := by
    rw [intervalIntegral.integral_of_le hL.le]
    exact norm_integral_le_lintegral_norm _
  refine (ENNReal.ofReal_le_ofReal h1).trans ((ENNReal.ofReal_toReal_le).trans ?_)
  refine lintegral_mono_ae ?_
  refine (ae_restrict_iff' measurableSet_Ioc).2 (ae_of_all _ fun u hu => ?_)
  refine ENNReal.ofReal_le_ofReal ?_
  rw [norm_smul, Real.norm_eq_abs]
  have h0 : 0 ≤ u / L := div_nonneg hu.1.le hL.le
  have h1' : |1 - u / L| ≤ 1 := by
    rw [abs_le]; constructor
    · have : u / L ≤ 1 := (div_le_one hL).2 hu.2
      linarith
    · linarith
  calc |1 - u / L| * ‖F u‖ ≤ 1 * ‖F u‖ := mul_le_mul_of_nonneg_right h1' (norm_nonneg _)
    _ ≤ g u := by rw [one_mul]; exact hF u hu

open Classical in
theorem le20_pt_of_17b (d q : ℕ) (s : ℝ) (hd : 2 ≤ d) (hs0 : 0 ≤ s) (hs : s < (d : ℝ) - 1)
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
    ∃ Cg : ℝ, 0 ≤ Cg ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      ∀ Ψ : Fin (nG N) → ℝ → ℝ → Phase d → Phase d, IsCompFlow s q hq f₀ ζ N (side N) Tst Ψ →
      ∀ i j : Fin (nG N), i ≠ j → ∀ t ∈ Icc (0 : ℝ) T, ∀ k : ℕ,
        ∀ z z' : Phase d, 0 < compDens f₀ Ψ i t z → 0 < compDens f₀ Ψ j t z' →
          ENNReal.ofReal ‖gradL s hq f₀ h χ H φ N (side N) Ψ (bst / 2 ^ k) i j t z z'‖ ≤
            ∫⁻ u in Ioc 0 (Real.sqrt (bst / 2 ^ k)), ENNReal.ofReal
              (Cg * (bst / 2 ^ k) ^ (-(((d - q : ℕ) : ℝ) / 2 + orbitExcess d q s)) *
                (1 + (h (Ψ i t 0 z))⁻¹ ^ 3 + (h (Ψ j t 0 z'))⁻¹ ^ 3) *
                ((1 + u / (bst / 2 ^ k)) *
                  ((if gridDist q hq (Ψ i t (t + u) z).1 (Ψ j t (t + u) z').1 ≤ 2 * (bst / 2 ^ k) then 1 else 0) +
                    (bst / 2 ^ k) ^ (((d - q : ℕ) : ℝ))))) := by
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
  have hCmb : 0 ≤ max 1 Mb := le_trans zero_le_one (le_max_left _ _)
  refine ⟨C * |W| * max 1 Mb * (2 * (cχ * (1 + Cx) + cG * Cv)), by positivity,
    max (max (max N₀ N₁) (max N₂ N₃)) N₄, fun N hN0 Ψ hΨ i j hij t ht k z z' hz hz' => ?_⟩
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
  have tc2 := fun (l : Fin (nG N)) (τ : ℝ) (hτ : τ ∈ Icc (0 : ℝ) Tst) => (hN N hN0' Ψ hΨ l).1 τ hτ
  obtain ⟨_, _, hreg⟩ := hΨ.regular
  have hWN := hW N hN1'
  have hM0 : 0 ≤ Mb := (bump_nonneg hbump _).trans ((tc2 i t htT).2.1 0)
  have hWnn : 0 ≤ W := ((mul_nonneg (Nat.cast_nonneg _)
      (KineticRiesz.Impl.LaneA.LemEst.gridWeight_nonneg N (side N) i))).trans (hWN i)
  have h0mem : (0 : ℝ) ∈ Icc (0 : ℝ) Tst := ⟨le_rfl, hTst0⟩
  have hτ' : ∀ u ∈ Ioc 0 L, t + u ∈ Icc (0 : ℝ) Tst := fun u hu =>
    ⟨by linarith [ht.1, hu.1], by linarith [ht.2, hu.2, hLle]⟩
  have hpos_tr : ∀ (l : Fin (nG N)) (zz : Phase d) (u : ℝ), u ∈ Ioc 0 L → 0 < compDens f₀ Ψ l t zz →
      0 < compDens f₀ Ψ l (t + u) (Ψ l t (t + u) zz) := fun l zz u hu hzz =>
    (compDens_transport hΨ l htT (hτ' u hu) zz) ▸ hzz
  have hback : ∀ (l : Fin (nG N)) (zz : Phase d) (u : ℝ), u ∈ Ioc 0 L →
      Ψ l (t + u) 0 (Ψ l t (t + u) zz) = Ψ l t 0 zz := fun l zz u hu =>
    congrFun (hΨ.flow_comp l t htT (t + u) (hτ' u hu) 0 h0mem) zz
  -- positivity of the density at `(z.1, v)` for `v` near `z.2`
  have hopen : IsOpen {v : Pos d | 0 < compDens f₀ Ψ i t (z.1, v)} :=
    isOpen_lt continuous_const ((hreg i t htT).1.continuous.comp (Continuous.prodMk continuous_const continuous_id))
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hopen z.2 (show 0 < compDens f₀ Ψ i t (z.1, z.2) from hz)
  have hlog0 : 0 ≤ Real.log (nG N) := Real.log_natCast_nonneg _
  -- the LE-17b v2 estimate at any positivity point `zz`, for any admissible cut-score bounds
  have h17at : ∀ (zz : Phase d), 0 < compDens f₀ Ψ i t zz → ∀ u ∈ Ioc 0 L, ∀ Gχ G1 : ℝ, 0 ≤ Gχ → 0 ≤ G1 →
      |χ (H * Real.log (nG N) * h (Ψ i (t + u) 0 (Ψ i t (t + u) zz)))| *
        ‖fderiv ℝ (fun v => Real.log (compDens f₀ Ψ i (t + u) ((Ψ i t (t + u) zz).1, v)))
          (Ψ i t (t + u) zz).2‖ ≤ Gχ →
      |χ (H * Real.log (nG N) * h (Ψ j (t + u) 0 (Ψ j t (t + u) z')))| *
        ‖fderiv ℝ (fun v => Real.log (compDens f₀ Ψ j (t + u) ((Ψ j t (t + u) z').1, v)))
          (Ψ j t (t + u) z').2‖ ≤ Gχ →
      (∃ DA : Phase d →L[ℝ] (Pos d →L[ℝ] ℝ),
        HasFDerivAt (fun y : Phase d => χ (H * Real.log (nG N) * h (Ψ i (t + u) 0 y)) •
          (if 0 < compDens f₀ Ψ i (t + u) y then
            fderiv ℝ (fun v => Real.log (compDens f₀ Ψ i (t + u) (y.1, v))) y.2
           else (0 : Pos d →L[ℝ] ℝ))) DA (Ψ i t (t + u) zz) ∧ ‖DA‖ ≤ G1) →
      DifferentiableAt ℝ (fun v' => transKernel s hq f₀ h χ H φ N (side N) Ψ b i j t u (zz.1, v') z') zz.2 ∧
      ‖fderiv ℝ (fun v' => transKernel s hq f₀ h χ H φ N (side N) Ψ b i j t u (zz.1, v') z') zz.2‖ ≤
        C * W * b ^ (-(((d - q : ℕ) : ℝ) / 2 + orbitExcess d q s)) * (1 + u / b) *
          ((if gridDist q hq (Ψ i t (t + u) zz).1 (Ψ j t (t + u) z').1 ≤ 2 * b then 1 else 0) +
            Mb * b ^ (((d - q : ℕ) : ℝ))) * (Gχ * (1 + Cx) + G1 * Cv) := by
    intro zz hzz u hu Gχ G1 hGχ0 hG10 hGi hGj hDAex
    have hu0 : 0 ≤ u := hu.1.le
    have htu : t + u ≤ Tst := (hτ' u hu).2
    have hτ := hτ' u hu
    obtain ⟨DA, hDA, hDAn⟩ := hDAex
    obtain ⟨DY, hDY, hDYx, hDYv⟩ := hfl N hN2' Ψ hΨ i t htT u hu0 htu zz
    exact hC b hb0 hbhalf f₀ h χ H N (side N) Ψ i j t u zz z' Mb W Gχ G1 Cx Cv hu0 hM0 hGχ0 hG10
      hCx hCv hWN (fun l => (hreg l (t + u) hτ).1.continuous.measurable) (fun l y => (tc2 l (t + u) hτ).2.1 y)
      (fun l y hy => ⟨((tc2 l (t + u) hτ).1 y hy).1, (hKζ y.1 ((tc2 l (t + u) hτ).1 y hy).1).2,
        (norm_snd_le y).trans ((tc2 l (t + u) hτ).1 y hy).2⟩)
      (hpos_tr i zz u hu hzz) (hpos_tr j z' u hu hz') hGi hGj DA hDA hDAn DY hDY hDYx hDYv
  -- (a) uniform bound near `z.2` with the `C_n` forms
  set Gχn : ℝ := cχ * (2 * (H * Real.log (nG N))) ^ 2 with hGχn
  set G1n : ℝ := cG * ((2 * (H * Real.log (nG N))) ^ 2 + (2 * (H * Real.log (nG N))) ^ 3) with hG1n
  have hGχn0 : 0 ≤ Gχn := by positivity
  have hG1n0 : 0 ≤ G1n := by positivity
  set Cb : ℝ := C * W * b ^ (-(((d - q : ℕ) : ℝ) / 2 + orbitExcess d q s)) * (1 + L / b) *
    (1 + Mb * b ^ (((d - q : ℕ) : ℝ))) * (Gχn * (1 + Cx) + G1n * Cv) with hCb
  have hkey : ∀ u ∈ Ioc 0 L, ∀ v ∈ ball z.2 ε,
      DifferentiableAt ℝ (fun v' => transKernel s hq f₀ h χ H φ N (side N) Ψ b i j t u (z.1, v') z') v ∧
      ‖fderiv ℝ (fun v' => transKernel s hq f₀ h χ H φ N (side N) Ψ b i j t u (z.1, v') z') v‖ ≤ Cb := by
    intro u hu v hv
    have hτ := hτ' u hu
    have hzv : 0 < compDens f₀ Ψ i t (z.1, v) := hball hv
    have hsi := hsc N hN3' Ψ hΨ i (t + u) hτ H hH0 _ (hpos_tr i (z.1, v) u hu hzv)
    have hsj := hsc N hN3' Ψ hΨ j (t + u) hτ H hH0 _ (hpos_tr j z' u hu hz')
    obtain ⟨DA, hDA, -, hDAn⟩ := hsi.2
    have h17 := h17at (z.1, v) hzv u hu Gχn G1n hGχn0 hG1n0 hsi.1.2 hsj.1.2 ⟨DA, hDA, hDAn⟩
    refine ⟨h17.1, h17.2.trans ?_⟩
    have hGnn : 0 ≤ Gχn * (1 + Cx) + G1n * Cv := by positivity
    have hInd1 : (if gridDist q hq (Ψ i t (t + u) (z.1, v)).1 (Ψ j t (t + u) z').1 ≤ 2 * b then (1 : ℝ) else 0) ≤ 1 := by
      split_ifs <;> norm_num
    have hInd0 : 0 ≤ (if gridDist q hq (Ψ i t (t + u) (z.1, v)).1 (Ψ j t (t + u) z').1 ≤ 2 * b then (1 : ℝ) else 0) := by
      split_ifs <;> norm_num
    exact (cb_arith hC0 hWnn hb0 hu.1.le hu.2 hInd0 hInd1 hM0 hGnn).trans_eq (by rw [hCb])
  have hmeas : ∀ v ∈ ball z.2 ε, AEStronglyMeasurable
      (fun u => transKernel s hq f₀ h χ H φ N (side N) Ψ b i j t u (z.1, v) z')
      (volume.restrict (Ioc 0 (Real.sqrt b))) := fun v hv =>
    (h10fN N hN4' Ψ hΨ i j hij t ht k (z.1, v) z' (hball hv) hz').1.aestronglyMeasurable
  have hint := h10fN N hN4' Ψ hΨ i j hij t ht k z z' hz hz'
  obtain ⟨-, hgrad⟩ := hasFDerivAt_avgU_of_uniform s hq f₀ h χ H φ N (side N) Ψ hb0 i j t z z' hε hmeas hint
    (fun u hu v hv => (hkey u hu v hv).1) (fun u hu v hv => (hkey u hu v hv).2)
  -- (b) the weight-form bound at the centre
  set x : ℝ := (h (Ψ i t 0 z))⁻¹ with hx
  set y : ℝ := (h (Ψ j t 0 z'))⁻¹ with hy
  have hhi : 0 < h (Ψ i t 0 z) := hpos_of_compDens_pos hbump hz
  have hhj : 0 < h (Ψ j t 0 z') := hpos_of_compDens_pos hbump hz'
  have hx0 : 0 ≤ x := (inv_pos.2 hhi).le
  have hy0 : 0 ≤ y := (inv_pos.2 hhj).le
  set Cg : ℝ := C * |W| * max 1 Mb * (2 * (cχ * (1 + Cx) + cG * Cv)) with hCg
  have hcenter : ∀ u ∈ Ioc 0 L,
      ‖fderiv ℝ (fun v' => transKernel s hq f₀ h χ H φ N (side N) Ψ b i j t u (z.1, v') z') z.2‖ ≤
        Cg * b ^ (-(((d - q : ℕ) : ℝ) / 2 + orbitExcess d q s)) * (1 + x ^ 3 + y ^ 3) *
          ((1 + u / b) * ((if gridDist q hq (Ψ i t (t + u) z).1 (Ψ j t (t + u) z').1 ≤ 2 * b then 1 else 0) +
            b ^ (((d - q : ℕ) : ℝ)))) := by
    intro u hu
    have hτ := hτ' u hu
    have hsi := hsc N hN3' Ψ hΨ i (t + u) hτ H hH0 _ (hpos_tr i z u hu hz)
    have hsj := hsc N hN3' Ψ hΨ j (t + u) hτ H hH0 _ (hpos_tr j z' u hu hz')
    obtain ⟨DA, hDA, hDAw, -⟩ := hsi.2
    rw [hback i z u hu] at hDAw
    have hGi : |χ (H * Real.log (nG N) * h (Ψ i (t + u) 0 (Ψ i t (t + u) z)))| *
        ‖fderiv ℝ (fun v => Real.log (compDens f₀ Ψ i (t + u) ((Ψ i t (t + u) z).1, v)))
          (Ψ i t (t + u) z).2‖ ≤ cχ * (x ^ 2 + y ^ 2) := by
      refine hsi.1.1.trans ?_
      rw [hback i z u hu]
      exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (sq_nonneg y)) hcχ
    have hGj : |χ (H * Real.log (nG N) * h (Ψ j (t + u) 0 (Ψ j t (t + u) z')))| *
        ‖fderiv ℝ (fun v => Real.log (compDens f₀ Ψ j (t + u) ((Ψ j t (t + u) z').1, v)))
          (Ψ j t (t + u) z').2‖ ≤ cχ * (x ^ 2 + y ^ 2) := by
      refine hsj.1.1.trans ?_
      rw [hback j z' u hu]
      exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (sq_nonneg x)) hcχ
    have h17 := h17at z hz u hu (cχ * (x ^ 2 + y ^ 2)) (cG * (x ^ 2 + x ^ 3)) (by positivity) (by positivity)
      hGi hGj ⟨DA, hDA, hDAw⟩
    refine h17.2.trans ?_
    have hInd0 : 0 ≤ (if gridDist q hq (Ψ i t (t + u) z).1 (Ψ j t (t + u) z').1 ≤ 2 * b then (1 : ℝ) else 0) := by
      split_ifs <;> norm_num
    exact center_arith hC0 hWnn hb0 hu.1.le hInd0 hx0 hy0 hcχ hcG hCx hCv
  -- integrate
  rw [hgrad]
  exact ofReal_norm_avg_le (fun u => fderiv ℝ (fun v' => transKernel s hq f₀ h χ H φ N (side N) Ψ b i j t u
    (z.1, v') z') z.2) hL0 _ hcenter

end KineticRiesz.Impl.LaneP.LemEst
