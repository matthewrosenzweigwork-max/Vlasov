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
public import KineticRiesz.Impl.LaneA.ThClassKernelMoment
public import KineticRiesz.Impl.LaneF.EstBasic
public import KineticRiesz.Impl.LaneF.DyadicMeans
public import KineticRiesz.Impl.LaneF.ScoreBounds
public import KineticRiesz.Impl.LaneF.GridJ
public import KineticRiesz.Impl.LaneF.GridConv
public import Mathlib.Analysis.Calculus.FDeriv.Measurable

/-!
# lem:est node 10f (lane P, helper S3 for lane A), source l.4109-4121 (D-E1, `transKernel` interval integrability)

Statement of record: `Workers/P/notes/LE10f_STATEMENT.lean.txt` (sha256 1b3912e2...). Conjunct
`IntervalIntegrable (u ↦ H_{ij,b}[u](z,z')) volume 0 (√b)` at positivity points, for `b = bst/2^k`, `bst ≤ b₀ = min(1/2,(Tst-T)²)`.
Route: (1) boundedness for `u ∈ [0,√b]`: `|χ·score·k| ≤ B_χ (2 H log n)² ‖∇_v(h∘Ψ)‖ ‖k‖` (ScoreBounds.abs_cutScore_le_bump with TC-2 (H)),
and `‖k‖ ≤ C W b^{-a}(1 + M b^p)` (A's staged `centeredKernel_pos_bound`, TC-2 (K)(R)(M)); (2) measurability in `u`
(`meas_cutTerm`): the clamped time/position path is continuous, `μ_{j,t+u}` is jointly continuous in `(u,y)` by TC-2 (D),
the mean `∫ J'(x_u, y) dμ_{j,t+u}` is measurable by `StronglyMeasurable.integral_prod_right'`, and `v`-derivative of `h∘Ψ_{·,0}`
along the path is measurable by Mathlib `measurable_fderiv_with_param` applied to the clamped (hence globally continuous) family.
Closure: no premises beyond the frozen binders. The aux lemmas below are reused by the conditional 10g/LE-20 helpers.
-/

set_option autoImplicit false

public section

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal

namespace KineticRiesz.Impl.LaneP.LemEst

open KineticRiesz KineticRiesz.LaneF KineticRiesz.Impl.LaneF


/-- `n ω_j ≤ W` for all large `N` (the grid weights stay bounded along the grid family; `q = 0` gives `n ω_j = 1`). -/
theorem exists_gridW {d : ℕ} (s : ℝ) (q : ℕ) (β η lam A A' A'' R θ : ℝ) (nG : ℕ → ℕ)
    (side : (N : ℕ) → Fin (nG N) → Fin q → ℕ)
    (hgrid : 0 < q → PowersCond (d - q) q s (orbitExcess d q s) β η lam A A' A'' R θ ∧
      ∃ m, IsGridFamily q β η lam nG m side)
    (hgrid0 : q = 0 → ∀ N, nG N = N) :
    ∃ W : ℝ, ∃ N₁ : ℕ, ∀ N : ℕ, N₁ ≤ N → ∀ j : Fin (nG N),
      (nG N : ℝ) * gridWeight N (side N) j ≤ W := by
  by_cases hq0 : q = 0
  · refine ⟨1, 0, fun N _ j => ?_⟩
    rw [gridWeight_eq, hgrid0 hq0 N]
    subst hq0
    simp only [Finset.univ_eq_empty, Finset.prod_empty]
    rcases Nat.eq_zero_or_pos N with h | h
    · simp [h]
    · rw [mul_one_div_cancel (by positivity)]
  · obtain ⟨hP, m, hG⟩ := hgrid (Nat.pos_of_ne_zero hq0)
    obtain ⟨C, N₀, hC⟩ := nGridWeight_bound q β η lam hP.2.2.1 hP.2.2.2.2.1 nG m side hG
    exact ⟨C, N₀, fun N hN j => (hC N hN j).2⟩

/-- Joint continuity of `(τ, y) ↦ h (Ψ_{i,τ,0} y)` on `[0,Tst] × Phase`, from the (D) clause of TC-2. -/
theorem continuousOn_hflow {d n : ℕ} {h : Phase d → ℝ} {Ψ : Fin n → ℝ → ℝ → Phase d → Phase d} {Tst : ℝ}
    (i : Fin n)
    (hD : ∀ t ∈ Icc (0 : ℝ) Tst, ∀ z : Phase d, ∃ L : ℝ × Phase d →L[ℝ] ℝ,
      HasFDerivWithinAt (fun p : ℝ × Phase d => h (Ψ i p.1 0 p.2)) L (Icc (0 : ℝ) Tst ×ˢ univ) (t, z)) :
    ContinuousOn (fun p : ℝ × Phase d => h (Ψ i p.1 0 p.2)) (Icc (0 : ℝ) Tst ×ˢ univ) := by
  intro p hp
  obtain ⟨L, hL⟩ := hD p.1 hp.1 p.2
  exact hL.continuousWithinAt

/-- The clamped version is globally continuous. -/
theorem continuous_hflow_clamp {d n : ℕ} {h : Phase d → ℝ} {Ψ : Fin n → ℝ → ℝ → Phase d → Phase d} {Tst : ℝ}
    (hTst : 0 ≤ Tst) (i : Fin n)
    (hc : ContinuousOn (fun p : ℝ × Phase d => h (Ψ i p.1 0 p.2)) (Icc (0 : ℝ) Tst ×ˢ univ)) :
    Continuous (fun p : ℝ × Phase d => h (Ψ i (Set.projIcc 0 Tst hTst p.1 : ℝ) 0 p.2)) := by
  have hcont : Continuous (fun p : ℝ × Phase d => ((Set.projIcc 0 Tst hTst p.1 : ℝ), p.2)) :=
    (continuous_subtype_val.comp (continuous_projIcc.comp continuous_fst)).prodMk continuous_snd
  exact hc.comp_continuous hcont (fun p => ⟨Subtype.property _, mem_univ _⟩)

/-- Transport of positivity: `μ_{i,τ}(Ψ_{i,t,τ} z) = μ_{i,t}(z)`. -/
theorem compDens_transport {d n : ℕ} {s : ℝ} {q : ℕ} {hq : 2 * q ≤ d} {f₀ : Phase d → ℝ}
    {ζ : Pos d → ℝ} {N : ℕ} {side : Fin n → Fin q → ℕ} {Tst : ℝ}
    {Ψ : Fin n → ℝ → ℝ → Phase d → Phase d} (hΨ : IsCompFlow s q hq f₀ ζ N side Tst Ψ) (i : Fin n)
    {t τ : ℝ} (ht : t ∈ Icc (0 : ℝ) Tst) (hτ : τ ∈ Icc (0 : ℝ) Tst) (z : Phase d) :
    compDens f₀ Ψ i τ (Ψ i t τ z) = compDens f₀ Ψ i t z := by
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) Tst := ⟨le_rfl, ht.1.trans ht.2⟩
  have := congrFun (hΨ.flow_comp i t ht τ hτ 0 h0) z
  simp only [Function.comp_apply] at this
  simp only [compDens, this]

/-- The path `u ↦ Ψ_{i,t,t+u} z` is continuous on `[0, Tst - t]`. -/
theorem continuousOn_traj {d n : ℕ} {s : ℝ} {q : ℕ} {hq : 2 * q ≤ d} {f₀ : Phase d → ℝ}
    {ζ : Pos d → ℝ} {N : ℕ} {side : Fin n → Fin q → ℕ} {Tst : ℝ}
    {Ψ : Fin n → ℝ → ℝ → Phase d → Phase d} (hΨ : IsCompFlow s q hq f₀ ζ N side Tst Ψ) (i : Fin n)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) Tst) (z : Phase d) :
    ContinuousOn (fun u : ℝ => Ψ i t (t + u) z) (Icc 0 (Tst - t)) := by
  have h1 : ContinuousOn (fun u' : ℝ => Ψ i t u' z) (Icc 0 Tst) := fun u' hu' =>
    (hΨ.flow_ode i z t ht u' hu').continuousWithinAt
  refine h1.comp (continuousOn_const.add continuousOn_id) (fun u hu => ⟨?_, ?_⟩)
  · linarith [hu.1, ht.1]
  · linarith [hu.2]


section Meas

variable {d n q : ℕ} {s : ℝ} {hq : 2 * q ≤ d} {f₀ h : Phase d → ℝ} {c : ℝ} {ζ : Pos d → ℝ} {N : ℕ}
  {side : Fin n → Fin q → ℕ} {Tst : ℝ} {Ψ : Fin n → ℝ → ℝ → Phase d → Phase d}

theorem measurable_clm_apply {α : Type*} [MeasurableSpace α] {φ : α → Pos d →L[ℝ] ℝ} {k : α → Pos d}
    (hφ : Measurable φ) (hk : Measurable k) : Measurable (fun a => φ a (k a)) :=
  (continuous_fst.clm_apply continuous_snd).measurable.comp (hφ.prodMk hk)

/-- The mean `∫ J'(x_u, y.1) dμ_{j, t+u}(y)` along a continuous path of positions is measurable in `u`
(time parameter already clamped: all hypotheses are global in `u`). -/
theorem measurable_meanAlong {μt : ℝ → Phase d → ℝ} {J' : Pos d → Pos d → Pos d}
    (hJ' : Measurable (fun p : Pos d × Pos d => J' p.1 p.2)) {x : ℝ → Pos d} (hx : Continuous x)
    (hμ : Continuous (fun p : ℝ × Phase d => μt p.1 p.2)) (hμ0 : ∀ u y, 0 ≤ μt u y) :
    Measurable (fun u => ∫ y, J' (x u) y.1 ∂(densMeas (μt u))) := by
  have heq : ∀ u, ∫ y, J' (x u) y.1 ∂(densMeas (μt u)) = ∫ y, μt u y • J' (x u) y.1 := by
    intro u
    unfold densMeas
    rw [integral_withDensity_eq_integral_toReal_smul (by fun_prop) (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
    refine integral_congr_ae (ae_of_all _ fun y => ?_)
    simp only [ENNReal.toReal_ofReal (hμ0 u y)]
  simp_rw [heq]
  refine StronglyMeasurable.measurable ?_
  have hF : Measurable (fun p : ℝ × Phase d => μt p.1 p.2 • J' (x p.1) p.2.1) :=
    hμ.measurable.smul (hJ'.comp ((hx.measurable.comp measurable_fst).prodMk (measurable_fst.comp measurable_snd)))
  exact hF.stronglyMeasurable.integral_prod_right'


/-- Measurability in `u` of the `i`-th cut-score term of `transKernel` along the transported phases. -/
theorem meas_cutTerm (hb : BumpWith q hq c h f₀) (hΨ : IsCompFlow s q hq f₀ ζ N side Tst Ψ)
    (hTst0 : 0 ≤ Tst) {χ : ℝ → ℝ} (H : ℝ) {J' : Pos d → Pos d → Pos d}
    (hJ' : Measurable (fun p : Pos d × Pos d => J' p.1 p.2)) (i j : Fin n) {t L : ℝ}
    (ht : t ∈ Icc (0 : ℝ) Tst) (hL : 0 ≤ L) (htL : t + L ≤ Tst) (z z' : Phase d)
    (hci : ContinuousOn (fun p : ℝ × Phase d => h (Ψ i p.1 0 p.2)) (Icc (0 : ℝ) Tst ×ˢ univ))
    (hcj : ContinuousOn (fun p : ℝ × Phase d => h (Ψ j p.1 0 p.2)) (Icc (0 : ℝ) Tst ×ˢ univ))
    (hdiff : ∀ τ ∈ Icc (0 : ℝ) Tst, ∀ y : Phase d, 0 < h (Ψ i τ 0 y) →
      DifferentiableAt ℝ (fun v => h (Ψ i τ 0 (y.1, v))) y.2)
    (hz : 0 < compDens f₀ Ψ i t z) :
    AEStronglyMeasurable (fun u : ℝ => cutScore f₀ h χ H Ψ i (t + u) (Ψ i t (t + u) z)
      (centeredKernel f₀ N side Ψ J' j (t + u) (Ψ i t (t + u) z) (Ψ j t (t + u) z')))
      (volume.restrict (Icc 0 L)) := by
  set uc : ℝ → ℝ := fun u => (Set.projIcc 0 L hL u : ℝ) with huc
  have huc_cont : Continuous uc := continuous_subtype_val.comp continuous_projIcc
  have huc_mem : ∀ u, uc u ∈ Icc (0 : ℝ) L := fun u => (projIcc 0 L hL u).2
  have huc_id : ∀ u ∈ Icc (0 : ℝ) L, uc u = u := fun u hu => by
    simp only [huc, projIcc_of_mem hL hu]
  set σ : ℝ → ℝ := fun u => t + uc u with hσ
  have hσm : ∀ u, σ u ∈ Icc (0 : ℝ) Tst := fun u =>
    ⟨by linarith [ht.1, (huc_mem u).1], by linarith [(huc_mem u).2]⟩
  have hσcont : Continuous σ := continuous_const.add huc_cont
  have hmemTr : ∀ u, uc u ∈ Icc (0 : ℝ) (Tst - t) := fun u =>
    ⟨(huc_mem u).1, by linarith [(huc_mem u).2]⟩
  have hw : Continuous (fun u => Ψ i t (σ u) z) :=
    (continuousOn_traj hΨ i ht z).comp_continuous huc_cont hmemTr
  have hw' : Continuous (fun u => Ψ j t (σ u) z') :=
    (continuousOn_traj hΨ j ht z').comp_continuous huc_cont hmemTr
  have hc0 : 0 < c := bump_c_pos hb
  have hglue : Continuous expNegInvGlue := (expNegInvGlue.contDiff (n := 0)).continuous
  have hfeq := bump_eq hb
  -- clamped flow functions
  have hGi := continuous_hflow_clamp hTst0 i hci
  have hGj := continuous_hflow_clamp hTst0 j hcj
  have hclamp : ∀ τ ∈ Icc (0 : ℝ) Tst, (Set.projIcc 0 Tst hTst0 τ : ℝ) = τ := fun τ hτ => by
    simp only [projIcc_of_mem hTst0 hτ]
  -- the mean term
  have hmean : Measurable (fun u => ∫ y, J' (Ψ i t (σ u) z).1 y.1
      ∂(densMeas (compDens f₀ Ψ j (σ u)))) := by
    refine measurable_meanAlong (μt := fun u y => compDens f₀ Ψ j (σ u) y) hJ'
      (x := fun u => (Ψ i t (σ u) z).1) (continuous_fst.comp hw) ?_ ?_
    · have : (fun p : ℝ × Phase d => compDens f₀ Ψ j (σ p.1) p.2) =
          fun p => c * expNegInvGlue (h (Ψ j (Set.projIcc 0 Tst hTst0 (σ p.1) : ℝ) 0 p.2)) := by
        funext p
        simp only [compDens, hfeq, hclamp _ (hσm p.1)]
      rw [this]
      exact continuous_const.mul (hglue.comp
        (hGj.comp ((hσcont.comp continuous_fst).prodMk continuous_snd)))
    · intro u y
      exact bump_nonneg hb _
  have hk : Measurable (fun u => centeredKernel f₀ N side Ψ J' j (σ u) (Ψ i t (σ u) z) (Ψ j t (σ u) z')) := by
    unfold centeredKernel
    exact (measurable_const (a := ((n : ℝ) * gridWeight N side j))).smul ((hJ'.comp ((continuous_fst.comp hw).measurable.prodMk
      (continuous_fst.comp hw').measurable)).sub hmean)
  -- the derivative in v of h along the flow
  set fG : ℝ × Pos d → Pos d → ℝ := fun p v => h (Ψ i (Set.projIcc 0 Tst hTst0 p.1 : ℝ) 0 (p.2, v)) with hfG
  have hfGc : Continuous (Function.uncurry fG) := by
    have : Function.uncurry fG = fun p : (ℝ × Pos d) × Pos d =>
        h (Ψ i (Set.projIcc 0 Tst hTst0 p.1.1 : ℝ) 0 (p.1.2, p.2)) := by
      funext p; rfl
    rw [this]
    exact hGi.comp ((continuous_fst.comp continuous_fst).prodMk
      ((continuous_snd.comp continuous_fst).prodMk continuous_snd))
  have hDmeas := measurable_fderiv_with_param (𝕜 := ℝ) hfGc
  have hpath : Continuous (fun u => (((σ u, (Ψ i t (σ u) z).1) : ℝ × Pos d), (Ψ i t (σ u) z).2)) :=
    ((hσcont.prodMk (continuous_fst.comp hw)).prodMk (continuous_snd.comp hw))
  have hDv : Measurable (fun u => fderiv ℝ (fG (σ u, (Ψ i t (σ u) z).1)) (Ψ i t (σ u) z).2) :=
    hDmeas.comp hpath.measurable
  have hmain : Measurable (fun u => cutScore f₀ h χ H Ψ i (σ u) (Ψ i t (σ u) z)
      (centeredKernel f₀ N side Ψ J' j (σ u) (Ψ i t (σ u) z) (Ψ j t (σ u) z'))) := by
    have heq : ∀ u, cutScore f₀ h χ H Ψ i (σ u) (Ψ i t (σ u) z)
        (centeredKernel f₀ N side Ψ J' j (σ u) (Ψ i t (σ u) z) (Ψ j t (σ u) z')) =
        χ (H * Real.log n * h (Ψ i t 0 z)) * ((h (Ψ i t 0 z) ^ 2)⁻¹ *
          (fderiv ℝ (fG (σ u, (Ψ i t (σ u) z).1)) (Ψ i t (σ u) z).2
            (centeredKernel f₀ N side Ψ J' j (σ u) (Ψ i t (σ u) z) (Ψ j t (σ u) z')))) := by
      intro u
      have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) Tst := ⟨le_rfl, hTst0⟩
      have hcomp : h (Ψ i (σ u) 0 (Ψ i t (σ u) z)) = h (Ψ i t 0 z) := by
        have := congrFun (hΨ.flow_comp i t ht (σ u) (hσm u) 0 h0) z
        simp only [Function.comp_apply] at this
        rw [this]
      have hcd := compDens_transport hΨ i ht (hσm u) z
      have hpos : 0 < compDens f₀ Ψ i (σ u) (Ψ i t (σ u) z) := hcd ▸ hz
      have hgpos : 0 < h (Ψ i t 0 z) := by
        by_contra hle
        have : compDens f₀ Ψ i t z = 0 := by
          simp only [compDens, hfeq, expNegInvGlue, not_lt.1 hle, ↓reduceIte, mul_zero] at *
        linarith
      unfold cutScore
      simp only [hpos, ↓reduceIte]
      rw [hcomp]
      congr 1
      have hfun : (fun v => Real.log (compDens f₀ Ψ i (σ u) ((Ψ i t (σ u) z).1, v))) =
          fun v => Real.log (c * expNegInvGlue (h (Ψ i (σ u) 0 ((Ψ i t (σ u) z).1, v)))) := by
        funext v; simp only [compDens, hfeq]
      rw [hfun, fderiv_log_bump hc0 (hdiff (σ u) (hσm u) _ (by rw [hcomp]; exact hgpos))
        (by rw [hcomp]; exact hgpos), hcomp]
      have hfGeq : fG (σ u, (Ψ i t (σ u) z).1) =
          fun v => h (Ψ i (σ u) 0 ((Ψ i t (σ u) z).1, v)) := by
        funext v; simp only [hfG, hclamp _ (hσm u)]
      rw [hfGeq]
      simp only [smul_apply, smul_eq_mul]
    simp_rw [heq]
    exact measurable_const.mul (measurable_const.mul (measurable_clm_apply hDv hk))
  refine hmain.aestronglyMeasurable.congr ?_
  rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_Icc]
  refine ae_of_all _ fun u hu => ?_
  simp only [hσ, huc_id u hu]

end Meas

section Bounds

variable {d : ℕ}

theorem measurable_angAvgForce_joint (s : ℝ) (q : ℕ) (hq : 2 * q ≤ d) :
    Measurable (fun p : Pos d × Pos d => angAvgForce s q hq p.1 p.2) := by
  unfold angAvgForce
  have hf : StronglyMeasurable (Function.uncurry fun (p : Pos d × Pos d) (α : Fin q → ℝ) =>
      rieszForce s (p.1 - planeRotation q hq α p.2)) := by
    refine Measurable.stronglyMeasurable ?_
    have h1 : Measurable (rieszForce (d := d) s) := measurable_rieszForce s
    have h2 : Measurable (fun r : (Pos d × Pos d) × (Fin q → ℝ) =>
        r.1.1 - planeRotation q hq r.2 r.1.2) :=
      ((continuous_fst.comp continuous_fst).sub
        ((KineticRiesz.Impl.LaneA.ThClass.continuous_planeRotation_joint q hq).comp
          (continuous_snd.prodMk (continuous_snd.comp continuous_fst)))).measurable
    exact h1.comp h2
  exact (hf.integral_prod_right (ν := volume.restrict
    (Set.pi univ (fun _ : Fin q => Icc (0 : ℝ) (2 * Real.pi))))).measurable.const_smul
      ((2 * Real.pi) ^ q)⁻¹

theorem measurable_dyadicPiece (s : ℝ) (q : ℕ) (hq : 2 * q ≤ d) {φ : ℝ → ℝ} (hφ : Continuous φ)
    (b : ℝ) : Measurable (fun p : Pos d × Pos d => dyadicPiece s q hq φ b p.1 p.2) := by
  unfold dyadicPiece
  exact (hφ.comp ((continuous_gridDist q hq).div_const b)).measurable.smul
    (measurable_angAvgForce_joint s q hq)

theorem diffAt_inr_of_contDiffOn {F : Phase d → ℝ} {U : Set (Phase d)} (hU : IsOpen U)
    (hF : ContDiffOn ℝ 2 F U) {y : Phase d} (hy : y ∈ U) :
    DifferentiableAt ℝ (fun v : Pos d => F (y.1, v)) y.2 ∧
      ‖fderiv ℝ (fun v : Pos d => F (y.1, v)) y.2‖ ≤ ‖iteratedFDeriv ℝ 1 F y‖ := by
  have hd : DifferentiableAt ℝ F y :=
    (hF.contDiffAt (hU.mem_nhds hy)).differentiableAt (by norm_num)
  have hinr : HasFDerivAt (fun v : Pos d => (y.1, v)) (ContinuousLinearMap.inr ℝ (Pos d) (Pos d)) y.2 :=
    hasFDerivAt_prodMk_right y.1 y.2
  have hc : HasFDerivAt (fun v : Pos d => F (y.1, v))
      ((fderiv ℝ F y).comp (ContinuousLinearMap.inr ℝ (Pos d) (Pos d))) y.2 :=
    HasFDerivAt.comp y.2 (f := fun v : Pos d => (y.1, v)) (g := F) hd.hasFDerivAt hinr
  refine ⟨hc.differentiableAt, ?_⟩
  rw [hc.fderiv, norm_iteratedFDeriv_one]
  have hnorm : ‖ContinuousLinearMap.inr ℝ (Pos d) (Pos d)‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one (fun v => by simp [Prod.norm_def])
  calc ‖(fderiv ℝ F y).comp (ContinuousLinearMap.inr ℝ (Pos d) (Pos d))‖
      ≤ ‖fderiv ℝ F y‖ * ‖ContinuousLinearMap.inr ℝ (Pos d) (Pos d)‖ :=
        ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ ‖fderiv ℝ F y‖ * 1 := mul_le_mul_of_nonneg_left hnorm (norm_nonneg _)
    _ = ‖fderiv ℝ F y‖ := mul_one _


theorem hpos_of_compDens_pos {d n q : ℕ} {hq : 2 * q ≤ d} {c : ℝ} {h f₀ : Phase d → ℝ}
    (hb : BumpWith q hq c h f₀) {Ψ : Fin n → ℝ → ℝ → Phase d → Phase d} {l : Fin n} {τ : ℝ}
    {y : Phase d} (hy : 0 < compDens f₀ Ψ l τ y) : 0 < h (Ψ l τ 0 y) := by
  by_contra hle
  have hdens : compDens f₀ Ψ l τ y = c * expNegInvGlue (h (Ψ l τ 0 y)) := by
    simp only [compDens, bump_eq hb]
  simp only [hdens, expNegInvGlue, not_lt.1 hle, ↓reduceIte, mul_zero] at hy
  exact lt_irrefl _ hy

end Bounds

open Classical in
theorem le10f (d q : ℕ) (s : ℝ) (hd : 2 ≤ d) (hs0 : 0 ≤ s) (hs : s < (d : ℝ) - 1)
    (hq : 2 * q ≤ d) (hp : 2 ≤ d - q) (horb : orbitExcess d q s < 1 / 4)
    (hextra : 0 < q → 4 ≤ d - q → ExtraCond (d - q) (orbitExcess d q s))
    (β η lam A A' A'' R θ : ℝ) (nG : ℕ → ℕ) (side : (N : ℕ) → Fin (nG N) → Fin q → ℕ)
    (hgrid : 0 < q → PowersCond (d - q) q s (orbitExcess d q s) β η lam A A' A'' R θ ∧
      ∃ m, IsGridFamily q β η lam nG m side)
    (hgrid0 : q = 0 → ∀ N, nG N = N)
    (f₀ : Phase d → ℝ) (c : ℝ) (h : Phase d → ℝ) (hbump : BumpWith q hq c h f₀)
    (T : ℝ) (hT : ENNReal.ofReal T < rieszTMax s f₀) :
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
          IntervalIntegrable
            (fun u => transKernel s hq f₀ h χ H φ N (side N) Ψ (bst / 2 ^ k) i j t u z z')
            volume 0 (Real.sqrt (bst / 2 ^ k))) := by
  intro Tst hTT hTst ζ hζ χ hχs hχ0 hχ1
  obtain ⟨K, δ, Rb, Mb, B, e, N₀, hK, hδ, hKζ, he, hN⟩ :=
    KineticRiesz.Impl.LaneA.LemEstTC2.compFlow_tc2 d q s hd hs0 hs hq hp horb hextra β η lam A A' A'' R θ
      nG side hgrid hgrid0 f₀ c h hbump T hT Tst hTT hTst ζ hζ
  obtain ⟨W, N₁, hW⟩ := exists_gridW s q β η lam A A' A'' R θ nG side hgrid hgrid0
  obtain ⟨Bχ, -, hBχ⟩ := exists_bound_cutoff hχs.continuous hχ0 hχ1
  have hTT' : 0 < Tst - T := by linarith
  have hb0pos : 0 < min (1 / 2 : ℝ) ((Tst - T) ^ 2) := lt_min (by norm_num) (by positivity)
  refine ⟨0, min (1 / 2 : ℝ) ((Tst - T) ^ 2), hb0pos, fun H _ bst hbst hbstle φ φfar hφ => ?_⟩
  obtain ⟨Ck, hCk0, hCk⟩ := KineticRiesz.Impl.LaneA.LemEst.centeredKernel_pos_bound d q s hs0 hq hp K hK δ hδ
    (hφ.1.of_le (by exact_mod_cast le_top)) hφ.2.1 Rb
  refine ⟨max N₀ N₁, fun N hN0 Ψ hΨ i j _ t ht k z z' hz hz' => ?_⟩
  have htT : t ∈ Icc (0 : ℝ) Tst := ⟨ht.1, ht.2.trans hTT.le⟩
  have hTst0 : 0 ≤ Tst := htT.1.trans htT.2
  set b : ℝ := bst / 2 ^ k with hbdef
  have hb0 : 0 < b := by positivity
  have hbbst : b ≤ bst := div_le_self hbst.le (one_le_pow₀ (by norm_num))
  have hbhalf : b ≤ 1 / 2 := hbbst.trans (hbstle.trans (min_le_left _ _))
  have hbsq : b ≤ (Tst - T) ^ 2 := hbbst.trans (hbstle.trans (min_le_right _ _))
  set L : ℝ := Real.sqrt b with hLdef
  have hL0 : 0 ≤ L := Real.sqrt_nonneg _
  have hLle : L ≤ Tst - T := by
    calc Real.sqrt b ≤ Real.sqrt ((Tst - T) ^ 2) := Real.sqrt_le_sqrt hbsq
      _ = Tst - T := Real.sqrt_sq hTT'.le
  have htL : t + L ≤ Tst := by linarith [ht.2]
  have hN0' : N₀ ≤ N := (le_max_left _ _).trans hN0
  have hN1' : N₁ ≤ N := (le_max_right _ _).trans hN0
  have hWN := hW N hN1'
  have hcont_h : Continuous h := hbump.1.continuous
  have h0mem : (0 : ℝ) ∈ Icc (0 : ℝ) Tst := ⟨le_rfl, hTst0⟩
  have tc2 := fun (l : Fin (nG N)) (τ : ℝ) (hτ : τ ∈ Icc (0 : ℝ) Tst) => (hN N hN0' Ψ hΨ l).1 τ hτ
  obtain ⟨_, _, hreg⟩ := hΨ.regular
  have hcont : ∀ l : Fin (nG N), ContinuousOn (fun p : ℝ × Phase d => h (Ψ l p.1 0 p.2))
      (Icc (0 : ℝ) Tst ×ˢ univ) :=
    fun l => continuousOn_hflow l (fun τ hτ y => ⟨_, (tc2 l τ hτ).2.2.2.2.2.2 y⟩)
  have hdb : ∀ (l : Fin (nG N)) (τ : ℝ), τ ∈ Icc (0 : ℝ) Tst → ∀ y : Phase d, 0 < h (Ψ l τ 0 y) →
      DifferentiableAt ℝ (fun v => h (Ψ l τ 0 (y.1, v))) y.2 ∧
      ‖fderiv ℝ (fun v => h (Ψ l τ 0 (y.1, v))) y.2‖ ≤ max B 0 := by
    intro l τ hτ y hy
    have hU : IsOpen {y : Phase d | 0 < h (Ψ l τ 0 y)} :=
      isOpen_lt continuous_const (hcont_h.comp (hΨ.flow_continuous l τ hτ 0 h0mem))
    obtain ⟨hd1, hd2⟩ := diffAt_inr_of_contDiffOn hU (tc2 l τ hτ).2.2.2.2.1
      (show y ∈ {y : Phase d | 0 < h (Ψ l τ 0 y)} from hy)
    exact ⟨hd1, hd2.trans (((tc2 l τ hτ).2.2.2.2.2.1 y hy 1 (by norm_num)).trans (le_max_left _ _))⟩
  have hM0 : 0 ≤ Mb := (bump_nonneg hbump _).trans ((tc2 i t htT).2.1 0)
  have hBχ0 : 0 ≤ Bχ := (abs_nonneg _).trans (hBχ 0)
  set Kb : ℝ := Ck * W * b ^ (-(((d - q : ℕ) : ℝ) / 2 + orbitExcess d q s)) *
    (1 + Mb * b ^ (((d - q : ℕ) : ℝ))) with hKb
  set Cs : ℝ := Bχ * (2 * (H * Real.log (nG N))) ^ 2 * max B 0 with hCs
  have hCs0 : 0 ≤ Cs := by positivity
  have hterm : ∀ (a a' : Fin (nG N)) (z₁ z₂ : Phase d), 0 < compDens f₀ Ψ a t z₁ →
      0 < compDens f₀ Ψ a' t z₂ → ∀ u ∈ Icc (0 : ℝ) L,
      ‖cutScore f₀ h χ H Ψ a (t + u) (Ψ a t (t + u) z₁)
        (centeredKernel f₀ N (side N) Ψ (dyadicPiece s q hq φ b) a' (t + u) (Ψ a t (t + u) z₁)
          (Ψ a' t (t + u) z₂))‖ ≤ Cs * Kb := by
    intro a a' z₁ z₂ h1 h2 u hu
    have hτ : t + u ∈ Icc (0 : ℝ) Tst := ⟨by linarith [ht.1, hu.1], by linarith [hu.2]⟩
    have hwpos : 0 < compDens f₀ Ψ a (t + u) (Ψ a t (t + u) z₁) :=
      (compDens_transport hΨ a htT hτ z₁) ▸ h1
    have hw'pos : 0 < compDens f₀ Ψ a' (t + u) (Ψ a' t (t + u) z₂) :=
      (compDens_transport hΨ a' htT hτ z₂) ▸ h2
    have hKa := (tc2 a (t + u) hτ).1 _ hwpos.ne'
    have hWnn : 0 ≤ W := ((mul_nonneg (Nat.cast_nonneg _)
      (KineticRiesz.Impl.LaneA.LemEst.gridWeight_nonneg N (side N) a'))).trans (hWN a')
    have hk := hCk b hb0 hbhalf f₀ N (side N) Ψ a' (t + u) (Ψ a t (t + u) z₁) (Ψ a' t (t + u) z₂) Mb W hM0
      (hWN a') (hreg a' (t + u) hτ).1.continuous.measurable ((tc2 a' (t + u) hτ).2.1)
      (fun y hy => ⟨((tc2 a' (t + u) hτ).1 y hy).1, (hKζ y.1 ((tc2 a' (t + u) hτ).1 y hy).1).2,
        (norm_snd_le y).trans ((tc2 a' (t + u) hτ).1 y hy).2⟩)
      hKa.1 (hKζ _ hKa.1).2 hw'pos
    have hind : ((if gridDist q hq (Ψ a t (t + u) z₁).1 (Ψ a' t (t + u) z₂).1 ≤ 2 * b then (1 : ℝ) else 0) +
        Mb * b ^ (((d - q : ℕ) : ℝ))) ≤ 1 + Mb * b ^ (((d - q : ℕ) : ℝ)) := by
      split_ifs <;> simp
    have hk' : ‖centeredKernel f₀ N (side N) Ψ (dyadicPiece s q hq φ b) a' (t + u)
        (Ψ a t (t + u) z₁) (Ψ a' t (t + u) z₂)‖ ≤ Kb :=
      hk.trans (mul_le_mul_of_nonneg_left hind (by positivity))
    obtain ⟨hdf, hnb⟩ := hdb a (t + u) hτ _ (hpos_of_compDens_pos hbump hwpos)
    have hcs := abs_cutScore_le_bump hbump χ H Ψ a (t + u) (Ψ a t (t + u) z₁)
      (centeredKernel f₀ N (side N) Ψ (dyadicPiece s q hq φ b) a' (t + u) (Ψ a t (t + u) z₁)
        (Ψ a' t (t + u) z₂)) hBχ hχ0 hdf
    rw [Real.norm_eq_abs]
    refine hcs.trans ?_
    have hnn : 0 ≤ Bχ * (2 * (H * Real.log (nG N))) ^ 2 := by positivity
    calc Bχ * (2 * (H * Real.log (nG N))) ^ 2 *
          ‖fderiv ℝ (fun v => h (Ψ a (t + u) 0 ((Ψ a t (t + u) z₁).1, v))) (Ψ a t (t + u) z₁).2‖ *
          ‖centeredKernel f₀ N (side N) Ψ (dyadicPiece s q hq φ b) a' (t + u) (Ψ a t (t + u) z₁)
            (Ψ a' t (t + u) z₂)‖
        ≤ Bχ * (2 * (H * Real.log (nG N))) ^ 2 * max B 0 * Kb :=
          mul_le_mul (mul_le_mul_of_nonneg_left hnb hnn) hk' (norm_nonneg _) (by positivity)
      _ = Cs * Kb := rfl
  have hbound : ∀ u ∈ Icc (0 : ℝ) L,
      ‖transKernel s hq f₀ h χ H φ N (side N) Ψ b i j t u z z'‖ ≤ Cs * Kb + Cs * Kb := by
    intro u hu
    unfold transKernel pairKernel
    exact (norm_add_le _ _).trans (add_le_add (hterm i j z z' hz hz' u hu) (hterm j i z' z hz' hz u hu))
  have hJmeas := measurable_dyadicPiece (d := d) s q hq hφ.1.continuous b
  have hm1 := meas_cutTerm (χ := χ) hbump hΨ hTst0 H hJmeas i j htT hL0 htL z z' (hcont i) (hcont j)
    (fun τ hτ y hy => (hdb i τ hτ y hy).1) hz
  have hm2 := meas_cutTerm (χ := χ) hbump hΨ hTst0 H hJmeas j i htT hL0 htL z' z (hcont j) (hcont i)
    (fun τ hτ y hy => (hdb j τ hτ y hy).1) hz'
  have hmeas : AEStronglyMeasurable
      (fun u => transKernel s hq f₀ h χ H φ N (side N) Ψ b i j t u z z') (volume.restrict (Icc 0 L)) := by
    simp only [transKernel, pairKernel]
    exact hm1.add hm2
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hL0]
  exact Integrable.of_bound (μ := volume.restrict (Ioc 0 L))
    (hmeas.mono_measure (Measure.restrict_mono Ioc_subset_Icc_self le_rfl)) (Cs * Kb + Cs * Kb)
    ((ae_restrict_iff' measurableSet_Ioc).2 (ae_of_all _ fun u hu => hbound u ⟨hu.1.le, hu.2⟩))

end KineticRiesz.Impl.LaneP.LemEst
