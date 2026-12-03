import Mathlib
import TerminalFieldCoulomb.Cube.CubeAbsorbedSplit
import TerminalFieldCoulomb.Cube.CubeDiffSrcLq
import TerminalFieldCoulomb.Cube.CubeCompBound
import TerminalFieldCoulomb.Cube.CubeLqSrcMeas
import TerminalFieldCoulomb.Cube.CubeS3Merge
import TerminalFieldCoulomb.Hierarchy.BarrierLevelData

/-!
# The absorbed cube `L^q` data at one time and one level (5c item i7, per-time part; the corresponding source passage)

`cube_lq_diffSrc_level`: the `L^q` bound `‖P_k cubeDiffSrcSym‖_q ≤ N D_S M_{k+1}` at every split
`N = k + m` (zero source when `m = 0`).

`cube_absorbed_data_level`: the cube analogue of `lqAbsorbedData_level`.  For a density `G` on
`PS (k+m)`, the exponential mark `w`, the retained-label compensator profile `g` with
`|∂_v g(u)(0,c)| ≤ G_v ‖c‖`, and the diffusion scalar `S ≥ 0` with `∫ S^p σ ≤ D_S^p`, the time
integrand `q · lqRHS` of the weighted `L^q` identity, with `S₃ = cubeS3 = cubeCompSrc + cubeDiffSrcSym`,
satisfies `CubeAbsorbedData` with the per-term coefficients identified by the hypotheses
`hs1`–`hs4` (`s₁ = C_flux κ A₁`, `s₂ = C_flux C_w κ D`, `s₃ = 2|d| b(u) G_v`, `s₄ = D_S`) and
`C ≥ C_d + 4 + C_J²` with `C_d = 8(2+M_E²)+104`, `C_J = C_flux C_w`.
-/

set_option linter.unusedSectionVars false

namespace TerminalFieldCoulomb.Cube

open Set Function Filter Topology MeasureTheory
open scoped NNReal ENNReal RealInnerProductSpace
open TerminalFieldCoulomb.Hierarchy TerminalFieldCoulomb.Existence TerminalFieldCoulomb.Glassey
  TerminalFieldCoulomb.Potential

variable {ψ : Space → ℝ} {ξ : ℝ → ℝ} {ζ a : ℝ} {b : ℝ → ℝ} {E : ℝ → Space → Space}
  {Gp : Space → ℝ} {p q ν ME : ℝ} {k m : ℕ}

/-- **`‖P_k cubeDiffSrcSym‖_q ≤ N D_S M_{k+1}` at every level** (`N = k + m`; zero for `m = 0`). -/
theorem cube_lq_diffSrc_level (hGp0 : ∀ x, 0 ≤ Gp x) (hGpm : Measurable Gp)
    (hpq : p.HolderConjugate q) (hq : 4 ≤ q) {G : PS (k + m) → ℝ} (hG : Measurable G)
    (hG0 : ∀ z, 0 ≤ G z) {w : Phase1 → ℝ} (hwm : Measurable w) (hw0 : ∀ z, 0 ≤ w z) {D : ℝ}
    {S : Phase1 → ℝ} (hSm : Measurable S) (hS0 : ∀ z, 0 ≤ S z)
    (hD : ∫⁻ z : Phase, ‖S (WithLp.ofLp z)‖ₑ ^ p * ENNReal.ofReal (Comparison.sigmaW z) ≤
      ENNReal.ofReal D ^ p) (hD0 : 0 ≤ D)
    (hM : ∀ m' (h : k + 1 + m' = k + m), Integrable fun Z => ‖retWeight (k + m) Gp Z *
      markedMarginalCast (k + 1) m' h G w Z‖ ^ q)
    (hS3m : AEStronglyMeasurable (cubeDiffSrcSym k m G w S)) :
    MemLp (fun Z => retWeight (k + m) Gp Z * cubeDiffSrcSym k m G w S Z) (ENNReal.ofReal q)
      volume ∧
    (∫ Z, ‖retWeight (k + m) Gp Z * cubeDiffSrcSym k m G w S Z‖ ^ q) ^ (1 / q) ≤
      (k + m : ℕ) * D * levelNormQ (k + m) Gp q G w (k + 1) ^ (1 / q) := by
  have hR : 0 ≤ ((k + m : ℕ) : ℝ) * D * levelNormQ (k + m) Gp q G w (k + 1) ^ (1 / q) :=
    mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hD0) (Real.rpow_nonneg (levelNormQ_nonneg _) _)
  cases m with
  | zero =>
    refine ⟨?_, zero_lq_le (q := q) (μ := (volume : Measure (Fin k → Phase1))) (by linarith)
      (ae_of_all _ fun Z => by simp only [cubeDiffSrcSym, mul_zero]) hR⟩
    have : (fun Z : Fin k → Phase1 => retWeight (k + 0) Gp Z * cubeDiffSrcSym k 0 G w S Z) =
        fun _ => 0 := funext fun Z => by simp only [cubeDiffSrcSym, mul_zero]
    rw [this]; exact MemLp.zero
  | succ m =>
    have h := lq_cubeDiffSrcSym_le (p := p) hGp0 hGpm hpq hq hG hG0 hwm hw0 hSm hS0 hD hD0
      (hM m _) hS3m
    rw [levelNormQ_eq (show k + 1 + m = k + (m + 1) by omega)]
    exact h


set_option maxHeartbeats 1600000 in
/-- **`CubeAbsorbedData` at one time and level for the concrete marked fluxes** (the corresponding source passage); see
the module docstring. -/
theorem cube_absorbed_data_level (hψ : IsRadialMollifier ψ) (hξ : IsClipProfile ξ) (hζ : 0 < ζ)
    (hζa : ζ < a) (hb : Continuous b) (hbpos : ∀ s, 0 < b s) (hEc : Continuous (Function.uncurry E))
    (hGp0 : ∀ x, 0 ≤ Gp x) (hGpm : Measurable Gp) (hpq : p.HolderConjugate q) (hq : 4 ≤ q)
    (hν : 0 < ν) (hν1 : ν ≤ 1)
    {G : PS (k + m) → ℝ} (hG : Measurable G) (hGi : Integrable G) (hG0 : ∀ z, 0 ≤ G z)
    {w : Phase1 → ℝ} (hwc : Continuous w) (hw0 : ∀ z, 0 ≤ w z)
    {Cw A1 D : ℝ} (hw : ∀ z, |w z| ≤ Cw)
    (hDw : ∀ z, velDerivNorm w z ≤ A1)
    (hD : ∫⁻ z : Phase, ‖velGradVec w (WithLp.ofLp z)‖ₑ ^ p *
      ENNReal.ofReal (Comparison.sigmaW z) ≤ ENNReal.ofReal D ^ p) (hD0 : 0 ≤ D) (u : ℝ)
    {d : ℝ} {g : ℝ → Phase1 → ℝ} (hDg : Continuous (fderiv ℝ (g u))) {Gv : ℝ} (hGv0 : 0 ≤ Gv)
    (hGv : ∀ z (c : Space), |fderiv ℝ (g u) z ((0 : Space), c)| ≤ Gv * ‖c‖)
    {S : Phase1 → ℝ} (hSm : Measurable S) (hS0 : ∀ z, 0 ≤ S z) {DS : ℝ}
    (hDS : ∫⁻ z : Phase, ‖S (WithLp.ofLp z)‖ₑ ^ p * ENNReal.ofReal (Comparison.sigmaW z) ≤
      ENNReal.ofReal DS ^ p) (hDS0 : 0 ≤ DS)
    (hqb : q * b u ^ 2 ≤ ν)
    (hMk : Integrable fun Z => ‖retWeight (k + m) Gp Z * markedMarginal k m G w Z‖ ^ q)
    (hMpos : 0 < levelNormQ (k + m) Gp q G w k ^ (1 / q))
    (hM1 : ∀ m' (h : k + 1 + m' = k + m), Integrable fun Z => ‖retWeight (k + m) Gp Z *
      markedMarginalCast (k + 1) m' h G w Z‖ ^ q)
    (hM2 : ∀ m' (h : k + 2 + m' = k + m), Integrable fun Z => ‖retWeight (k + m) Gp Z *
      markedMarginalCast (k + 2) m' h G w Z‖ ^ q)
    {gF pφ : Fin k → (Fin k → Phase1) → Space} {β : (Fin k → Phase1) → ℝ}
    (hβ : ∀ Z, β Z ≤ (8 * (2 + ME ^ 2) + 64 * ν) * k)
    (hcp : ∀ Z, ∑ i, ‖pφ i Z‖ ^ 2 ≤ 64 * k)
    (hI1 : Integrable (fun Z => (retWeight (k + m) Gp Z * markedMarginal k m G w Z) ^ (q - 2) *
      ∑ i, ‖gF i Z‖ ^ 2))
    (hI2 : Integrable (fun Z => (retWeight (k + m) Gp Z * markedMarginal k m G w Z) ^ q * β Z))
    (hI3 : ∀ i, Integrable (fun Z =>
      (q - 1) * (retWeight (k + m) Gp Z * markedMarginal k m G w Z) ^ (q - 2) *
        ⟪gF i Z, retWeight (k + m) Gp Z • fluxJ ψ ζ a k m G w Z i +
          retWeight (k + m) Gp Z • fluxC ψ ξ a b E u G w Z i⟫ +
      (retWeight (k + m) Gp Z * markedMarginal k m G w Z) ^ (q - 1) *
        ⟪pφ i Z, retWeight (k + m) Gp Z • fluxJ ψ ζ a k m G w Z i +
          retWeight (k + m) Gp Z • fluxC ψ ξ a b E u G w Z i⟫))
    (hI4 : Integrable (fun Z => (retWeight (k + m) Gp Z * markedMarginal k m G w Z) ^ (q - 1) *
      (retWeight (k + m) Gp Z * srcS1 ψ ζ a k m G w Z +
        retWeight (k + m) Gp Z * srcS2 ψ ζ a k m G w Z +
        retWeight (k + m) Gp Z * cubeS3 ψ ξ a b E d g u k m G w S Z)))
    {C ε₁ ε₂ δ₁ δ₂ : ℝ}
    (hCC : (8 * (2 + ME ^ 2) + 104) + 4 + (Comparison.fluxConst * Cw) ^ 2 ≤ C)
    (hs1 : Comparison.fluxConst * Comparison.kappa a q * A1 ≤ C * ε₁)
    (hs3 : 2 * |d| * b u * Gv ≤ C * ε₂)
    (hs2 : Comparison.fluxConst * Cw * Comparison.kappa a q * D ≤ δ₁) (hs4 : DS ≤ δ₂) :
    CubeAbsorbedData k (k + m) q ν (Comparison.kappa a q) C ε₁ ε₂ δ₁ δ₂
      (q * lqRHS volume ν q (fun Z => retWeight (k + m) Gp Z * markedMarginal k m G w Z) gF pφ
        (fun i Z => retWeight (k + m) Gp Z • fluxJ ψ ζ a k m G w Z i)
        (fun i Z => retWeight (k + m) Gp Z • fluxC ψ ξ a b E u G w Z i) β
        (fun Z => retWeight (k + m) Gp Z * srcS1 ψ ζ a k m G w Z)
        (fun Z => retWeight (k + m) Gp Z * srcS2 ψ ζ a k m G w Z)
        (fun Z => retWeight (k + m) Gp Z * cubeS3 ψ ξ a b E d g u k m G w S Z))
      (levelNormQ (k + m) Gp q G w k ^ (1 / q)) (levelNormQ (k + m) Gp q G w (k + 1) ^ (1 / q))
      (levelNormQ (k + m) Gp q G w (k + 2) ^ (1 / q)) := by
  have ha : 0 < a := hζ.trans hζa
  have hq0 : 0 < q := by linarith
  have hwm : Measurable w := hwc.measurable
  have hP0 : ∀ Z : Fin k → Phase1, 0 ≤ retWeight (k + m) Gp Z := fun Z =>
    (Comparison.weightP_pos (N := k + m) hGp0 _).le
  have hH0 : ∀ Z, 0 ≤ markedMarginal k m G w Z := markedMarginal_nonneg k m hG0 hw0
  have hF0 : ∀ Z, 0 ≤ retWeight (k + m) Gp Z * markedMarginal k m G w Z := fun Z =>
    mul_nonneg (hP0 Z) (hH0 Z)
  have hFm : Measurable fun Z => retWeight (k + m) Gp Z * markedMarginal k m G w Z :=
    (measurable_retWeight hGpm).mul (measurable_markedMarginal k m hG hwm)
  have hFq : Integrable fun Z => (retWeight (k + m) Gp Z * markedMarginal k m G w Z) ^ q :=
    hMk.congr (ae_of_all _ fun Z => by simp only [Real.norm_of_nonneg (hF0 Z)])
  have hpair : Measurable fun Z : Fin k → Phase1 => (u, Z) := measurable_const.prodMk measurable_id
  have hCm : ∀ i, AEStronglyMeasurable
      (fun Z => retWeight (k + m) Gp Z • fluxC ψ ξ a b E u G w Z i) volume := fun i =>
    ((measurable_retWeight hGpm).smul ((measurable_fluxC_joint (Gc := fun _ => G)
      (wc := fun _ => w) (sc := fun _ => u) hξ hψ ha hb hbpos hEc continuous_const
      (hG.comp measurable_snd) (hwm.comp measurable_snd) i).comp hpair)).aestronglyMeasurable
  have hcompm : Measurable fun Z => cubeCompSrc ψ ξ a b E d g u G w Z :=
    (measurable_cubeCompSrc_joint (Gc := fun _ => G) (wc := fun _ => w) (sc := fun _ => u) hξ hψ
      ha hb hbpos hEc continuous_const (hG.comp measurable_snd) (hwm.comp measurable_snd)
      (g := g) (hDg.comp continuous_snd) d).comp hpair
  have hdiffm : Measurable fun Z => cubeDiffSrcSym k m G w S Z :=
    (measurable_cubeDiffSrcSym_joint (Gc := fun _ => G) (wc := fun _ => w) (Sc := fun _ => S)
      (hG.comp measurable_snd) (hwm.comp measurable_snd) (hSm.comp measurable_snd)).comp hpair
  have hC : ∀ i, ∀ᵐ Z, ‖retWeight (k + m) Gp Z • fluxC ψ ξ a b E u G w Z i‖ ≤
      2 * b u * (retWeight (k + m) Gp Z * markedMarginal k m G w Z) := fun i => by
    filter_upwards [norm_fluxC_le_ae (ψ := ψ) (E := E) hξ hGi hG0 hwm hw0 hw (hbpos u) i]
      with Z hZ
    rw [norm_smul, Real.norm_of_nonneg (hP0 Z)]
    calc retWeight (k + m) Gp Z * ‖fluxC ψ ξ a b E u G w Z i‖ ≤
        retWeight (k + m) Gp Z * (2 * b u * markedMarginal k m G w Z) :=
          mul_le_mul_of_nonneg_left hZ (hP0 Z)
      _ = _ := by ring
  have hMk' : levelNormQ (k + m) Gp q G w k =
      ∫ Z, (retWeight (k + m) Gp Z * markedMarginal k m G w Z) ^ q := by
    rw [levelNormQ_eq (show k + m = k + m from rfl)]
    exact integral_congr_ae (ae_of_all _ fun Z => by
      show ‖retWeight (k + m) Gp Z * markedMarginal k m G w Z‖ ^ q = _
      rw [Real.norm_of_nonneg (hF0 Z)])
  -- the compensator piece
  have hFn : Integrable (fun Z => ‖retWeight (k + m) Gp Z * markedMarginal k m G w Z‖ ^ q) := hMk
  have hFL := memLp_of_integrable_rpow hq0 hFm.aestronglyMeasurable hFn
  have hbs := hbpos u
  have hcomp_ae := abs_cubeCompSrc_le_ae (ψ := ψ) (ξ := ξ) (a := a) (b := b) (E := E) hξ hGi hG0
    hwm hw0 hw hbs hGv0 hGv d
  set c₃ : ℝ := 2 * k * |d| * b u * Gv with hc₃
  have hc₃0 : 0 ≤ c₃ := by positivity
  have hcompn : ∀ᵐ Z : Fin k → Phase1, ‖retWeight (k + m) Gp Z *
      cubeCompSrc ψ ξ a b E d g u G w Z‖ ≤ c₃ * ‖retWeight (k + m) Gp Z *
        markedMarginal k m G w Z‖ := by
    filter_upwards [hcomp_ae] with Z hZ
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (hP0 Z),
      abs_of_nonneg (hH0 Z)]
    calc retWeight (k + m) Gp Z * |cubeCompSrc ψ ξ a b E d g u G w Z| ≤
        retWeight (k + m) Gp Z * (c₃ * markedMarginal k m G w Z) :=
          mul_le_mul_of_nonneg_left hZ (hP0 Z)
      _ = _ := by ring
  have hcompL : MemLp (fun Z => retWeight (k + m) Gp Z * cubeCompSrc ψ ξ a b E d g u G w Z)
      (ENNReal.ofReal q) volume :=
    (hFL.const_mul c₃).of_le ((measurable_retWeight hGpm).mul hcompm).aestronglyMeasurable (by
      filter_upwards [hcompn] with Z hZ
      rw [Real.norm_eq_abs (c₃ * _), abs_mul, abs_of_nonneg hc₃0]
      simpa [Real.norm_eq_abs] using hZ)
  have hcompb : (∫ Z, ‖retWeight (k + m) Gp Z * cubeCompSrc ψ ξ a b E d g u G w Z‖ ^ q) ^ (1 / q) ≤
      c₃ * (∫ Z, ‖retWeight (k + m) Gp Z * markedMarginal k m G w Z‖ ^ q) ^ (1 / q) :=
    lqNorm_le_of_ae_le_mul hq0 hc₃0 hcompL.aestronglyMeasurable hFm.aestronglyMeasurable hFn
      hcompn
  have hFeq : (∫ Z, ‖retWeight (k + m) Gp Z * markedMarginal k m G w Z‖ ^ q) =
      ∫ Z, (retWeight (k + m) Gp Z * markedMarginal k m G w Z) ^ q :=
    integral_congr_ae (ae_of_all _ fun Z => by beta_reduce; rw [Real.norm_of_nonneg (hF0 Z)])
  -- the diffusion piece
  obtain ⟨hdiffL, hdiffb⟩ := cube_lq_diffSrc_level hGp0 hGpm hpq hq hG hG0 hwm hw0 hSm hS0 hDS
    hDS0 hM1 hdiffm.aestronglyMeasurable
  -- assembly of `S₃`
  have hS3e : (fun Z => retWeight (k + m) Gp Z * cubeS3 ψ ξ a b E d g u k m G w S Z) =
      fun Z => retWeight (k + m) Gp Z * cubeCompSrc ψ ξ a b E d g u G w Z +
        retWeight (k + m) Gp Z * cubeDiffSrcSym k m G w S Z := funext fun Z => by
    simp only [cubeS3, mul_add]
  have hS3L : MemLp (fun Z => retWeight (k + m) Gp Z * cubeS3 ψ ξ a b E d g u k m G w S Z)
      (ENNReal.ofReal q) volume := by
    rw [hS3e]; exact hcompL.add hdiffL
  have hS3b : (∫ Z, ‖retWeight (k + m) Gp Z * cubeS3 ψ ξ a b E d g u k m G w S Z‖ ^ q) ^ (1 / q) ≤
      k * (2 * |d| * b u * Gv) * (∫ Z, (retWeight (k + m) Gp Z * markedMarginal k m G w Z) ^ q) ^ (1 / q) +
        ((k + m : ℕ) : ℝ) * DS * levelNormQ (k + m) Gp q G w (k + 1) ^ (1 / q) := by
    have e : (∫ Z, ‖retWeight (k + m) Gp Z * cubeS3 ψ ξ a b E d g u k m G w S Z‖ ^ q) =
        ∫ Z, ‖retWeight (k + m) Gp Z * cubeCompSrc ψ ξ a b E d g u G w Z +
          retWeight (k + m) Gp Z * cubeDiffSrcSym k m G w S Z‖ ^ q := by
      have := congrFun hS3e
      exact integral_congr_ae (ae_of_all _ fun Z => by simp only [this Z])
    rw [e]
    have h1 := lqNorm_add_le (by linarith : (1 : ℝ) ≤ q) hcompL.aestronglyMeasurable
      hdiffL.aestronglyMeasurable (integrable_norm_rpow_of_memLp hq0 hcompL)
      (integrable_norm_rpow_of_memLp hq0 hdiffL)
    rw [hFeq] at hcompb
    refine h1.trans ?_
    have : c₃ = k * (2 * |d| * b u * Gv) := by simp only [hc₃]; ring
    rw [this] at hcompb
    linarith
  have hKd : (8 * (2 + ME ^ 2) + 64 * ν) * k + 64 * k / 2 ≤ (8 * (2 + ME ^ 2) + 104) * k := by
    have := weight_consts_le (k := k) (ME := ME) hν1
    have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    linarith
  have hM1' : 0 ≤ levelNormQ (k + m) Gp q G w (k + 1) ^ (1 / q) :=
    Real.rpow_nonneg (levelNormQ_nonneg _) _
  have hM2' : 0 ≤ levelNormQ (k + m) Gp q G w (k + 2) ^ (1 / q) :=
    Real.rpow_nonneg (levelNormQ_nonneg _) _
  rw [hMk'] at hMpos ⊢
  refine cube_absorbed_of_split (N := k + m) (Cd := 8 * (2 + ME ^ 2) + 104)
    (CJ := Comparison.fluxConst * Cw) (b := b u) (s1 := Comparison.fluxConst * Comparison.kappa a q * A1)
    (s2 := Comparison.fluxConst * Cw * Comparison.kappa a q * D) (s3 := 2 * |d| * b u * Gv)
    (s4 := DS) hF0 hFm.aestronglyMeasurable (by linarith) hν hν1 hFq hβ hcp
    (fun i => memLp_fluxJ_level hψ hζ hζa hGp0 hGpm hpq hq hG hwm hw hM1 i) hCm hC (hbpos u).le
    (memLp_srcS1_level hψ hζ hζa hGp0 hGpm hpq hq hG hGi hG0 hwm hw hDw hM1)
    (memLp_srcS2_level hψ hζ hζa hGp0 hGpm hpq hq hG hGi hG0 hwm hw hDw hD hM2) hS3L
    hI1 hI2 hI3 hI4 hKd (by positivity) hqb hMpos hM1' hM2' (Nat.cast_nonneg _)
    (fun i => lq_fluxJ_level hψ hζ hζa hGp0 hGpm hpq hq hG hwm hw hM1 i)
    ((lq_srcS1_level hψ hζ hζa hGp0 hGpm hpq hq hG hGi hG0 hwm hw hDw hM1).trans_eq (by ring))
    ((lq_srcS2_level hψ hζ hζa hGp0 hGpm hpq hq hG hGi hG0 hwm hw hDw hD hD0 hM2).trans_eq
      (by ring))
    hS3b hCC hs1 hs3 hs2 hs4

end TerminalFieldCoulomb.Cube
