import Mathlib
import TerminalFieldCoulomb.Hierarchy.BarrierHdatGL

/-!
# Decoupled mark constants for eq:barrier at `G_L` (A62; nodes `cmp_norm_ineq`, `cmp_barrier`,
`lem_comparison`; the corresponding source passage, the corresponding source passage)

The chain `lqAbsorbedData_level → _cast → _rate_GL → _levelRate_GL` with SEPARATE bounds
`|w| ≤ C_w` and `‖Dw‖ ≤ B_d`. The derivative bound is used only qualitatively (the clipped source
bound `abs_omSource_clip_le_ae`, flux integrability, `velLpD` finiteness), so the absorbed constants
are `C_J = C_{S2} = C_flux C_w`, `C_{S1} = C_flux`, independent of `B_d` (the corresponding source passage: `B_*, C_*` depend
on the uniform bound on `w`, not on its derivatives).
-/

namespace TerminalFieldCoulomb.Hierarchy
open Set Function Filter Topology MeasureTheory
open scoped ENNReal RealInnerProductSpace

section Level

open TerminalFieldCoulomb.Potential TerminalFieldCoulomb.Existence TerminalFieldCoulomb.Glassey

variable {ψ : Space → ℝ} {ξ : ℝ → ℝ} {ζ a : ℝ} {b : ℝ → ℝ} {E : ℝ → Space → Space}
  {Gp : Space → ℝ} {p q ν ME : ℝ} {k m : ℕ}

/-- `lqAbsorbedData_level` with `|w| ≤ C_w` and `‖Dw‖ ≤ B_d` decoupled; the constants do not
involve `B_d`. -/
theorem lqAbsorbedData_level_dec (hψ : IsRadialMollifier ψ) (hξ : IsClipProfile ξ) (hζ : 0 < ζ)
    (hζa : ζ < a) (hb : Continuous b) (hbpos : ∀ s, 0 < b s) (hEc : Continuous (Function.uncurry E))
    (hGp0 : ∀ x, 0 ≤ Gp x) (hGpm : Measurable Gp) (hpq : p.HolderConjugate q) (hq : 4 ≤ q)
    (hν : 0 < ν) (hν1 : ν ≤ 1)
    {G : PS (k + m) → ℝ} (hG : Measurable G) (hGi : Integrable G) (hG0 : ∀ z, 0 ≤ G z)
    (hsym : ∀ (σ : Equiv.Perm (Fin (k + m))) {h : PS (k + m) → ℝ}, Measurable h →
      (∃ c, ∀ y, |h y| ≤ c) → ∫ y, G y * h (relabel σ y) = ∫ y, G y * h y)
    {w : Phase1 → ℝ} (hwc : Continuous w) (hDwc : Continuous (fderiv ℝ w)) (hw0 : ∀ z, 0 ≤ w z)
    {Cw Bd A1 D : ℝ} (hw : ∀ z, |w z| ≤ Cw) (hDwB : ∀ z, ‖fderiv ℝ w z‖ ≤ Bd)
    (hDw : ∀ z, velDerivNorm w z ≤ A1)
    (hD : ∫⁻ z : Phase, ‖velGradVec w (WithLp.ofLp z)‖ₑ ^ p *
      ENNReal.ofReal (Comparison.sigmaW z) ≤ ENNReal.ofReal D ^ p) (hD0 : 0 ≤ D) (u : ℝ)
    (hMk : Integrable fun Z => ‖retWeight (k + m) Gp Z * markedMarginal k m G w Z‖ ^ q)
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
        retWeight (k + m) Gp Z * omSource G w
          (fun j y => clipTerm ψ ξ a b E (k + m) u y.1 (Fin.natAdd k j)) Z))) :
    LqAbsorbedData k (k + m) q ν (Comparison.kappa a q) (8 * (2 + ME ^ 2) + 104)
      (Comparison.fluxConst * Cw) Comparison.fluxConst (Comparison.fluxConst * Cw) (b u) A1 D
      (q * lqRHS volume ν q (fun Z => retWeight (k + m) Gp Z * markedMarginal k m G w Z) gF pφ
        (fun i Z => retWeight (k + m) Gp Z • fluxJ ψ ζ a k m G w Z i)
        (fun i Z => retWeight (k + m) Gp Z • fluxC ψ ξ a b E u G w Z i) β
        (fun Z => retWeight (k + m) Gp Z * srcS1 ψ ζ a k m G w Z)
        (fun Z => retWeight (k + m) Gp Z * srcS2 ψ ζ a k m G w Z)
        (fun Z => retWeight (k + m) Gp Z * omSource G w
          (fun j y => clipTerm ψ ξ a b E (k + m) u y.1 (Fin.natAdd k j)) Z))
      (levelNormQ (k + m) Gp q G w k ^ (1 / q)) (levelNormQ (k + m) Gp q G w (k + 1) ^ (1 / q))
      (levelNormQ (k + m) Gp q G w (k + 2) ^ (1 / q)) := by
  have ha : 0 < a := hζ.trans hζa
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
  -- measurability of the clipped terms at the time `u`
  have hpair : Measurable fun Z : Fin k → Phase1 => (u, Z) := measurable_const.prodMk measurable_id
  have hCm : ∀ i, AEStronglyMeasurable
      (fun Z => retWeight (k + m) Gp Z • fluxC ψ ξ a b E u G w Z i) volume := fun i =>
    ((measurable_retWeight hGpm).smul ((measurable_fluxC_joint (Gc := fun _ => G)
      (wc := fun _ => w) (sc := fun _ => u) hξ hψ ha hb hbpos hEc continuous_const
      (hG.comp measurable_snd) (hwm.comp measurable_snd) i).comp hpair)).aestronglyMeasurable
  have hS3meas : Measurable fun Z => omSource G w
      (fun j y => clipTerm ψ ξ a b E (k + m) u y.1 (Fin.natAdd k j)) Z :=
    (measurable_omSource_joint (Gc := fun _ => G) (wc := fun _ => w) (sc := fun _ => u) hξ hψ
      ha hb hbpos hEc continuous_const (hG.comp measurable_snd) (hwm.comp measurable_snd)
      (hDwc.comp continuous_snd)).comp hpair
  have hC : ∀ i, ∀ᵐ Z, ‖retWeight (k + m) Gp Z • fluxC ψ ξ a b E u G w Z i‖ ≤
      2 * b u * (retWeight (k + m) Gp Z * markedMarginal k m G w Z) := fun i => by
    filter_upwards [norm_fluxC_le_ae (ψ := ψ) (E := E) hξ hGi hG0 hwm hw0 hw (hbpos u) i]
      with Z hZ
    rw [norm_smul, Real.norm_of_nonneg (hP0 Z)]
    calc retWeight (k + m) Gp Z * ‖fluxC ψ ξ a b E u G w Z i‖ ≤
        retWeight (k + m) Gp Z * (2 * b u * markedMarginal k m G w Z) :=
          mul_le_mul_of_nonneg_left hZ (hP0 Z)
      _ = _ := by ring
  have hS3 := abs_omSource_clip_le_ae (ψ := ψ) (a := a) (E := E) hξ hGi hG0 hsym hwm hw0
    (fun z => (hw z).trans (le_max_left Cw Bd)) (fun z => (hDwB z).trans (le_max_right Cw Bd))
    (hbpos u)
  -- levels
  have hMk' : levelNormQ (k + m) Gp q G w k =
      ∫ Z, (retWeight (k + m) Gp Z * markedMarginal k m G w Z) ^ q := by
    rw [levelNormQ_eq (show k + m = k + m from rfl)]
    exact integral_congr_ae (ae_of_all _ fun Z => by
      show ‖retWeight (k + m) Gp Z * markedMarginal k m G w Z‖ ^ q = _
      rw [Real.norm_of_nonneg (hF0 Z)])
  rw [hMk']
  refine lqAbsorbedData_of_split_weight (N := k + m) hF0 hFm.aestronglyMeasurable (by linarith)
    hν hν1 hFq hβ hcp
    (fun i => memLp_fluxJ_level hψ hζ hζa hGp0 hGpm hpq hq hG hwm hw hM1 i) hCm hC
    (hbpos u).le
    (memLp_srcS1_level hψ hζ hζa hGp0 hGpm hpq hq hG hGi hG0 hwm hw hDw hM1)
    (memLp_srcS2_level hψ hζ hζa hGp0 hGpm hpq hq hG hGi hG0 hwm hw hDw hD hM2)
    (memLp_srcS3_level hGp0 hGpm hpq hq hG hG0 hwm hw0 (hbpos u).le hD hM1
      hS3meas.aestronglyMeasurable hS3)
    hI1 hI2 hI3 hI4
    (fun i => lq_fluxJ_level hψ hζ hζa hGp0 hGpm hpq hq hG hwm hw hM1 i)
    (lq_srcS1_level hψ hζ hζa hGp0 hGpm hpq hq hG hGi hG0 hwm hw hDw hM1)
    ((lq_srcS2_level hψ hζ hζa hGp0 hGpm hpq hq hG hGi hG0 hwm hw hDw hD hD0 hM2).trans_eq
      (by ring))
    (lq_srcS3_level hGp0 hGpm hpq hq hG hG0 hwm hw0 (hbpos u).le hD hD0 hM1
      hS3meas.aestronglyMeasurable hS3)

end Level

section Cast

open TerminalFieldCoulomb.Potential TerminalFieldCoulomb.Existence TerminalFieldCoulomb.Glassey

variable {ψ : Space → ℝ} {ξ : ℝ → ℝ} {ζ a : ℝ} {b : ℝ → ℝ} {E : ℝ → Space → Space}
  {Gp : Space → ℝ} {p q ν ME : ℝ}

/-- `lqAbsorbedData_level_cast` with decoupled `C_w`, `B_d`. -/
theorem lqAbsorbedData_level_cast_dec (hψ : IsRadialMollifier ψ) (hξ : IsClipProfile ξ) (hζ : 0 < ζ)
    (hζa : ζ < a) (hb : Continuous b) (hbpos : ∀ s, 0 < b s) (hEc : Continuous (Function.uncurry E))
    (hGp0 : ∀ x, 0 ≤ Gp x) (hGpm : Measurable Gp) (hpq : p.HolderConjugate q) (hq : 4 ≤ q)
    (hν : 0 < ν) (hν1 : ν ≤ 1) {N k m : ℕ} (h : k + m = N)
    {G : PS N → ℝ} (hG : Measurable G) (hGi : Integrable G) (hG0 : ∀ z, 0 ≤ G z)
    (hsym : ∀ (σ : Equiv.Perm (Fin N)) {f : PS N → ℝ}, Measurable f →
      (∃ c, ∀ y, |f y| ≤ c) → ∫ y, G y * f (relabel σ y) = ∫ y, G y * f y)
    {w : Phase1 → ℝ} (hwc : Continuous w) (hDwc : Continuous (fderiv ℝ w)) (hw0 : ∀ z, 0 ≤ w z)
    {Cw Bd A1 D : ℝ} (hw : ∀ z, |w z| ≤ Cw) (hDwB : ∀ z, ‖fderiv ℝ w z‖ ≤ Bd)
    (hDw : ∀ z, velDerivNorm w z ≤ A1)
    (hD : ∫⁻ z : Phase, ‖velGradVec w (WithLp.ofLp z)‖ₑ ^ p *
      ENNReal.ofReal (Comparison.sigmaW z) ≤ ENNReal.ofReal D ^ p) (hD0 : 0 ≤ D) (u : ℝ)
    (hMk : Integrable fun Z => ‖retWeight N Gp Z * markedMarginalCast k m h G w Z‖ ^ q)
    (hM1 : ∀ m' (h' : k + 1 + m' = N), Integrable fun Z => ‖retWeight N Gp Z *
      markedMarginalCast (k + 1) m' h' G w Z‖ ^ q)
    (hM2 : ∀ m' (h' : k + 2 + m' = N), Integrable fun Z => ‖retWeight N Gp Z *
      markedMarginalCast (k + 2) m' h' G w Z‖ ^ q)
    {gF pφ : Fin k → (Fin k → Phase1) → Space} {β : (Fin k → Phase1) → ℝ}
    (hβ : ∀ Z, β Z ≤ (8 * (2 + ME ^ 2) + 64 * ν) * k)
    (hcp : ∀ Z, ∑ i, ‖pφ i Z‖ ^ 2 ≤ 64 * k)
    (hI1 : Integrable (fun Z => (retWeight N Gp Z * markedMarginalCast k m h G w Z) ^ (q - 2) *
      ∑ i, ‖gF i Z‖ ^ 2))
    (hI2 : Integrable (fun Z => (retWeight N Gp Z * markedMarginalCast k m h G w Z) ^ q * β Z))
    (hI3 : ∀ i, Integrable (fun Z =>
      (q - 1) * (retWeight N Gp Z * markedMarginalCast k m h G w Z) ^ (q - 2) *
        ⟪gF i Z, retWeight N Gp Z • fluxJ ψ ζ a k m (fun z => G (castPS h z)) w Z i +
          retWeight N Gp Z • fluxC ψ ξ a b E u (fun z => G (castPS h z)) w Z i⟫ +
      (retWeight N Gp Z * markedMarginalCast k m h G w Z) ^ (q - 1) *
        ⟪pφ i Z, retWeight N Gp Z • fluxJ ψ ζ a k m (fun z => G (castPS h z)) w Z i +
          retWeight N Gp Z • fluxC ψ ξ a b E u (fun z => G (castPS h z)) w Z i⟫))
    (hI4 : Integrable (fun Z => (retWeight N Gp Z * markedMarginalCast k m h G w Z) ^ (q - 1) *
      (retWeight N Gp Z * srcS1 ψ ζ a k m (fun z => G (castPS h z)) w Z +
        retWeight N Gp Z * srcS2 ψ ζ a k m (fun z => G (castPS h z)) w Z +
        retWeight N Gp Z * omSource (fun z => G (castPS h z)) w
          (fun j y => clipTerm ψ ξ a b E (k + m) u y.1 (Fin.natAdd k j)) Z))) :
    LqAbsorbedData k N q ν (Comparison.kappa a q) (8 * (2 + ME ^ 2) + 104)
      (Comparison.fluxConst * Cw) Comparison.fluxConst (Comparison.fluxConst * Cw) (b u) A1 D
      (q * lqRHS volume ν q (fun Z => retWeight N Gp Z * markedMarginalCast k m h G w Z) gF pφ
        (fun i Z => retWeight N Gp Z • fluxJ ψ ζ a k m (fun z => G (castPS h z)) w Z i)
        (fun i Z => retWeight N Gp Z • fluxC ψ ξ a b E u (fun z => G (castPS h z)) w Z i) β
        (fun Z => retWeight N Gp Z * srcS1 ψ ζ a k m (fun z => G (castPS h z)) w Z)
        (fun Z => retWeight N Gp Z * srcS2 ψ ζ a k m (fun z => G (castPS h z)) w Z)
        (fun Z => retWeight N Gp Z * omSource (fun z => G (castPS h z)) w
          (fun j y => clipTerm ψ ξ a b E (k + m) u y.1 (Fin.natAdd k j)) Z))
      (levelNormQ N Gp q G w k ^ (1 / q)) (levelNormQ N Gp q G w (k + 1) ^ (1 / q))
      (levelNormQ N Gp q G w (k + 2) ^ (1 / q)) := by
  subst h
  exact lqAbsorbedData_level_dec hψ hξ hζ hζa hb hbpos hEc hGp0 hGpm hpq hq hν hν1 hG hGi hG0 hsym
    hwc hDwc hw0 hw hDwB hDw hD hD0 u hMk hM1 hM2 hβ hcp hI1 hI2 hI3 hI4

end Cast

section Concrete

open TerminalFieldCoulomb.Potential TerminalFieldCoulomb.Existence TerminalFieldCoulomb.Glassey

variable {ψ : Space → ℝ} {ξ : ℝ → ℝ} {ζ a : ℝ} {b : ℝ → ℝ} {E : ℝ → Space → Space}
  {p q ν ME : ℝ}

/-- `lqAbsorbedData_rate_GL` with decoupled `C_w`, `B_d`. -/
theorem lqAbsorbedData_rate_GL_dec (hψ : IsRadialMollifier ψ) (hξ : IsClipProfile ξ) (hζ : 0 < ζ)
    (hζa : ζ < a) (hb : Continuous b) (hbpos : ∀ s, 0 < b s) (hEc : Continuous (Function.uncurry E))
    (hEM : ∀ s x, ‖E s x‖ ≤ ME) (hpq : p.HolderConjugate q) (hq : 4 ≤ q)
    (hν : 0 < ν) (hν1 : ν ≤ 1) {N k m : ℕ} (h : k + m = N)
    {G : PS N → ℝ} (hG : Measurable G) (hGi : Integrable G) (hG0 : ∀ z, 0 ≤ G z)
    (hsym : ∀ (σ : Equiv.Perm (Fin N)) {f : PS N → ℝ}, Measurable f →
      (∃ c, ∀ y, |f y| ≤ c) → ∫ y, G y * f (relabel σ y) = ∫ y, G y * f y)
    {w : Phase1 → ℝ} (hwc : Continuous w) (hDwc : Continuous (fderiv ℝ w)) (hw0 : ∀ z, 0 ≤ w z)
    {Cw Bd : ℝ} (hw : ∀ z, |w z| ≤ Cw) (hDwB : ∀ z, ‖fderiv ℝ w z‖ ≤ Bd) (u : ℝ)
    {c0 c1 : ℝ} (hH1 : ContDiff ℝ 1 (markedMarginalCast k m h G w))
    (hHc : ∀ Z, ‖markedMarginalCast k m h G w Z‖ ≤ c0)
    (hDHc : ∀ Z, ‖fderiv ℝ (markedMarginalCast k m h G w) Z‖ ≤ c1)
    (hHw : Integrable fun Z => (1 + ‖Z‖) ^ (16 * k * ⌈q⌉₊ + 2 * (16 * k) + 2) *
      ‖markedMarginalCast k m h G w Z‖)
    (hDw : Integrable fun Z => (1 + ‖Z‖) ^ (16 * k * ⌈q⌉₊ + 2 * (16 * k) + 2) *
      ‖fderiv ℝ (markedMarginalCast k m h G w) Z‖)
    (hJw : ∀ i, Integrable fun Z => (1 + ‖Z‖) ^ (16 * k * ⌈q⌉₊ + 2 * (16 * k) + 2) *
      ‖fluxJ ψ ζ a k m (fun z => G (castPS h z)) w Z i‖)
    (hCw : ∀ i, Integrable fun Z => (1 + ‖Z‖) ^ (16 * k * ⌈q⌉₊ + 2 * (16 * k) + 2) *
      ‖fluxC ψ ξ a b E u (fun z => G (castPS h z)) w Z i‖)
    (hBw : Integrable fun Z => (1 + ‖Z‖) ^ (16 * k * ⌈q⌉₊ + 2 * (16 * k) + 2) *
      ‖srcS1 ψ ζ a k m (fun z => G (castPS h z)) w Z +
        srcS2 ψ ζ a k m (fun z => G (castPS h z)) w Z +
        omSource (fun z => G (castPS h z)) w
          (fun j y => clipTerm ψ ξ a b E (k + m) u y.1 (Fin.natAdd k j)) Z‖)
    (hMk : Integrable fun Z => ‖retWeight N (fun x => potentialSmooth ψ ζ x - potentialSmooth ψ a x) Z *
      markedMarginalCast k m h G w Z‖ ^ q)
    (hM1 : ∀ m' (h' : k + 1 + m' = N), Integrable fun Z =>
      ‖retWeight N (fun x => potentialSmooth ψ ζ x - potentialSmooth ψ a x) Z *
        markedMarginalCast (k + 1) m' h' G w Z‖ ^ q)
    (hM2 : ∀ m' (h' : k + 2 + m' = N), Integrable fun Z =>
      ‖retWeight N (fun x => potentialSmooth ψ ζ x - potentialSmooth ψ a x) Z *
        markedMarginalCast (k + 2) m' h' G w Z‖ ^ q) :
    LqAbsorbedData k N q ν (Comparison.kappa a q) (8 * (2 + ME ^ 2) + 104)
      (Comparison.fluxConst * Cw) Comparison.fluxConst (Comparison.fluxConst * Cw) (b u)
      (velSupA1 w) (velLpD p w)
      (∫ Z, lqA' ν (logWeight N (fun x => potentialSmooth ψ ζ x - potentialSmooth ψ a x))
        (markedMarginalCast k m h G w) (retField ψ ζ a N E u)
        (fluxJ ψ ζ a k m (fun z => G (castPS h z)) w)
        (fluxC ψ ξ a b E u (fun z => G (castPS h z)) w)
        (fun Z => srcS1 ψ ζ a k m (fun z => G (castPS h z)) w Z +
          srcS2 ψ ζ a k m (fun z => G (castPS h z)) w Z +
          omSource (fun z => G (castPS h z)) w
            (fun j y => clipTerm ψ ξ a b E (k + m) u y.1 (Fin.natAdd k j)) Z)
        (fun x => q * x ^ (q - 1)) (fun x => q * (q - 1) * x ^ (q - 2))
        (fun x => (q - 2) * x ^ q) Z)
      (levelNormQ N (fun x => potentialSmooth ψ ζ x - potentialSmooth ψ a x) q G w k ^ (1 / q))
      (levelNormQ N (fun x => potentialSmooth ψ ζ x - potentialSmooth ψ a x) q G w (k + 1) ^ (1 / q))
      (levelNormQ N (fun x => potentialSmooth ψ ζ x - potentialSmooth ψ a x) q G w (k + 2) ^
        (1 / q)) := by
  subst h
  have ha : 0 < a := hζ.trans hζa
  have hq2 : 2 ≤ q := by linarith
  have hp0 : 0 < p := hpq.pos
  obtain ⟨hGp2, hGK, hGp0, hodd⟩ := zetaPotential_weight_hyp hψ hζ hζa
  set Gp := fun x => potentialSmooth ψ ζ x - potentialSmooth ψ a x with hGpdef
  have hGpm : Measurable Gp := hGp2.continuous.measurable
  obtain ⟨BG, hGB⟩ := exists_pairPot_le hψ hζ ha
  obtain ⟨K, hK0, hK⟩ := exists_norm_kLoc_le hψ hζ ha
  have hBK : ∀ x, ‖kLoc ψ ζ a x‖ ≤ K := hK
  have hME : 0 ≤ ME := (norm_nonneg _).trans (hEM 0 0)
  have hBG : 0 ≤ BG := (hGp0 0).trans (hGB 0)
  have hφ := contDiff_logWeight (N := k + m) (k := k) hGp2 hGp0
  set φ := logWeight (k + m) Gp (k := k) with hφdef
  set H := markedMarginalCast k m rfl G w with hHdef
  have hwm : Measurable w := hwc.measurable
  have hB : ∀ z, velDerivNorm w z ≤ Bd := fun z => (velDerivNorm_le w z).trans (hDwB z)
  have hD := lintegral_velGrad_le_velLpD hp0 hB
  have hDw' : ∀ z, velDerivNorm w z ≤ velSupA1 w := velDerivNorm_le_velSupA1 hB
  have hee : ∀ Z, Real.exp (φ Z) = retWeight (k + m) Gp Z := exp_logWeight hGp0
  have hFe : expWt φ H = fun Z => retWeight (k + m) Gp Z * H Z :=
    funext fun Z => by simp only [expWt, hee]
  -- measurability of the weighted fluxes
  have hpair : Measurable fun Z : Fin k → Phase1 => (u, Z) := measurable_const.prodMk measurable_id
  have hPJ : ∀ i, AEStronglyMeasurable (fun Z => Real.exp (φ Z) •
      fluxJ ψ ζ a k m (fun z => G (castPS rfl z)) w Z i) := fun i => by
    simp only [hee]
    exact (memLp_fluxJ_level hψ hζ hζa hGp0 hGpm hpq hq hG hwm hw hM1 i).aestronglyMeasurable
  have hPC : ∀ i, AEStronglyMeasurable (fun Z => Real.exp (φ Z) •
      fluxC ψ ξ a b E u (fun z => G (castPS rfl z)) w Z i) := fun i => by
    simp only [hee]
    exact ((measurable_retWeight hGpm).smul ((measurable_fluxC_joint (Gc := fun _ => G)
      (wc := fun _ => w) (sc := fun _ => u) hξ hψ ha hb hbpos hEc continuous_const
      (hG.comp measurable_snd) (hwm.comp measurable_snd) i).comp hpair)).aestronglyMeasurable
  have hS1m := (memLp_srcS1_level hψ hζ hζa hGp0 hGpm hpq hq hG hGi hG0 hwm hw hDw' hM1).aestronglyMeasurable
  have hS2m := (memLp_srcS2_level hψ hζ hζa hGp0 hGpm hpq hq hG hGi hG0 hwm hw hDw' hD hM2).aestronglyMeasurable
  have hS3meas : Measurable fun Z => omSource (fun z => G (castPS rfl z)) w
      (fun j y => clipTerm ψ ξ a b E (k + m) u y.1 (Fin.natAdd k j)) Z :=
    (measurable_omSource_joint (Gc := fun _ => G) (wc := fun _ => w) (sc := fun _ => u) hξ hψ
      ha hb hbpos hEc continuous_const (hG.comp measurable_snd) (hwm.comp measurable_snd)
      (hDwc.comp continuous_snd)).comp hpair
  have hS3m : AEStronglyMeasurable fun Z => retWeight (k + m) Gp Z *
      omSource (fun z => G (castPS rfl z)) w
        (fun j y => clipTerm ψ ξ a b E (k + m) u y.1 (Fin.natAdd k j)) Z :=
    ((measurable_retWeight hGpm).mul hS3meas).aestronglyMeasurable
  have hPB : AEStronglyMeasurable fun Z => Real.exp (φ Z) *
      (srcS1 ψ ζ a k m (fun z => G (castPS rfl z)) w Z +
        srcS2 ψ ζ a k m (fun z => G (castPS rfl z)) w Z +
        omSource (fun z => G (castPS rfl z)) w
          (fun j y => clipTerm ψ ξ a b E (k + m) u y.1 (Fin.natAdd k j)) Z) := by
    simp only [hee, mul_add]
    exact (hS1m.add hS2m).add hS3m
  have hrfc : Continuous (retField ψ ζ a (k + m) E u (k := k)) :=
    (continuous_retField hψ hζ ha hEc).comp (continuous_const.prodMk continuous_id)
  obtain ⟨hI1, hI2, hI3, hI4⟩ := integrable_lqRHS_pieces (ν := ν) (q := q) hν.le hq2
    (n := 16 * k) (A := (2 + 2 * k * BG) ^ (8 * k)) (L := 32 * k + 32 * (k : ℝ) ^ 2 * K)
    (R := 1 + ME + k * K) (M := 48 * k) (by positivity) (by positivity) (by positivity)
    (by positivity) hφ (fun Z => by rw [hee]; exact retWeight_le_poly hGp0 hGB Z)
    (norm_fderiv_logWeight_le_lin hGp2 hGK hGp0 hBK)
    (abs_velLap_logWeight_le hGp2 hGK hGp0) hH1
    (fun Z => markedMarginal_nonneg k m hG0 hw0 Z) hHc hDHc hrfc
    (fun Z => norm_retField_le hEM hBK u Z) hPJ hPC hPB hHw hDw hJw hCw hBw
  have hF0 : ∀ Z, 0 ≤ expWt φ H Z := fun Z =>
    mul_nonneg (Real.exp_pos _).le (markedMarginal_nonneg k m hG0 hw0 Z)
  have hS : ∀ Z, Real.exp (φ Z) * (srcS1 ψ ζ a k m (fun z => G (castPS rfl z)) w Z +
        srcS2 ψ ζ a k m (fun z => G (castPS rfl z)) w Z +
        omSource (fun z => G (castPS rfl z)) w
          (fun j y => clipTerm ψ ξ a b E (k + m) u y.1 (Fin.natAdd k j)) Z) =
      retWeight (k + m) Gp Z * srcS1 ψ ζ a k m (fun z => G (castPS rfl z)) w Z +
        retWeight (k + m) Gp Z * srcS2 ψ ζ a k m (fun z => G (castPS rfl z)) w Z +
        retWeight (k + m) Gp Z * omSource (fun z => G (castPS rfl z)) w
          (fun j y => clipTerm ψ ξ a b E (k + m) u y.1 (Fin.natAdd k j)) Z := fun Z => by
    rw [hee]; ring
  have hI4' : Integrable fun Z => expWt φ H Z ^ (q - 1) *
      (retWeight (k + m) Gp Z * srcS1 ψ ζ a k m (fun z => G (castPS rfl z)) w Z +
        retWeight (k + m) Gp Z * srcS2 ψ ζ a k m (fun z => G (castPS rfl z)) w Z +
        retWeight (k + m) Gp Z * omSource (fun z => G (castPS rfl z)) w
          (fun j y => clipTerm ψ ξ a b E (k + m) u y.1 (Fin.natAdd k j)) Z) :=
    hI4.congr (ae_of_all _ fun Z => by simp only [hS Z])
  have hbr := integral_lqRHSDens (μ := volume) (ν := ν) hI1 hI2 hI3 hI4'
  have hbr' := (integral_congr_ae (μ := volume) (ae_of_all _ fun Z => lqA'_eq_q_lqRHSDens (ν := ν) hq2
      φ H (retField ψ ζ a (k + m) E u) (fluxJ ψ ζ a k m (fun z => G (castPS rfl z)) w)
      (fluxC ψ ξ a b E u (fun z => G (castPS rfl z)) w)
      (fun Z => srcS1 ψ ζ a k m (fun z => G (castPS rfl z)) w Z +
        srcS2 ψ ζ a k m (fun z => G (castPS rfl z)) w Z +
        omSource (fun z => G (castPS rfl z)) w
          (fun j y => clipTerm ψ ξ a b E (k + m) u y.1 (Fin.natAdd k j)) Z)
      (fun Z => retWeight (k + m) Gp Z * srcS1 ψ ζ a k m (fun z => G (castPS rfl z)) w Z)
      (fun Z => retWeight (k + m) Gp Z * srcS2 ψ ζ a k m (fun z => G (castPS rfl z)) w Z)
      (fun Z => retWeight (k + m) Gp Z * omSource (fun z => G (castPS rfl z)) w
          (fun j y => clipTerm ψ ξ a b E (k + m) u y.1 (Fin.natAdd k j)) Z)
      Z (hF0 Z) (hS Z))).trans ((integral_const_mul q _).trans (congrArg (q * ·) hbr))
  rw [hbr']
  rw [hFe] at hI1 hI2 hI3 hI4' ⊢
  simp only [hee] at hI3 ⊢
  have hβ : ∀ Z, lqBracket ν q φ (retField ψ ζ a (k + m) E u) Z ≤
      (8 * (2 + ME ^ 2) + 64 * ν) * k := fun Z => by
    simpa only [lqBracket, velSlot, LinearIsometryEquiv.norm_map, velBasis] using
      weightBracket_le (N := k + m) hGp2 hGK hGp0 hodd (hEM u) hν.le hq2 Z
  have hcp : ∀ Z, ∑ i, ‖velSlot (fderiv ℝ φ Z) i‖ ^ 2 ≤ 64 * k := fun Z => by
    simpa only [velSlot, LinearIsometryEquiv.norm_map] using
      sum_norm_sq_velGrad_logWeight_le (N := k + m) hGp2 hGK hGp0 Z
  exact lqAbsorbedData_level_cast_dec (ME := ME) hψ hξ hζ hζa hb hbpos hEc hGp0 hGpm hpq hq hν hν1 rfl
    hG hGi hG0 hsym hwc hDwc hw0 hw hDwB hDw' hD (velLpD_nonneg p w) u hMk hM1 hM2 hβ hcp
    hI1 hI2 hI3 hI4'

end Concrete


section System

open TerminalFieldCoulomb.Potential TerminalFieldCoulomb.Existence TerminalFieldCoulomb.Glassey
open scoped NNReal

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ mΩ}
  {ψ : Space → ℝ} {ξ : ℝ → ℝ} {ζ a : ℝ} {b : ℝ → ℝ} {E : ℝ → Space → Space} {ν ME : ℝ}

/-- **`hdat` with decoupled mark bounds** (the corresponding source passage, A62): `lqAbsorbedData_levelRate_GL` with
`|w| ≤ B` and `‖Dw‖ ≤ B_d`; the constants `C_d = 8(2 + M_E²) + 104`, `C_J = C_{S2} = C_flux B`,
`C_{S1} = C_flux` do not involve `B_d`. -/
theorem lqAbsorbedData_levelRate_GL_dec [IsProbabilityMeasure P] {N : ℕ}
    {W W' : ℝ≥0 → Ω → Fin N × Fin 3 → ℝ}
    (hW' : HRS.IsBrownianFiltration P ℱ W') (hae : ∀ᵐ ω ∂P, ∀ t, W' t ω = W t ω)
    (hψ : IsRadialMollifier ψ) (hξ : IsClipProfile ξ) (hζ : 0 < ζ) (hζa : ζ < a)
    (hb : Continuous b) (hbpos : ∀ s, 0 < b s) {DE : ℝ → Space → Space →L[ℝ] Space}
    (hE : IsC1SpaceField E DE) (hEM : ∀ s x, ‖E s x‖ ≤ ME)
    {D2E : ℝ → Space → Space →L[ℝ] (Space →L[ℝ] Space)}
    (hE2 : ∀ t x, HasFDerivAt (DE t) (D2E t x) x)
    (hD2Ec : Continuous (uncurry D2E)) {BE₁ BE₂ : ℝ} (hBE₁ : ∀ t x, ‖DE t x‖ ≤ BE₁)
    (hBE₂ : ∀ t x, ‖D2E t x‖ ≤ BE₂)
    {Y₀ : Ω → PS N} (hY₀ : ∀ t : ℝ, Measurable[ℱ t] Y₀) {Y : ℝ → Ω → PS N}
    (hY : HRS.IsAdditiveSDESolution P ℱ W (zetaAuxDrift ψ ξ ζ a b E N)
      (noiseVec N ν) Y₀ (fun _ => ⊤) Y)
    {G₀ : PS N → ℝ} (hG₀ : ContDiff ℝ 2 G₀) (hG₀s : HasCompactSupport G₀)
    (hlaw : P.map Y₀ = volume.withDensity fun y => ENNReal.ofReal (G₀ y))
    (hG₀σ : ∀ (σ : Equiv.Perm (Fin N)) y, G₀ (relabel σ y) = G₀ y) {T : ℝ} (hT : 0 < T)
    (Ψ : ℝ → Ω → PS N ≃ₜ PS N)
    (hΨ : ∀ t, 0 ≤ t → ∀ ω y, Ψ t ω (HRS.picardLim (zetaAuxDrift ψ ξ ζ a b E N)
        (noiseVec N ν) (fun s => W' s ω) y t) = y)
    (hjm : ∀ t, 0 ≤ t → Measurable fun p : Ω × PS N => Ψ t p.1 p.2)
    (h0 : ∀ s z, 0 ≤ auxDens P G₀ Ψ s z)
    (hmass : ∀ s, 0 ≤ s → Measurable (auxDens P G₀ Ψ s) ∧ Integrable (auxDens P G₀ Ψ s) ∧
        ∫ z, auxDens P G₀ Ψ s z = 1)
    (hdens : ∀ s, 0 ≤ s → ∀ h : PS N → ℝ, Measurable h → (∃ c, ∀ y, |h y| ≤ c) →
        ∫ ω, h (Y s ω) ∂P = ∫ z, auxDens P G₀ Ψ s z * h z)
    {w : ℝ → Phase1 → ℝ} (hw : HRS.IsC12On T univ w)
    (hw0 : ∀ s ∈ Icc 0 T, ∀ z, 0 ≤ w s z) {B Bd : ℝ} (hwB : ∀ s ∈ Icc 0 T, ∀ z, |w s z| ≤ B)
    (hDwB : ∀ s ∈ Icc 0 T, ∀ z, ‖fderiv ℝ (w s) z‖ ≤ Bd)
    {p q : ℝ} (hpq : p.HolderConjugate q) (hq : 4 ≤ q) (hν : 0 < ν) (hν1 : ν ≤ 1)
    {k : ℕ} (hk : k ≤ N) {r : ℝ} (hr : r ∈ Icc 0 T) :
    LqAbsorbedData k N q ν (Comparison.kappa a q) (8 * (2 + ME ^ 2) + 104)
      (Comparison.fluxConst * B) Comparison.fluxConst (Comparison.fluxConst * B) (b r)
      (velSupA1 (w r)) (velLpD p (w r))
      (lqLevelRate P G₀ Ψ T w q ν ψ ξ ζ a b E k r)
      (levelNormQ N (fun x => potentialSmooth ψ ζ x - potentialSmooth ψ a x) q
        (auxDens P G₀ Ψ r) (w r) k ^ (1 / q))
      (levelNormQ N (fun x => potentialSmooth ψ ζ x - potentialSmooth ψ a x) q
        (auxDens P G₀ Ψ r) (w r) (k + 1) ^ (1 / q))
      (levelNormQ N (fun x => potentialSmooth ψ ζ x - potentialSmooth ψ a x) q
        (auxDens P G₀ Ψ r) (w r) (k + 2) ^ (1 / q)) := by
  have ha : 0 < a := hζ.trans hζa
  have hwM : ∀ s ∈ Icc 0 T, ∀ z, |w s z| ≤ max B Bd := fun s hs z =>
    (hwB s hs z).trans (le_max_left _ _)
  have hDwM : ∀ s ∈ Icc 0 T, ∀ z, ‖fderiv ℝ (w s) z‖ ≤ max B Bd := fun s hs z =>
    (hDwB s hs z).trans (le_max_right _ _)
  have hq1 : (1 : ℝ) ≤ q := by linarith
  have hkm : k + (N - k) = N := Nat.add_sub_cancel' hk
  have hwm : ∀ s ∈ Icc 0 T, Measurable (w s) := fun s hs =>
    (isC12On_continuous_slice hw hs).measurable
  have hrate : lqLevelRate P G₀ Ψ T w q ν ψ ξ ζ a b E k r =
      ∫ x, lqACast k (N - k) hkm P G₀ Ψ T w (fun x => potentialSmooth ψ ζ x - potentialSmooth ψ a x)
        q ν ψ ξ ζ a b E r x := by
    simp only [lqLevelRate, hk, ↓reduceDIte]
  rw [hrate]
  simp only [lqACast, tclamp_eq hr]
  set pw := 16 * k * ⌈q⌉₊ + 2 * (16 * k) + 2
  obtain ⟨c₀, c₁, c₂, d₀, d₁, d₂, hH⟩ := markedMarginal_unif_clamped (P := P) k (N - k) hkm hW' hψ hξ hζ ha
    hb hbpos hE hE2 hD2Ec hBE₁ hBE₂ hEM ν hG₀ hG₀s hT.le Ψ hΨ hjm hwm hwB pw
  obtain ⟨dJ, dC, dB, hF⟩ := flux_polyWeight_unif_cast k (N - k) hkm hW' hae hψ hξ hζ ha hb hbpos hE hEM
    ν hY₀ hY hG₀ hG₀s hlaw hG₀σ hT.le Ψ hΨ hjm h0 hmass hdens hw hw0 hwM hDwM pw
  obtain ⟨h1, h2, h3, -, h5, h6, -⟩ := hH r
  obtain ⟨hJ, hC, hBs⟩ := hF r
  rw [tclamp_eq hr] at h1 h2 h3 h5 h6 hJ hC hBs
  have hHw := integrable_polyWeight_of_lintegral_le h1.continuous.aestronglyMeasurable
    (le_max_right d₀ 0) (h5.trans (ENNReal.ofReal_le_ofReal (le_max_left _ _)))
  have hDw := integrable_polyWeight_of_lintegral_le
    (h1.continuous_fderiv (by norm_num)).aestronglyMeasurable
    (le_max_right d₁ 0) (h6.trans (ENNReal.ofReal_le_ofReal (le_max_left _ _)))
  have hsym : ∀ (σ : Equiv.Perm (Fin N)) {f : PS N → ℝ}, Measurable f →
      (∃ c, ∀ y, |f y| ≤ c) → ∫ y, auxDens P G₀ Ψ r y * f (relabel σ y) =
        ∫ y, auxDens P G₀ Ψ r y * f y := fun σ f hf ⟨c, hc⟩ =>
    zetaAux_density_relabel hW' hae hψ hξ hζ ha hb hbpos hE.toIsLipSpaceField (hY₀ 0) hY
      hG₀.continuous.measurable hlaw hG₀σ hr.1 (hdens r hr.1) σ hf hc
  have hM := integrable_levelWeight_rpow_GL hW' hae hψ hξ hζ hζa hb hbpos hE hEM hE2 hD2Ec hBE₁
    hBE₂ hY₀ hY hG₀ hG₀s hlaw hG₀σ hT Ψ hΨ hjm h0 hmass hdens hw hw0 hwM hDwM hq1 hr
  exact lqAbsorbedData_rate_GL_dec hψ hξ hζ hζa hb hbpos hE.continuous hEM hpq hq hν hν1 hkm
    (hmass r hr.1).1 (hmass r hr.1).2.1 (h0 r) hsym (isC12On_continuous_slice hw hr)
    (isC12On_continuous_fderiv_slice hw hr) (hw0 r hr) (hwB r hr) (hDwB r hr) r
    (h1.of_le (by norm_num)) h2 h3 hHw.1 hDw.1 (fun i => (hJ i).1) (fun i => (hC i).1) hBs.1
    (hM k (N - k) hkm) (hM (k + 1)) (hM (k + 2))

end System

end TerminalFieldCoulomb.Hierarchy
