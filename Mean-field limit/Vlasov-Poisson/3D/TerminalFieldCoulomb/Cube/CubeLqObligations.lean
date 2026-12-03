import Mathlib
import TerminalFieldCoulomb.Cube.CubeLqRegularAbs
import TerminalFieldCoulomb.Cube.CubeLqJointMeas
import TerminalFieldCoulomb.Cube.CubeLqSrcMeas
import TerminalFieldCoulomb.Cube.CubeConcreteAll
import TerminalFieldCoulomb.Hierarchy.LqInstance

/-!
# Abstract smooth-data regularity and joint-measurability obligations of the cube `L^q` identity
(A75 items 1 and 2)

`cube_obligations_of`: abstract form (generic `G`, profile `g`, mark `cubeExpMark d m0 g`) of the
obligations `hHc`, `hHd`, `hH2`, `hJm`, `hCm`, `hS1`, `hS2`, `hS3` for the clamped families
`cubeHc, cubeJc, cubeCc, cubeS1c, cubeS2c, cubeS3c`.
-/

set_option linter.unusedSectionVars false

namespace TerminalFieldCoulomb.Cube

open Set Function Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal RealInnerProductSpace
open TerminalFieldCoulomb.Hierarchy TerminalFieldCoulomb.Existence TerminalFieldCoulomb.Glassey
  TerminalFieldCoulomb.Potential TerminalFieldCoulomb.Prescribed

universe u

/-- The clamped exponential-mark source is jointly continuous. -/
theorem continuous_cubeExpSrc_clamped {T : ℝ} (hT : 0 ≤ T) {g : ℝ → Phase1 → ℝ}
    (hg : HRS.IsC12On T univ g) (ν d m0 : ℝ) :
    Continuous fun p : ℝ × Phase1 => cubeExpSrc ν d m0 g (tclamp T p.1) p.2 := by
  have hcm : Continuous fun p : ℝ × Phase1 => (tclamp T p.1, p.2) :=
    ((continuous_tclamp T).comp continuous_fst).prodMk continuous_snd
  have hmem : ∀ p : ℝ × Phase1, (tclamp T p.1, p.2) ∈ Icc 0 T ×ˢ (univ : Set Phase1) :=
    fun p => ⟨tclamp_mem hT _, mem_univ _⟩
  have hDg : Continuous fun p : ℝ × Phase1 => fderiv ℝ (g (tclamp T p.1)) p.2 :=
    hg.cont_fderiv.comp_continuous hcm hmem
  have hwc : Continuous fun p : ℝ × Phase1 => cubeExpMark d m0 g (tclamp T p.1) p.2 :=
    (continuous_cubeExpMark hg).comp_continuous hcm hmem
  unfold cubeExpSrc
  refine (continuous_const.mul (continuous_finsetSum _ fun c _ => ?_)).mul hwc
  exact (hDg.clm_apply continuous_const).pow 2


section Abstract

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {k m : ℕ} {ψ : Space → ℝ} {ξ : ℝ → ℝ}
  {ζ a : ℝ} {b : ℝ → ℝ} {E : ℝ → Space → Space} {ν T d m0 : ℝ} {g : ℝ → Phase1 → ℝ}

set_option maxHeartbeats 1600000 in
/-- **Abstract form of the smooth-data obligations**: for an abstract density `G`, profile `g`
(`w = cubeExpMark d m0 g`), the regularity and joint-measurability obligations follow from joint
measurability of `G` at the clamped time, weighted weak continuity data and uniform `C²` slice
bounds. -/
theorem cube_obligations_of [IsProbabilityMeasure P]
    (hψ : IsRadialMollifier ψ) (hξ : IsClipProfile ξ) (hζ : 0 < ζ) (ha : 0 < a)
    (hb : Continuous b) (hbpos : ∀ s, 0 < b s) (hE : Continuous (uncurry E)) (hT : 0 < T)
    (hgC : HRS.IsC12On T univ g) {G : ℝ → PS (k + m) → ℝ}
    (hGcm : Measurable fun q : ℝ × PS (k + m) => G (tclamp T q.1) q.2)
    {Y : ℝ → Ω → PS (k + m)} (hYm : ∀ s, 0 ≤ s → Measurable (Y s))
    (hYc : ∀ ω, ContinuousOn (fun s => Y s ω) (Icc 0 T))
    {V : ℝ → PS (k + m) → ℝ} {c₀ : ℝ} (hVm : Measurable (uncurry V))
    (hV0 : ∀ σ ∈ Icc 0 T, ∀ y, |V σ y| ≤ c₀)
    (hGi : ∀ s ∈ Icc 0 T, Integrable (G s))
    (hdens : ∀ s ∈ Icc 0 T, ∀ h : PS (k + m) → ℝ, Measurable h → (∃ c, ∀ y, |h y| ≤ c) →
      ∫ ω, h (Y s ω) * Real.exp (-d * ∫ σ in (0 : ℝ)..s, V σ (Y σ ω)) ∂P =
        ∫ z, G s z * h z)
    {Bw : ℝ} (hwB : ∀ s ∈ Icc 0 T, ∀ z, |cubeExpMark d m0 g s z| ≤ Bw) {c₁ c₂ : ℝ}
    (hH2 : ∀ s ∈ Icc (0 : ℝ) T, ContDiff ℝ 2 (markedMarginal k m (G s) (cubeExpMark d m0 g s)))
    (h1 : ∀ s ∈ Icc (0 : ℝ) T,
      ∀ Zk, ‖fderiv ℝ (markedMarginal k m (G s) (cubeExpMark d m0 g s)) Zk‖ ≤ c₁)
    (h2 : ∀ s ∈ Icc (0 : ℝ) T,
      ∀ Zk, ‖fderiv ℝ (fderiv ℝ (markedMarginal k m (G s) (cubeExpMark d m0 g s))) Zk‖ ≤ c₂) :
    ((∀ s, ContDiff ℝ 2 (cubeHc k m T G (cubeExpMark d m0 g) s)) ∧
    Continuous (uncurry (cubeHc k m T G (cubeExpMark d m0 g))) ∧
    Continuous (fun q : ℝ × (Fin k → Phase1) =>
      fderiv ℝ (cubeHc k m T G (cubeExpMark d m0 g) q.1) q.2)) ∧
    (∀ i, Measurable fun q : ℝ × (Fin k → Phase1) =>
      cubeJc ψ ζ a k m T G (cubeExpMark d m0 g) q.1 q.2 i) ∧
    (∀ i, Measurable fun q : ℝ × (Fin k → Phase1) =>
      cubeCc ψ ξ a b E k m T G (cubeExpMark d m0 g) q.1 q.2 i) ∧
    (Measurable fun q : ℝ × (Fin k → Phase1) =>
      cubeS1c ψ ζ a k m T G (cubeExpMark d m0 g) q.1 q.2) ∧
    (Measurable fun q : ℝ × (Fin k → Phase1) =>
      cubeS2c ψ ζ a k m T G (cubeExpMark d m0 g) q.1 q.2) ∧
    (Measurable fun q : ℝ × (Fin k → Phase1) =>
      cubeS3c ψ ξ a b E d g k m T G (cubeExpMark d m0 g) (cubeExpSrc ν d m0 g) q.1 q.2) := by
  have hclm : ∀ r, tclamp T r ∈ Icc 0 T := tclamp_mem hT.le
  have hclc : Continuous (tclamp T) := continuous_tclamp T
  have hcm : Continuous fun p : ℝ × Phase1 => (tclamp T p.1, p.2) :=
    (hclc.comp continuous_fst).prodMk continuous_snd
  have hmem : ∀ p : ℝ × Phase1, (tclamp T p.1, p.2) ∈ Icc 0 T ×ˢ (univ : Set Phase1) :=
    fun p => ⟨hclm _, mem_univ _⟩
  have hGm : ∀ s ∈ Icc 0 T, Measurable (G s) := fun s hs => by
    have := hGcm.comp ((measurable_const (a := s)).prodMk measurable_id)
    simpa [tclamp_eq hs, Function.comp_def] using this
  have hwgw : HRS.IsC12On T univ (cubeExpMark d m0 g) := isC12On_cubeExpMark hT hgC
  have hwcc : Continuous fun p : ℝ × Phase1 => cubeExpMark d m0 g (tclamp T p.1) p.2 :=
    hwgw.cont.comp_continuous hcm hmem
  have hDwcc : Continuous fun p : ℝ × Phase1 => fderiv ℝ (cubeExpMark d m0 g (tclamp T p.1)) p.2 :=
    hwgw.cont_fderiv.comp_continuous hcm hmem
  have hDgc : Continuous fun p : ℝ × Phase1 => fderiv ℝ (g (tclamp T p.1)) p.2 :=
    hgC.cont_fderiv.comp_continuous hcm hmem
  refine ⟨cubeHc_regular_of (P := P) k m hT.le (B := Bw) (c₀ := c₀) (d := d) hYm hYc hVm hV0
    hGm hGi hdens hwgw hwB hH2 h1 h2, fun i => ?_, fun i => ?_, ?_, ?_, ?_⟩
  · exact meas_fluxJ_gen hψ hζ ha m (Gc := fun r => G (tclamp T r))
      (wc := fun r => cubeExpMark d m0 g (tclamp T r)) hGcm hwcc.measurable i
  · exact measurable_fluxC_joint (Gc := fun r => G (tclamp T r))
      (wc := fun r => cubeExpMark d m0 g (tclamp T r)) hξ hψ ha hb hbpos hE hclc hGcm hwcc.measurable i
  · exact meas_srcS1_gen hψ hζ ha m (Gc := fun r => G (tclamp T r))
      (wc := fun r => cubeExpMark d m0 g (tclamp T r)) hGcm hwcc.measurable hDwcc
  · exact meas_srcS2_gen hψ hζ ha m (Gc := fun r => G (tclamp T r))
      (wc := fun r => cubeExpMark d m0 g (tclamp T r)) hGcm hwcc.measurable hDwcc
  · exact measurable_cubeS3_joint (Gc := fun r => G (tclamp T r))
      (wc := fun r => cubeExpMark d m0 g (tclamp T r)) hξ hψ ha hb hbpos hE hclc hGcm hwcc.measurable hDgc d
      (Sc := fun r => cubeExpSrc ν d m0 g (tclamp T r))
      (continuous_cubeExpSrc_clamped hT.le hgC ν d m0).measurable

end Abstract

end TerminalFieldCoulomb.Cube
