import Mathlib
import TerminalFieldCoulomb.Cube.CubeMarkedEqPre

/-!
# The cube level-`k` weak equation for the exponential mark `w = e^{d(g-m)}` (the corresponding source passage)

`cube_marked_eq_weak_exp` instantiates `cube_marked_eq_weak_pre` with `w = cubeExpMark d m g`,
`S = cubeExpSrc ν d m g = ν d² |∇_v g|² w` and a time-independent compactly supported `C²`
retained test: the result is the equation in the `hweak` shape of `LqGeneralIdentity` with the
fluxes `preJ`, `fluxC` and sources `omSource markRet`, `omSource markOm`, `cubeCompSrc`,
`cubeDiffSrc` (not yet symmetrized into `fluxJ`, `srcS1`, `srcS2`).
-/

namespace TerminalFieldCoulomb.Cube

open Set Function Filter Topology MeasureTheory
open TerminalFieldCoulomb.Hierarchy TerminalFieldCoulomb.Potential TerminalFieldCoulomb.Existence
  TerminalFieldCoulomb.Glassey

theorem norm_velUnit1_le (c : Fin 3) : ‖velUnit1 c‖ ≤ 1 := by
  simp [velUnit1, Prod.norm_def]

variable {k m : ℕ} {ψ : Space → ℝ} {ξ : ℝ → ℝ} {ζ a : ℝ} {b : ℝ → ℝ} {E : ℝ → Space → Space}
  {ν T : ℝ} {g : ℝ → Phase1 → ℝ}

/-- **Bounds and continuity of the exponential mark and its source.** -/
theorem cubeExpMark_bounds (hT : 0 < T) (hν : 0 ≤ ν) (hg : HRS.IsC12On T univ g) {Bg : ℝ}
    (hgB : ∀ s ∈ Icc 0 T, ∀ z, |g s z| ≤ Bg) (hDgB : ∀ s ∈ Icc 0 T, ∀ z, ‖fderiv ℝ (g s) z‖ ≤ Bg)
    (d m0 : ℝ) :
    ∃ B BS : ℝ, (∀ s ∈ Icc 0 T, ∀ z, |cubeExpMark d m0 g s z| ≤ B) ∧
      (∀ s ∈ Icc 0 T, ∀ z, ‖fderiv ℝ (cubeExpMark d m0 g s) z‖ ≤ B) ∧
      (∀ s ∈ Icc 0 T, ∀ z, |cubeExpSrc ν d m0 g s z| ≤ BS) ∧
      (∀ s ∈ Icc 0 T, Continuous (cubeExpSrc ν d m0 g s)) := by
  set Bw := Real.exp (|d| * (Bg + |m0|)) with hBw
  have hBg0 : 0 ≤ Bg := (norm_nonneg _).trans (hDgB 0 ⟨le_rfl, hT.le⟩ 0)
  have hw : ∀ s ∈ Icc 0 T, ∀ z, |cubeExpMark d m0 g s z| ≤ Bw := fun s hs z => by
    rw [cubeExpMark, abs_of_pos (Real.exp_pos _), hBw]
    refine Real.exp_le_exp.2 ?_
    calc d * (g s z - m0) ≤ |d * (g s z - m0)| := le_abs_self _
      _ = |d| * |g s z - m0| := abs_mul _ _
      _ ≤ |d| * (Bg + |m0|) := mul_le_mul_of_nonneg_left
          ((abs_sub _ _).trans (add_le_add (hgB s hs z) le_rfl)) (abs_nonneg _)
  have hBw0 : 0 ≤ Bw := (Real.exp_pos _).le
  have hX : 0 ≤ |d| * Bw * Bg := mul_nonneg (mul_nonneg (abs_nonneg d) hBw0) hBg0
  refine ⟨Bw + |d| * Bw * Bg, ν * d ^ 2 * (3 * Bg ^ 2) * Bw, ?_, ?_, ?_, ?_⟩
  · exact fun s hs z => (hw s hs z).trans (by linarith)
  · intro s hs z
    rw [fderiv_cubeExpMark hg hs, norm_smul, Real.norm_eq_abs, abs_mul]
    have h3 : |d| * |cubeExpMark d m0 g s z| * ‖fderiv ℝ (g s) z‖ ≤ |d| * Bw * Bg :=
      mul_le_mul (mul_le_mul_of_nonneg_left (hw s hs z) (abs_nonneg _)) (hDgB s hs z)
        (norm_nonneg _) (mul_nonneg (abs_nonneg _) hBw0)
    linarith
  · intro s hs z
    unfold cubeExpSrc
    rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : 0 ≤ ν * d ^ 2)]
    refine mul_le_mul (mul_le_mul_of_nonneg_left ?_ (by positivity)) (hw s hs z) (abs_nonneg _)
      (by positivity)
    rw [abs_of_nonneg (Finset.sum_nonneg fun c _ => sq_nonneg _)]
    calc _ ≤ ∑ _c : Fin 3, Bg ^ 2 := Finset.sum_le_sum fun c _ => by
          have h1 : |fderiv ℝ (g s) z (velUnit1 c)| ≤ Bg := by
            rw [← Real.norm_eq_abs]
            refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
            calc _ ≤ Bg * 1 := mul_le_mul (hDgB s hs z) (norm_velUnit1_le c) (norm_nonneg _) hBg0
              _ = Bg := mul_one _
          rw [← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) h1 2
      _ = 3 * Bg ^ 2 := by simp
  · intro s hs
    have hDc := isC12On_continuous_fderiv_slice hg hs
    have hwc := isC12On_continuous_slice (isC12On_cubeExpMark (d := d) (m := m0) hT hg) hs
    unfold cubeExpSrc
    refine (continuous_const.mul (continuous_finsetSum _ fun c _ => ?_)).mul hwc
    exact (isBoundedBilinearMap_apply.continuous.comp (hDc.prodMk continuous_const)).pow 2

/-- **The cube level-`k` weak marked equation** for `w = e^{d(g−m0)}` (the corresponding source passage), in the shape of
`hweak` of `LqGeneralIdentity` (retained test `ψt` time independent, `C²`, compactly supported),
before symmetrization of the fluxes and pair sources.  `hforward` is the forward equation of the
path-weighted density `G` with scalar potential `Vp = −d ∑ c_j · ∇_v g_j`
(`pathWeighted_forward_eq_concrete`). -/
theorem cube_marked_eq_weak_exp
    (hψ : IsRadialMollifier ψ) (hξ : IsClipProfile ξ) (hζ : 0 < ζ) (ha : 0 < a)
    (hb : Continuous b) (hbpos : ∀ s, 0 < b s) (hE : Continuous (uncurry E)) {ME : ℝ}
    (hEM : ∀ s x, ‖E s x‖ ≤ ME) (hν : 0 ≤ ν) (hT : 0 < T) {d : ℝ} (m0 : ℝ)
    (G Vp : ℝ → PS (k + m) → ℝ)
    (hforward : ∀ f : ℝ → PS (k + m) → ℝ, HRS.IsC12On T univ f → ∀ {C : ℝ},
      (∀ t ∈ Icc 0 T, ∀ y, |f t y| ≤ C) → (∀ t ∈ Icc 0 T, ∀ y, ‖fderiv ℝ (f t) y‖ ≤ C) →
      (∀ t ∈ Icc 0 T, ∀ y, |genDrift T f (zetaAuxDrift ψ ξ ζ a b E (k + m))
        (noiseVec (k + m) ν) t y| ≤ C) → ∀ {t : ℝ}, t ∈ Icc 0 T →
      ∫ z, G t z * f t z = (∫ z, G 0 z * f 0 z) +
        ∫ s in Icc 0 t, ∫ z, G s z * (genDrift T f (zetaAuxDrift ψ ξ ζ a b E (k + m))
          (noiseVec (k + m) ν) s z - d * Vp s z * f s z))
    (hGi : ∀ s ∈ Icc 0 T, Integrable (G s))
    (hg : HRS.IsC12On T univ g) (hbw : IsBackwardSol T ν E g) {Bg : ℝ}
    (hgB : ∀ s ∈ Icc 0 T, ∀ z, |g s z| ≤ Bg) (hDgB : ∀ s ∈ Icc 0 T, ∀ z, ‖fderiv ℝ (g s) z‖ ≤ Bg)
    (hVp : ∀ s ∈ Icc 0 T, ∀ y, Vp s y = ∑ j : Fin (k + m), fderiv ℝ (g s) (y.1 j, y.2 j)
      ((0 : Space), clipTerm ψ ξ a b E (k + m) s y.1 j))
    {ψt : (Fin k → Phase1) → ℝ} (hψt : ContDiff ℝ 2 ψt) (hψc : HasCompactSupport ψt)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    ∫ Z, ψt Z * markedMarginal k m (G t) (cubeExpMark d m0 g t) Z =
      (∫ Z, ψt Z * markedMarginal k m (G 0) (cubeExpMark d m0 g 0) Z) +
        ∫ s in Icc 0 t,
          ((∫ Z, retGen T ν (fun _ => ψt) ψ ζ a (k + m) E s Z *
              markedMarginal k m (G s) (cubeExpMark d m0 g s) Z) +
            (∑ i, ∫ Z, fderiv ℝ ψt Z (vIn i (preJ ψ ζ a (G s) (cubeExpMark d m0 g s) Z i))) +
            (∑ i, ∫ Z, fderiv ℝ ψt Z
              (vIn i (fluxC ψ ξ a b E s (G s) (cubeExpMark d m0 g s) Z i))) +
            (∫ Z, ψt Z * omSource (G s) (cubeExpMark d m0 g s)
              (fun j y => markRet ψ ζ a j y) Z) +
            (∫ Z, ψt Z * omSource (G s) (cubeExpMark d m0 g s)
              (fun j y => markOm ψ ζ a j y) Z) +
            (∫ Z, ψt Z * cubeCompSrc ψ ξ a b E d g s (G s) (cubeExpMark d m0 g s) Z) +
            ∫ Z, ψt Z * cubeDiffSrc (G s) (cubeExpMark d m0 g s) (cubeExpSrc ν d m0 g s) Z) := by
  obtain ⟨B, BS, hB1, hB2, hB3, hB4⟩ := cubeExpMark_bounds hT hν hg hgB hDgB d m0
  obtain ⟨r, hr⟩ := hψc.isCompact.isBounded.subset_closedBall (0 : Fin k → Phase1)
  have hφ := HRS.isC12On_of_contDiff T univ ψt hψt
  exact cube_marked_eq_weak_pre (φ := fun _ => ψt) (ρ := r) hψ hξ hζ ha hb hbpos hE hEM hν hT G Vp
    hforward hGi hg hDgB hVp hφ
    (fun s _ Z hZ => by
      by_contra h
      have h1 : Z ∈ tsupport ψt := subset_closure (Function.mem_support.2 h)
      have h2 := hr h1
      rw [Metric.mem_closedBall, dist_zero_right] at h2
      linarith)
    (isC12On_cubeExpMark hT hg) (cubeExpMark_isBackwardSolSrc hg hbw d m0)
    (fun s hs z e => by rw [fderiv_cubeExpMark hg hs]; simp) hB1 hB2 hB3 hB4 ht

end TerminalFieldCoulomb.Cube
