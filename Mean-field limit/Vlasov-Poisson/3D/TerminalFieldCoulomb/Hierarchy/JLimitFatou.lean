import Mathlib
import TerminalFieldCoulomb.Hierarchy.BarrierInputs
import TerminalFieldCoulomb.Hierarchy.NormFluxBridge

/-!
# Passage to the limit `j → ∞` in the level norms (`hier_j_limit`; the corresponding source passage)

Source (the corresponding source passage): "Thus the normalizers, terminal mass and the bounded test gradients used below pass
to the limit at fixed `N, ζ`. … Compact weak lower semicontinuity gives the ordinary norm bound for
the limiting initial datum and prescribed field."

Route (log as a route deviation, same strength): lower semicontinuity of the level norms is
obtained by Fatou's lemma twice (inner marginal integral and outer weighted `L^q` integral) from
pointwise convergence of the auxiliary densities, instead of weak `L^q` compactness.

* `ofReal_integral_le_liminf`, `mul_rpow_liminf_eq`, `ofReal_mul_rpow_eq`: Fatou helpers.
* `levelNormQ_le_of_tendsto`: `N_k(G_j, w_j) ≤ M_j → M` and `G_j → G`, `w_j → w` pointwise give
  `N_k(G, w) ≤ M` (integrability of the `j`-level integrands assumed; they are properties of the
  smooth approximations).
* `tendsto_auxDens`: `G_{N,j}(s, z) → G_N(s, z)` from convergence of the inverse path maps and
  uniform convergence of the launch densities (dominated convergence).
-/

namespace TerminalFieldCoulomb.Hierarchy
open Set Function Filter Topology MeasureTheory
open scoped NNReal ENNReal

/-- **Fatou for real integrals**: `ofReal (∫ f) ≤ liminf ofReal (∫ f_j)` if `ofReal f ≤ liminf
ofReal f_j` a.e., the `f_j ≥ 0` are integrable. -/
theorem ofReal_integral_le_liminf {α : Type*} [MeasurableSpace α] {μ : Measure α} {f : α → ℝ}
    {fj : ℕ → α → ℝ} (hf0 : 0 ≤ᵐ[μ] f) (hfj0 : ∀ j, 0 ≤ᵐ[μ] fj j) (hint : ∀ j, Integrable (fj j) μ)
    (hpt : ∀ᵐ x ∂μ, ENNReal.ofReal (f x) ≤ liminf (fun j => ENNReal.ofReal (fj j x)) atTop) :
    ENNReal.ofReal (∫ x, f x ∂μ) ≤ liminf (fun j => ENNReal.ofReal (∫ x, fj j x ∂μ)) atTop := by
  calc ENNReal.ofReal (∫ x, f x ∂μ) ≤ ∫⁻ x, ENNReal.ofReal (f x) ∂μ :=
        by
          by_cases hf : Integrable f μ
          · exact (ofReal_integral_eq_lintegral_ofReal hf hf0).le
          · simp [integral_undef hf]
    _ ≤ ∫⁻ x, liminf (fun j => ENNReal.ofReal (fj j x)) atTop ∂μ := lintegral_mono_ae hpt
    _ ≤ liminf (fun j => ∫⁻ x, ENNReal.ofReal (fj j x) ∂μ) atTop :=
        lintegral_liminf_le' fun j => (hint j).aemeasurable.ennreal_ofReal
    _ = liminf (fun j => ENNReal.ofReal (∫ x, fj j x ∂μ)) atTop := by
        congr 1; funext j; rw [ofReal_integral_eq_lintegral_ofReal (hint j) (hfj0 j)]

/-- `(c x)^q` commutes with `liminf` on `ℝ≥0∞` (`c < ∞`, `q ≥ 0`). -/
theorem mul_rpow_liminf_eq {c : ℝ≥0∞} (hc : c ≠ ∞) {q : ℝ} (hq : 0 ≤ q) (u : ℕ → ℝ≥0∞) :
    (c * liminf u atTop) ^ q = liminf (fun j => (c * u j) ^ q) atTop := by
  have hmono : Monotone fun y : ℝ≥0∞ => (c * y) ^ q := fun x y hxy =>
    by simp only; gcongr
  have hcont : Continuous fun y : ℝ≥0∞ => (c * y) ^ q :=
    (ENNReal.continuous_rpow_const).comp (ENNReal.continuous_const_mul hc)
  exact hmono.map_liminf_of_continuousAt u hcont.continuousAt

theorem ofReal_mul_rpow_eq {r x q : ℝ} (hr : 0 ≤ r) (hx : 0 ≤ x) (hq : 0 ≤ q) :
    ENNReal.ofReal ((r * x) ^ q) = (ENNReal.ofReal r * ENNReal.ofReal x) ^ q := by
  rw [← ENNReal.ofReal_mul hr, ENNReal.ofReal_rpow_of_nonneg (mul_nonneg hr hx) hq]

/-- **Lower semicontinuity of the level norms** (the corresponding source passage "compact weak lower semicontinuity"; Fatou
form). If `G_j → G` and `w_j → w` pointwise, all nonnegative and measurable, the level-`k`
marginal integrands of `G_j` are integrable for a.e. retained `Z`, the weighted `q`-th powers are
integrable, and `N_k(G_j, w_j) ≤ M_j → M`, then `N_k(G, w) ≤ M`. -/
theorem levelNormQ_le_of_tendsto {N k m : ℕ} (h : k + m = N) {Gp : Space → ℝ}
    (hGp0 : ∀ x, 0 ≤ Gp x) {q : ℝ} (hq : 0 < q) {G : Existence.PS N → ℝ}
    {Gj : ℕ → Existence.PS N → ℝ} {w : Phase1 → ℝ} {wj : ℕ → Phase1 → ℝ}
    (hGj0 : ∀ j z, 0 ≤ Gj j z) (hwj0 : ∀ j z, 0 ≤ wj j z)
    (hG : ∀ z, Tendsto (fun j => Gj j z) atTop (𝓝 (G z)))
    (hw : ∀ z, Tendsto (fun j => wj j z) atTop (𝓝 (w z)))
    (hin : ∀ j, ∀ᵐ Zk : Fin k → Phase1, Integrable (fun Z' : Fin m → Phase1 =>
      Gj j (castPS h ((markSplit k m).symm (Zk, Z'))) * ∏ i, wj j (Z' i)))
    (hout : ∀ j, Integrable (fun Z : Fin k → Phase1 =>
      (retWeight N Gp Z * markedMarginalCast k m h (Gj j) (wj j) Z) ^ q))
    {M : ℕ → ℝ} {Ml : ℝ} (hM : ∀ᶠ j in atTop, levelNormQ N Gp q (Gj j) (wj j) k ≤ M j)
    (hMl : Tendsto M atTop (𝓝 Ml)) :
    levelNormQ N Gp q G w k ≤ Ml := by
  have hG0 : ∀ z, 0 ≤ G z := fun z => ge_of_tendsto' (hG z) fun j => hGj0 j z
  have hw0 : ∀ z, 0 ≤ w z := fun z => ge_of_tendsto' (hw z) fun j => hwj0 j z
  have hL : ∀ j, levelNormQ N Gp q (Gj j) (wj j) k =
      ∫ Z, (retWeight N Gp Z * markedMarginalCast k m h (Gj j) (wj j) Z) ^ q :=
    fun j => levelNormQ_eq_rpow hGp0 (hGj0 j) (hwj0 j) h
  have hLj0 : ∀ j, 0 ≤ levelNormQ N Gp q (Gj j) (wj j) k := fun j => by
    rw [hL j]
    exact integral_nonneg fun Z => Real.rpow_nonneg (mul_nonneg
      (Comparison.weightP_pos hGp0 _).le (markedMarginal_nonneg k m (fun _ => hGj0 j _)
        (hwj0 j) Z)) _
  have hMl0 : 0 ≤ Ml := ge_of_tendsto hMl (hM.mono fun j hj => (hLj0 j).trans hj)
  rw [levelNormQ_eq_rpow hGp0 hG0 hw0 h]
  have hmm0 : ∀ Z, 0 ≤ markedMarginalCast k m h G w Z := fun Z =>
    markedMarginal_nonneg k m (fun _ => hG0 _) hw0 Z
  have hmmj0 : ∀ j Z, 0 ≤ markedMarginalCast k m h (Gj j) (wj j) Z := fun j Z =>
    markedMarginal_nonneg k m (fun _ => hGj0 j _) (hwj0 j) Z
  have hr0 : ∀ Z : Fin k → Phase1, 0 ≤ retWeight N Gp Z := fun Z =>
    (Comparison.weightP_pos hGp0 _).le
  -- inner Fatou
  have hinner : ∀ᵐ Zk : Fin k → Phase1 ∂volume,
      ENNReal.ofReal (markedMarginalCast k m h G w Zk) ≤
        liminf (fun j => ENNReal.ofReal (markedMarginalCast k m h (Gj j) (wj j) Zk)) atTop := by
    filter_upwards [ae_all_iff.2 hin] with Zk hZk
    unfold markedMarginalCast markedMarginal
    refine ofReal_integral_le_liminf (ae_of_all _ fun Z' => mul_nonneg (hG0 _)
      (Finset.prod_nonneg fun i _ => hw0 _))
      (fun j => ae_of_all _ fun Z' => mul_nonneg (hGj0 j _)
        (Finset.prod_nonneg fun i _ => hwj0 j _)) hZk (ae_of_all _ fun Z' => ?_)
    have ht : Tendsto (fun j => Gj j (castPS h ((markSplit k m).symm (Zk, Z'))) *
        ∏ i, wj j (Z' i)) atTop
        (𝓝 (G (castPS h ((markSplit k m).symm (Zk, Z'))) * ∏ i, w (Z' i))) :=
      (hG _).mul (tendsto_finsetProd _ fun i _ => hw _)
    exact ((ENNReal.tendsto_ofReal ht).liminf_eq).ge
  -- outer Fatou
  have hpt : ∀ᵐ Z : Fin k → Phase1 ∂volume,
      ENNReal.ofReal ((retWeight N Gp Z * markedMarginalCast k m h G w Z) ^ q) ≤
        liminf (fun j => ENNReal.ofReal
          ((retWeight N Gp Z * markedMarginalCast k m h (Gj j) (wj j) Z) ^ q)) atTop := by
    filter_upwards [hinner] with Z hZ
    simp only [ofReal_mul_rpow_eq (hr0 Z) (hmm0 Z) hq.le,
      fun j => ofReal_mul_rpow_eq (hr0 Z) (hmmj0 j Z) hq.le]
    rw [← mul_rpow_liminf_eq ENNReal.ofReal_ne_top hq.le]
    gcongr
  have hF := ofReal_integral_le_liminf (ae_of_all _ fun Z => Real.rpow_nonneg
      (mul_nonneg (hr0 Z) (hmm0 Z)) _)
    (fun j => ae_of_all _ fun Z => Real.rpow_nonneg (mul_nonneg (hr0 Z) (hmmj0 j Z)) _) hout hpt
  simp only [← hL] at hF
  have hlim : liminf (fun j => ENNReal.ofReal (levelNormQ N Gp q (Gj j) (wj j) k)) atTop ≤
      ENNReal.ofReal Ml := by
    rw [← (ENNReal.tendsto_ofReal hMl).liminf_eq]
    exact liminf_le_liminf (hM.mono fun j hj => ENNReal.ofReal_le_ofReal hj)
  exact (ENNReal.ofReal_le_ofReal_iff hMl0).1 (hF.trans hlim)

/-- **Pointwise convergence of the auxiliary densities** (the corresponding source passage): if the inverse path maps
converge, `Ψ_j(s, ω) z → Ψ(s, ω) z` for every noise `ω`, and the launch densities converge
uniformly to a continuous limit with a common bound, then
`G_{N,j}(s, z) = ∫ G₀ⱼ(Ψ_j(s, ω) z) dP → G_N(s, z)` (dominated convergence). -/
theorem tendsto_auxDens {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsFiniteMeasure P] {N : ℕ} {G₀ : Existence.PS N → ℝ} {G₀j : ℕ → Existence.PS N → ℝ}
    {Ψ : ℝ → Ω → Existence.PS N ≃ₜ Existence.PS N}
    {Ψj : ℕ → ℝ → Ω → Existence.PS N ≃ₜ Existence.PS N} {s : ℝ} {z : Existence.PS N}
    (hmeas : ∀ j, AEStronglyMeasurable (fun ω => G₀j j (Ψj j s ω z)) P) {C : ℝ}
    (hC : ∀ j y, |G₀j j y| ≤ C) (hG : TendstoUniformly G₀j G₀ atTop) (hGc : Continuous G₀)
    (hΨ : ∀ ω, Tendsto (fun j => Ψj j s ω z) atTop (𝓝 (Ψ s ω z))) :
    Tendsto (fun j => auxDens P (G₀j j) (Ψj j) s z) atTop (𝓝 (auxDens P G₀ Ψ s z)) := by
  unfold auxDens
  refine tendsto_integral_of_dominated_convergence (fun _ => C) hmeas (integrable_const C)
    (fun j => ae_of_all _ fun ω => by rw [Real.norm_eq_abs]; exact hC j _) (ae_of_all _ ?_)
  intro ω
  exact hG.tendsto_comp hGc.continuousAt (hΨ ω)

end TerminalFieldCoulomb.Hierarchy
