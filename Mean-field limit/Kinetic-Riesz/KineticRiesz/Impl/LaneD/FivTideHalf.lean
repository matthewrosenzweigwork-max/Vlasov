module

public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import KineticRiesz.Impl.LaneG.FailEntTide

/-!
# th:failure (iv), node Fiv5e-tide (chart-independent part): the tidal half difference (source l.6596-6614)

"Differentiating the isolated translation of pair `l` in the direction `ξ`, `|ξ| = 1`, contributes
`-(λ/2N) Σ_{a=1,2} (DK(D_a+Y) - DK(D_a-Y))ξ = -(λ/2N) Σ_a ∫_{-1}^1 D²K(D_a+uY)[ξ,Y] du
 = -(2λ/N) D²K(D)[ξ,y] + O_δ((h|Y| + |Y-y|)/N)`. We used `|D| > δ` and `|Y| ≤ Ch`."

Here `K = K₀ = kZero` (`rieszForce 0`, FailEntTide), `DK₀(x)ξ = dkZero x ξ`, `D²K₀(x)[ξ,w] = tideVec x w ξ`.
* `norm_sub_sub_two_smul_le`: generic second-order half difference `g(P+Y) - g(P-Y) - 2g'(c)Y` (mean value).
* `tide_halfDiff`: for `δ ≤ |D| ≤ R`, `|P - D| ≤ δ/4`, `|Y| ≤ δ/4`:
  `|DK₀(P+Y)ξ - DK₀(P-Y)ξ - 2 D²K₀(D)[ξ,y]| ≤ C_{δ,R} (|P-D||Y| + |Y|² + |Y-y|) |ξ|`.
* `tide_pair`: the displayed sum over `a = 1, 2` with prefactor `-(c/2)`, `c = λ/N` (eq:tide).
Constants come from compactness of the shell `δ/2 ≤ |x| ≤ R + δ` (no explicit third derivative).
UNCONDITIONAL. Proof-internal helpers for th:failure; no frozen statement.
-/

set_option autoImplicit false

@[expose] public section

namespace KineticRiesz.Impl.LaneD.Fiv5

open Set Metric Filter Topology
open KineticRiesz.Impl.LaneG.FailEnt

section generic

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Second-order half difference by the mean value inequality. -/
theorem norm_sub_sub_two_smul_le {g : E → F} {g' : E → E →L[ℝ] F} {c P Y : E} {L : ℝ} (hL0 : 0 ≤ L)
    (hd : ∀ u ∈ Icc (-1 : ℝ) 1, HasFDerivAt g (g' (P + u • Y)) (P + u • Y))
    (hL : ∀ u ∈ Icc (-1 : ℝ) 1, ‖g' (P + u • Y) - g' c‖ ≤ L * ‖P + u • Y - c‖) :
    ‖g (P + Y) - g (P - Y) - (2 : ℝ) • g' c Y‖ ≤ 2 * (L * (‖P - c‖ + ‖Y‖) * ‖Y‖) := by
  set φ : ℝ → F := fun u => g (P + u • Y) - u • g' c Y with hφ
  have hder : ∀ u ∈ Icc (-1 : ℝ) 1,
      HasDerivWithinAt φ (g' (P + u • Y) Y - g' c Y) (Icc (-1 : ℝ) 1) u := by
    intro u hu
    have h1 : HasDerivAt (fun u : ℝ => P + u • Y) Y u := by
      simpa using ((hasDerivAt_id u).smul_const Y).const_add P
    have h2 := (hd u hu).comp_hasDerivAt u h1
    have h3 : HasDerivAt (fun u : ℝ => u • g' c Y) (g' c Y) u := by
      simpa using (hasDerivAt_id u).smul_const (g' c Y)
    exact (h2.sub h3).hasDerivWithinAt
  have hbd : ∀ u ∈ Ico (-1 : ℝ) 1, ‖g' (P + u • Y) Y - g' c Y‖ ≤ L * (‖P - c‖ + ‖Y‖) * ‖Y‖ := by
    intro u hu
    have hu' : u ∈ Icc (-1 : ℝ) 1 := Ico_subset_Icc_self hu
    have habs : |u| ≤ 1 := abs_le.2 ⟨hu'.1, hu'.2⟩
    have hz : ‖P + u • Y - c‖ ≤ ‖P - c‖ + ‖Y‖ := by
      calc ‖P + u • Y - c‖ = ‖(P - c) + u • Y‖ := by congr 1; abel
        _ ≤ ‖P - c‖ + ‖u • Y‖ := norm_add_le _ _
        _ = ‖P - c‖ + |u| * ‖Y‖ := by rw [norm_smul, Real.norm_eq_abs]
        _ ≤ ‖P - c‖ + 1 * ‖Y‖ := by gcongr
        _ = ‖P - c‖ + ‖Y‖ := by ring
    rw [← sub_apply]
    calc ‖(g' (P + u • Y) - g' c) Y‖ ≤ ‖g' (P + u • Y) - g' c‖ * ‖Y‖ :=
          ContinuousLinearMap.le_opNorm _ _
      _ ≤ L * ‖P + u • Y - c‖ * ‖Y‖ := by gcongr; exact hL u hu'
      _ ≤ L * (‖P - c‖ + ‖Y‖) * ‖Y‖ := by gcongr
  have key := norm_image_sub_le_of_norm_deriv_le_segment' hder hbd 1 ⟨by norm_num, le_rfl⟩
  have e : φ 1 - φ (-1) = g (P + Y) - g (P - Y) - (2 : ℝ) • g' c Y := by
    simp only [hφ, one_smul, neg_smul, ← sub_eq_add_neg, two_smul]
    abel
  rw [e] at key
  calc _ ≤ L * (‖P - c‖ + ‖Y‖) * ‖Y‖ * (1 - -1) := key
    _ = 2 * (L * (‖P - c‖ + ‖Y‖) * ‖Y‖) := by ring

end generic

section kzero

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ E] in
theorem contDiffOn_kZero : ContDiffOn ℝ 3 (kZero (E := E)) {x | x ≠ 0} := by
  have h1 : ContDiffOn ℝ 3 (fun x : E => (‖x‖ ^ 2)⁻¹) {x | x ≠ 0} :=
    (contDiff_norm_sq ℝ).contDiffOn.inv (fun x hx => pow_ne_zero 2 (norm_ne_zero_iff.2 hx))
  exact h1.smul contDiffOn_id

omit [FiniteDimensional ℝ E] in
theorem fderiv_kZero_apply {x : E} (hx : x ≠ 0) (ξ : E) : fderiv ℝ kZero x ξ = dkZero x ξ := by
  obtain ⟨L, hL, hLξ⟩ := hasFDerivAt_kZero hx
  rw [hL.fderiv, hLξ]

omit [FiniteDimensional ℝ E] in
theorem fderiv_fderiv_kZero_apply {x : E} (hx : x ≠ 0) (w ξ : E) :
    fderiv ℝ (fderiv ℝ (kZero (E := E))) x w ξ = tideVec x w ξ := by
  obtain ⟨L, hL, hLw⟩ := hasFDerivAt_dkZero hx ξ
  have hU : IsOpen {x : E | x ≠ 0} := isOpen_ne
  have hG : DifferentiableAt ℝ (fderiv ℝ (kZero (E := E))) x :=
    ((contDiffOn_kZero.fderiv_of_isOpen hU (m := 2) (by norm_num)).differentiableOn
      two_ne_zero).differentiableAt (hU.mem_nhds hx)
  have h2 : HasFDerivAt (fun y => fderiv ℝ kZero y ξ)
      ((ContinuousLinearMap.apply ℝ E ξ).comp (fderiv ℝ (fderiv ℝ (kZero (E := E))) x)) x :=
    (ContinuousLinearMap.apply ℝ E ξ).hasFDerivAt.comp x hG.hasFDerivAt
  have h3 : HasFDerivAt (fun y => fderiv ℝ kZero y ξ) L x :=
    hL.congr_of_eventuallyEq (by
      filter_upwards [hU.mem_nhds hx] with y hy using fderiv_kZero_apply hy ξ)
  rw [← hLw, ← h2.unique h3]
  rfl

/-- **eq:tide, one source pair (l.6601-6612).** -/
theorem tide_halfDiff {δ R : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ D P Y y ξ : E, δ ≤ ‖D‖ → ‖D‖ ≤ R → ‖P - D‖ ≤ δ / 4 → ‖Y‖ ≤ δ / 4 →
      ‖dkZero (P + Y) ξ - dkZero (P - Y) ξ - (2 : ℝ) • tideVec D y ξ‖ ≤
        C * (‖P - D‖ * ‖Y‖ + ‖Y‖ ^ 2 + ‖Y - y‖) * ‖ξ‖ := by
  set U : Set E := {x | x ≠ 0} with hUdef
  have hU : IsOpen U := isOpen_ne
  set G := fderiv ℝ (kZero (E := E)) with hGdef
  set G2 := fderiv ℝ G with hG2def
  have hG : ContDiffOn ℝ 2 G U := contDiffOn_kZero.fderiv_of_isOpen hU (by norm_num)
  have hG2 : ContDiffOn ℝ 1 G2 U := hG.fderiv_of_isOpen hU (by norm_num)
  have hG3c : ContinuousOn (fderiv ℝ G2) U := hG2.continuousOn_fderiv_of_isOpen hU le_rfl
  set A : Set E := closedBall (0 : E) (R + δ) ∩ {x | δ / 2 ≤ ‖x‖} with hAdef
  have hA : IsCompact A := (isCompact_closedBall _ _).inter_right (isClosed_le continuous_const continuous_norm)
  have hAU : A ⊆ U := fun x hx => by
    have : 0 < ‖x‖ := lt_of_lt_of_le (by positivity) hx.2
    exact norm_pos_iff.1 this
  obtain ⟨M2, hM2⟩ := IsCompact.exists_bound_of_continuousOn (E := E →L[ℝ] E →L[ℝ] E) hA
    (hG2.continuousOn.mono hAU)
  -- the norm instance on the third-level operator space is built in two steps (direct synthesis fails)
  let i2 : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] E) := inferInstance
  let s2 : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] E) := inferInstance
  obtain ⟨M3, hM3⟩ := IsCompact.exists_bound_of_continuousOn (E := E →L[ℝ] (E →L[ℝ] E →L[ℝ] E)) hA
    (hG3c.mono hAU)
  set L := max M3 0 with hLdef
  set M := max M2 0 with hMdef
  refine ⟨2 * L + 2 * M, by positivity, ?_⟩
  intro D P Y y ξ hD hDR hP hY
  have hball : ∀ z ∈ closedBall D (δ / 2), z ∈ A := by
    intro z hz
    rw [mem_closedBall, dist_eq_norm] at hz
    refine ⟨?_, ?_⟩
    · rw [mem_closedBall, dist_zero_right]
      have := norm_le_insert' z D
      have h2 : ‖z‖ ≤ ‖D‖ + ‖z - D‖ := by
        have := norm_add_le D (z - D); simpa [add_sub_cancel] using this
      linarith
    · show δ / 2 ≤ ‖z‖
      have := norm_sub_norm_le D z
      rw [norm_sub_rev D z] at this
      linarith
  have hmem : ∀ u ∈ Icc (-1 : ℝ) 1, P + u • Y ∈ closedBall D (δ / 2) := by
    intro u hu
    rw [mem_closedBall, dist_eq_norm]
    have habs : |u| ≤ 1 := abs_le.2 ⟨hu.1, hu.2⟩
    calc ‖P + u • Y - D‖ = ‖(P - D) + u • Y‖ := by congr 1; abel
      _ ≤ ‖P - D‖ + |u| * ‖Y‖ := by rw [← Real.norm_eq_abs, ← norm_smul]; exact norm_add_le _ _
      _ ≤ δ / 4 + 1 * (δ / 4) := by gcongr
      _ = δ / 2 := by ring
  have hDb : D ∈ closedBall D (δ / 2) := mem_closedBall_self (by positivity)
  have hLip : ∀ z ∈ closedBall D (δ / 2), ‖G2 z - G2 D‖ ≤ L * ‖z - D‖ := fun z hz =>
    (convex_closedBall D (δ / 2)).norm_image_sub_le_of_norm_hasFDerivWithin_le (f := G2)
      (fun x hx => ((hG2.differentiableOn one_ne_zero x (hAU (hball x hx))).differentiableAt
        (hU.mem_nhds (hAU (hball x hx)))).hasFDerivAt.hasFDerivWithinAt)
      (fun x hx => (hM3 x (hball x hx)).trans (le_max_left _ _)) hDb hz
  have hdG : ∀ u ∈ Icc (-1 : ℝ) 1, HasFDerivAt G (G2 (P + u • Y)) (P + u • Y) := fun u hu =>
    ((hG.differentiableOn two_ne_zero _ (hAU (hball _ (hmem u hu)))).differentiableAt
      (hU.mem_nhds (hAU (hball _ (hmem u hu))))).hasFDerivAt
  have hmain := norm_sub_sub_two_smul_le (le_max_right M3 0) hdG
    (fun u hu => hLip _ (hmem u hu))
  have hp : P + Y ≠ 0 := hAU (hball _ (by simpa using hmem 1 ⟨by norm_num, le_rfl⟩))
  have hm : P - Y ≠ 0 := hAU (hball _ (by
    simpa [neg_smul, one_smul, ← sub_eq_add_neg] using hmem (-1) ⟨le_rfl, by norm_num⟩))
  have hD0 : D ≠ 0 := hAU (hball _ hDb)
  have e : dkZero (P + Y) ξ - dkZero (P - Y) ξ - (2 : ℝ) • tideVec D y ξ =
      (G (P + Y) - G (P - Y) - (2 : ℝ) • G2 D Y) ξ + (2 : ℝ) • (G2 D (Y - y)) ξ := by
    rw [← fderiv_kZero_apply hp, ← fderiv_kZero_apply hm, ← fderiv_fderiv_kZero_apply hD0]
    simp only [sub_apply, smul_apply, map_sub, hGdef, hG2def]
    module
  have hM2D : ‖G2 D‖ ≤ M := (hM2 D (hball D hDb)).trans (le_max_left _ _)
  have hY2 : 0 ≤ ‖Y - y‖ := norm_nonneg _
  have hL0 : 0 ≤ L := le_max_right _ _
  have hM0 : 0 ≤ M := le_max_right _ _
  rw [e]
  calc _ ≤ ‖(G (P + Y) - G (P - Y) - (2 : ℝ) • G2 D Y) ξ‖ + ‖(2 : ℝ) • (G2 D (Y - y)) ξ‖ :=
        norm_add_le _ _
    _ ≤ ‖G (P + Y) - G (P - Y) - (2 : ℝ) • G2 D Y‖ * ‖ξ‖ + 2 * (M * ‖Y - y‖ * ‖ξ‖) := by
        gcongr
        · exact ContinuousLinearMap.le_opNorm _ _
        · rw [norm_smul, Real.norm_two]
          gcongr
          calc ‖(G2 D (Y - y)) ξ‖ ≤ ‖G2 D (Y - y)‖ * ‖ξ‖ := ContinuousLinearMap.le_opNorm _ _
            _ ≤ ‖G2 D‖ * ‖Y - y‖ * ‖ξ‖ := by gcongr; exact ContinuousLinearMap.le_opNorm _ _
            _ ≤ M * ‖Y - y‖ * ‖ξ‖ := by gcongr
    _ ≤ 2 * (L * (‖P - D‖ + ‖Y‖) * ‖Y‖) * ‖ξ‖ + 2 * (M * ‖Y - y‖ * ‖ξ‖) := by gcongr
    _ ≤ (2 * L + 2 * M) * (‖P - D‖ * ‖Y‖ + ‖Y‖ ^ 2 + ‖Y - y‖) * ‖ξ‖ := by
        have hξ := norm_nonneg ξ
        have hPD := norm_nonneg (P - D)
        have hYn := norm_nonneg Y
        nlinarith [mul_nonneg (mul_nonneg hL0 hY2) hξ, mul_nonneg (mul_nonneg hM0 hξ) (mul_nonneg hPD hYn),
          mul_nonneg (mul_nonneg hM0 hξ) (sq_nonneg ‖Y‖)]

/-- **eq:tide (l.6596-6612)**, both source particles `a = 1, 2` of pair `l`, prefactor `-(c/2)` (`c = λ/N`). -/
theorem tide_pair {δ R : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (c : ℝ) (D D₁ D₂ Y y ξ : E), δ ≤ ‖D‖ → ‖D‖ ≤ R → ‖D₁ - D‖ ≤ δ / 4 →
      ‖D₂ - D‖ ≤ δ / 4 → ‖Y‖ ≤ δ / 4 →
      ‖(-(c / 2)) • ((dkZero (D₁ + Y) ξ - dkZero (D₁ - Y) ξ) + (dkZero (D₂ + Y) ξ - dkZero (D₂ - Y) ξ)) -
          (-(2 * c)) • tideVec D y ξ‖ ≤
        |c| * C * ((‖D₁ - D‖ + ‖D₂ - D‖) * ‖Y‖ + ‖Y‖ ^ 2 + ‖Y - y‖) * ‖ξ‖ := by
  obtain ⟨C, hC0, hC⟩ := tide_halfDiff (E := E) (R := R) hδ
  refine ⟨C, hC0, fun c D D₁ D₂ Y y ξ hD hDR h1 h2 hY => ?_⟩
  have e1 := hC D D₁ Y y ξ hD hDR h1 hY
  have e2 := hC D D₂ Y y ξ hD hDR h2 hY
  have e : (-(c / 2)) • ((dkZero (D₁ + Y) ξ - dkZero (D₁ - Y) ξ) + (dkZero (D₂ + Y) ξ - dkZero (D₂ - Y) ξ)) -
      (-(2 * c)) • tideVec D y ξ =
      (-(c / 2)) • ((dkZero (D₁ + Y) ξ - dkZero (D₁ - Y) ξ - (2 : ℝ) • tideVec D y ξ) +
        (dkZero (D₂ + Y) ξ - dkZero (D₂ - Y) ξ - (2 : ℝ) • tideVec D y ξ)) := by
    simp only [smul_add, smul_sub, smul_smul]
    match_scalars <;> ring
  rw [e, norm_smul, norm_neg, norm_div, Real.norm_eq_abs, Real.norm_two]
  have hs := norm_add_le (dkZero (D₁ + Y) ξ - dkZero (D₁ - Y) ξ - (2 : ℝ) • tideVec D y ξ)
    (dkZero (D₂ + Y) ξ - dkZero (D₂ - Y) ξ - (2 : ℝ) • tideVec D y ξ)
  have hc := abs_nonneg c
  have hξ := norm_nonneg ξ
  have hYn := norm_nonneg Y
  calc |c| / 2 * ‖_‖ ≤ |c| / 2 * (C * (‖D₁ - D‖ * ‖Y‖ + ‖Y‖ ^ 2 + ‖Y - y‖) * ‖ξ‖ +
        C * (‖D₂ - D‖ * ‖Y‖ + ‖Y‖ ^ 2 + ‖Y - y‖) * ‖ξ‖) := by gcongr; exact hs.trans (add_le_add e1 e2)
    _ ≤ |c| * C * ((‖D₁ - D‖ + ‖D₂ - D‖) * ‖Y‖ + ‖Y‖ ^ 2 + ‖Y - y‖) * ‖ξ‖ := by
        have := mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hc hC0) hξ) hYn)
          (add_nonneg (norm_nonneg (D₁ - D)) (norm_nonneg (D₂ - D)))
        nlinarith

end kzero

end KineticRiesz.Impl.LaneD.Fiv5
