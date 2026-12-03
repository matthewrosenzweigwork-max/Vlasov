import Mathlib
import TerminalFieldCoulomb.Hierarchy.NormWeight
import TerminalFieldCoulomb.Hierarchy.MarkedS3
import TerminalFieldCoulomb.Hierarchy.MarkedCast
import TerminalFieldCoulomb.Hierarchy.MarkedFlux
import TerminalFieldCoulomb.Comparison.Flux
import TerminalFieldCoulomb.Hierarchy.MarkedBounded

/-!
# `eq:allflux` on the marked carrier (`cmp_norm_ineq`, the corresponding source passage)

Bridge between the registered `Comparison` flux bounds (carrier `Fin n → Phase`, `eLpNorm`) and
the registered `Hierarchy` fluxes of `eq:markedeq` (carrier `Fin n → Phase1`, the marked
marginals `markedMarginal1/2`):

* `toPhaseN`, `liftP`, `eLpNorm_comp_toPhaseN`, `eLpNorm_retWeight_mul`: coordinatewise `toLp`
  is measure preserving, and `retWeight = weightP ∘ toPhaseN`.
* `fluxJ_eq_comparison`, `srcS1_eq_comparison`, `srcS2_eq_comparison`: pointwise
  identifications (`markedMarginal1/2_eq_cast`, the normalizations `(N−k)/N` and
  `(N−k)(N−k−1)/N` with `N = k + m + 1`, resp. `k + m + 2`); for `S₁`, `S₂` at every `Z_k` whose
  `H_{k+1}`- (resp. `H_{k+2}`-) slice is integrable, which holds a.e. (`ae_integrable_snoc`,
  `ae_integrable_snoc_two`).
* `lqNorm_le_of_eLpNorm_le`, `lqNorm_add_le`, `lqNorm_le_of_ae_le_mul`: from `eLpNorm` to the
  real norms `(∫‖·‖^q)^{1/q}` used by `norm_ineq_of_lq_identity`.
* `lq_fluxJ_le`, `lq_srcS1_le`, `lq_srcS2_le`, `lq_srcS3_le`: eq:allflux,
  `‖J_i‖_{q,k} ≤ Cκ M_{k+1}`, `‖S₁‖_{q,k} ≤ Ckκ A₁ M_{k+1}`, `‖S₂‖_{q,k} ≤ CNκ D M_{k+2}`,
  `‖S₃‖_{q,k} ≤ 2N b D M_{k+1}`, with `M_j = (∫ ‖P_j H_j‖^q)^{1/q}` on `Fin j → Phase1` and
  `H_j = markedMarginalCast j m _ G w`.
-/

namespace TerminalFieldCoulomb.Hierarchy

open MeasureTheory Set Function Filter
open scoped ENNReal RealInnerProductSpace

noncomputable def toPhaseN (n : ℕ) : (Fin n → Phase1) ≃ᵐ (Fin n → Phase) :=
  MeasurableEquiv.piCongrRight fun _ => MeasurableEquiv.toLp 2 (Space × Space)

theorem toPhaseN_apply {n : ℕ} (Z : Fin n → Phase1) (i : Fin n) :
    toPhaseN n Z i = WithLp.toLp 2 (Z i) := rfl

theorem measurePreserving_toPhaseN (n : ℕ) : MeasurePreserving (toPhaseN n) :=
  volume_preserving_pi fun _ => WithLp.volume_preserving_toLp Space Space

theorem eLpNorm_comp_toPhaseN {E : Type*} [NormedAddCommGroup E] {n : ℕ}
    (f : (Fin n → Phase) → E) (p : ℝ≥0∞) :
    eLpNorm (fun Z => f (toPhaseN n Z)) p volume = eLpNorm f p volume := by
  have h := (toPhaseN n).measurableEmbedding.eLpNorm_map_measure (g := f) (p := p)
    (μ := (volume : Measure (Fin n → Phase1)))
  rw [(measurePreserving_toPhaseN n).map_eq] at h
  exact h.symm

/-- Lift to the `Phase` carrier. -/
noncomputable def liftP {n : ℕ} (H : (Fin n → Phase1) → ℝ) (Z : Fin n → Phase) : ℝ :=
  H fun i => WithLp.ofLp (Z i)

theorem liftP_toPhaseN {n : ℕ} (H : (Fin n → Phase1) → ℝ) (Z : Fin n → Phase1) :
    liftP H (toPhaseN n Z) = H Z := rfl

theorem measurable_liftP {n : ℕ} {H : (Fin n → Phase1) → ℝ} (hH : Measurable H) :
    Measurable (liftP H) :=
  hH.comp (toPhaseN n).symm.measurable

theorem retWeight_eq_weightP {N k : ℕ} (Gp : Space → ℝ) (Z : Fin k → Phase1) :
    retWeight N Gp Z = Comparison.weightP N Gp (toPhaseN k Z) := rfl

theorem integral_fin_one_phase {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (g : (Fin 1 → Phase) → E) :
    ∫ W : Fin 1 → Phase, g W = ∫ z : Phase1, g (fun _ => WithLp.toLp 2 z) := by
  set φ : Phase1 ≃ᵐ (Fin 1 → Phase) :=
    (MeasurableEquiv.toLp 2 (Space × Space)).trans (MeasurableEquiv.funUnique (Fin 1) Phase).symm
  have hφ : MeasurePreserving φ :=
    (volume_preserving_funUnique (Fin 1) Phase).symm.comp (WithLp.volume_preserving_toLp Space Space)
  exact (hφ.integral_comp' g).symm

theorem integral_fin_two_phase {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (g : (Fin 2 → Phase) → E) :
    ∫ W : Fin 2 → Phase, g W =
      ∫ p : Phase1 × Phase1, g ![WithLp.toLp 2 p.1, WithLp.toLp 2 p.2] := by
  set φ : Phase1 × Phase1 ≃ᵐ (Fin 2 → Phase) :=
    ((MeasurableEquiv.toLp 2 (Space × Space)).prodCongr (MeasurableEquiv.toLp 2 (Space × Space))).trans
      (MeasurableEquiv.piFinTwo fun _ => Phase).symm
  have hφ : MeasurePreserving φ :=
    (volume_preserving_piFinTwo fun _ => Phase).symm.comp
      ((WithLp.volume_preserving_toLp Space Space).prod (WithLp.volume_preserving_toLp Space Space))
  exact (hφ.integral_comp' g).symm

theorem append_toPhaseN_one {k : ℕ} (Z : Fin k → Phase1) (z : Phase1) :
    Fin.append (toPhaseN k Z) (fun _ : Fin 1 => WithLp.toLp 2 z) = toPhaseN (k + 1) (Fin.snoc Z z) := by
  funext i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · rw [toPhaseN_apply, Fin.snoc_last]
    exact Fin.append_right _ _ 0
  · rw [toPhaseN_apply, Fin.snoc_castSucc]
    exact Fin.append_left _ _ j

theorem append_toPhaseN_two {k : ℕ} (Z : Fin k → Phase1) (z z' : Phase1) :
    Fin.append (toPhaseN k Z) ![WithLp.toLp 2 z, WithLp.toLp 2 z'] =
      toPhaseN (k + 2) (Fin.snoc (Fin.snoc Z z) z') := by
  funext i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · rw [toPhaseN_apply, Fin.snoc_last]
    exact Fin.append_right _ _ 1
  · refine Fin.lastCases ?_ (fun l => ?_) j
    · rw [toPhaseN_apply, Fin.snoc_castSucc, Fin.snoc_last]
      exact Fin.append_right _ _ 0
    · rw [toPhaseN_apply, Fin.snoc_castSucc, Fin.snoc_castSucc]
      exact Fin.append_left _ _ l


theorem measurePreserving_snocEquiv (k : ℕ) :
    MeasurePreserving (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) => Phase1) (Fin.last k))
      volume ((volume : Measure Phase1).prod (volume : Measure (Fin k → Phase1))) :=
  measurePreserving_piFinSuccAbove (fun _ => (volume : Measure Phase1)) (Fin.last k)

theorem ae_integrable_snoc {k : ℕ} {H : (Fin (k + 1) → Phase1) → ℝ} (hH : Integrable H) :
    ∀ᵐ Z : Fin k → Phase1, Integrable (fun z => H (Fin.snoc Z z)) := by
  have := sigmaFinite_volume_pi k
  set e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) => Phase1) (Fin.last k)
  have he := measurePreserving_snocEquiv k
  have h2 : Integrable (H ∘ e.symm) ((volume : Measure Phase1).prod volume) :=
    (he.symm _).integrable_comp_emb e.symm.measurableEmbedding |>.2 hH
  filter_upwards [h2.prod_left_ae] with Z hZ
  exact hZ.congr (ae_of_all _ fun z => by simp [e]; rfl)

theorem ae_integrable_snoc_two {k : ℕ} {H : (Fin (k + 2) → Phase1) → ℝ} (hH : Integrable H) :
    ∀ᵐ Z : Fin k → Phase1,
      Integrable (fun p : Phase1 × Phase1 => H (Fin.snoc (Fin.snoc Z p.1) p.2)) := by
  have := sigmaFinite_volume_pi k
  have := sigmaFinite_volume_pi (k + 1)
  set e1 := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 2) => Phase1) (Fin.last (k + 1))
  set e2 := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) => Phase1) (Fin.last k)
  set e : (Fin (k + 2) → Phase1) ≃ᵐ (Phase1 × Phase1) × (Fin k → Phase1) :=
    (e1.trans ((MeasurableEquiv.refl Phase1).prodCongr e2)).trans MeasurableEquiv.prodAssoc.symm
  have he : MeasurePreserving e volume
      (((volume : Measure Phase1).prod (volume : Measure Phase1)).prod
        (volume : Measure (Fin k → Phase1))) :=
    (measurePreserving_prodAssoc (volume : Measure Phase1) (volume : Measure Phase1)
      (volume : Measure (Fin k → Phase1))).symm.comp
      (((MeasurePreserving.id (volume : Measure Phase1)).prod
        (measurePreserving_snocEquiv k)).comp (measurePreserving_snocEquiv (k + 1)))
  have : SFinite ((volume : Measure Phase1).prod (volume : Measure Phase1)) :=
    Measure.prod.instSFinite
  have h2 : Integrable (H ∘ e.symm) _ :=
    (he.symm _).integrable_comp_emb e.symm.measurableEmbedding |>.2 hH
  filter_upwards [h2.prod_left_ae] with Z hZ
  have h3 := hZ.swap
  exact h3.congr (ae_of_all _ fun p => by
    obtain ⟨z, z'⟩ := p
    simp [e, e1, e2, MeasurableEquiv.prodCongr, MeasurableEquiv.prodAssoc]; rfl)


/-! ### The velocity gradient as a vector -/

/-- `∇_u w(z)` as a vector of `Space` (Riesz representative of `X ↦ Dw(z)(0, X)`). -/
noncomputable def velGradVec (w : Phase1 → ℝ) (z : Phase1) : Space :=
  (InnerProductSpace.toDual ℝ Space).symm
    ((fderiv ℝ w z).comp (ContinuousLinearMap.inr ℝ Space Space))

theorem inner_velGradVec (w : Phase1 → ℝ) (z : Phase1) (X : Space) :
    ⟪velGradVec w z, X⟫ = fderiv ℝ w z ((0 : Space), X) := by
  simp [velGradVec, InnerProductSpace.toDual_symm_apply]

theorem norm_velGradVec (w : Phase1 → ℝ) (z : Phase1) : ‖velGradVec w z‖ = velDerivNorm w z := by
  simp [velGradVec, velDerivNorm]

theorem measurable_velGradVec (w : Phase1 → ℝ) : Measurable (velGradVec w) :=
  (InnerProductSpace.toDual ℝ Space).symm.continuous.measurable.comp
    ((((ContinuousLinearMap.compL ℝ Space Phase1 ℝ).flip
      (ContinuousLinearMap.inr ℝ Space Space)).continuous.measurable).comp (measurable_fderiv ℝ w))

/-! ### Pointwise identification of the fluxes -/

variable {ψ : Space → ℝ} {ζ a : ℝ} {k m : ℕ}

/-- The registered `Hierarchy.fluxJ` is the `Comparison.fluxJ` of the lifted level-`(k+1)`
marginal, at `N = k + (m + 1)`. -/
theorem fluxJ_eq_comparison (G : Existence.PS (k + (m + 1)) → ℝ) (w : Phase1 → ℝ)
    (Z : Fin k → Phase1) (i : Fin k) :
    fluxJ ψ ζ a k (m + 1) G w Z i =
      Comparison.fluxJ (k + (m + 1)) (kLoc ψ ζ a) (fun x => w (WithLp.ofLp x))
        (liftP (markedMarginalCast (k + 1) m (by omega) G w)) i (toPhaseN k Z) := by
  unfold fluxJ Comparison.fluxJ
  rw [integral_fin_one_phase]
  simp_rw [append_toPhaseN_one, liftP_toPhaseN, ← markedMarginal1_eq_cast]
  congr 1
  push_cast; ring


theorem A1_nonneg_of {w : Phase1 → ℝ} {A1 : ℝ} (hDw : ∀ z, velDerivNorm w z ≤ A1) : 0 ≤ A1 :=
  le_trans (by rw [← norm_velGradVec]; exact norm_nonneg _) (hDw 0)

theorem norm_inner_velGradVec_le {w : Phase1 → ℝ} {A1 CK : ℝ} (hDw : ∀ z, velDerivNorm w z ≤ A1)
    {K : Space} (hK : ‖K‖ ≤ CK) (z : Phase1) : ‖⟪velGradVec w z, K⟫‖ ≤ A1 * CK :=
  (norm_inner_le_norm _ _).trans (mul_le_mul (by rw [norm_velGradVec]; exact hDw z) hK
    (norm_nonneg _) (A1_nonneg_of hDw))

/-- `S₁` identification at a fixed `Z_k` whose `H_{k+1}`-slice is integrable. -/
theorem srcS1_eq_comparison (G : Existence.PS (k + (m + 1)) → ℝ) {w : Phase1 → ℝ}
    {Z : Fin k → Phase1} (hK : Measurable (kLoc ψ ζ a)) {CK A1 : ℝ}
    (hKb : ∀ x, ‖kLoc ψ ζ a x‖ ≤ CK) (hDw : ∀ z, velDerivNorm w z ≤ A1)
    (hH : Integrable (fun z => markedMarginal1 k m G w Z z)) :
    srcS1 ψ ζ a k (m + 1) G w Z =
      Comparison.fluxS1 (k + (m + 1)) (kLoc ψ ζ a) (fun x => velGradVec w (WithLp.ofLp x))
        (liftP (markedMarginalCast (k + 1) m (by omega) G w)) (toPhaseN k Z) := by
  unfold srcS1 Comparison.fluxS1
  simp_rw [integral_fin_one_phase, append_toPhaseN_one, liftP_toPhaseN, ← markedMarginal1_eq_cast]
  have hint : ∀ i : Fin k, Integrable (fun z : Phase1 => markedMarginal1 k m G w Z z *
      ⟪velGradVec w z, kLoc ψ ζ a (z.1 - (Z i).1)⟫) := fun i =>
    hH.mul_bdd ((measurable_velGradVec w).inner
        (hK.comp (measurable_fst.sub measurable_const))).aestronglyMeasurable
      (ae_of_all _ fun z => norm_inner_velGradVec_le hDw (hKb _) z)
  have e : ∫ z, markedMarginal1 k m G w Z z *
      ∑ i, fderiv ℝ w z ((0 : Space), kLoc ψ ζ a (z.1 - (Z i).1)) =
      ∑ i, ∫ z, markedMarginal1 k m G w Z z * ⟪velGradVec w z, kLoc ψ ζ a (z.1 - (Z i).1)⟫ := by
    rw [← integral_finsetSum _ fun i _ => hint i]
    simp_rw [Finset.mul_sum, inner_velGradVec]
  rw [e]
  congr 1
  · push_cast; ring
  · refine Finset.sum_congr rfl fun i _ => integral_congr_ae (ae_of_all _ fun z => ?_)
    simp only [smul_eq_mul, real_inner_comm]
    rfl

/-- `S₂` identification at a fixed `Z_k` whose `H_{k+2}`-slice is integrable. -/
theorem srcS2_eq_comparison (G : Existence.PS (k + (m + 2)) → ℝ) {w : Phase1 → ℝ}
    (hwm : Measurable w) {Z : Fin k → Phase1} (hK : Measurable (kLoc ψ ζ a)) {CK A1 Cw : ℝ}
    (hKb : ∀ x, ‖kLoc ψ ζ a x‖ ≤ CK) (hDw : ∀ z, velDerivNorm w z ≤ A1)
    (hw : ∀ z, |w z| ≤ Cw)
    (hH : Integrable (fun p : Phase1 × Phase1 => markedMarginal2 k m G w Z p.1 p.2)) :
    srcS2 ψ ζ a k (m + 2) G w Z =
      Comparison.fluxS2 (k + (m + 2)) (kLoc ψ ζ a) (fun x => w (WithLp.ofLp x))
        (fun x => velGradVec w (WithLp.ofLp x))
        (liftP (markedMarginalCast (k + 2) m (by omega) G w)) (toPhaseN k Z) := by
  unfold srcS2 Comparison.fluxS2
  rw [integral_fin_two_phase]
  simp_rw [append_toPhaseN_two, liftP_toPhaseN, ← markedMarginal2_eq_cast]
  have hint : Integrable (fun p : Phase1 × Phase1 => markedMarginal2 k m G w Z p.1 p.2 *
      (⟪velGradVec w p.1, kLoc ψ ζ a (p.1.1 - p.2.1)⟫ * w p.2)) := by
    refine hH.mul_bdd (c := A1 * CK * Cw) ((((measurable_velGradVec w).comp measurable_fst).inner
        (hK.comp ((measurable_fst.comp measurable_fst).sub
          (measurable_fst.comp measurable_snd)))).mul
        (hwm.comp measurable_snd)).aestronglyMeasurable (ae_of_all _ fun p => ?_)
    rw [norm_mul]
    exact mul_le_mul (norm_inner_velGradVec_le hDw (hKb _) p.1)
      (by rw [Real.norm_eq_abs]; exact hw _) (norm_nonneg _)
      (mul_nonneg (A1_nonneg_of hDw) ((norm_nonneg _).trans (hKb 0)))
  have e := integral_prod _ hint
  simp only at e
  have e2 : ∫ z, ∫ z', markedMarginal2 k m G w Z z z' *
      (fderiv ℝ w z ((0 : Space), kLoc ψ ζ a (z.1 - z'.1)) * w z') =
      ∫ p : Phase1 × Phase1, markedMarginal2 k m G w Z p.1 p.2 *
        (⟪velGradVec w p.1, kLoc ψ ζ a (p.1.1 - p.2.1)⟫ * w p.2) := by
    have e' := e.symm
    simp_rw [inner_velGradVec] at e' ⊢
    exact e'
  rw [e2]
  congr 1
  · push_cast; ring
  · refine integral_congr_ae (ae_of_all _ fun p => ?_)
    simp only [smul_eq_mul, real_inner_comm, Matrix.cons_val_zero, Matrix.cons_val_one,
      Phase.pos, WithLp.ofLp_toLp]
    ring

/-! ### Real `L^q` norms -/

theorem lqNorm_eq_toReal {α E : Type*} [MeasurableSpace α] {μ : Measure α} [NormedAddCommGroup E]
    {g : α → E} {q : ℝ} (hq : 0 < q) (hgm : AEStronglyMeasurable g μ)
    (hg : Integrable (fun x => ‖g x‖ ^ q) μ) :
    eLpNorm g (ENNReal.ofReal q) μ = ENNReal.ofReal ((∫ x, ‖g x‖ ^ q ∂μ) ^ (1 / q)) := by
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by simpa using hq) ENNReal.ofReal_ne_top hgm,
    ENNReal.toReal_ofReal hq.le,
    ← ENNReal.ofReal_rpow_of_nonneg (integral_nonneg fun x => by positivity) (by positivity),
    ofReal_integral_eq_lintegral_ofReal hg (ae_of_all _ fun x => by positivity)]
  congr 1
  refine lintegral_congr fun x => ?_
  rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hq.le]

/-- From an `eLpNorm` bound to the real `(∫‖·‖^q)^{1/q}` bound. -/
theorem lqNorm_le_of_eLpNorm_le {α β E F : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} [NormedAddCommGroup E] [NormedAddCommGroup F]
    {f : α → E} {g : β → F} {q C : ℝ} (hq : 0 < q) (hC : 0 ≤ C)
    (hgm : AEStronglyMeasurable g ν) (hg : Integrable (fun x => ‖g x‖ ^ q) ν)
    (h : eLpNorm f (ENNReal.ofReal q) μ ≤ ENNReal.ofReal C * eLpNorm g (ENNReal.ofReal q) ν) :
    (∫ x, ‖f x‖ ^ q ∂μ) ^ (1 / q) ≤ C * (∫ x, ‖g x‖ ^ q ∂ν) ^ (1 / q) := by
  rw [lqNorm_eq_toReal hq hgm hg, ← ENNReal.ofReal_mul hC] at h
  have hfin : eLpNorm f (ENNReal.ofReal q) μ ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top h
  have hfm := aestronglyMeasurable_of_eLpNorm_ne_top hfin
  have hlow : ENNReal.ofReal ((∫ x, ‖f x‖ ^ q ∂μ) ^ (1 / q)) ≤ eLpNorm f (ENNReal.ofReal q) μ := by
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by simpa using hq) ENNReal.ofReal_ne_top hfm,
      ENNReal.toReal_ofReal hq.le,
      ← ENNReal.ofReal_rpow_of_nonneg (integral_nonneg fun x => by positivity) (by positivity)]
    refine ENNReal.rpow_le_rpow ?_ (by positivity)
    have h1 := enorm_integral_le_lintegral_enorm (μ := μ) (fun x => ‖f x‖ ^ q)
    rw [Real.enorm_eq_ofReal (integral_nonneg fun x => by positivity)] at h1
    refine h1.trans (le_of_eq (lintegral_congr fun x => ?_))
    rw [Real.enorm_eq_ofReal (by positivity), ← ofReal_norm,
      ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hq.le]
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 (hlow.trans h)

/-! ### Measurability and integrability of the marginals -/

theorem measurable_castPS {n n' : ℕ} (h : n = n') : Measurable (castPS h) := by
  subst h; exact measurable_id

theorem integrable_comp_castPS {n n' : ℕ} (h : n = n') {G : Existence.PS n' → ℝ}
    (hG : Integrable G) : Integrable (fun z => G (castPS h z)) := by
  subst h; exact hG

theorem measurable_markedMarginal (k m : ℕ) {G : Existence.PS (k + m) → ℝ} (hG : Measurable G)
    {w : Phase1 → ℝ} (hw : Measurable w) : Measurable (markedMarginal k m G w) := by
  have := sigmaFinite_volume_pi m
  have hf : StronglyMeasurable (fun q : (Fin k → Phase1) × (Fin m → Phase1) =>
      G ((markSplit k m).symm q) * ∏ j, w (q.2 j)) :=
    ((hG.comp (markSplit k m).symm.measurable).mul
      ((measurable_prod_mark hw).comp measurable_snd)).stronglyMeasurable
  exact hf.integral_prod_right'.measurable

theorem measurable_markedMarginalCast {N : ℕ} (k m : ℕ) (h : k + m = N) {G : Existence.PS N → ℝ}
    (hG : Measurable G) {w : Phase1 → ℝ} (hw : Measurable w) :
    Measurable (markedMarginalCast k m h G w) :=
  measurable_markedMarginal k m (hG.comp (measurable_castPS h)) hw

theorem integrable_markedMarginalCast {N : ℕ} (k m : ℕ) (h : k + m = N) {G : Existence.PS N → ℝ}
    (hG : Measurable G) (hGi : Integrable G) (hG0 : ∀ z, 0 ≤ G z) {w : Phase1 → ℝ}
    (hw : Measurable w) {B : ℝ} (hwB : ∀ z, |w z| ≤ B) :
    Integrable (markedMarginalCast k m h G w) := by
  have := integrable_polyWeight_markedMarginal k m (hG.comp (measurable_castPS h)) hw hwB 0
    (by simpa using integrable_comp_castPS h hGi) (fun z => hG0 _)
  simp only [pow_zero, one_mul] at this
  exact this

theorem measurable_snoc_pair (k : ℕ) :
    Measurable fun q : (Fin k → Phase1) × Phase1 => (Fin.snoc q.1 q.2 : Fin (k + 1) → Phase1) :=
  by
  have h := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) => Phase1)
    (Fin.last k)).symm.measurable.comp (measurable_swap (α := Fin k → Phase1) (β := Phase1))
  convert h using 1
  funext q; simp; rfl

/-! ### `eq:allflux` on the marked carrier -/

theorem measurable_retWeight {N k : ℕ} {Gp : Space → ℝ} (hGpm : Measurable Gp) :
    Measurable (retWeight (k := k) N Gp) :=
  (Comparison.measurable_weightP hGpm).comp (toPhaseN k).measurable

theorem eLpNorm_retWeight_mul {N n : ℕ} (Gp : Space → ℝ) (H : (Fin n → Phase1) → ℝ) (r : ℝ≥0∞) :
    eLpNorm (fun Z : Fin n → Phase => Comparison.weightP N Gp Z * liftP H Z) r volume =
      eLpNorm (fun Z : Fin n → Phase1 => retWeight N Gp Z * H Z) r volume :=
  (eLpNorm_comp_toPhaseN (fun Z : Fin n → Phase => Comparison.weightP N Gp Z * liftP H Z) r).symm

variable {Gp : Space → ℝ} {p q : ℝ}

/-- **`‖J_i‖_{q,k} ≤ C κ M_{k+1}`** (eq:allflux, the corresponding source passage) for the registered `Hierarchy.fluxJ`, with
`M_{k+1} = ‖P_{k+1} H_{k+1}‖_q` on the marked carrier (`N = k + (m + 1)`). -/
theorem lq_fluxJ_le (hψ : Potential.IsRadialMollifier ψ) (hζ : 0 < ζ) (hζa : ζ < a)
    (hGp0 : ∀ x, 0 ≤ Gp x) (hGpm : Measurable Gp) (hpq : p.HolderConjugate q) (hq : 4 ≤ q)
    {G : Existence.PS (k + (m + 1)) → ℝ} (hG : Measurable G) {w : Phase1 → ℝ}
    (hwm : Measurable w) {Cw : ℝ} (hw : ∀ z, |w z| ≤ Cw)
    (hM : Integrable fun Z => ‖retWeight (k + (m + 1)) Gp Z *
      markedMarginalCast (k + 1) m (by omega) G w Z‖ ^ q) (i : Fin k) :
    (∫ Z, ‖retWeight (k + (m + 1)) Gp Z • fluxJ ψ ζ a k (m + 1) G w Z i‖ ^ q) ^ (1 / q) ≤
      Comparison.fluxConst * Cw * Comparison.kappa a q *
        (∫ Z, ‖retWeight (k + (m + 1)) Gp Z *
          markedMarginalCast (k + 1) m (by omega) G w Z‖ ^ q) ^ (1 / q) := by
  have hKL := Comparison.zetaKernel_hyp hψ hζ hζa
  have hH1 := measurable_markedMarginalCast (k + 1) m (by omega) hG hwm
  have h := Comparison.flux_J_bound (N := k + (m + 1)) hGp0 hGpm (hζ.trans hζa) hpq hq
    (kLoc ψ ζ a) hKL.1 hKL.2 (fun x => w (WithLp.ofLp x)) (hwm.comp (WithLp.measurable_ofLp _ _))
    (fun z => hw _) (k := k) (by push_cast; linarith) _ (measurable_liftP hH1) i
  have hL : eLpNorm (fun Z : Fin k → Phase1 =>
      retWeight (k + (m + 1)) Gp Z • fluxJ ψ ζ a k (m + 1) G w Z i) (ENNReal.ofReal q) volume =
      eLpNorm (fun Z : Fin k → Phase => Comparison.weightP (k + (m + 1)) Gp Z •
        Comparison.fluxJ (k + (m + 1)) (kLoc ψ ζ a) (fun x => w (WithLp.ofLp x))
          (liftP (markedMarginalCast (k + 1) m (by omega) G w)) i Z) (ENNReal.ofReal q) volume := by
    rw [← eLpNorm_comp_toPhaseN]
    congr 1; funext Z; rw [fluxJ_eq_comparison]; rfl
  rw [← hL, eLpNorm_retWeight_mul] at h
  have hCw : 0 ≤ Cw := (abs_nonneg _).trans (hw 0)
  exact lqNorm_le_of_eLpNorm_le (by linarith)
    (mul_nonneg (mul_nonneg Comparison.fluxConst_nonneg hCw)
      (Real.rpow_nonneg (hζ.trans hζa).le _))
    ((measurable_retWeight hGpm).mul hH1).aestronglyMeasurable hM h

theorem measurable_velGradVec_ofLp (w : Phase1 → ℝ) :
    Measurable fun x : Phase => velGradVec w (WithLp.ofLp x) :=
  (measurable_velGradVec w).comp (WithLp.measurable_ofLp _ _)

/-- **`‖S₁‖_{q,k} ≤ C k κ A₁ M_{k+1}`** (eq:allflux) for the registered `Hierarchy.srcS1`
(`N = k + (m + 1)`, `G ≥ 0` integrable, `|w| ≤ C_w`, `|∇_u w| ≤ A₁`). -/
theorem lq_srcS1_le (hψ : Potential.IsRadialMollifier ψ) (hζ : 0 < ζ) (hζa : ζ < a)
    (hGp0 : ∀ x, 0 ≤ Gp x) (hGpm : Measurable Gp) (hpq : p.HolderConjugate q) (hq : 4 ≤ q)
    {G : Existence.PS (k + (m + 1)) → ℝ} (hG : Measurable G) (hGi : Integrable G)
    (hG0 : ∀ z, 0 ≤ G z) {w : Phase1 → ℝ} (hwm : Measurable w) {Cw A1 : ℝ}
    (hw : ∀ z, |w z| ≤ Cw) (hDw : ∀ z, velDerivNorm w z ≤ A1)
    (hM : Integrable fun Z => ‖retWeight (k + (m + 1)) Gp Z *
      markedMarginalCast (k + 1) m (by omega) G w Z‖ ^ q) :
    (∫ Z, ‖retWeight (k + (m + 1)) Gp Z * srcS1 ψ ζ a k (m + 1) G w Z‖ ^ q) ^ (1 / q) ≤
      Comparison.fluxConst * k * Comparison.kappa a q * A1 *
        (∫ Z, ‖retWeight (k + (m + 1)) Gp Z *
          markedMarginalCast (k + 1) m (by omega) G w Z‖ ^ q) ^ (1 / q) := by
  have hKL := Comparison.zetaKernel_hyp hψ hζ hζa
  obtain ⟨CK0, -, hCK⟩ := exists_bound_kernelSmooth_sub hψ
  have hKb : ∀ x, ‖kLoc ψ ζ a x‖ ≤ CK0 * ((ζ ^ 2)⁻¹ + (a ^ 2)⁻¹) :=
    fun x => hCK ζ a hζ (hζ.trans hζa) x
  have hH1 := measurable_markedMarginalCast (k + 1) m (by omega) hG hwm
  have hH1i := integrable_markedMarginalCast (k + 1) m (by omega) hG hGi hG0 hwm hw
  have h := Comparison.flux_S1_bound (N := k + (m + 1)) hGp0 hGpm (hζ.trans hζa) hpq hq
    (kLoc ψ ζ a) hKL.1 hKL.2 _ (measurable_velGradVec_ofLp w)
    (fun z => by rw [norm_velGradVec]; exact hDw _) (k := k) (by push_cast; linarith) _
    (measurable_liftP hH1)
  have hae : ∀ᵐ Z : Fin k → Phase1, srcS1 ψ ζ a k (m + 1) G w Z =
      Comparison.fluxS1 (k + (m + 1)) (kLoc ψ ζ a) (fun x => velGradVec w (WithLp.ofLp x))
        (liftP (markedMarginalCast (k + 1) m (by omega) G w)) (toPhaseN k Z) := by
    filter_upwards [ae_integrable_snoc hH1i] with Z hZ
    refine srcS1_eq_comparison G hKL.1 hKb hDw ?_
    simp_rw [markedMarginal1_eq_cast]; exact hZ
  have hL : eLpNorm (fun Z : Fin k → Phase1 =>
      retWeight (k + (m + 1)) Gp Z * srcS1 ψ ζ a k (m + 1) G w Z) (ENNReal.ofReal q) volume =
      eLpNorm (fun Z : Fin k → Phase => Comparison.weightP (k + (m + 1)) Gp Z *
        Comparison.fluxS1 (k + (m + 1)) (kLoc ψ ζ a) (fun x => velGradVec w (WithLp.ofLp x))
          (liftP (markedMarginalCast (k + 1) m (by omega) G w)) Z) (ENNReal.ofReal q) volume := by
    rw [← eLpNorm_comp_toPhaseN]
    refine eLpNorm_congr_ae ?_
    filter_upwards [hae] with Z hZ
    rw [hZ]; rfl
  rw [← hL, eLpNorm_retWeight_mul] at h
  have hA1 : 0 ≤ A1 := A1_nonneg_of hDw
  refine lqNorm_le_of_eLpNorm_le (by linarith) ?_
    ((measurable_retWeight hGpm).mul hH1).aestronglyMeasurable hM h
  have := Real.rpow_nonneg (hζ.trans hζa).le (1 - 3 / q)
  exact mul_nonneg (mul_nonneg (mul_nonneg Comparison.fluxConst_nonneg (Nat.cast_nonneg _))
    this) hA1

/-- **`‖S₂‖_{q,k} ≤ C N κ D M_{k+2}`** (eq:allflux) for the registered `Hierarchy.srcS2`
(`N = k + (m + 2)`), with `D` in the form `∫ |∇_u w|^p σ ≤ D^p` on `Phase`. -/
theorem lq_srcS2_le (hψ : Potential.IsRadialMollifier ψ) (hζ : 0 < ζ) (hζa : ζ < a)
    (hGp0 : ∀ x, 0 ≤ Gp x) (hGpm : Measurable Gp) (hpq : p.HolderConjugate q) (hq : 4 ≤ q)
    {G : Existence.PS (k + (m + 2)) → ℝ} (hG : Measurable G) (hGi : Integrable G)
    (hG0 : ∀ z, 0 ≤ G z) {w : Phase1 → ℝ} (hwm : Measurable w) {Cw A1 D : ℝ}
    (hw : ∀ z, |w z| ≤ Cw) (hDw : ∀ z, velDerivNorm w z ≤ A1)
    (hD : ∫⁻ z : Phase, ‖velGradVec w (WithLp.ofLp z)‖ₑ ^ p *
      ENNReal.ofReal (Comparison.sigmaW z) ≤ ENNReal.ofReal D ^ p) (hD0 : 0 ≤ D)
    (hM : Integrable fun Z => ‖retWeight (k + (m + 2)) Gp Z *
      markedMarginalCast (k + 2) m (by omega) G w Z‖ ^ q) :
    (∫ Z, ‖retWeight (k + (m + 2)) Gp Z * srcS2 ψ ζ a k (m + 2) G w Z‖ ^ q) ^ (1 / q) ≤
      (k + (m + 2) : ℕ) * Comparison.fluxConst * Cw * Comparison.kappa a q * D *
        (∫ Z, ‖retWeight (k + (m + 2)) Gp Z *
          markedMarginalCast (k + 2) m (by omega) G w Z‖ ^ q) ^ (1 / q) := by
  have hKL := Comparison.zetaKernel_hyp hψ hζ hζa
  obtain ⟨CK0, -, hCK⟩ := exists_bound_kernelSmooth_sub hψ
  have hKb : ∀ x, ‖kLoc ψ ζ a x‖ ≤ CK0 * ((ζ ^ 2)⁻¹ + (a ^ 2)⁻¹) :=
    fun x => hCK ζ a hζ (hζ.trans hζa) x
  have hH2 := measurable_markedMarginalCast (k + 2) m (by omega) hG hwm
  have hH2i := integrable_markedMarginalCast (k + 2) m (by omega) hG hGi hG0 hwm hw
  have h := Comparison.flux_S2_bound (N := k + (m + 2)) hGp0 hGpm (hζ.trans hζa) hpq hq
    (kLoc ψ ζ a) hKL.1 hKL.2 (fun x => w (WithLp.ofLp x)) (hwm.comp (WithLp.measurable_ofLp _ _))
    (fun z => hw _) _
    (measurable_velGradVec_ofLp w) hD (k := k) (by push_cast; linarith) _ (measurable_liftP hH2)
  have hae : ∀ᵐ Z : Fin k → Phase1, srcS2 ψ ζ a k (m + 2) G w Z =
      Comparison.fluxS2 (k + (m + 2)) (kLoc ψ ζ a) (fun x => w (WithLp.ofLp x))
        (fun x => velGradVec w (WithLp.ofLp x))
        (liftP (markedMarginalCast (k + 2) m (by omega) G w)) (toPhaseN k Z) := by
    filter_upwards [ae_integrable_snoc_two hH2i] with Z hZ
    refine srcS2_eq_comparison G hwm hKL.1 hKb hDw hw ?_
    simp_rw [markedMarginal2_eq_cast]; exact hZ
  have hL : eLpNorm (fun Z : Fin k → Phase1 =>
      retWeight (k + (m + 2)) Gp Z * srcS2 ψ ζ a k (m + 2) G w Z) (ENNReal.ofReal q) volume =
      eLpNorm (fun Z : Fin k → Phase => Comparison.weightP (k + (m + 2)) Gp Z *
        Comparison.fluxS2 (k + (m + 2)) (kLoc ψ ζ a) (fun x => w (WithLp.ofLp x))
          (fun x => velGradVec w (WithLp.ofLp x))
          (liftP (markedMarginalCast (k + 2) m (by omega) G w)) Z) (ENNReal.ofReal q) volume := by
    rw [← eLpNorm_comp_toPhaseN]
    refine eLpNorm_congr_ae ?_
    filter_upwards [hae] with Z hZ
    rw [hZ]; rfl
  rw [← hL, eLpNorm_retWeight_mul] at h
  have hCw : 0 ≤ Cw := (abs_nonneg _).trans (hw 0)
  refine lqNorm_le_of_eLpNorm_le (by linarith) ?_
    ((measurable_retWeight hGpm).mul hH2).aestronglyMeasurable hM h
  have := Real.rpow_nonneg (hζ.trans hζa).le (1 - 3 / q)
  have := Comparison.fluxConst_nonneg
  positivity

theorem srcS3Bound_eq_snoc (b : ℝ) (G : Existence.PS (k + (m + 1)) → ℝ) (w : Phase1 → ℝ) :
    srcS3Bound k b (m + 1) G w = fun Z => 2 * ((m + 1 : ℕ) : ℝ) * b *
      ∫ z, velDerivNorm w z * markedMarginalCast (k + 1) m (by omega) G w (Fin.snoc Z z) := by
  funext Z; simp only [srcS3Bound, markedMarginal1_eq_cast]

theorem measurable_srcS3Bound (b : ℝ) {G : Existence.PS (k + (m + 1)) → ℝ} (hG : Measurable G)
    {w : Phase1 → ℝ} (hwm : Measurable w) : Measurable (srcS3Bound k b (m + 1) G w) := by
  rw [srcS3Bound_eq_snoc]
  have hf : StronglyMeasurable (fun q : (Fin k → Phase1) × Phase1 => velDerivNorm w q.2 *
      markedMarginalCast (k + 1) m (by omega) G w (Fin.snoc q.1 q.2)) :=
    (((measurable_velDerivNorm w).comp measurable_snd).mul
      ((measurable_markedMarginalCast (k + 1) m (by omega) hG hwm).comp
        (measurable_snoc_pair k))).stronglyMeasurable
  exact measurable_const.mul hf.integral_prod_right'.measurable

theorem srcS3Bound_nonneg {b : ℝ} (hb : 0 ≤ b) {G : Existence.PS (k + (m + 1)) → ℝ}
    (hG0 : ∀ z, 0 ≤ G z) {w : Phase1 → ℝ} (hw0 : ∀ z, 0 ≤ w z) (Z : Fin k → Phase1) :
    0 ≤ srcS3Bound k b (m + 1) G w Z := by
  simp only [srcS3Bound]
  refine mul_nonneg (by positivity) (integral_nonneg fun z => mul_nonneg ?_ ?_)
  · rw [← norm_velGradVec]; exact norm_nonneg _
  · exact integral_nonneg fun _ => mul_nonneg (hG0 _) (Finset.prod_nonneg fun _ _ => hw0 _)

/-- **`‖S₃‖_{q,k} ≤ C N b D M_{k+1}`** (eq:allflux): any `S₃` with
`|S₃| ≤ 2(N−k) b ∫|∇_u w| H_{k+1}` a.e. (the conclusion of `abs_omSource_clip_le_ae`) satisfies
`‖P_k S₃‖_q ≤ 2 N b D M_{k+1}` (`N = k + (m + 1)`). -/
theorem lq_srcS3_le (hGp0 : ∀ x, 0 ≤ Gp x) (hGpm : Measurable Gp) (hpq : p.HolderConjugate q)
    (hq : 4 ≤ q) {G : Existence.PS (k + (m + 1)) → ℝ} (hG : Measurable G) (hG0 : ∀ z, 0 ≤ G z)
    {w : Phase1 → ℝ} (hwm : Measurable w) (hw0 : ∀ z, 0 ≤ w z) {b D : ℝ} (hb : 0 ≤ b)
    (hD : ∫⁻ z : Phase, ‖velGradVec w (WithLp.ofLp z)‖ₑ ^ p *
      ENNReal.ofReal (Comparison.sigmaW z) ≤ ENNReal.ofReal D ^ p) (hD0 : 0 ≤ D)
    (hM : Integrable fun Z => ‖retWeight (k + (m + 1)) Gp Z *
      markedMarginalCast (k + 1) m (by omega) G w Z‖ ^ q)
    {S3 : (Fin k → Phase1) → ℝ} (hS3m : AEStronglyMeasurable S3) (hS3 : ∀ᵐ Z, |S3 Z| ≤ srcS3Bound k b (m + 1) G w Z) :
    (∫ Z, ‖retWeight (k + (m + 1)) Gp Z * S3 Z‖ ^ q) ^ (1 / q) ≤
      2 * (k + (m + 1) : ℕ) * b * D *
        (∫ Z, ‖retWeight (k + (m + 1)) Gp Z *
          markedMarginalCast (k + 1) m (by omega) G w Z‖ ^ q) ^ (1 / q) := by
  have hH1 := measurable_markedMarginalCast (k + 1) m (by omega) hG hwm
  have h := Comparison.flux_S3_bound (N := k + (m + 1)) hGp0 hGpm hpq hb _
    (measurable_velGradVec_ofLp w) hD (k := k) (by push_cast; linarith) _ (measurable_liftP hH1)
    (liftP (srcS3Bound k b (m + 1) G w)) (measurable_liftP (measurable_srcS3Bound b hG hwm))
    (fun Z => by
      show |srcS3Bound k b (m + 1) G w (fun i => WithLp.ofLp (Z i))| ≤ _
      rw [abs_of_nonneg (srcS3Bound_nonneg hb hG0 hw0 _), integral_fin_one_phase]
      simp only [srcS3Bound, markedMarginal1_eq_cast]
      have e : ∀ z : Phase1, Fin.append Z (fun _ : Fin 1 => WithLp.toLp 2 z) =
          toPhaseN (k + 1) (Fin.snoc (fun i => WithLp.ofLp (Z i)) z) :=
        fun z => append_toPhaseN_one (fun i => WithLp.ofLp (Z i)) z
      simp_rw [e, liftP_toPhaseN, smul_eq_mul, norm_velGradVec]
      refine le_of_eq ?_
      congr 1
      · push_cast; ring
      · exact integral_congr_ae (ae_of_all _ fun z => mul_comm _ _))
  rw [eLpNorm_retWeight_mul, eLpNorm_retWeight_mul] at h
  have hmono : eLpNorm (fun Z => retWeight (k + (m + 1)) Gp Z * S3 Z) (ENNReal.ofReal q) volume ≤
      eLpNorm (fun Z => retWeight (k + (m + 1)) Gp Z * srcS3Bound k b (m + 1) G w Z)
        (ENNReal.ofReal q) volume := by
    refine eLpNorm_mono_ae ((measurable_retWeight hGpm).aestronglyMeasurable.mul hS3m) ?_
    filter_upwards [hS3] with Z hZ
    have hP := (Comparison.weightP_pos (N := k + (m + 1)) hGp0 (toPhaseN k Z)).le
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul, retWeight_eq_weightP,
      abs_of_nonneg hP]
    exact mul_le_mul_of_nonneg_left (hZ.trans (le_abs_self _)) hP
  refine lqNorm_le_of_eLpNorm_le (by linarith) (by positivity)
    ((measurable_retWeight hGpm).mul hH1).aestronglyMeasurable hM (hmono.trans h)

/-! ### Minkowski and pointwise domination for the real `L^q` norms -/

section LqAlgebra

variable {α E : Type*} [MeasurableSpace α] {μ : Measure α} [NormedAddCommGroup E]

theorem lqNorm_le_of_ae_le_mul {F : Type*} [NormedAddCommGroup F] {f : α → E} {g : α → F}
    {c r : ℝ} (hr : 0 < r) (hc : 0 ≤ c) (hfm : AEStronglyMeasurable f μ)
    (hgm : AEStronglyMeasurable g μ) (hg : Integrable (fun x => ‖g x‖ ^ r) μ)
    (h : ∀ᵐ x ∂μ, ‖f x‖ ≤ c * ‖g x‖) :
    (∫ x, ‖f x‖ ^ r ∂μ) ^ (1 / r) ≤ c * (∫ x, ‖g x‖ ^ r ∂μ) ^ (1 / r) :=
  lqNorm_le_of_eLpNorm_le hr hc hgm hg (eLpNorm_le_mul_eLpNorm_of_ae_le_mul hfm h _)

/-- Minkowski for the real `(∫‖·‖^r)^{1/r}`, `r ≥ 1`. -/
theorem lqNorm_add_le {f g : α → E} {r : ℝ} (hr : 1 ≤ r) (hfm : AEStronglyMeasurable f μ)
    (hgm : AEStronglyMeasurable g μ) (hf : Integrable (fun x => ‖f x‖ ^ r) μ)
    (hg : Integrable (fun x => ‖g x‖ ^ r) μ) :
    (∫ x, ‖f x + g x‖ ^ r ∂μ) ^ (1 / r) ≤
      (∫ x, ‖f x‖ ^ r ∂μ) ^ (1 / r) + (∫ x, ‖g x‖ ^ r ∂μ) ^ (1 / r) := by
  have hr0 : 0 < r := by linarith
  have h := eLpNorm_add_le (μ := μ) (f := f) (g := g) (p := ENNReal.ofReal r)
    (by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hr)
  rw [lqNorm_eq_toReal hr0 hfm hf, lqNorm_eq_toReal hr0 hgm hg,
    ← ENNReal.ofReal_add (by positivity) (by positivity)] at h
  have hfin : eLpNorm (f + g) (ENNReal.ofReal r) μ ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top h
  have hsm := aestronglyMeasurable_of_eLpNorm_ne_top hfin
  have hlow : ENNReal.ofReal ((∫ x, ‖f x + g x‖ ^ r ∂μ) ^ (1 / r)) ≤
      eLpNorm (f + g) (ENNReal.ofReal r) μ := by
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by simpa using hr0) ENNReal.ofReal_ne_top hsm,
      ENNReal.toReal_ofReal hr0.le,
      ← ENNReal.ofReal_rpow_of_nonneg (integral_nonneg fun x => by positivity) (by positivity)]
    refine ENNReal.rpow_le_rpow ?_ (by positivity)
    have h1 := enorm_integral_le_lintegral_enorm (μ := μ) (fun x => ‖f x + g x‖ ^ r)
    rw [Real.enorm_eq_ofReal (integral_nonneg fun x => by positivity)] at h1
    refine h1.trans (le_of_eq (lintegral_congr fun x => ?_))
    rw [Real.enorm_eq_ofReal (by positivity), ← ofReal_norm,
      ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hr0.le]
    rfl
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 (hlow.trans h)

end LqAlgebra

end TerminalFieldCoulomb.Hierarchy
