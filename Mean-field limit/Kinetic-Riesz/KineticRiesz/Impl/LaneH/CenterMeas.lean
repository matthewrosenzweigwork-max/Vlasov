module

public import KineticRiesz.Impl.LaneH.KernelField
public import KineticRiesz.Impl.LaneH.CentersBall

/-!
# G4: measurability of the center event, and the a.e. form of the field bound under `π`

* `centerEvent_iff_finset`: for each center, the count condition of eq:count over all radii
  `R ∈ [B, R₀]` is equivalent to a condition over the finitely many index sets `J ∌ i`. For a
  nonempty `J` it depends on `ϖ` only through `max_{l ∈ J} |c_l - c_i|`, and the set of admissible
  values of that maximum is an upper set of `ℝ`.
* `measurableSet_centerEvent`. Without it `ProbabilityTheory.cond` would only restrict to a
  measurable hull. `paramLaw_ae_centerEvent`: `CenterEvent` holds `π`-a.s.
* `paramLaw_ae_boosts_mem_ball`: the boost analogue of `paramLaw_ae_centers_mem_ball`.
* `extField_small_allk_ae`: `extField_small_allk` almost surely under the frozen `paramLaw`, with the
  anchor's parameters `B = L^{-D}`, `R₀ = 2r + 1` and restricted densities of radius `r`.
-/

set_option autoImplicit false

public section

namespace KineticRiesz.Impl.LaneH

open MeasureTheory Filter Topology Metric

/-- eq:count over all radii is equivalent to a condition over finitely many index sets -/
theorem centerEvent_iff_finset {d L : ℕ} (B C₀ R₀ : ℝ) (ϖ : Fin L → Pos d × Pos d) :
    LaneH.CenterEvent B C₀ R₀ ϖ ↔
      (∀ i j, i ≠ j → 8 * B < ‖(ϖ i).1 - (ϖ j).1‖) ∧
      ∀ i, ∀ J : Finset (Fin L), i ∉ J → ∀ R, B ≤ R → R ≤ R₀ →
        (∀ l ∈ J, ‖(ϖ l).1 - (ϖ i).1‖ ≤ R) →
        (J.card : ℝ) ≤ C₀ * ((L : ℝ) * R ^ d + Real.log L) := by
  unfold LaneH.CenterEvent
  refine and_congr Iff.rfl ⟨fun h i J hiJ R hB hR hJ => ?_, fun h i R hB hR => ?_⟩
  · refine le_trans ?_ (h i R hB hR)
    have hsub : J ⊆ Finset.univ.filter (fun l => l ≠ i ∧ ‖(ϖ l).1 - (ϖ i).1‖ ≤ R) :=
      fun l hl => Finset.mem_filter.2 ⟨Finset.mem_univ _, fun hli => hiJ (hli ▸ hl), hJ l hl⟩
    exact_mod_cast Finset.card_le_card hsub
  · exact h i _ (by simp) R hB hR fun l hl => (Finset.mem_filter.1 hl).2.2

theorem measurable_centerDist {d L : ℕ} (i j : Fin L) :
    Measurable fun ϖ : Fin L → Pos d × Pos d => ‖(ϖ j).1 - (ϖ i).1‖ :=
  ((continuous_apply j).fst.sub (continuous_apply i).fst).norm.measurable

/-- the count condition for one index set is measurable -/
theorem measurableSet_countCond {d L : ℕ} (B R₀ c : ℝ) (φ : ℝ → ℝ) (i : Fin L)
    (J : Finset (Fin L)) :
    MeasurableSet {ϖ : Fin L → Pos d × Pos d | ∀ R, B ≤ R → R ≤ R₀ →
      (∀ l ∈ J, ‖(ϖ l).1 - (ϖ i).1‖ ≤ R) → c ≤ φ R} := by
  rcases J.eq_empty_or_nonempty with rfl | hJ
  · have h : {ϖ : Fin L → Pos d × Pos d | ∀ R, B ≤ R → R ≤ R₀ →
        (∀ l ∈ (∅ : Finset (Fin L)), ‖(ϖ l).1 - (ϖ i).1‖ ≤ R) → c ≤ φ R} =
        {_ϖ | ∀ R, B ≤ R → R ≤ R₀ → c ≤ φ R} := by
      ext ϖ; simp
    rw [h]
    exact MeasurableSet.const _
  · set A : Set ℝ := {T | ∀ R, B ≤ R → R ≤ R₀ → T ≤ R → c ≤ φ R} with hAdef
    have hup : IsUpperSet A := fun T T' hTT' hT R hB hR hT'R => hT R hB hR (hTT'.trans hT'R)
    have hA : MeasurableSet A := hup.ordConnected.measurableSet
    have hg : Measurable (J.sup' hJ fun l (ϖ : Fin L → Pos d × Pos d) => ‖(ϖ l).1 - (ϖ i).1‖) :=
      Finset.measurable_sup' hJ fun l _ => measurable_centerDist i l
    have heq : {ϖ : Fin L → Pos d × Pos d | ∀ R, B ≤ R → R ≤ R₀ →
        (∀ l ∈ J, ‖(ϖ l).1 - (ϖ i).1‖ ≤ R) → c ≤ φ R} =
        (J.sup' hJ fun l (ϖ : Fin L → Pos d × Pos d) => ‖(ϖ l).1 - (ϖ i).1‖) ⁻¹' A := by
      ext ϖ
      simp only [Set.mem_ofPred_eq, Set.mem_preimage, hAdef, Finset.sup'_apply,
        Finset.sup'_le_iff]
    rw [heq]
    exact hg hA

/-- the center event is measurable -/
theorem measurableSet_centerEvent {d L : ℕ} (B C₀ R₀ : ℝ) :
    MeasurableSet {ϖ : Fin L → Pos d × Pos d | LaneH.CenterEvent B C₀ R₀ ϖ} := by
  have hset : {ϖ : Fin L → Pos d × Pos d | LaneH.CenterEvent B C₀ R₀ ϖ} =
      {ϖ | (∀ i j, i ≠ j → 8 * B < ‖(ϖ i).1 - (ϖ j).1‖) ∧
        ∀ i, ∀ J : Finset (Fin L), i ∉ J → ∀ R, B ≤ R → R ≤ R₀ →
          (∀ l ∈ J, ‖(ϖ l).1 - (ϖ i).1‖ ≤ R) →
          (J.card : ℝ) ≤ C₀ * ((L : ℝ) * R ^ d + Real.log L)} := by
    ext ϖ; exact centerEvent_iff_finset B C₀ R₀ ϖ
  rw [hset]
  refine Measurable.setOf (Measurable.and ?_ ?_)
  · refine Measurable.forall fun i => Measurable.forall fun j => measurable_const.imp ?_
    exact measurableSet_setOfPred.1 (measurableSet_lt measurable_const (measurable_centerDist j i))
  · refine Measurable.forall fun i => Measurable.forall fun J => measurable_const.imp ?_
    exact measurableSet_setOfPred.1 (measurableSet_countCond B R₀ _ _ i J)

/-- the center event holds `π`-almost surely -/
theorem paramLaw_ae_centerEvent {d L : ℕ} (cη pη : Pos d → ℝ) (B C₀ R₀ : ℝ) :
    ∀ᵐ ϖ ∂(LaneH.paramLaw L cη pη B C₀ R₀), LaneH.CenterEvent B C₀ R₀ ϖ := by
  unfold LaneH.paramLaw
  exact ProbabilityTheory.ae_cond_mem (measurableSet_centerEvent B C₀ R₀)

theorem pi_ae_boost_norm_le {d L : ℕ} (r : ℝ) (c p : Pos d → ℝ) (j : Fin L) :
    ∀ᵐ ϖ ∂(Measure.pi (fun _ : Fin L =>
      (LaneG.densLaw c).prod (LaneG.densLaw (LaneH.restrictDensity r p)))), ‖(ϖ j).2‖ ≤ r := by
  have h1 := densLaw_restrictDensity_ae_norm_le r p
  rw [ae_iff] at h1 ⊢
  have hset : {ϖ : Fin L → Pos d × Pos d | ¬ ‖(ϖ j).2‖ ≤ r} =
      Function.eval j ⁻¹' (Set.univ ×ˢ {x : Pos d | ¬ ‖x‖ ≤ r}) := by
    ext ϖ; simp
  rw [hset]
  have : SigmaFinite (LaneG.densLaw c) := by unfold LaneG.densLaw; infer_instance
  have : SigmaFinite (LaneG.densLaw (LaneH.restrictDensity r p)) := by
    unfold LaneG.densLaw; infer_instance
  refine Measure.pi_eval_preimage_null _ ?_
  rw [Measure.prod_prod, h1, mul_zero]

/-- under `paramLaw` with restricted boost density, almost surely every boost lies in the closed
`r`-ball -/
theorem paramLaw_ae_boosts_mem_ball {d L : ℕ} (r : ℝ) (c p : Pos d → ℝ) (B C₀ R₀ : ℝ) :
    ∀ᵐ ϖ ∂(LaneH.paramLaw L c (LaneH.restrictDensity r p) B C₀ R₀), ∀ j, ‖(ϖ j).2‖ ≤ r := by
  unfold LaneH.paramLaw
  have hpi : ∀ᵐ ϖ ∂(Measure.pi (fun _ : Fin L =>
      (LaneG.densLaw c).prod (LaneG.densLaw (LaneH.restrictDensity r p)))), ∀ j, ‖(ϖ j).2‖ ≤ r :=
    ae_all_iff.2 fun j => pi_ae_boost_norm_le r c p j
  exact ProbabilityTheory.cond_absolutelyContinuous.ae_le hpi

/-- G4 field part under `π`: with the anchor's `paramLaw` parameters (`B = L^{-D}`, `R₀ = 2r + 1`,
centers and boosts restricted to radius `r`), almost surely every fixed spatial derivative of
`F_i^ext` is at most `ε` for large `L`, uniformly in `|u| ≤ A` and in `C¹` component families with
supports in the moving-frame `R`-balls and mass at most `M` -/
theorem extField_small_allk_ae {d : ℕ} (hd : 1 ≤ d) {s D C₀ r A R : ℝ} (hs : 0 < s)
    (hD : 1 / (d : ℝ) < D) (hDs : D < 1 / s) (hC₀ : 0 ≤ C₀) (hr : 0 ≤ r) (hR : 0 ≤ R)
    (c p : Pos d → ℝ) (k : ℕ) (M : ℝ) :
    ∀ ε > 0, ∀ᶠ L : ℕ in atTop, ∀ᵐ ϖ ∂(LaneH.paramLaw L (LaneH.restrictDensity r c)
        (LaneH.restrictDensity r p) ((L : ℝ) ^ (-D)) C₀ (2 * r + 1)),
      ∀ u : ℝ, |u| ≤ A → ∀ fam : Fin L → Phase d → ℝ,
      (∀ j, ContDiff ℝ 1 (spatialDensity (fam j))) →
      (∀ j, tsupport (spatialDensity (fam j)) ⊆
        closedBall (((L : ℝ) ^ (-1 / s))⁻¹ • (ϖ j).1 + u • (ϖ j).2) R) →
      (∀ j, ∫ z, ‖spatialDensity (fam j) z‖ ≤ M) →
      ∀ i : Fin L, ∀ x ∈ closedBall (((L : ℝ) ^ (-1 / s))⁻¹ • (ϖ i).1 + u • (ϖ i).2) R,
        ‖iteratedFDeriv ℝ k (extField s fam i) x‖ ≤ ε := by
  intro ε hε
  filter_upwards [extField_small_allk (P := r) (A := A) hd hs hD hDs hC₀
    (by linarith : (0 : ℝ) < 2 * r + 1) (by linarith : 2 * r ≤ 2 * r + 1) hR k M ε hε] with L hL
  have hb := paramLaw_ae_boosts_mem_ball (L := L) r (LaneH.restrictDensity r c) p
    ((L : ℝ) ^ (-D)) C₀ (2 * r + 1)
  filter_upwards [paramLaw_ae_centerEvent (L := L) (LaneH.restrictDensity r c)
      (LaneH.restrictDensity r p) ((L : ℝ) ^ (-D)) C₀ (2 * r + 1),
    paramLaw_ae_centers_mem_ball (L := L) r c (LaneH.restrictDensity r p) ((L : ℝ) ^ (-D)) C₀
      (2 * r + 1), hb] with ϖ hEv hc hp
  exact hL ϖ hEv hc hp

end KineticRiesz.Impl.LaneH
