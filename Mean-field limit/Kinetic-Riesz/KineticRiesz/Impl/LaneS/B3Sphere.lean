module

public import KineticRiesz.Impl.LaneS.B3Frame
public import KineticRiesz.Impl.LaneD.PairDensity
public import KineticRiesz.Impl.LaneC.FailIII.PairMember
public import KineticRiesz.LaneG.PolarLaw

/-!
# th:failure (iv), Fiv5 node [B3] (Lane S): bounded density of `(w, n'', u₀)` (sphere change of variables)

Source l.6513-6522 (the law of `(p, n_σ, n_∓)` in the chart variables has a bounded density).

Route (replaces the Jacobian `2θ'(b) sin^{d-2} 2θ` of the source; see Workers/S/notes/B3_PLAN.txt):
`w = p n_σ` has a bounded Lebesgue density (polar coordinates, `capLawPlus_eq`), and `n'' = H_{n_σ} n_∓` with the
reflection `H_{n_σ} = hhFrame e n_σ`; the cap law of `n_∓` is bounded by a multiple of the projected ball measure
`tauS` (D's `capLaw_le`), which every linear isometry preserves. Hence (skew product)
`law(w, n'', u₀) ≤ C • vol ⊗ (tauS ⊗ ϑ-law)` (`map_pairParamLaw_le`).

Author S; reviewer B.
-/

set_option autoImplicit false

@[expose] public section
noncomputable section

namespace KineticRiesz.Impl.LaneS.B3

open MeasureTheory Set Metric KineticRiesz KineticRiesz.LaneG KineticRiesz.Impl.LaneG.Failure
  KineticRiesz.Impl.LaneG.FailEnt KineticRiesz.Impl.LaneD.PairDensity
open scoped ENNReal NNReal

variable {d : ℕ}

/-- Reference measure on directions: the radial projection of Lebesgue measure on the punctured unit ball. -/
abbrev tauS (d : ℕ) : Measure (Pos d) := ((volume : Measure (Pos d)).restrict (pball d)).map nrm

theorem nrm_isometry (L : Pos d ≃ₗᵢ[ℝ] Pos d) (x : Pos d) : L (nrm x) = nrm (L x) := by
  simp [nrm]

theorem tauS_map_isometry (L : Pos d ≃ₗᵢ[ℝ] Pos d) : (tauS d).map L = tauS d := by
  have hL : Measurable L := L.continuous.measurable
  have hpre : (L : Pos d → Pos d) ⁻¹' pball d = pball d := by
    ext x; simp [pball]
  have hA : ((volume : Measure (Pos d)).restrict (pball d)).map L =
      (volume : Measure (Pos d)).restrict (pball d) := by
    have := (L.measurePreserving.restrict_preimage (measurableSet_pball (d := d))).map_eq
    rwa [hpre] at this
  rw [tauS, Measure.map_map hL measurable_nrm]
  have hc : (L : Pos d → Pos d) ∘ nrm = nrm ∘ L := funext (nrm_isometry L)
  rw [hc, ← Measure.map_map measurable_nrm hL, hA]

instance isFiniteMeasure_tauS : IsFiniteMeasure (tauS d) := by
  have : IsFiniteMeasure ((volume : Measure (Pos d)).restrict (pball d)) :=
    isFiniteMeasure_restrict.2 (ne_of_lt (lt_of_le_of_lt (measure_mono diff_subset)
      measure_ball_lt_top))
  infer_instance

theorem measurable_hhFrame_dir (e : Pos d) :
    Measurable (fun y : Pos d × Pos d => hhFrame e (‖y.1‖⁻¹ • y.1) y.2) := by
  unfold hhFrame
  fun_prop

/-- Generic skew-product bound. -/
theorem skew_le {P1 : Measure (ℝ × Pos d)} {P2 : Measure (Pos d × ℝ)} [SFinite P1] [SFinite P2]
    (θ : Measure ℝ) [SFinite θ] {C1 C2 : ℝ≥0} (h1 : P1.map (fun x => x.1 • x.2) ≤ C1 • volume)
    (h2 : P2 ≤ C2 • (tauS d).prod θ) (e : Pos d) :
    (P1.prod P2).map (fun x => (x.1.1 • x.1.2,
        (hhFrame e (‖x.1.1 • x.1.2‖⁻¹ • (x.1.1 • x.1.2)) x.2.1, x.2.2))) ≤
      (C1 * C2) • (volume : Measure (Pos d)).prod ((tauS d).prod θ) := by
  have hf : Measurable (fun x : ℝ × Pos d => x.1 • x.2) := by fun_prop
  set sk : Pos d × (Pos d × ℝ) → Pos d × (Pos d × ℝ) :=
    fun y => (y.1, (hhFrame e (‖y.1‖⁻¹ • y.1) y.2.1, y.2.2)) with hsk
  have hskm : Measurable sk :=
    measurable_fst.prodMk (((measurable_hhFrame_dir e).comp
      (measurable_fst.prodMk (measurable_fst.comp measurable_snd))).prodMk
      (measurable_snd.comp measurable_snd))
  have hcomp : (fun x : (ℝ × Pos d) × (Pos d × ℝ) => (x.1.1 • x.1.2,
        (hhFrame e (‖x.1.1 • x.1.2‖⁻¹ • (x.1.1 • x.1.2)) x.2.1, x.2.2))) =
      sk ∘ Prod.map (fun x : ℝ × Pos d => x.1 • x.2) id := by
    funext x; rfl
  have hpres : MeasurePreserving sk ((volume : Measure (Pos d)).prod ((tauS d).prod θ))
      ((volume : Measure (Pos d)).prod ((tauS d).prod θ)) := by
    refine (MeasurePreserving.id (volume : Measure (Pos d))).skew_product
      (g := fun w (y : Pos d × ℝ) => (hhFrame e (‖w‖⁻¹ • w) y.1, y.2)) ?_ (ae_of_all _ fun w => ?_)
    · exact ((measurable_hhFrame_dir e).comp
        (measurable_fst.prodMk (measurable_fst.comp measurable_snd))).prodMk
        (measurable_snd.comp measurable_snd)
    · have hg : (fun y : Pos d × ℝ => (hhFrame e (‖w‖⁻¹ • w) y.1, y.2)) =
          Prod.map (hhLIE e (‖w‖⁻¹ • w)) id := by funext y; rfl
      rw [hg, ← Measure.map_prod_map _ _ (hhLIE e _).continuous.measurable measurable_id,
        tauS_map_isometry, Measure.map_id]
  rw [hcomp, ← Measure.map_map hskm (hf.prodMap measurable_id),
    ← Measure.map_prod_map _ _ hf measurable_id, Measure.map_id]
  calc ((P1.map fun x => x.1 • x.2).prod P2).map sk
      ≤ ((C1 • (volume : Measure (Pos d))).prod (C2 • (tauS d).prod θ)).map sk :=
        Measure.map_mono (Measure.prod_mono h1 h2) hskm
    _ = (C1 * C2) • (volume : Measure (Pos d)).prod ((tauS d).prod θ) := by
        rw [Measure.prod_smul_left, Measure.prod_smul_right, Measure.map_smul, Measure.map_smul,
          hpres.map_eq, smul_smul]
        all_goals exact hskm.aemeasurable

/-- The law of `p n` is `capLawPlus` (polar form of Lane C's integral identity). -/
theorem map_smul_capN {π : ℝ → ℝ} {g : Pos d → ℝ} (hπm : Measurable π) (hπpos : ∀ r, π r ≠ 0 → 0 < r)
    (hgm : Measurable g) :
    (((volume : Measure ℝ).withDensity fun x => ENNReal.ofReal (π x)).prod
        (KineticRiesz.Impl.LaneC.FailIII.capN g)).map (fun x => x.1 • x.2) = capLawPlus π g := by
  have hf : Measurable (fun x : ℝ × Pos d => x.1 • x.2) := by fun_prop
  haveI : SFinite (KineticRiesz.Impl.LaneC.FailIII.capN g) := by
    unfold KineticRiesz.Impl.LaneC.FailIII.capN; infer_instance
  ext A hA
  rw [Measure.map_apply hf hA, Measure.prod_apply (hf hA), ← lintegral_indicator_one hA,
    KineticRiesz.Impl.LaneC.FailIII.lintegral_capLawPlus hπm hπpos hgm (measurable_one.indicator hA)]
  refine lintegral_congr fun x => ?_
  rw [← lintegral_indicator_one (measurable_prodMk_left (hf hA))]
  rfl

/-- `capLawPlus π g ≤ C • volume` for bounded `π, g` with `π = 0` near `0`. -/
theorem capLawPlus_le (hd : 1 ≤ d) {π : ℝ → ℝ} {g : Pos d → ℝ} (hπm : Measurable π) (hgm : Measurable g)
    (hg : ∀ x, 0 ≤ g x) {pmin Mπ Mg : ℝ} (hpmin : 0 < pmin) (hπK : ∀ r, π r ≠ 0 → pmin ≤ r)
    (hπ0 : ∀ r, 0 ≤ π r) (hπM : ∀ r, π r ≤ Mπ) (hgM : ∀ x, g x ≤ Mg) :
    capLawPlus π g ≤ (Real.toNNReal (Mπ * Mg * pmin ^ (1 - (d : ℝ))) : ℝ≥0∞) • volume := by
  rw [capLawPlus_eq hd hπm hgm hg, ← withDensity_const]
  refine withDensity_mono (Filter.Eventually.of_forall fun u => ?_)
  show ENNReal.ofReal _ ≤ ENNReal.ofReal _
  refine ENNReal.ofReal_le_ofReal ?_
  unfold polarDens
  by_cases h0 : π ‖u‖ = 0
  · rw [h0, zero_mul, zero_mul]
    have hMπ : 0 ≤ Mπ := (hπ0 0).trans (hπM 0)
    have hMg : 0 ≤ Mg := (hg 0).trans (hgM 0)
    positivity
  · have hp := hπK _ h0
    have hu : 0 < ‖u‖ := hpmin.trans_le hp
    have hpow : ‖u‖ ^ (1 - (d : ℝ)) ≤ pmin ^ (1 - (d : ℝ)) :=
      Real.rpow_le_rpow_of_nonpos hpmin hp (by
        have : (1 : ℝ) ≤ d := by exact_mod_cast hd
        linarith)
    have hMg : 0 ≤ Mg := (hg 0).trans (hgM 0)
    have h1 : π ‖u‖ * g (‖u‖⁻¹ • u) ≤ Mπ * Mg :=
      mul_le_mul (hπM _) (hgM _) (hg _) ((hπ0 0).trans (hπM 0))
    exact mul_le_mul h1 hpow (Real.rpow_nonneg hu.le _)
      (mul_nonneg ((hπ0 0).trans (hπM 0)) hMg)

end KineticRiesz.Impl.LaneS.B3
