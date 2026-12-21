module

public import KineticRiesz.Impl.LaneH.GavgEnergy

/-! # Lane H checked helpers: lem:gavg chain, node G11b (finite energy of `g`, l.7885-7900)
Author: worker-H (Claude Opus 5.5), 2026-12-14. Checked-helper candidates, not anchors.
`H(f) < ∞` (all three parts) for `f ≤ B` carried by a box `|x|, |v| ≤ R`, `0 < s < d`.
The consumer applies this to `g = sol(∓h)` (bounded and supported in `K_η`, l.7786-7793). -/

set_option autoImplicit false

public section

namespace KineticRiesz.Impl.LaneH

open MeasureTheory Set Filter KineticRiesz
open scoped ENNReal NNReal

variable {d : ℕ}

/-- `H₊ < ∞` when the lower spatial density is dominated by a bounded integrable `c ≥ 0`. -/
theorem interactionPos_lt_top_of_le (hd : 1 ≤ d) {s : ℝ} (hs : 0 < s) (hsd : s < d)
    {f : Phase d → ℝ} {c : Pos d → ℝ} (hcm : Measurable c) (hc0 : ∀ x, 0 ≤ c x)
    (hci : Integrable c) {Mc : ℝ} (hMc : ∀ x, c x ≤ Mc)
    (hρ : ∀ x, spatialDensityL f x ≤ ENNReal.ofReal (c x)) :
    interactionPos s f < ⊤ := by
  have hsd' : s - 1 + 1 < d := by linarith
  have hn := KineticRiesz.LaneA.integrable_nearOne hd hsd'
  set K : ℝ := (1 / s) * (Mc * (∫ y : Pos d, KineticRiesz.LaneA.nearOne (s - 1) y) + ∫ y, c y)
    with hK
  have hgm := KineticRiesz.Impl.LaneD.FieldConv.measurable_rieszPotential (d := d) s
  have hinner : ∀ x : Pos d, ∫⁻ y, ENNReal.ofReal (rieszPotential s (x - y) * c y) ≤
      ENNReal.ofReal K := fun x => by
    have hbi : Integrable (fun y => (1 / s) *
        (KineticRiesz.LaneA.nearOne (s - 1) (x - y) * Mc + c y)) :=
      (((hn.comp_sub_left x).mul_const Mc).add hci).const_mul _
    have hval : ∫ y, (1 / s) * (KineticRiesz.LaneA.nearOne (s - 1) (x - y) * Mc + c y) = K := by
      rw [integral_const_mul, integral_add ((hn.comp_sub_left x).mul_const Mc) hci,
        integral_mul_const, integral_sub_left_eq_self
          (fun y => KineticRiesz.LaneA.nearOne (s - 1) y) volume x, hK]
      ring
    rw [← hval, ofReal_integral_eq_lintegral_ofReal hbi (ae_of_all _ fun y => mul_nonneg
      (by positivity) (add_nonneg (mul_nonneg (KineticRiesz.LaneA.nearOne_nonneg _ _)
        ((hc0 y).trans (hMc y))) (hc0 y)))]
    refine lintegral_mono fun y => ENNReal.ofReal_le_ofReal ?_
    have hg := KineticRiesz.Impl.LaneD.FieldConv.abs_rieszPotential_le_bdd hs (x - y)
    have hn0 := KineticRiesz.LaneA.nearOne_nonneg (d := d) (s - 1) (x - y)
    have hcy := hc0 y
    have hcM := hMc y
    have hs1 : 0 ≤ 1 / s := by positivity
    calc rieszPotential s (x - y) * c y ≤ |rieszPotential s (x - y)| * c y :=
          mul_le_mul_of_nonneg_right (le_abs_self _) hcy
      _ ≤ (1 / s) * (KineticRiesz.LaneA.nearOne (s - 1) (x - y) + 1) * c y :=
          mul_le_mul_of_nonneg_right hg hcy
      _ = (1 / s) * (KineticRiesz.LaneA.nearOne (s - 1) (x - y) * c y + c y) := by ring
      _ ≤ (1 / s) * (KineticRiesz.LaneA.nearOne (s - 1) (x - y) * Mc + c y) := by gcongr
  unfold interactionPos
  calc ∫⁻ q : Pos d × Pos d, ENNReal.ofReal (rieszPotential s (q.1 - q.2)) *
        spatialDensityL f q.1 * spatialDensityL f q.2
      ≤ ∫⁻ q : Pos d × Pos d, ENNReal.ofReal (c q.1) *
          ENNReal.ofReal (rieszPotential s (q.1 - q.2) * c q.2) := by
        refine lintegral_mono fun q => ?_
        rw [ENNReal.ofReal_mul (rieszPotential_nonneg_of_pos hs _)]
        calc ENNReal.ofReal (rieszPotential s (q.1 - q.2)) * spatialDensityL f q.1 *
              spatialDensityL f q.2
            ≤ ENNReal.ofReal (rieszPotential s (q.1 - q.2)) * ENNReal.ofReal (c q.1) *
                ENNReal.ofReal (c q.2) := mul_le_mul' (mul_le_mul' le_rfl (hρ _)) (hρ _)
          _ = _ := by ring
    _ = ∫⁻ x, ENNReal.ofReal (c x) * ∫⁻ y, ENNReal.ofReal (rieszPotential s (x - y) * c y) := by
        have hmeas : AEMeasurable (fun q : Pos d × Pos d => ENNReal.ofReal (c q.1) *
            ENNReal.ofReal (rieszPotential s (q.1 - q.2) * c q.2))
            ((volume : Measure (Pos d)).prod volume) :=
          ((hcm.comp measurable_fst).ennreal_ofReal.mul
            (((hgm.comp (measurable_fst.sub measurable_snd)).mul
              (hcm.comp measurable_snd)).ennreal_ofReal)).aemeasurable
        rw [show (volume : Measure (Pos d × Pos d)) = (volume : Measure (Pos d)).prod volume from rfl,
          lintegral_prod _ hmeas]
        refine lintegral_congr fun x => ?_
        dsimp only
        rw [lintegral_const_mul (f := fun y => ENNReal.ofReal (rieszPotential s (x - y) * c y)) _
          ((hgm.comp (measurable_const.sub measurable_id)).mul hcm).ennreal_ofReal]
    _ ≤ ∫⁻ x, ENNReal.ofReal (c x) * ENNReal.ofReal K :=
        lintegral_mono fun x => mul_le_mul' le_rfl (hinner x)
    _ = ENNReal.ofReal (∫ x, c x) * ENNReal.ofReal K := by
        rw [lintegral_mul_const _ hcm.ennreal_ofReal,
          ← ofReal_integral_eq_lintegral_ofReal hci (ae_of_all _ hc0)]
    _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top

/-- G11b: an `f ≤ B` vanishing off the box `|x|, |v| ≤ R` has finite energy (`0 < s < d`). -/
theorem vlasovEnergyFinite_of_bdd_box (hd : 1 ≤ d) {s : ℝ} (hs : 0 < s) (hsd : s < d)
    {f : Phase d → ℝ} {B R : ℝ} (hB : ∀ z, f z ≤ B)
    (hR : ∀ z, f z ≠ 0 → ‖z.1‖ ≤ R ∧ ‖z.2‖ ≤ R) : VlasovEnergyFinite s f := by
  set B' : ℝ := max B 0
  set ball : Set (Pos d) := Metric.closedBall (0 : Pos d) R
  have hball : MeasurableSet ball := Metric.isClosed_closedBall.measurableSet
  have hvol : volume ball < ⊤ := (isCompact_closedBall (0 : Pos d) R).measure_lt_top
  have hbox : volume (ball ×ˢ ball) < ⊤ :=
    ((isCompact_closedBall (0 : Pos d) R).prod (isCompact_closedBall (0 : Pos d) R)).measure_lt_top
  -- pointwise: `ofReal (w * f z) ≤ 1_box(z) ofReal (W * B')` for `0 ≤ w ≤ W` on the box
  have hpt : ∀ (w : Phase d → ℝ) (W : ℝ), (∀ z, 0 ≤ w z) → (∀ z, ‖z.2‖ ≤ R → w z ≤ W) → ∀ z,
      ENNReal.ofReal (w z * f z) ≤ (ball ×ˢ ball).indicator (fun _ => ENNReal.ofReal (W * B')) z := by
    intro w W hw hW z
    by_cases hz : f z = 0
    · simp [hz]
    obtain ⟨h1, h2⟩ := hR z hz
    have hmem : z ∈ ball ×ˢ ball := ⟨by simpa [ball] using h1, by simpa [ball] using h2⟩
    rw [indicator_of_mem hmem]
    refine ENNReal.ofReal_le_ofReal ?_
    rcases le_or_gt (f z) 0 with hf | hf
    · have : w z * f z ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (hw z) hf
      exact this.trans (mul_nonneg ((hw z).trans (hW z h2)) (le_max_right _ _))
    · exact mul_le_mul (hW z h2) ((hB z).trans (le_max_left _ _)) hf.le ((hw z).trans (hW z h2))
  refine ⟨?_, ?_, interactionNeg_lt_top hs f⟩
  · -- kinetic part
    unfold kineticPart
    calc ∫⁻ z, ENNReal.ofReal (‖z.2‖ ^ 2 * f z)
        ≤ ∫⁻ z, (ball ×ˢ ball).indicator (fun _ => ENNReal.ofReal (R ^ 2 * B')) z :=
          lintegral_mono (hpt (fun z => ‖z.2‖ ^ 2) (R ^ 2) (fun z => by positivity)
            (fun z hz => pow_le_pow_left₀ (norm_nonneg _) hz 2))
      _ = ENNReal.ofReal (R ^ 2 * B') * volume (ball ×ˢ ball) :=
          lintegral_indicator_const (hball.prod hball) _
      _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top hbox
  · -- interaction part, via the spatial-density bound `ρ_f ≤ B' |B_R| 1_{B_R}`
    set c : Pos d → ℝ := ball.indicator (fun _ => B' * (volume ball).toReal)
    have hc0 : ∀ x, 0 ≤ c x := fun x => by
      simp only [c]
      exact indicator_nonneg (fun _ _ => mul_nonneg (le_max_right _ _) ENNReal.toReal_nonneg) x
    refine interactionPos_lt_top_of_le hd hs hsd (c := c) (Mc := B' * (volume ball).toReal)
      (measurable_const.indicator hball) hc0
      ?_ (fun x => ?_) (fun x => ?_)
    · rw [integrable_indicator_iff hball]
      exact integrableOn_const hvol.ne
    · simp only [c]
      exact indicator_le_self' (fun _ _ => mul_nonneg (le_max_right _ _) ENNReal.toReal_nonneg) x
    · unfold spatialDensityL
      have hv : ∀ v, ENNReal.ofReal (f (x, v)) ≤
          (ball ×ˢ ball).indicator (fun _ => ENNReal.ofReal (1 * B')) (x, v) := fun v => by
        simpa using hpt (fun _ => 1) 1 (fun _ => zero_le_one) (fun _ _ => le_rfl) (x, v)
      by_cases hx : x ∈ ball
      · calc ∫⁻ v, ENNReal.ofReal (f (x, v))
            ≤ ∫⁻ v, ball.indicator (fun _ => ENNReal.ofReal B') v := lintegral_mono fun v => by
              refine (hv v).trans ?_
              by_cases hvb : v ∈ ball
              · rw [indicator_of_mem (show (x, v) ∈ ball ×ˢ ball from ⟨hx, hvb⟩),
                  indicator_of_mem hvb, one_mul]
              · rw [indicator_of_notMem (fun h => hvb h.2)]; exact zero_le
          _ = ENNReal.ofReal B' * volume ball := lintegral_indicator_const hball _
          _ = ENNReal.ofReal (c x) := by
              simp only [c, indicator_of_mem hx]
              rw [ENNReal.ofReal_mul (le_max_right _ _), ENNReal.ofReal_toReal hvol.ne]
      · have h0 : ∀ v, ENNReal.ofReal (f (x, v)) = 0 := fun v => le_antisymm
          ((hv v).trans (by rw [indicator_of_notMem (fun h => hx h.1)])) zero_le
        simp [h0]

end KineticRiesz.Impl.LaneH
