module
public import KineticRiesz.Ext.KRReview.Near

set_option autoImplicit false
public section
noncomputable section

namespace KineticRiesz.Pro.Round

open MeasureTheory Set Filter Topology ProbabilityTheory KineticRiesz.LaneG
  KineticRiesz.Impl.LaneG.Failure KineticRiesz.Impl.LaneG.Perturb Metric
open scoped ENNReal

variable {d n : ℕ}


theorem cost_pair {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (X Y : Ω → Param d) (hX : Measurable X) (hY : Measurable Y)
    {ρ : Measure (Param d)} [IsProbabilityMeasure ρ]
    (hd : μ.map (fun ω => (X ω, Y ω)) ≤ (4 : ℝ≥0∞) • ρ.prod ρ)
    {h t : ℝ} (a b : Fin 2) {M : ℝ≥0∞}
    (hb : ρ.map (fun q => broken h q b t) ≤ M • volume) (s r : ℝ) :
    ∫⁻ ω, ENNReal.ofReal (crossCost s r (broken h (X ω) a t - broken h (Y ω) b t)) ∂μ ≤
       4 * M * ∫⁻ x : Pos d, ENNReal.ofReal (crossCost s r x) := by
  let g : Pos d → ℝ≥0∞ := fun x => ENNReal.ofReal (crossCost s r x)
  have hg : Measurable g := ENNReal.measurable_ofReal.comp (crossCost_meas _ _)
  let G : Param d × Param d → ℝ≥0∞ :=
    fun p => g (broken h p.1 a t - broken h p.2 b t)
  have hG : Measurable G := hg.comp (((broken_meas h a t).comp measurable_fst).sub
    ((broken_meas h b t).comp measurable_snd))
  have hrow : ∀ x : Pos d, ∫⁻ q, g (x - broken h q b t) ∂ρ ≤ M * ∫⁻ z, g z := by
    intro x
    have hm : Measurable (fun z => g (x-z)) := hg.comp (measurable_const.sub measurable_id)
    rw [← lintegral_map hm (broken_meas h b t)]
    refine (lintegral_mono' hb le_rfl).trans_eq ?_
    rw [lintegral_smul_measure, lintegral_sub_left_eq_self, smul_eq_mul]
  change ∫⁻ ω, G (X ω, Y ω) ∂μ ≤ 4 * M * ∫⁻ x, g x
  rw [← lintegral_map hG (hX.prodMk hY)]
  refine (lintegral_mono' hd le_rfl).trans ?_
  rw [lintegral_smul_measure, smul_eq_mul, mul_assoc, lintegral_prod G hG.aemeasurable]
  gcongr
  refine (lintegral_mono (fun x => hrow (broken h x a t))).trans_eq ?_
  rw [lintegral_const, measure_univ, mul_one]

/-- Comparison data for a single endpoint, including an optional common isometry. -/
structure EndpointClose (h t c B L : ℝ) (ω : Fin n → Param d) (Z : Config d (2*n)) : Prop where
  within : ∀ i (a b : Fin 2), a ≠ b →
    c * h ≤ ‖(Z (finProdFinEquiv (a,i))).1 - (Z (finProdFinEquiv (b,i))).1‖
  sep : ∀ i l (a b : Fin 2), i ≠ l →
    8 * B ≤ ‖broken h (ω i) a t - broken h (ω l) b t‖
  cross : ∀ i l (a b : Fin 2), i ≠ l →
    ‖broken h (ω i) a t - broken h (ω l) b t‖ ≤
      ‖(Z (finProdFinEquiv (a,i))).1 - (Z (finProdFinEquiv (b,l))).1‖ + 2 * B
  diam : ∀ i l, ‖(Z i).1 - (Z l).1‖ ≤ L

@[expose] def nearError (s r L : ℝ) (p : Phase d × Phase d) : ℝ :=
  |rieszPotential s (p.1.1 - p.2.1) - potTr s r L p|

theorem cost_cross {s r h t c B L : ℝ} {ω : Fin n → Param d} {Z : Config d (2*n)}
    (hs : 0 < s) (hr : 0 < r) (hr1 : r ≤ 1) (hrL : r ≤ L) (hB : 0 < B)
    (he : EndpointClose h t c B L ω Z) (i l : Fin n) (a b : Fin 2) (hil : i ≠ l) :
    nearError s r L (Z (finProdFinEquiv (a,i)), Z (finProdFinEquiv (b,l))) ≤
      crossCost s r (broken h (ω i) a t - broken h (ω l) b t) := by
  have hb := he.sep i l a b hil
  have hc := he.cross i l a b hil
  have hp := lt_of_lt_of_le (show 0 < 8 * B by positivity) hb
  rw [← crossCost_eq hs hp]
  exact abs_gRad_sub_clamp_le_cross hs.le hr hr1 hrL hp (by linarith) (he.diam _ _)

end KineticRiesz.Pro.Round

