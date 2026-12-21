module

public import KineticRiesz.Impl.LaneI.X7gHLSMaxPos

set_option autoImplicit false

/-!
# X7g IC.6.5c (part 1): splitting `G = 1{G > α} G + 1{G ≤ α} G` and the weak truncation bound

For `α < ∞` and measurable `G`, the centred maximal function satisfies
`M G ≤ M (1{G > α} G) + α` pointwise, hence for `t > 0`
`vol {ofReal t < M G} ≤ 4^d (ofReal (t/2))⁻¹ ∫ 1{ofReal (t/2) < G} G` (IC.6.5b with `α = ofReal (t/2)`).
-/

@[expose] public section

namespace KineticRiesz.Impl.LaneI.X7gHLS

open MeasureTheory Set Metric
open scoped ENNReal

/-- Averages split: the small part of `G` contributes at most `α` to every closed-ball average. -/
lemma avg_le_avg_indicator_add {d : ℕ} {G : KineticRiesz.Pos d → ℝ≥0∞} (hG : Measurable G)
    {α : ℝ≥0∞} (hα : α ≠ ⊤) (x : KineticRiesz.Pos d) {s : ℝ} (hs : 0 < s) :
    (volume (closedBall x s))⁻¹ * (∫⁻ y in closedBall x s, G y)
      ≤ (volume (closedBall x s))⁻¹ * (∫⁻ y in closedBall x s, indicator {y | α < G y} G y)
        + α := by
  have hv0 : volume (closedBall x s) ≠ 0 := (measure_closedBall_pos volume x hs).ne'
  have hvt : volume (closedBall x s) ≠ ⊤ := measure_closedBall_lt_top.ne
  have hpt : ∀ y, G y ≤ indicator {y | α < G y} G y + α := by
    intro y
    by_cases hy : α < G y
    · rw [indicator_of_mem (show y ∈ {y | α < G y} from hy)]
      exact le_add_right le_rfl
    · rw [indicator_of_notMem (show y ∉ {y | α < G y} from hy), zero_add]
      exact not_lt.1 hy
  have hint : (∫⁻ y in closedBall x s, G y)
      ≤ (∫⁻ y in closedBall x s, indicator {y | α < G y} G y) + α * volume (closedBall x s) := by
    calc (∫⁻ y in closedBall x s, G y)
        ≤ ∫⁻ y in closedBall x s, (indicator {y | α < G y} G y + α) := lintegral_mono hpt
      _ = (∫⁻ y in closedBall x s, indicator {y | α < G y} G y)
            + α * volume (closedBall x s) := by
          rw [lintegral_add_right _ measurable_const, setLIntegral_const]
  calc (volume (closedBall x s))⁻¹ * (∫⁻ y in closedBall x s, G y)
      ≤ (volume (closedBall x s))⁻¹
          * ((∫⁻ y in closedBall x s, indicator {y | α < G y} G y) + α * volume (closedBall x s)) := by
        gcongr
    _ = (volume (closedBall x s))⁻¹ * (∫⁻ y in closedBall x s, indicator {y | α < G y} G y)
          + α := by
        rw [mul_add, mul_left_comm, ENNReal.inv_mul_cancel hv0 hvt, mul_one]

/-- Pointwise split of the centred maximal function at level `α`. -/
lemma maxFn_le_indicator_add {d : ℕ} {G : KineticRiesz.Pos d → ℝ≥0∞} (hG : Measurable G)
    {α : ℝ≥0∞} (hα : α ≠ ⊤) (x : KineticRiesz.Pos d) :
    KineticRiesz.Impl.LaneI.RU1b.maxFn volume G x
      ≤ KineticRiesz.Impl.LaneI.RU1b.maxFn volume (indicator {y | α < G y} G) x + α := by
  refine iSup₂_le (fun s hs => ?_)
  have h1 := avg_le_avg_indicator_add hG hα x (s := s) hs
  have h2 : (volume (closedBall x s))⁻¹ * (∫⁻ y in closedBall x s, indicator {y | α < G y} G y)
      ≤ KineticRiesz.Impl.LaneI.RU1b.maxFn volume (indicator {y | α < G y} G) x :=
    le_iSup₂ (f := fun t (_ : t ∈ Ioi (0 : ℝ)) =>
      (volume (closedBall x t))⁻¹ * (∫⁻ y in closedBall x t, indicator {y | α < G y} G y)) s hs
  exact h1.trans (by gcongr)

/-- Weak truncation bound at level `t > 0` (IC.6.5b with `α = ofReal (t/2)`). -/
lemma volume_maxFn_gt_le {d : ℕ} (hd : 1 ≤ d) {G : KineticRiesz.Pos d → ℝ≥0∞} (hG : Measurable G)
    {t : ℝ} (ht : 0 < t) :
    volume {x : KineticRiesz.Pos d | ENNReal.ofReal t < KineticRiesz.Impl.LaneI.RU1b.maxFn volume G x}
      ≤ 4 ^ d * (ENNReal.ofReal (t / 2))⁻¹
          * (∫⁻ y, indicator {y | ENNReal.ofReal (t / 2) < G y} G y) := by
  have hα0 : 0 < ENNReal.ofReal (t / 2) := ENNReal.ofReal_pos.2 (by linarith)
  have hαt : ENNReal.ofReal (t / 2) ≠ ⊤ := ENNReal.ofReal_ne_top
  have hsub : {x : KineticRiesz.Pos d | ENNReal.ofReal t < KineticRiesz.Impl.LaneI.RU1b.maxFn volume G x}
      ⊆ {x : KineticRiesz.Pos d | ENNReal.ofReal (t / 2)
          < KineticRiesz.Impl.LaneI.RU1b.maxFn volume
              (indicator {y | ENNReal.ofReal (t / 2) < G y} G) x} := by
    intro x hx
    have hx' : ENNReal.ofReal t < KineticRiesz.Impl.LaneI.RU1b.maxFn volume G x := hx
    show ENNReal.ofReal (t / 2) < KineticRiesz.Impl.LaneI.RU1b.maxFn volume
      (indicator {y | ENNReal.ofReal (t / 2) < G y} G) x
    by_contra hcon
    have hcon' : KineticRiesz.Impl.LaneI.RU1b.maxFn volume
        (indicator {y | ENNReal.ofReal (t / 2) < G y} G) x ≤ ENNReal.ofReal (t / 2) := not_lt.1 hcon
    have h1 := maxFn_le_indicator_add hG hαt x
    have h2 : KineticRiesz.Impl.LaneI.RU1b.maxFn volume G x
        ≤ ENNReal.ofReal (t / 2) + ENNReal.ofReal (t / 2) :=
      h1.trans (by gcongr)
    have h3 : ENNReal.ofReal (t / 2) + ENNReal.ofReal (t / 2) = ENNReal.ofReal t := by
      rw [← ENNReal.ofReal_add (by linarith) (by linarith)]
      congr 1
      ring
    rw [h3] at h2
    exact absurd (lt_of_lt_of_le hx' h2) (lt_irrefl _)
  calc volume {x : KineticRiesz.Pos d | ENNReal.ofReal t < KineticRiesz.Impl.LaneI.RU1b.maxFn volume G x}
      ≤ volume {x : KineticRiesz.Pos d | ENNReal.ofReal (t / 2)
          < KineticRiesz.Impl.LaneI.RU1b.maxFn volume
              (indicator {y | ENNReal.ofReal (t / 2) < G y} G) x} := measure_mono hsub
    _ ≤ 4 ^ d * (ENNReal.ofReal (t / 2))⁻¹
          * (∫⁻ y, indicator {y | ENNReal.ofReal (t / 2) < G y} G y) :=
        maxFn_weak_one_one_pos hd _ hα0 hαt

end KineticRiesz.Impl.LaneI.X7gHLS
