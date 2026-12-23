module

public import KineticRiesz.Pro.LE20Time
public import KineticRiesz.Impl.LaneP.LemEst.LE20Slice

set_option autoImplicit false

public section

open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal

namespace KineticRiesz.Impl.LaneP.LemEst

open KineticRiesz KineticRiesz.LaneF KineticRiesz.Impl.LaneF

noncomputable section

variable {d q : ℕ}

@[expose] def le20A (d q : ℕ) (R : ℝ) := (4 * Real.pi * (R + 1)) ^ q * 2 ^ (d - 2 * q)
@[expose] def le20Theta (a p : ℝ) : ℝ := 1 + 2 ^ a / (1 - (2 : ℝ) ^ (a - p))
@[expose] def le20Vol (d : ℕ) (R : ℝ) := (volume (closedBall (0 : Phase d) R)).toReal
@[expose] def le20VelVol (d : ℕ) (R : ℝ) := (volume (closedBall (0 : Pos d) R)).toReal

@[expose] def le20Weight (q : ℕ) (hq : 2 * q ≤ d) (a : ℝ) (f g : Phase d → ℝ) (z z' : Phase d) : ℝ≥0∞ :=
  if 0 < f z ∧ 0 < g z' then ENNReal.ofReal (1 + gridDist q hq z.1 z'.1 ^ (-a)) else 0

theorem le20Weight_meas (q : ℕ) (hq : 2 * q ≤ d) (a : ℝ) {f g : Phase d → ℝ} (hf : Measurable f)
    (hg : Measurable g) :
    Measurable (fun x : Phase d × Phase d => le20Weight q hq a f g x.1 x.2) := by
  have hD : Measurable (fun x : Phase d × Phase d => gridDist q hq x.1.1 x.2.1) :=
    by
      have hpair : Continuous (fun x : Phase d × Phase d => (x.1.1, x.2.1)) := by fun_prop
      have hcomp := (continuous_gridDist q hq).comp hpair
      simpa only [Function.comp_def] using hcomp.measurable
  exact Measurable.ite ((measurableSet_lt measurable_const (hf.comp measurable_fst)).inter
      (measurableSet_lt measurable_const (hg.comp measurable_snd)))
    (measurable_const.add (hD.pow_const (-a))).ennreal_ofReal measurable_const

theorem le20Theta_nonneg {a p : ℝ} (hap : a < p) : 0 ≤ le20Theta a p := by
  have h : 0 < 1 - (2 : ℝ) ^ (a - p) :=
    sub_pos.2 (Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (sub_neg.2 hap))
  unfold le20Theta
  positivity

theorem le20_ball {R C : ℝ} {F : Phase d → ℝ≥0∞} (h : ∀ z, F z ≠ 0 → ‖z‖ ≤ R ∧ F z ≤ ENNReal.ofReal C) :
    ∫⁻ z, F z ≤ ENNReal.ofReal (le20Vol d R * C) := by
  have hball : MeasurableSet (closedBall (0 : Phase d) R) := isClosed_closedBall.measurableSet
  have hm : F ≤ (closedBall (0 : Phase d) R).indicator (fun _ => ENNReal.ofReal C) := by
    intro z
    by_cases hz : F z = 0
    · rw [hz]; exact bot_le
    obtain ⟨hR, hC⟩ := h z hz
    rw [indicator_of_mem (mem_closedBall_zero_iff.mpr hR)]
    exact hC
  refine (lintegral_mono hm).trans ?_
  rw [lintegral_indicator hball, setLIntegral_const, le20Vol, ENNReal.ofReal_mul ENNReal.toReal_nonneg,
    ENNReal.ofReal_toReal (measure_closedBall_lt_top.ne), mul_comm]

@[expose] def le20Q0 (d q : ℕ) (R Rr a : ℝ) : ℝ :=
  le20Vol d R * (le20VelVol d R * (le20A d q Rr + le20A d q Rr * le20Theta a (↑(d-q : ℕ))) +
    le20Vol d R * 2)

theorem le20_mass (q : ℕ) (hq : 2 * q ≤ d) {a R Rr : ℝ} (ha : 0 ≤ a)
    (hap : a < ((d - q : ℕ) : ℝ)) (hRr : 0 ≤ Rr)
    {f g : Phase d → ℝ} (hfm : Measurable f) (hf : ∀ z, 0 < f z → ‖z‖ ≤ R)
    (hg : ∀ z, 0 < g z → ‖z‖ ≤ R ∧ ∀ l, planeRadius q hq l z.1 ≤ Rr) :
    (∫⁻ z', ∫⁻ z, le20Weight q hq a f g z z') ≤ ENNReal.ofReal (le20Q0 d q R Rr a) := by
  apply le20_ball
  intro z' hz'
  have hg' : 0 < g z' := by
    by_contra h
    apply hz'
    simp [le20Weight, h]
  obtain ⟨hR', hr'⟩ := hg z' hg'
  refine ⟨hR', ?_⟩
  let S := {z : Phase d | 0 < f z}
  have hS : ∀ z ∈ S, z.1 ∈ univ ∧ ‖z.2‖ ≤ R :=
    fun z hz => ⟨mem_univ _, (norm_snd_le z).trans (hf z hz)⟩
  have hvel : ∀ x : Pos d, x ∈ univ →
      volume {v : Pos d | ‖v‖ ≤ R ∧ gridDist q hq x z'.1 ≤ 2 * (1/2)} ≤ ENNReal.ofReal (le20VelVol d R) := by
    intro x _
    rw [le20VelVol, ENNReal.ofReal_toReal measure_closedBall_lt_top.ne]
    exact measure_mono (fun v hv => mem_closedBall_zero_iff.mpr hv.1)
  have hnear := slice_core q hq S univ R hS Prod.fst Prod.fst (b := 1/2) (ρ := 1) ha hap
    one_pos le_rfl ENNReal.toReal_nonneg hRr z' hr' (fun z _ hz => by simpa using hz) hvel
  simp only [Real.one_rpow, mul_one] at hnear
  let G := fun z : Phase d => if 0 < f z then ENNReal.ofReal 2 else 0
  have hG : Measurable G := by
    exact Measurable.ite (measurableSet_lt measurable_const hfm) measurable_const measurable_const
  have hfar : (∫⁻ z, G z) ≤ ENNReal.ofReal (le20Vol d R * 2) := by
    apply le20_ball
    intro z hz
    by_cases h : 0 < f z
    · exact ⟨hf z h, by simp [G, h]⟩
    · exact absurd (by simp [G, h] : G z = 0) hz
  have hA : 0 ≤ le20A d q Rr := by unfold le20A; positivity
  have hθ := le20Theta_nonneg hap
  have hV : 0 ≤ le20VelVol d R := ENNReal.toReal_nonneg
  have hV' : 0 ≤ le20Vol d R := ENNReal.toReal_nonneg
  rw [ENNReal.ofReal_add (by positivity) (by positivity)]
  refine le_trans ?_ (add_le_add hnear hfar)
  rw [← lintegral_add_right _ hG]
  apply lintegral_mono
  intro z
  by_cases h : 0 < f z
  · simp only [le20Weight, h, hg', and_self, ↓reduceIte]
    by_cases hD : gridDist q hq z.1 z'.1 ≤ 1
    · have hm : z ∈ {y : Phase d | y ∈ S ∧ gridDist q hq y.1 z'.1 ≤ 2 * (1/2)} := ⟨h, by simpa using hD⟩
      rw [indicator_of_mem hm]
      exact le_self_add
    · have hD' := Real.rpow_le_one_of_one_le_of_nonpos (not_le.1 hD).le (neg_nonpos.mpr ha)
      refine le_trans (b := G z) ?_ le_add_self
      simp only [G, h, ↓reduceIte]
      exact ENNReal.ofReal_le_ofReal (by linarith)
  · simp [le20Weight, h]

end

end KineticRiesz.Impl.LaneP.LemEst
