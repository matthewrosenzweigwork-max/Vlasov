module
public import KineticRiesz.Pro.ClassBody
public import KineticRiesz.Pro.ClassSlice
public import KineticRiesz.Frozen.LaneF.ConfigMeas

/-! Smooth sampling of deformations with simultaneous bounds on all
finite label projections. -/
set_option autoImplicit false
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology Metric Module
open scoped ENNReal NNReal Pointwise
namespace KineticRiesz.Pro.Class
open KineticRiesz.LaneF

variable {d q n N k m : ℕ} {side : Fin n → Fin q → ℕ}
theorem phaseHaar : (volume : Measure (Phase d)).IsAddHaarMeasure := by
  change ((volume : Measure (Pos d)).prod (volume : Measure (Pos d))).IsAddHaarMeasure
  infer_instance
attribute [local instance] phaseHaar
theorem configHaar : (volume : Measure (Config d N)).IsAddHaarMeasure := by
  let : SigmaFinite (volume : Measure (Phase d)) := Measure.prod.instSigmaFinite
  exact Measure.pi.isAddHaarMeasure (fun _ : Fin N => (volume : Measure (Phase d)))
attribute [local instance] configHaar
variable (e : Fin N ≃ Vertex side)

def GoodNoise (e : Fin N ≃ Vertex side) (t : ℝ) (f : Config d N → ℝ) : Prop :=
  ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f ∧ HasCompactSupport f ∧ (∀ U, 0 ≤ f U) ∧
  IsProbabilityMeasure (configMeas f) ∧
  (∀ U, f U ≠ 0 → gauge e U < (1 + pad (finrank ℝ (Config d N))) * t) ∧
  (∀ U, ENNReal.ofReal (f U) * volume {x : Config d N | gauge e x ≤ t} ≤ 1)

theorem gauge_zero : gauge (d := d) e 0 = 0 := by
  simpa using gauge_smul e 0 (0 : Config d N)

theorem gauge_compact (hS : ∀ i l, 0 < side i l) (t : ℝ) :
    IsCompact {x : Config d N | gauge e x ≤ t} := by
  exact (isCompact_closedBall (0 : Config d N) t).of_isClosed_subset
    (isClosed_le (gauge_cont e) continuous_const)
    fun x hx => mem_closedBall_zero_iff.mpr ((norm_le_gauge e hS x).trans hx)

theorem gauge_pos {t : ℝ} (ht : 0 < t) :
    0 < volume {x : Config d N | gauge e x ≤ t} := by
  have hopen : IsOpen {x : Config d N | gauge e x < t} :=
    isOpen_lt (gauge_cont e) continuous_const
  refine (hopen.measure_pos (volume : Measure (Config d N)) ⟨0,?_⟩).trans_le (measure_mono (fun x hx => (show gauge e x < t from hx).le))
  show gauge e (0 : Config d N) < t
  rwa [gauge_zero]

theorem exists_goodNoise (hS : ∀ i l, 0 < side i l) {t : ℝ} (ht : 0 < t) :
    ∃ f : Config d N → ℝ, GoodNoise e t f := by
  let T := (1 + pad (finrank ℝ (Config d N))) * t
  have hT : t < T := lt_mul_of_one_lt_left ht (lt_add_of_pos_right _ (pad_pos _))
  let A := {x : Config d N | gauge e x ≤ t}
  let B := {x : Config d N | gauge e x < T}
  obtain ⟨χ,hs,hb,hsupp,hone⟩ := exists_contDiff_support_eq_eq_one_iff
    (n := (⊤ : ℕ∞)) (s := B) (t := A) (isOpen_lt (gauge_cont e) continuous_const)
    (isClosed_le (gauge_cont e) continuous_const) (fun _ h => lt_of_le_of_lt h hT)
  have hcs : HasCompactSupport χ := by
    apply (gauge_compact (d := d) e hS T).of_isClosed_subset (isClosed_tsupport _)
    rw [tsupport,hsupp]
    exact closure_minimal (fun x hx => (show gauge e x < T from hx).le)
      (isClosed_le (gauge_cont e) continuous_const)
  have hn (x) := hb (mem_range_self x)
  have hi := hs.continuous.integrable_of_hasCompactSupport (μ := (volume : Measure (Config d N))) hcs
  let I := ∫ x, χ x
  have hI : volume A ≤ ENNReal.ofReal I := by
    rw [show I = ∫ x, χ x from rfl, ofReal_integral_eq_lintegral_ofReal hi
      (Eventually.of_forall fun x => (hn x).1)]
    calc
      _ = ∫⁻ _x in A, (1:ℝ≥0∞) := by rw [setLIntegral_const,one_mul]
      _ ≤ ∫⁻ x in A, ENNReal.ofReal (χ x) := by
        refine setLIntegral_mono' (gauge_compact (d := d) e hS t).measurableSet fun x hx => ?_
        rw [(hone x).mp hx, ENNReal.ofReal_one]
      _ ≤ _ := lintegral_mono' Measure.restrict_le_self le_rfl
  have hI0 : 0 < I := ENNReal.ofReal_pos.mp ((gauge_pos e ht).trans_le hI)
  let f := fun x => χ x / I
  have hn' (x) : 0 ≤ f x := div_nonneg (hn x).1 hI0.le
  refine ⟨f, hs.div_const _, ?_, hn', ?_, ?_, ?_⟩
  · exact hcs.mono (fun x hx => fun hz => hx (by simp [f,hz]))
  · constructor
    rw [configMeas, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal (hi.div_const I) (Eventually.of_forall hn'),
      integral_div, show (∫ x, χ x) = I from rfl, div_self hI0.ne', ENNReal.ofReal_one]
  · intro x hx
    change x ∈ B
    rw [← hsupp]
    exact fun hz => hx (by simp [f,hz])
  · intro x
    refine (mul_le_mul_right hI _).trans ?_
    rw [← ENNReal.ofReal_mul (hn' x), show f x * I = χ x from div_mul_cancel₀ _ hI0.ne']
    exact ENNReal.ofReal_le_one.mpr (hn x).2

theorem goodNoise_bound {t : ℝ} {f : Config d N → ℝ}
    (hf : GoodNoise e t f) (B : Set (Config d N)) (hB : MeasurableSet B) :
    configMeas f B * volume {x : Config d N | gauge e x ≤ t} ≤
      volume ({x : Config d N | gauge e x < (1 + pad (finrank ℝ (Config d N))) * t} ∩ B) := by
  let A := {x : Config d N | gauge e x < (1 + pad (finrank ℝ (Config d N))) * t}
  have hA : MeasurableSet A := (isOpen_lt (gauge_cont e) continuous_const).measurableSet
  rw [configMeas,withDensity_apply _ hB, ← lintegral_mul_const _
    hf.1.continuous.measurable.ennreal_ofReal, ← Measure.restrict_apply hA,
    ← lintegral_indicator_one hA]
  apply lintegral_mono
  intro x
  by_cases hx : x ∈ A
  · rw [indicator_of_mem hx]
    exact hf.2.2.2.2.2 x
  · dsimp only
    rw [indicator_of_notMem hx, show f x = 0 from not_ne_iff.mp
      (fun h => hx (hf.2.2.2.2.1 x h)), ENNReal.ofReal_zero, zero_mul]

end KineticRiesz.Pro.Class
