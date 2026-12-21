module
public import KineticRiesz.LaneG.RoundLaw
public import KineticRiesz.LaneG.FailureProb
public import KineticRiesz.LaneG.RoundDeletion

set_option autoImplicit false
public section
noncomputable section
namespace KineticRiesz.Pro.Round

open MeasureTheory ProbabilityTheory Set Filter Topology
open KineticRiesz.LaneG KineticRiesz.Impl.LaneG.Failure
open scoped ENNReal

variable {d n : ℕ}


/-- Each pair uses a microscopic shift in addition to its macroscopic starting time. -/
abbrev Param (d : ℕ) := (Pos d × Pos d) × (ℝ × Pos d × Pos d × ℝ) × ℝ

@[expose] def shiftLaw : Measure ℝ :=
  (2 : ℝ≥0∞) • (volume.restrict (Icc (-(1/4)) (1/4) : Set ℝ))

instance : IsProbabilityMeasure shiftLaw := by
  constructor
  rw [shiftLaw, Measure.smul_apply, Measure.restrict_apply_univ, Real.volume_Icc, smul_eq_mul]
  norm_num
  rw [ENNReal.ofReal_div_of_pos (by norm_num)]
  norm_num
  rw [ENNReal.mul_inv_cancel (by norm_num) (by simp)]

@[expose] def params (δ : FailData d) (j : ℕ) : Measure (Param d) :=
  (cpLaw δ j).prod ((pairParamLaw δ.π δ.ϑ δ.g).prod shiftLaw)

theorem params_prob (hd : 2 ≤ d) {s : ℝ} {δ : FailData d} (hδ : IsFailData d s δ) (j : ℕ) :
    IsProbabilityMeasure (params δ j) := by
  have := isProbabilityMeasure_cpLaw hδ j
  obtain ⟨-, -, -, -, -, -, -, -, -, -, hpair, -⟩ := hδ
  obtain ⟨-, hπ0, hπ1, -, -, -, hϑ0, hϑ1, -, ε, hcap⟩ := hpair hd
  obtain ⟨-, -, -, -, hg0, -, hg1, -⟩ := hcap
  have := isProbabilityMeasure_pairParamLaw δ.π δ.ϑ δ.g hπ0 hπ1 hϑ0 hϑ1 hg0 hg1
  unfold params
  infer_instance

@[expose] def velocity (q : Param d) (i : Fin 2) (o : Bool) : Pos d :=
  q.1.2 + (if i = 0 then (1 : ℝ) else -1) •
    (q.2.1.1 • (if o then q.2.1.2.2.1 else q.2.1.2.1))

@[expose] def broken (h : ℝ) (q : Param d) (i : Fin 2) (t : ℝ) : Pos d :=
  q.1.1 + (t - h * q.2.2) • velocity q i (decide (h * q.2.2 ≤ t))

end KineticRiesz.Pro.Round
