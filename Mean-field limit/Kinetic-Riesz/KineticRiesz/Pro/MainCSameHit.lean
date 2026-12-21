module

public import KineticRiesz.Pro.MainCSameGeometry
public import KineticRiesz.Impl.LaneC.LemFieldderFiber

set_option autoImplicit false
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
namespace KineticRiesz.Pro.MainC


open Metric KineticRiesz.LaneC.Sec2 KineticRiesz.Impl.LaneC.PairFlow
open KineticRiesz.Impl.LaneC.LemPairAux
variable {d N : ℕ} {K : Pos d → Pos d} {χ : Pos d → ℝ} {f : ℝ → Phase d → ℝ}
  {R u₀ t h u : ℝ} {L LR : ℝ≥0} {P : Phase d × Phase d → ℝ → Phase d × Phase d}

open KineticRiesz.Impl.LaneC.LemFieldderAux

def hitWt (P : Phase d × Phase d → ℝ → Phase d × Phase d)
    (z : Phase d) (u r p : ℝ) (wt : Phase d → ℝ) (w : Phase d) : ℝ≥0∞ :=
  (closedBall (0 : Pos d) (3*r)).indicator 1 (relX P z u w) *
    ‖relV P z u w‖ₑ ^ (-p) * ENNReal.ofReal (wt w)

theorem hitWt_meas {r p : ℝ} {wt : Phase d → ℝ} (hw : Measurable wt)
    (hP : Measurable (fun zz => P zz u)) (z : Phase d) :
    Measurable (hitWt P z u r p wt) := by
  have hp := hP.comp (measurable_id.prodMk (measurable_const (a := z)) :
    Measurable (fun x : Phase d => (x,z)))
  exact (((measurable_one.indicator measurableSet_closedBall).comp
    (hp.fst.fst.sub hp.snd.fst)).mul ((hp.fst.snd.sub hp.snd.snd).enorm.pow_const _)).mul
      hw.ennreal_ofReal

theorem small_velocity_mass (d : ℕ) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ (V : Pos d → Pos d) (τ r : ℝ),
    0 < τ → 0 < r → AntilipschitzWith 2 (fun v => τ⁻¹ • V v) → Measurable V →
    (∫⁻ v, (closedBall (0:Pos d) (3*r)).indicator 1 (V v)) ≤ C * ENNReal.ofReal ((r/τ)^d) := by
  obtain ⟨B,hB⟩ := pos_volume_preimage_le_of_antilipschitz d
  have hB₁ : volume (ball (0:Pos d) 1) < ⊤ := measure_ball_lt_top
  let C := ((B*2:ℝ≥0) : ℝ≥0∞)^d * ENNReal.ofReal (3^d) * volume (ball (0:Pos d) 1)
  refine ⟨C,by unfold C; finiteness,?_⟩
  intro V τ r hτ hr ha hm
  let A := closedBall (0:Pos d) (3*r)
  let S := closedBall (0:Pos d) (3*(r/τ))
  have he : V ⁻¹' A = (fun v => τ⁻¹ • V v) ⁻¹' S := by
    ext v
    simp only [mem_preimage,A,S,mem_closedBall_zero_iff,norm_smul,Real.norm_eq_abs,
      abs_inv,abs_of_pos hτ,inv_mul_eq_div,← mul_div_assoc,div_le_div_iff_of_pos_right hτ]
  have h : (∫⁻ v, (closedBall (0:Pos d) (3*r)).indicator 1 (V v)) = volume (V ⁻¹' A) := by
    rw [← lintegral_indicator_one (hm (show MeasurableSet A from measurableSet_closedBall))]
    exact lintegral_congr (fun v => by
      by_cases hv : V v ∈ A
      · rw [indicator_of_mem hv,indicator_of_mem (show v ∈ V ⁻¹' A from hv)]; rfl
      · rw [indicator_of_notMem hv,indicator_of_notMem (show v ∉ V ⁻¹' A from hv)])
  rw [h,he]
  refine (hB ha S).trans_eq ?_
  unfold S C
  rw [Measure.addHaar_closedBall _ _ (by positivity),
    finrank_euclideanSpace_fin,mul_pow, ENNReal.ofReal_mul (by positivity)]
  ac_rfl

#print axioms small_velocity_mass

end KineticRiesz.Pro.MainC
