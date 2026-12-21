module
public import KineticRiesz.Ext.KRLaw.Delete
public import KineticRiesz.Ext.KRLaw.Density
public import KineticRiesz.Ext.KRLaw.Rates
set_option autoImplicit false
public section
noncomputable section
namespace KineticRiesz.Pro.Round

open MeasureTheory ProbabilityTheory Set Filter Topology
open KineticRiesz.LaneG KineticRiesz.Impl.LaneG.Failure
open scoped ENNReal

variable {d n : ℕ}


open KineticRiesz.Impl.Deletion KineticRiesz.Impl.LaneG.Round

variable {h B V M : ℝ}

theorem times_card (hh : 0 ≤ h) (hB : 0 < B) (hV : 0 < V) :
    ((times h B V).card : ℝ) ≤ (1+h/B)*(3+4*V) := by
  have h0 := Int.floor_nonneg.mpr (by positivity : 0 ≤ h*(2*V)/B+1)
  rw [times,Int.card_Icc,← Int.cast_natCast,Int.toNat_of_nonneg (by omega)]
  push_cast
  have hf := Int.floor_le (h*(2*V)/B+1)
  have hx : 0 ≤ h/B := by positivity
  linarith [show h*(2*V)/B = 2*(h/B)*V by ring]

@[expose] def pairRisk (d : ℕ) (M h B V : ℝ) :=
  (1+h/B) * B^d * (4 * (3+4*V) * M * 9^d * posBallVol d)

theorem compat_le {μ : Measure (Param d)} (hd : 1 ≤ d)
    (hh : 0 ≤ h) (hB : 0 < B) (hV : 0 < V)
    (hM : 0 ≤ M) (hm : ∀ i t, μ.map (fun q => broken h q i t) ≤ ENNReal.ofReal M • volume)
    (y : Param d) :
    μ {x | ¬compat h B V x y} ≤ ENNReal.ofReal (pairRisk d M h B V) := by
  let T := times h B V
  let W (i l : Fin 2) (k : ℤ) := (fun q : Param d => broken h q i (k*(B/(2*V)))) ⁻¹'
    Metric.ball (broken h y l (k*(B/(2*V)))) (9*B)
  have hs : {x | ¬compat h B V x y} ⊆ ⋃ i, ⋃ l, ⋃ k ∈ T, W i l k := by
    intro x hx
    simp only [compat,mem_ofPred_eq,not_forall,not_le] at hx
    obtain ⟨i,l,k,hk,hx⟩ := hx
    exact Set.mem_iUnion.mpr ⟨i,Set.mem_iUnion.mpr ⟨l,Set.mem_iUnion₂.mpr
      ⟨k,hk,by simpa [W,Metric.mem_ball,dist_eq_norm] using hx⟩⟩⟩
  have hw (i l : Fin 2) (k : ℤ) :
      μ (W i l k) ≤ ENNReal.ofReal (M * ((9*B)^d * posBallVol d)) := by
    unfold W
    rw [← Measure.map_apply (broken_meas _ _ _) measurableSet_ball,
      ENNReal.ofReal_mul hM, ← volume_ball_pos_eq hd (broken h y l (k*(B/(2*V)))) (by positivity)]
    exact hm i _ _
  refine (measure_mono hs).trans ((measure_iUnion_fintype_le _ _).trans ?_)
  refine le_trans (Finset.sum_le_sum fun i _ => (measure_iUnion_fintype_le μ _).trans
    (Finset.sum_le_sum fun l _ => (measure_biUnion_finset_le _ _).trans
      (Finset.sum_le_sum fun k _ => hw i l k))) ?_
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  rw [← ENNReal.ofReal_natCast,← ENNReal.ofReal_natCast,← ENNReal.ofReal_mul (Nat.cast_nonneg _),
    ← ENNReal.ofReal_mul (Nat.cast_nonneg _),← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  apply ENNReal.ofReal_le_ofReal
  have hv := Metric.measure_ball_pos volume (0 : Pos d) one_pos
  rw [volume_ball_pos_eq hd 0 zero_le_one, one_pow, one_mul, ENNReal.ofReal_pos] at hv
  have hvol : 0 ≤ posBallVol d := hv.le
  refine le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (times_card hh hB hV) (by positivity)) (by positivity))
    (by positivity)) (le_of_eq ?_)
  unfold pairRisk
  push_cast
  ring

theorem Powers.pairRisk_zero {s a b c η : ℝ} (H : Powers d s a b c η) (M V : ℝ) :
    Tendsto (fun n : ℕ => n * ENNReal.ofReal (pairRisk d M (stepH a (2*n)) (sepB c (2*n)) V))
      atTop (𝓝 0) := by
  have ht := ((tendsto_sep_rate H.hac H.hsep).comp double_inf).mul_const
    (4 * (3+4*V) * M * 9^d * posBallVol d / 2)
  rw [zero_mul] at ht
  have he := ENNReal.tendsto_ofReal ht
  rw [ENNReal.ofReal_zero] at he
  refine he.congr fun n => ?_
  rw [← ENNReal.ofReal_natCast,← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  congr 1
  simp only [stepH,sepB,pairRisk,Function.comp_apply]
  push_cast
  ring

end KineticRiesz.Pro.Round
