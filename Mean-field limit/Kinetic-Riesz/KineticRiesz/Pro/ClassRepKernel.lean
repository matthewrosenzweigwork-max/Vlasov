module
public import KineticRiesz.Pro.ClassArray
public import KineticRiesz.Pro.ClassFlat

set_option autoImplicit false
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
namespace KineticRiesz.Pro.Class
open KineticRiesz KineticRiesz.LaneF KineticRiesz.Impl.LaneF
open KineticRiesz.Impl.LaneE.Criterion KineticRiesz.Impl.LaneA.ThClassStab
variable {d n q N : ℕ} {hq : 2*q ≤ d} {side : Fin n → Fin q → ℕ}


def RepBound (f : (Fin n → Pos d) → Pos d) : Prop :=
  (∃ L : ℝ≥0, LipschitzWith L f) ∧ ∃ B : ℝ, ∀ x, ‖f x‖ ≤ B

theorem RepBound.add {f g : (Fin n → Pos d) → Pos d} (hf : RepBound f) (hg : RepBound g) :
    RepBound (fun x => f x + g x) := by
  obtain ⟨⟨L,hL⟩,B,hB⟩ := hf
  obtain ⟨⟨M,hM⟩,C,hC⟩ := hg
  exact ⟨⟨_,hL.add hM⟩,B+C,fun x => (norm_add_le _ _).trans (add_le_add (hB x) (hC x))⟩

theorem RepBound.smul {f : (Fin n → Pos d) → Pos d} (hf : RepBound f) (c : ℝ) :
    RepBound (fun x => c • f x) := by
  obtain ⟨⟨L,hL⟩,B,hB⟩ := hf
  refine ⟨⟨_, (c • ContinuousLinearMap.id ℝ (Pos d)).lipschitzWith.comp hL⟩,‖c‖ * B,fun x => ?_⟩
  rw [norm_smul]
  exact mul_le_mul_of_nonneg_left (hB x) (norm_nonneg _)

theorem repBound_sum {ι : Type*} (S : Finset ι) {f : ι → (Fin n → Pos d) → Pos d}
    (hf : ∀ i ∈ S, RepBound (f i)) : RepBound (fun x => ∑ i ∈ S, f i x) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact ⟨⟨0,LipschitzWith.of_dist_le_mul (fun _ _ => by simp)⟩,0,fun _ => norm_zero.le⟩
  | @insert i S hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self _ _)).add
      (ih (fun j hj => hf j (Finset.mem_insert_of_mem hj)))

theorem repBound_pi {f : Fin n → (Fin n → Pos d) → Pos d}
    (hf : ∀ i, RepBound (f i)) :
    ∃ L : ℝ≥0, ∃ B : ℝ, LipschitzWith L (fun x i => f i x) ∧ ∀ x, ‖fun i => f i x‖ ≤ B := by
  choose L hL using fun i => (hf i).1
  choose B hB using fun i => (hf i).2
  refine ⟨∑ i, L i,∑ i, |B i|,LipschitzWith.of_dist_le_mul (fun x y => ?_),fun x => ?_⟩
  · refine (dist_pi_le_iff (by positivity)).2 fun i => (hL i |>.dist_le_mul x y).trans
      (mul_le_mul_of_nonneg_right ?_ dist_nonneg)
    exact_mod_cast Finset.single_le_sum (f := L) (fun _ _ => zero_le) (Finset.mem_univ i)
  · refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => (hB i x).trans ?_
    exact (le_abs_self _).trans (Finset.single_le_sum (f := fun i => |B i|)
      (fun _ _ => abs_nonneg _) (Finset.mem_univ i))

def repK (K : Pos d → Pos d) (hq : 2*q ≤ d) (i j : Fin n)
    (α : Fin q → ℝ) (x : Fin n → Pos d) := K (x i - planeRotation q hq α (x j))

theorem repK_lip {K : Pos d → Pos d} {L : ℝ≥0} (hK : LipschitzWith L K)
    (hq : 2*q ≤ d) (i j : Fin n) (α : Fin q → ℝ) :
    LipschitzWith (L * 2) (repK K hq i j α) := by
  refine LipschitzWith.of_dist_le_mul fun x y => (hK.dist_le_mul _ _).trans ?_
  rw [NNReal.coe_mul,NNReal.coe_ofNat,mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ L.2
  rw [dist_eq_norm,dist_eq_norm,← rotCLM_apply,← rotCLM_apply,
    sub_sub_sub_comm,← map_sub,rotCLM_apply]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_planeRotation,two_mul]
  exact add_le_add (norm_le_pi_norm (x-y) i) (norm_le_pi_norm (x-y) j)

theorem repBound_avg {K : Pos d → Pos d} {L : ℝ≥0} {B : ℝ}
    (hK : LipschitzWith L K) (hb : ∀ x, ‖K x‖ ≤ B)
    (hq : 2*q ≤ d) (i j : Fin n) :
    RepBound (fun x => ∫ α in torusBox q, repK K hq i j α x) := by
  have hc : IsCompact (torusBox q) := isCompact_univ_pi fun _ => isCompact_Icc
  have hi (x) : IntegrableOn (fun α => repK K hq i j α x) (torusBox q) :=
    (hK.continuous.comp (continuous_const.sub (continuous_planeRotation q hq (x j)))).continuousOn.integrableOn_compact hc
  let V := volume.real (torusBox q)
  have hv : 0 ≤ V := measureReal_nonneg
  refine ⟨⟨Real.toNNReal (V * ((L*2 : ℝ≥0) : ℝ)),LipschitzWith.of_dist_le_mul ?_⟩,
    V * B,fun x => ?_⟩
  · intro x y
    simp only [dist_eq_norm,← integral_sub (hi x) (hi y)]
    refine (norm_integral_le_integral_norm _).trans ?_
    have hb' : IntegrableOn (fun _ : Fin q → ℝ => ((L*2:ℝ≥0):ℝ) * ‖x-y‖) (torusBox q) :=
      integrableOn_const hc.measure_lt_top.ne
    refine (integral_mono ((hi x).sub' (hi y)).norm hb' (fun α => ?_)).trans ?_
    · simpa only [dist_eq_norm] using (repK_lip hK hq i j α).dist_le_mul x y
    · rw [setIntegral_const,smul_eq_mul,← mul_assoc]
      exact mul_le_mul_of_nonneg_right (Real.le_coe_toNNReal _) (norm_nonneg _)
  · refine (norm_integral_le_integral_norm _).trans ?_
    have hb' : IntegrableOn (fun _ : Fin q → ℝ => B) (torusBox q) :=
      integrableOn_const hc.measure_lt_top.ne
    refine (integral_mono (hi x).norm hb' (fun α => hb _)).trans ?_
    rw [setIntegral_const,smul_eq_mul]

end KineticRiesz.Pro.Class
