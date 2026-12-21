module

public import KineticRiesz.Impl.LaneC.LemPairB2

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

def relX (P : Phase d × Phase d → ℝ → Phase d × Phase d) (z : Phase d) (u : ℝ) (w : Phase d) :=
  (P (w,z) u).1.1 - (P (w,z) u).2.1

def relV (P : Phase d × Phase d → ℝ → Phase d × Phase d) (z : Phase d) (u : ℝ) (w : Phase d) :=
  (P (w,z) u).1.2 - (P (w,z) u).2.2

theorem endpoint_bound
    (hP : IsPairPath K χ f N R u₀ t P)
    (hF : ∀ v ∈ Icc u₀ t, LipschitzWith L (vlasovForce K (f v)))
    (hKR : LipschitzWith LR (KR K χ R)) (hN : 2 ≤ N) (htu : t - u₀ ≤ h)
    (hsmall : ((L : ℝ) + 2 * (((N : ℝ) - 1)⁻¹ * LR)) * h ^ 2 ≤ 1 / 32)
    (hu : u ∈ Icc u₀ t) (hu' : u < t) (z : Phase d) (x : Pos d) :
    AntilipschitzWith 2 (fun v => (t-u)⁻¹ • relX P z u (x,v)) ∧
    AntilipschitzWith 2 (fun v => relV P z u (x,v)) := by
  have hτ := sub_pos.mpr hu'
  have hP' : IsPairPath K χ f N R u t P := by
    have he : Icc u t ⊆ Icc u₀ t := Icc_subset_Icc_left hu.1
    exact fun zz => ⟨(hP zz).1,fun v hv => ((hP zz).2 v (he hv)).mono he⟩
  have hF' : ∀ v ∈ Icc u t, LipschitzWith L (vlasovForce K (f v)) :=
    fun v hv => hF v ⟨hu.1.trans hv.1,hv.2⟩
  have hn : 1 < (N:ℝ) := by exact_mod_cast (show 1 < N by omega)
  have h1 := sub_pos.mpr hn
  have ht : t-u ≤ h := (sub_le_sub_left hu.1 t).trans htu
  have hsmall' : ((L : ℝ) + 2 * (((N : ℝ) - 1)⁻¹ * LR)) * (t-u)^2 ≤ 1/32 :=
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hτ.le ht 2) (by positivity)).trans hsmall
  let ins := fun w : Phase d => ((w.1,(t-u)⁻¹ • w.2),z)
  have hs := relMap_near_shear hP' hF' hKR hN hτ hu'.le le_rfl hsmall' (ins := ins) (σ := 1)
    (fun z z' => by simp [ins,sub_eq_add_neg])
    (fun z z' => by simp [ins,sub_eq_add_neg])
    (fun z z' => by simp [ins,Prod.norm_def])
    (fun z z' => by
      simp only [ins,sub_self,Prod.norm_def,norm_zero,← smul_sub,norm_smul,Real.norm_eq_abs,
        abs_inv,abs_of_pos hτ,Prod.snd_sub]
      exact max_le le_rfl (by positivity)) (left_mem_Icc.mpr hu'.le)
  have hxy (a b : Pos d) :
      ‖relX P z u (x,a) - relX P z u (x,b) - -((t-u) • (a-b))‖ ≤
        1/4 * ((t-u)*‖a-b‖) ∧
      ‖(t-u) • (relV P z u (x,a) - relV P z u (x,b) - (a-b))‖ ≤
        1/4 * ((t-u)*‖a-b‖) := by
    have he := hs (x,(t-u) • b) (x,(t-u) • a)
    have hf : (u-t)/(t-u) = -1 := by rw [← neg_sub t u,neg_div,div_self hτ.ne']
    simp only [ins,relMap,inv_smul_smul₀ hτ.ne',hf,neg_smul,one_smul,
      Prod.norm_def,Prod.fst_sub,Prod.snd_sub,sub_self,zero_add,
      ← smul_sub,norm_zero,norm_smul,Real.norm_eq_abs,abs_of_pos hτ] at he
    simpa only [relX,relV,max_le_iff,max_eq_right (mul_nonneg hτ.le (norm_nonneg _)),norm_smul,Real.norm_eq_abs,abs_of_pos hτ] using he
  constructor
  · refine AntilipschitzWith.of_le_mul_dist fun a b => ?_
    rw [dist_eq_norm,dist_eq_norm,NNReal.coe_ofNat,← smul_sub,norm_smul,Real.norm_eq_abs,
      abs_inv,abs_of_pos hτ,← mul_assoc, ← div_eq_mul_inv,div_mul_eq_mul_div,le_div_iff₀ hτ]
    have he := (hxy a b).1
    rw [norm_sub_rev] at he
    have he' := (norm_sub_norm_le _ _).trans he
    rw [norm_neg,norm_smul,Real.norm_eq_abs,abs_of_pos hτ] at he'
    nlinarith [norm_nonneg (a-b)]
  · refine AntilipschitzWith.of_le_mul_dist fun a b => ?_
    rw [dist_eq_norm,dist_eq_norm,NNReal.coe_ofNat]
    have he := (hxy a b).2
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos hτ,norm_sub_rev] at he
    have he' := (mul_le_mul_of_nonneg_left (norm_sub_norm_le _ _) hτ.le).trans he
    apply le_of_mul_le_mul_left _ hτ
    nlinarith [norm_nonneg (a-b)]

#print axioms endpoint_bound

end KineticRiesz.Pro.MainC
