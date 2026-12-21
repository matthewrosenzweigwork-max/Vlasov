module
public import KineticRiesz.Ext.KRReview.CorePair
public import KineticRiesz.Ext.KRLaw.Numeric
set_option autoImplicit false
public section
noncomputable section

namespace KineticRiesz.Pro.Round

open MeasureTheory Set Filter Topology ProbabilityTheory KineticRiesz.LaneG
  KineticRiesz.Impl.LaneG.Failure KineticRiesz.Impl.LaneG.Perturb Metric
open scoped ENNReal

variable {d n : ℕ}

open KineticRiesz.Impl.LaneD KineticRiesz.Impl.LaneD.PairCompact
  KineticRiesz.Impl.LaneD.PairCentralSpec KineticRiesz.Impl.LaneD.PairInverse
  KineticRiesz.Impl.LaneC.FailIII

variable {s lam a b c η : ℝ} {δ : FailData d}


theorem rad_le {ρ : ℝ} (hρ : 0 < ρ) (j : ℕ) : radIn j ρ ≤ ρ :=
  mul_le_of_le_one_left hρ.le (sub_le_self _ (by positivity))

theorem cut_velocity {U : ℝ} {j : ℕ} {q : Param d} (hq : q ∈ core δ j)
    (hP : 0 < δ.ρP) (hu : q.2.1.1 ≤ U) (i : Fin 2) (o : Bool) :
    ‖velocity q i o‖ ≤ δ.ρP + U := by
  have h1 : ‖q.1.2‖ ≤ δ.ρP := hq.1.2.trans (rad_le hP _)
  have hp := hq.2.1.1
  have hm := hq.2.1.2.2.1
  have hn := hq.2.1.2.2.2.2.1
  rw [LinearIsometryEquiv.norm_map] at hn
  have hsign : |if i = 0 then (1:ℝ) else -1| = 1 := by split <;> norm_num
  have hdir : ‖if o then q.2.1.2.2.1 else q.2.1.2.1‖ = 1 := by
    split
    · exact hn
    · exact hm
  unfold velocity
  apply (norm_add_le _ _).trans
  rw [norm_smul,norm_smul,Real.norm_eq_abs,hsign,Real.norm_eq_abs,abs_of_pos hp,
    hdir,one_mul,mul_one]
  exact add_le_add h1 hu

theorem powers_near (H : Powers d s a b c η) (D : ℝ) :
    ∀ᶠ N : ℕ in atTop, D * stepH a N * Traj.loss s (stepH a N) (stepH (1/s) N) ≤ sepB c N := by
  have h : -a + (-(1/s) - -a) * min (s/2) (1/2 : ℝ) - -c < 0 := by
    linarith [H.htail,show (-(1/s) - -a) * min (s/2) (1/2 : ℝ) =
      min (s/2) (1/2 : ℝ) * (a - 1/s) by ring]
  have ht := (tendsto_nat_rpow_neg h).const_mul D
  rw [mul_zero] at ht
  filter_upwards [eventually_gt_atTop 0, ht.eventually (ge_mem_nhds zero_lt_one)] with N hN hn
  have hp : (0:ℝ) < N := by positivity
  rw [Real.rpow_sub hp, Real.rpow_add hp, Real.rpow_mul hp.le, Real.rpow_sub hp,
    ← mul_div_assoc, ← mul_assoc, div_le_iff₀ (by positivity), one_mul] at hn
  exact hn

theorem setup_admissible (H : Powers d s a b c η) (hlam : 0 < lam) (hδ : IsFailData d s δ) :
    ∃ V R r U : ℝ, 0 < V ∧ V ≤ R ∧ 0 < r ∧ 0 ≤ U ∧
      ∀ᶠ n : ℕ in atTop, ∀ j, ∀ Q : Fin n → Param d,
        admitR (stepH a (2*n)) (sepB c (2*n)) V (core δ j) Q →
        ∃ W, Traj.Admissible s lam (stepH a (2*n)) (sepB c (2*n)) R r (stepH (1/s) (2*n))
          U V Q W := by
  obtain ⟨r,U,hr,hU,hW⟩ := pair_setup H hlam hδ
  obtain ⟨hC,hP,_⟩ := hδ
  let V := δ.ρP + U
  have hv : 0 < V := by unfold V; positivity
  let R := 2 * (δ.ρC + V + 2)
  refine ⟨V,R,r,U,hv,by unfold R; linarith,hr,hU,?_⟩
  have he := ((tendsto_nat_rpow_neg (neg_neg_of_pos H.ha)).const_mul 2).mul_const V
  rw [mul_zero,zero_mul] at he
  have hb := (tendsto_nat_rpow_neg (neg_neg_of_pos H.cp)).const_mul 2
  rw [mul_zero] at hb
  filter_upwards [double_inf.eventually hW,
    double_inf.eventually (powers_near H (Traj.coeff s lam r * U)),
    double_inf.eventually (he.eventually (ge_mem_nhds zero_lt_one)),
    double_inf.eventually (hb.eventually (ge_mem_nhds zero_lt_one)),
    double_inf.eventually (H.ratio.eventually (ge_mem_nhds zero_lt_one)),eventually_gt_atTop 0]
    with n hw hnear hh hb' hratio hn j Q hQ
  have hstep : 0 < stepH a (2*n) := by unfold stepH; positivity
  have hlh : stepH (1/s) (2*n) ≤ stepH a (2*n) :=
    (div_le_one hstep).mp hratio
  have hu : ∀ i, (Q i).2.1.1 ≤ U ∧ ∃ w,
      Traj.Pair s lam r (stepH (1/s) (2*n)) U (2*n) (Q i) w :=
    fun i => hw j (Q i) (hQ.1 i).2.1
  choose W hW' using fun i => (hu i).2
  refine ⟨W,hlh,hU,hv,hnear,?_,?_,hW',?_,hQ.2⟩
  · intro i
    exact (hQ.1 i).2.2.trans (sub_le_self _ (by positivity))
  · intro i
    have hi : ‖(Q i).1.1‖ ≤ δ.ρC := (hQ.1 i).1.1.trans (rad_le hC _)
    change 2 * stepH a (2*n) * V ≤ 1 at hh
    change 2 * sepB c (2*n) ≤ 1 at hb'
    unfold R
    linarith
  · exact fun i => cut_velocity (hQ.1 i) hP (hu i).1

#print axioms setup_admissible
end KineticRiesz.Pro.Round
