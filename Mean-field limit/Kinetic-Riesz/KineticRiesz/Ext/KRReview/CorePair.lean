module
public import KineticRiesz.Ext.KRReview.CoreOrbit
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


@[expose] def PairLip (δ : FailData d) (s lam L : ℝ) (N : ℕ) : Prop :=
  ∀ j, ∀ q ∈ pairCut δ j, ∀ q' ∈ pairCut δ j,
    ‖(pairCentral s lam N q 0).1 - (pairCentral s lam N q' 0).1‖ ≤
      stepH (1/s) N * (L * dist q q') ∧
    ‖(pairCentral s lam N q 0).2 - (pairCentral s lam N q' 0).2‖ ≤ L * dist q q'

theorem pair_lipschitz (hd : 2 ≤ d) (hs : 0 < s) (hlam : 0 < lam) (hδ : IsFailData d s δ) :
    ∃ L : ℝ, 0 < L ∧ ∀ N : ℕ, 0 < N → PairLip δ s lam L N := by
  obtain ⟨K,hK,hdom,hcut⟩ := compact_cut hd hs hδ
  obtain ⟨L,hL,hlip⟩ := caps_lip hs hlam hK hdom
  refine ⟨L,hL,?_⟩
  intro N hN j q hq q' hq'
  obtain ⟨k,hk,rfl⟩ := hcut j q hq
  obtain ⟨k',hk',rfl⟩ := hcut j q' hq'
  obtain ⟨w,hw,he⟩ := PairI1M.pairCentral_qParam hs hlam hN (hdom k hk)
  obtain ⟨w',hw',he'⟩ := PairI1M.pairCentral_qParam hs hlam hN (hdom k' hk')
  rw [he,he']
  have h := hlip hN k hk k' hk' w w' hw hw'
  have hp : 0 < (N:ℝ)^(1/s) := by positivity
  rw [Prod.dist_eq, max_le_iff] at h
  simp only [dist_eq_norm, ← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos hp] at h
  rw [stepH, Real.rpow_neg (Nat.cast_nonneg _), le_inv_mul_iff₀ hp,dist_eq_norm]
  exact h

theorem pair_setup (H : Powers d s a b c η) (hlam : 0 < lam) (hδ : IsFailData d s δ) :
    ∃ r U : ℝ, 0 < r ∧ 0 ≤ U ∧ ∀ᶠ N : ℕ in atTop,
      ∀ j, ∀ q : Param d, q.2.1 ∈ pairCut δ j →
        q.2.1.1 ≤ U ∧ ∃ w, Traj.Pair s lam r (stepH (1/s) N) U N q w := by
  obtain ⟨K,hK,hdom,hcut⟩ := compact_cut H.hd H.hs hδ
  obtain ⟨r,C,hr,hbound⟩ := (pairOrbit_tails_pos H.hs hlam H.ha (H.hac.trans H.hc) hK hdom).2.2
  obtain ⟨P,hP⟩ := compact_upper hK (f:=fun k : PairParam d => k.1) continuous_fst
  let U := max 0 (max C P)
  refine ⟨r,U,hr,le_max_left _ _,?_⟩
  filter_upwards [eventually_gt_atTop 0,hbound] with N hN hb j q hq
  obtain ⟨k,hk,he⟩ := hcut j _ hq
  obtain ⟨w,hw,he'⟩ := PairI1M.pairCentral_qParam H.hs hlam hN (hdom k hk)
  have hp : k.1 ≤ U := (hP k hk).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hq1 : k.1 = q.2.1.1 := congrArg Prod.fst he
  have hl : 0 < stepH (1/s) N := by unfold stepH; positivity
  refine ⟨hq1 ▸ hp,w,Traj.pair_mk H.hs hlam hr hl (H.hl N) hN (hdom k hk)
    hq1 (congrArg (fun p => p.2.1) he) (congrArg (fun p => p.2.2.1) he) hw ?_ ?_ ?_ hp⟩
  · rw [← he, he']
  · intro t
    simpa only [stepH, neg_div] using (hb k hk w hw t).1
  · apply le_trans (hb k hk w hw 0).2
    rw [abs_zero,add_zero,neg_div,mul_comm]
    exact mul_le_mul_of_nonneg_left ((le_max_left _ _).trans (le_max_right _ _)) hl.le

#print axioms pair_setup
#print axioms pair_lipschitz
end KineticRiesz.Pro.Round
