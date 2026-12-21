module
public import KineticRiesz.Ext.KRFinal.Window
set_option autoImplicit false
@[expose] public section
noncomputable section
namespace KineticRiesz.Pro.Round
open MeasureTheory Set Metric Filter Topology KineticRiesz.LaneG
  KineticRiesz.Impl.LaneG.Failure KineticRiesz.Impl.LaneC.FailIII KineticRiesz.Impl.LaneG.FailEnt
open scoped ENNReal
variable {d : ℕ}
open KineticRiesz.LaneH
theorem window_positive {s : ℝ} {δ : FailData d} (hd : 2 ≤ d) (hδ : IsFailData d s δ)
    {j : ℕ} {o : Bool} {x : KRObs.Active d} (h : inside δ j o x) :
    0 < failF δ s (KRObs.broken 0 x).1 ∧ 0 < failF δ s (KRObs.broken 0 x).2 := by
  obtain ⟨ha,hb,hc,he,hf,_⟩ := h
  have h1 := ha.trans (rad_lt hδ.1 j)
  have h2 := hb.trans (rad_lt hδ.2.1 j)
  have hw : ‖‖x.2.2.1‖⁻¹ • x.2.2.1‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hc), inv_mul_cancel₀ hc.ne']
  have e := smul_inv_smul₀ hc.ne' x.2.2.1
  have hp : x.2.2.1 ∈ pairUGood δ := ⟨_,_,hc,he,hw,hf,Or.inl e.symm⟩
  have hm : -x.2.2.1 ∈ pairUGood δ := ⟨_,_,hc,he,hw,hf,Or.inr (congrArg Neg.neg e.symm)⟩
  simp only [KRObs.broken,zero_mul,zero_smul,add_zero]
  exact ⟨failF_pos_pair hd hδ h1 (subset_closure hp) (by simpa using h2),
    failF_pos_pair hd hδ h1 (subset_closure hm) (by simpa [sub_eq_add_neg] using h2)⟩

theorem axis_guard (hd : 2 ≤ d) (s : ℝ) {j : ℕ} {o : Bool} {x : KRObs.Active d}
    (h : inside (pairBundle d hd s) j o x) :
    KRObs.axial x.2 ∧ KRObs.signOK (KRObs.broken 1 x) := by
  obtain ⟨_,hb,hc,he,hf,ht⟩ := h
  have hP : ‖x.2.1‖ < kap := hb.trans (rad_lt kap_pos _)
  let n := ‖x.2.2.1‖⁻¹ • x.2.2.1
  have hπ := tsupport_nbumpE_subset volume (1:ℝ) kap_pos.le
    (subset_tsupport _ he.ne')
  have hg : n ∈ closedBall (eLast d hd) kap :=
    tsupport_capDens_subset hd kap_pos.le (subset_tsupport _ hf.ne')
  rw [mem_closedBall, Real.dist_eq, abs_le] at hπ
  rw [mem_closedBall, dist_eq_norm] at hg
  let k : Fin d := ⟨d-1,by omega⟩
  have hn := (PiLp.norm_apply_le (n - eLast d hd) k).trans hg
  have hp := (PiLp.norm_apply_le x.2.1 k).trans_lt hP
  simp [eLast, k, Real.norm_eq_abs,abs_le] at hn
  rw [Real.norm_eq_abs,abs_lt] at hp
  have hv : (x.2.2.1) k = ‖x.2.2.1‖ * n k := by
    have e : x.2.2.1 = ‖x.2.2.1‖ • n := (smul_inv_smul₀ hc.ne' _).symm
    exact congrArg (fun y : Pos d => y k) e
  have hn' : -(1/16:ℝ) ≤ n k - 1 := by
    have hu : 1 ≤ n k + kap := hn.1
    unfold kap at hu
    linarith
  have hn'' : 1/2 < (x.2.2.1) k := by
    rw [hv]
    unfold kap at hπ
    nlinarith
  have hu : x.2.2.2 ≠ 0 := by
    intro hw
    cases o <;> norm_num [side,hw] at ht
  have hk : k.val = d-1 := rfl
  simp only [KRObs.axial, KRObs.signOK,KRObs.broken, KRObs.last_eq hk,PiLp.add_apply,PiLp.sub_apply]
  unfold kap at hp
  exact ⟨⟨by linarith,hu⟩,by linarith,by linarith⟩

def safeWindow (δ : FailData d) (s : ℝ) (j : ℕ) (o : Bool) (x : KRObs.Active d) : Prop :=
  (KRObs.axial x.2 ∧ KRObs.signOK (KRObs.broken 1 x)) ∧
  (ContinuousAt (activeWeight δ j o) x ∧ 0 < activeWeight δ j o x) ∧
  0 < failF δ s (KRObs.broken 0 x).1 ∧ 0 < failF δ s (KRObs.broken 0 x).2

theorem enlarge (hd : 2 ≤ d) {s : ℝ} (hs : 0 < s ∧ s < d) {j : ℕ} (hj : 1 ≤ j) (o : Bool) :
    let δ := pairBundle d hd s
    IsCompact (window δ j o) ∧ ∃ K : Set (KRObs.Active d), IsCompact K ∧
      (∀ p ∈ window δ j o, K ∈ 𝓝 p) ∧ ∀ x ∈ K, safeWindow δ s j o x := by
  intro δ
  have hδ := isFailData_pairBundle hd (Or.inl hs)
  have hk : IsCompact (window δ j o) := (core_compact hd hs j).image (continuous_coord o).fst
  have hi : IsOpen {y | inside δ j o y} :=
    isOpen_iff_mem_nhds.mpr fun _ hy => inside_mem hd hδ hy
  obtain ⟨r,hr,hsub⟩ := hk.exists_cthickening_subset_open hi (fun _ h => in_window hδ hj h)
  refine ⟨hk,_,hk.cthickening (r := r),?_,?_⟩
  · intro p hp
    apply mem_of_superset (ball_mem_nhds p hr)
    intro y hy
    exact mem_cthickening_of_dist_le y p r _ hp (mem_ball.mp hy).le
  intro x hx
  exact ⟨axis_guard hd s (hsub hx),window_weight hd hδ (hsub hx),window_positive hd hδ (hsub hx)⟩
end KineticRiesz.Pro.Round
