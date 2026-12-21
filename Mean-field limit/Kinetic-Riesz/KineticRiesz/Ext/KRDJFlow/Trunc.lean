module
public import KineticRiesz.Ext.KRDJFlow.Complete
public import KineticRiesz.Ext.KRDJFlow.Localize
public import KineticRiesz.Impl.LaneE.CriterionSurv

/-! The truncated Newtonian field. Volume preservation follows by identifying
the forward maps with the checked flow of `Criterion.exists_truncFlow`.
The inverse is the negative-time map of the complete autonomous flow. -/
set_option autoImplicit false
@[expose] public section
noncomputable section

open Set MeasureTheory Filter Topology
open scoped NNReal
namespace KineticRiesz.Pro.DJ
open KineticRiesz.Impl.LaneE.Criterion
variable {d N : ℕ}


theorem trunc_c1 (N : ℕ) (c : ℝ) {R : ℝ} (hR : 0 < R) {K : Pos d → Pos d}
    (hK2 : ContDiffOn ℝ 2 K {0}ᶜ) :
    ContDiff ℝ 1 (pairField (N := N) c (truncK R K)) := by
  have hx : ContDiff ℝ 1 (fun z : Config d N => fun j => (z j).1) :=
    contDiff_pi.mpr fun i => (contDiff_pi.mp (contDiff_id : ContDiff ℝ 1 (id : Config d N → Config d N)) i).fst
  have hA := (truncAcc_contDiff c hR hK2).comp hx
  refine contDiff_pi.mpr fun i => ?_
  change ContDiff ℝ 1 (fun z : Config d N =>
    ((z i).2, truncAcc c R K (fun j => (z j).1) i))
  exact (contDiff_pi.mp (contDiff_id : ContDiff ℝ 1 (id : Config d N → Config d N)) i).snd.prodMk (contDiff_pi.mp hA i)

theorem trunc_eqOn (c : ℝ) {R : ℝ} (hR1 : 1 ≤ R) {K : Pos d → Pos d}
    (hK2 : ContDiffOn ℝ 2 K {0}ᶜ) {s CK : ℝ} (hKb : KernelBounds s CK K) (hs : 0 ≤ s)
    {T : ℝ} {Z Z' : ℝ → Config d N} (h0 : Z 0 = Z' 0)
    (hZ : ∀ t ∈ Icc (0 : ℝ) T, HasDerivWithinAt Z
      (pairField c (truncK R K) (Z t)) (Icc 0 T) t)
    (hZ' : ∀ t ∈ Icc (0 : ℝ) T, HasDerivWithinAt Z'
      (pairField c (truncK R K) (Z' t)) (Icc 0 T) t) :
    EqOn Z Z' (Icc 0 T) := by
  obtain ⟨_,hl⟩ := exists_lipschitz_truncK hK2 hKb hs hR1
  obtain ⟨_,hL⟩ := pairField_truncK_lipschitz (N := N) c hl
  have hnh : ∀ t ∈ Ico (0 : ℝ) T, Icc 0 T ∈ 𝓝[≥] t := fun t ht =>
    mem_of_superset (Icc_mem_nhdsGE ht.2) (Icc_subset_Icc_left ht.1)
  exact ODE_solution_unique (v := fun _ => pairField c (truncK R K)) (fun _ => hL)
    (fun t ht => (hZ t ht).continuousWithinAt)
    (fun t ht => (hZ t (Ico_subset_Icc_self ht)).mono_of_mem_nhdsWithin (hnh t ht))
    (fun t ht => (hZ' t ht).continuousWithinAt)
    (fun t ht => (hZ' t (Ico_subset_Icc_self ht)).mono_of_mem_nhdsWithin (hnh t ht)) h0

theorem exists_trunc_flow (N : ℕ) (c : ℝ) {R : ℝ} (hR1 : 1 ≤ R) {K : Pos d → Pos d}
    (hK2 : ContDiffOn ℝ 2 K {0}ᶜ) {s CK : ℝ} (hKb : KernelBounds s CK K) (hs : 0 ≤ s) :
    Nonempty (GlobalFlow (pairField (N := N) c (truncK R K))) := by
  obtain ⟨_,hl⟩ := exists_lipschitz_truncK hK2 hKb hs hR1
  obtain ⟨_,hL⟩ := pairField_truncK_lipschitz (N := N) c hl
  have hV := trunc_c1 N c (zero_lt_one.trans_le hR1) hK2
  obtain ⟨X,h0,hadd,hder,hC⟩ := complete_flow hV hL
  have hc (t : ℝ) : Continuous (X t) :=
    hC.continuous.comp (continuous_const.prodMk continuous_id)
  have hm (t : ℝ) (ht : 0 ≤ t) : MeasurePreserving (X t) volume volume := by
    obtain ⟨Y,hY⟩ := exists_truncFlow (N := N) c hR1 hK2 hKb hs ht
    obtain ⟨hY0,_,hYd,hYm⟩ := hY 0 (left_mem_Icc.mpr ht)
    have hEq : X t = Y 0 t := by
      funext z
      exact trunc_eqOn c hR1 hK2 hKb hs (Z := fun u => X u z)
        (Z' := fun u => Y 0 u z) ((h0 z).trans (hY0 z).symm)
        (fun u _ => (hder z u).hasDerivWithinAt) (hYd z) (right_mem_Icc.mpr ht)
    rw [hEq]
    exact (hYm _ (right_mem_Icc.mpr ht)).2.2
  refine ⟨⟨X,h0,hadd,hder,hC,fun t => ?_⟩⟩
  rcases le_total 0 t with ht|ht
  · exact hm t ht
  let e : Config d N ≃ᵐ Config d N :=
    { toFun := X (-t)
      invFun := X t
      left_inv := fun z => by rw [← hadd, add_neg_cancel, h0]
      right_inv := fun z => by rw [← hadd, neg_add_cancel, h0]
      measurable_toFun := (hc _).measurable
      measurable_invFun := (hc _).measurable }
  exact MeasurePreserving.symm e (hm (-t) (neg_nonneg.mpr ht))

#print axioms trunc_c1
#print axioms trunc_eqOn
#print axioms exists_trunc_flow
end KineticRiesz.Pro.DJ
