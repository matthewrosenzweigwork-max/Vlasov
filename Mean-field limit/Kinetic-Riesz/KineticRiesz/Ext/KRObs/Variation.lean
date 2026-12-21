module
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.ContDiff.RCLike
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
set_option autoImplicit false
@[expose] public section
noncomputable section
open MeasureTheory Set Metric Filter Topology Module
open scoped ENNReal NNReal
namespace KRObs

variable {X E Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

theorem lip_compact {K : Set X} {f : X → Y} (hK : IsCompact K)
    (hf : ∀ x ∈ K, ContDiffAt ℝ 1 f x) : ∃ L, LipschitzOnWith L f K := by
  apply LocallyLipschitzOn.exists_lipschitzOnWith_of_compact hK
  intro x hx
  obtain ⟨L,t,ht,h⟩ := (hf x hx).exists_lipschitzOnWith
  exact ⟨L,t,mem_nhdsWithin_of_mem_nhds ht,h⟩

theorem uniform_tube {K : Set X} {S : Set (X × E)} (hK : IsCompact K)
    (h : ∀ x ∈ K, S ∈ 𝓝 (x,(0:E))) :
    ∃ r : ℝ, 0 < r ∧ K ×ˢ closedBall (0:E) r ⊆ S := by
  have sub : K ×ˢ ({0} : Set E) ⊆ interior S := by
    rintro ⟨x,y⟩ ⟨hx,hy⟩
    change y = 0 at hy
    subst y
    exact mem_interior_iff_mem_nhds.mpr (h x hx)
  obtain ⟨u,v,_,hv,hu,hv',hsub⟩ := generalized_tube_lemma hK isCompact_singleton isOpen_interior sub
  obtain ⟨r,hr,hr'⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (hv.mem_nhds (hv' (mem_singleton 0)))
  exact ⟨r,hr, fun z hz => interior_subset (hsub ⟨hu hz.1,hr' hz.2⟩)⟩

theorem mixed_change {f : X × E → Y} {x y : X} {e : E} {r L : ℝ} (he : ‖e‖ ≤ r)
    (hx : ∀ u ∈ closedBall (0:E) r, DifferentiableAt ℝ f (x,u))
    (hy : ∀ u ∈ closedBall (0:E) r, DifferentiableAt ℝ f (y,u))
    (hd : ∀ u ∈ closedBall (0:E) r,
      ‖fderiv ℝ f (x,u) - fderiv ℝ f (y,u)‖ ≤ L * dist x y) :
    ‖(f (x,e) - f (y,e)) - (f (x,0) - f (y,0))‖ ≤ L * dist x y * ‖e‖ := by
  let J := ContinuousLinearMap.inr ℝ X E
  have hJ : ‖J‖ ≤ 1 := by
    apply J.opNorm_le_bound zero_le_one
    intro u
    change ‖((0:X),u)‖ ≤ _
    simp [Prod.norm_def]
  have hr : 0 ≤ r := le_trans (norm_nonneg _) he
  let D := fun u => fderiv ℝ f (x,u) - fderiv ℝ f (y,u)
  have hm : ∀ u ∈ closedBall (0:E) r,
      HasFDerivWithinAt (fun v => f (x,v) - f (y,v)) ((D u).comp J) (closedBall 0 r) u := by
    intro u hu
    dsimp [D]
    rw [ContinuousLinearMap.sub_comp]
    exact (((hx u hu).hasFDerivAt.comp u (hasFDerivAt_prodMk_right x u)).sub
      ((hy u hu).hasFDerivAt.comp u (hasFDerivAt_prodMk_right y u))).hasFDerivWithinAt
  have hD : ∀ u ∈ closedBall (0:E) r, ‖(D u).comp J‖ ≤ L * dist x y := by
    intro u hu
    exact ((D u).opNorm_comp_le J).trans ((mul_le_of_le_one_right (norm_nonneg _) hJ).trans (hd u hu))
  simpa only [sub_zero] using (convex_closedBall (0:E) r).norm_image_sub_le_of_norm_hasFDerivWithin_le
    hm hD (mem_closedBall_self hr) (show e ∈ closedBall (0:E) r by simpa)

theorem variation {K : Set X} {f : X × E → Y} (hK : IsCompact K)
    (hf : ∀ x ∈ K, ContDiffAt ℝ 2 f (x,0))
    (h0 : ∀ x ∈ K, f (x,0) = 0) :
    ∃ r L : ℝ, 0 < r ∧ 0 ≤ L ∧
      (∀ x ∈ K, ∀ e : E, ‖e‖ ≤ r → ‖f (x,e)‖ ≤ L * ‖e‖) ∧
      ∀ x ∈ K, ∀ y ∈ K, ∀ e e' : E, ‖e‖ ≤ r → ‖e'‖ ≤ r →
        dist (f (x,e)) (f (y,e')) ≤ L * (dist e e' + dist x y * ‖e‖) := by
  obtain ⟨r,hr,hs⟩ := uniform_tube (E := E) (S := {z | ContDiffAt ℝ 2 f z}) hK
    (fun x hx => (hf x hx).eventually (by simp))
  have hK' := hK.prod (isCompact_closedBall (0:E) r)
  have hc : ∀ z ∈ K ×ˢ closedBall (0:E) r, ContDiffAt ℝ 2 f z := fun _ hz => hs hz
  obtain ⟨a,ha⟩ := lip_compact hK' (f := f) (fun z hz => (hc z hz).of_le (by norm_num))
  obtain ⟨b,hb⟩ := lip_compact hK' (f := fderiv ℝ f) (fun z hz => (hc z hz).fderiv_right (by norm_num))
  let L : ℝ := max a b
  have hl : 0 ≤ L := le_trans a.coe_nonneg (le_max_left _ _)
  have H : ∀ x ∈ K, ∀ e e' : E, ‖e‖ ≤ r → ‖e'‖ ≤ r →
      dist (f (x,e)) (f (x,e')) ≤ L * dist e e' := by
    intro x hx e e' he he'
    have := ha.dist_le_mul (x,e) ⟨hx,by simpa⟩ (x,e') ⟨hx,by simpa⟩
    simp [Prod.dist_eq] at this
    exact this.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) dist_nonneg)
  refine ⟨r,L,hr,hl,?_,?_⟩
  · intro x hx e he
    simpa [h0 x hx] using H x hx e 0 he (by simpa using hr.le)
  intro x hx y hy e e' he he'
  have hm := mixed_change (f := f) (x := x) (y := y) (L := L) he
    (fun u hu => (hc _ ⟨hx,hu⟩).differentiableAt (by norm_num))
    (fun u hu => (hc _ ⟨hy,hu⟩).differentiableAt (by norm_num)) (by
      intro u hu
      have := hb.dist_le_mul (x,u) ⟨hx,hu⟩ (y,u) ⟨hy,hu⟩
      simp [Prod.dist_eq] at this
      rw [← dist_eq_norm]
      exact this.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) dist_nonneg))
  simp only [h0 x hx,h0 y hy,sub_zero,← dist_eq_norm] at hm
  refine (dist_triangle _ (f (y,e)) _).trans ?_
  rw [mul_add,← mul_assoc,add_comm]
  exact add_le_add (H y hy _ _ he he') hm
end KRObs
