import Mathlib
import TerminalFieldCoulomb.Glassey.Classical.FlowC1

/-!
# Second-order regularity and variational bounds for the flow (`hier_smooth_regularity`, 6c)

Source (the corresponding source passage): "Its derivatives and inverse derivatives of orders one and two are bounded at each
fixed approximation by the variational equations."

For an `IsC1Field f Df` whose spatial derivative `Df` has a jointly continuous spatial derivative
`D2f`, with `‖Df‖ ≤ B₁` and `‖D²f‖ ≤ B₂` on a time window `[a, b]`:
* `IsC2Field.norm_jac_le`: `‖J(t₀, x, s)‖ ≤ e^{B₁|s−t₀|}` (first variation);
* `IsC2Field.norm_jac_sub_le`: `‖J(x) − J(x')‖ ≤ B₂ T e^{3B₁T} ‖x − x'‖` (second variation);
* `IsC2Field.contDiff_jac`: `x ↦ J(t₀, x, s)` is `C¹`, obtained by applying the registered
  first-order theorem to the truncated augmented system `(x, w)' = (f(x), Df(x) W(w))`;
* `flow_contDiff_two_of_bounds_on_Icc`: `x ↦ flow t₀ x s` is `C²`, with
  `‖Dφ‖ ≤ e^{B₁T}` and `‖D²φ‖ ≤ B₂ T e^{3B₁T}` (`T = |s − t₀|`), uniformly in `x`.
Applied to a flow and, with `t₀` and `s` exchanged, to its inverse.
-/

set_option linter.unusedSectionVars false
namespace TerminalFieldCoulomb.Hierarchy
open Set Filter Topology Metric Function
open scoped NNReal ContDiff
open TerminalFieldCoulomb.Glassey

section Cutoff
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- A `C¹` compactly supported cutoff map `W` with `W w = w` on the closed ball of radius `R`,
with bounded values and a global Lipschitz constant. -/
theorem exists_cutoffMap (R : ℝ) :
    ∃ (W : E → E) (C : ℝ) (L : ℝ≥0), ContDiff ℝ 1 W ∧ (∀ w, ‖w‖ ≤ R → W w = w) ∧
      (∀ w, ‖W w‖ ≤ C) ∧ LipschitzWith L W := by
  have hd : Disjoint (ball (0 : E) (R + 1))ᶜ (closedBall (0 : E) R) := by
    rw [Set.disjoint_left]
    intro x hx hx'
    exact hx (mem_ball_zero_iff.2 (by rw [mem_closedBall_zero_iff] at hx'; linarith))
  obtain ⟨χ, hχ, hr, hs, ht⟩ := exists_contDiff_zero_iff_one_iff_of_isClosed (n := 1)
    (isOpen_ball.isClosed_compl) isClosed_closedBall hd
  set W : E → E := fun w => χ w • w with hW
  have hWd : ContDiff ℝ 1 W := hχ.smul contDiff_id
  have hout : ∀ w, R + 1 ≤ ‖w‖ → W w = 0 := fun w hw => by
    have : χ w = 0 := (hs w).1 (by simpa [mem_ball_zero_iff] using hw)
    simp [hW, this]
  have hsupp : HasCompactSupport W := by
    refine HasCompactSupport.intro (isCompact_closedBall (0 : E) (R + 1)) fun w hw => hout w ?_
    by_contra h; exact hw (mem_closedBall_zero_iff.2 (by linarith))
  obtain ⟨C, hC⟩ := hWd.continuous.bounded_above_of_compact_support hsupp
  have hsupp' : HasCompactSupport (fderiv ℝ W) := hsupp.fderiv ℝ
  obtain ⟨L, hL⟩ := (hWd.continuous_fderiv one_ne_zero).bounded_above_of_compact_support hsupp'
  refine ⟨W, C, Real.toNNReal L, hWd, fun w hw => ?_, hC, ?_⟩
  · have : χ w = 1 := (ht w).1 (mem_closedBall_zero_iff.2 hw)
    simp [hW, this]
  · refine lipschitzWith_of_nnnorm_fderiv_le (hWd.differentiable one_ne_zero) fun w => ?_
    rw [← NNReal.coe_le_coe, coe_nnnorm, Real.coe_toNNReal']
    exact (hL w).trans (le_max_left _ _)
end Cutoff

section Bounds
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- A `C¹` field with a `C¹` spatial derivative `D2f` (jointly continuous), with global uniform
bounds `‖Df‖ ≤ B1`, `‖D2f‖ ≤ B2`. -/
structure IsC2Field (f : ℝ → E → E) (Df : ℝ → E → E →L[ℝ] E)
    (D2f : ℝ → E → E →L[ℝ] (E →L[ℝ] E)) (B1 B2 : ℝ) : Prop where
  c1 : IsC1Field f Df
  d2 : ∀ t x, HasFDerivAt (Df t) (D2f t x) x
  cont2 : Continuous (uncurry D2f)
  b1 : ∀ t x, ‖Df t x‖ ≤ B1
  b2 : ∀ t x, ‖D2f t x‖ ≤ B2

theorem lipschitzWith_of_hasFDerivAt_bound {F G : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] {g : F → G} {g' : F → F →L[ℝ] G}
    (h : ∀ x, HasFDerivAt g (g' x) x) {B : ℝ} (hB : ∀ x, ‖g' x‖ ≤ B) :
    LipschitzWith (Real.toNNReal B) g := by
  refine lipschitzWith_of_nnnorm_fderiv_le (fun x => (h x).differentiableAt) fun x => ?_
  rw [(h x).fderiv, ← NNReal.coe_le_coe, coe_nnnorm, Real.coe_toNNReal']
  exact (hB x).trans (le_max_left _ _)

variable {f : ℝ → E → E} {Df : ℝ → E → E →L[ℝ] E} {D2f : ℝ → E → E →L[ℝ] (E →L[ℝ] E)}
  {B1 B2 : ℝ}

namespace IsC2Field

variable (hf : IsC2Field f Df D2f B1 B2)
include hf

theorem B1_nonneg : 0 ≤ B1 := (norm_nonneg _).trans (hf.b1 0 0)
theorem B2_nonneg : 0 ≤ B2 := (norm_nonneg (D2f 0 0)).trans (hf.b2 0 0)

theorem lipschitz_f (t : ℝ) : LipschitzWith (Real.toNNReal B1) (f t) :=
  lipschitzWith_of_hasFDerivAt_bound (hf.c1.hasFDerivAt t) (hf.b1 t)

theorem lipschitz_Df (t : ℝ) : LipschitzWith (Real.toNNReal B2) (Df t) :=
  lipschitzWith_of_hasFDerivAt_bound (hf.d2 t) (hf.b2 t)

theorem abs_sub_le_of_mem {t₀ s r : ℝ} (hr : r ∈ Icc (min t₀ s) (max t₀ s)) : |r - t₀| ≤ |s - t₀| := by
  rw [abs_le]
  rcases le_total t₀ s with h | h
  · rw [min_eq_left h, max_eq_right h] at hr
    rw [abs_of_nonneg (sub_nonneg.2 h)]; constructor <;> linarith [hr.1, hr.2]
  · rw [min_eq_right h, max_eq_left h] at hr
    rw [abs_of_nonpos (sub_nonpos.2 h)]; constructor <;> linarith [hr.1, hr.2]

theorem norm_jac_le (t₀ : ℝ) (x : E) (s : ℝ) :
    ‖hf.c1.jac t₀ x s‖ ≤ Real.exp (B1 * |s - t₀|) := by
  have ht₀ : t₀ ∈ Icc (min t₀ s) (max t₀ s) := ⟨min_le_left _ _, le_max_left _ _⟩
  have hs : s ∈ Icc (min t₀ s) (max t₀ s) := ⟨min_le_right _ _, le_max_right _ _⟩
  have := norm_le_gronwallBound_Icc (γ := hf.c1.jac t₀ x)
    (γ' := fun r => (Df r (hf.c1.lip.flow t₀ x r)).comp (hf.c1.jac t₀ x r)) (δ := 1) (K := B1)
    (ε := 0) ht₀ (fun r _ => (hf.c1.hasDerivAt_jac t₀ x r).hasDerivWithinAt)
    (by simpa using ContinuousLinearMap.norm_id_le (𝕜 := ℝ) (E := E))
    (fun r _ => by
      rw [add_zero]
      exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
        (mul_le_mul_of_nonneg_right (hf.b1 _ _) (norm_nonneg _))) s hs
  rwa [gronwallBound_ε0, one_mul] at this

theorem dist_flow_le' (t₀ s : ℝ) (x y : E) :
    ‖hf.c1.lip.flow t₀ x s - hf.c1.lip.flow t₀ y s‖ ≤ ‖x - y‖ * Real.exp (B1 * |s - t₀|) := by
  have := hf.c1.lip.dist_flow_le (K := Real.toNNReal B1) (t₀ := t₀) (t := s)
    (fun r _ => hf.lipschitz_f r) x y
  rwa [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal _ hf.B1_nonneg] at this

/-- **Lipschitz bound for the Jacobian of the flow in the initial point** (second-order
variational estimate): `‖J(x) − J(x')‖ ≤ B₂ T e^{3 B₁ T} ‖x − x'‖`, `T = |s − t₀|`. -/
theorem norm_jac_sub_le (t₀ : ℝ) (x x' : E) (s : ℝ) :
    ‖hf.c1.jac t₀ x s - hf.c1.jac t₀ x' s‖ ≤
      B2 * |s - t₀| * Real.exp (3 * B1 * |s - t₀|) * ‖x - x'‖ := by
  set T := |s - t₀| with hT
  have ht₀ : t₀ ∈ Icc (min t₀ s) (max t₀ s) := ⟨min_le_left _ _, le_max_left _ _⟩
  have hs : s ∈ Icc (min t₀ s) (max t₀ s) := ⟨min_le_right _ _, le_max_right _ _⟩
  have hB1 := hf.B1_nonneg
  have hB2 := hf.B2_nonneg
  set ε := B2 * ‖x - x'‖ * Real.exp (B1 * T) * Real.exp (B1 * T) with hε
  have hε0 : 0 ≤ ε := by positivity
  have key := norm_le_gronwallBound_Icc
    (γ := fun r => hf.c1.jac t₀ x r - hf.c1.jac t₀ x' r)
    (γ' := fun r => (Df r (hf.c1.lip.flow t₀ x r)).comp (hf.c1.jac t₀ x r) -
      (Df r (hf.c1.lip.flow t₀ x' r)).comp (hf.c1.jac t₀ x' r)) (δ := 0) (K := B1) (ε := ε)
    ht₀ (fun r _ => ((hf.c1.hasDerivAt_jac t₀ x r).sub
      (hf.c1.hasDerivAt_jac t₀ x' r)).hasDerivWithinAt)
    (by simp) (fun r hr => by
      have hrT := abs_sub_le_of_mem hf hr
      have e : (Df r (hf.c1.lip.flow t₀ x r)).comp (hf.c1.jac t₀ x r) -
          (Df r (hf.c1.lip.flow t₀ x' r)).comp (hf.c1.jac t₀ x' r) =
          (Df r (hf.c1.lip.flow t₀ x r)).comp (hf.c1.jac t₀ x r - hf.c1.jac t₀ x' r) +
          (Df r (hf.c1.lip.flow t₀ x r) - Df r (hf.c1.lip.flow t₀ x' r)).comp
            (hf.c1.jac t₀ x' r) := by
        ext v; simp
      rw [e]
      refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
      · exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
          (mul_le_mul_of_nonneg_right (hf.b1 _ _) (norm_nonneg _))
      · refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
        have h1 : ‖Df r (hf.c1.lip.flow t₀ x r) - Df r (hf.c1.lip.flow t₀ x' r)‖ ≤
            B2 * (‖x - x'‖ * Real.exp (B1 * T)) := by
          have := (hf.lipschitz_Df r).dist_le_mul (hf.c1.lip.flow t₀ x r)
            (hf.c1.lip.flow t₀ x' r)
          rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal _ hB2] at this
          refine this.trans (mul_le_mul_of_nonneg_left ((dist_flow_le' hf t₀ r x x').trans ?_) hB2)
          gcongr
        have h2 : ‖hf.c1.jac t₀ x' r‖ ≤ Real.exp (B1 * T) :=
          (norm_jac_le hf t₀ x' r).trans (Real.exp_le_exp.2 (by gcongr))
        calc _ ≤ B2 * (‖x - x'‖ * Real.exp (B1 * T)) * Real.exp (B1 * T) :=
              mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
          _ = ε := by rw [hε]; ring) s hs
  have hg := gronwallBound_le_mul_exp (δ := 0) (K := B1) (ε := ε) (x := T) hε0 hB1
  have := key.trans hg
  refine this.trans (le_of_eq ?_)
  have e3 : Real.exp (3 * B1 * T) = Real.exp (B1 * T) * Real.exp (B1 * T) * Real.exp (B1 * T) := by
    rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
  rw [hε, zero_add, e3]
  ring

end IsC2Field
end Bounds

section Augmented
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [FiniteDimensional ℝ E]
variable {f : ℝ → E → E} {Df : ℝ → E → E →L[ℝ] E} {D2f : ℝ → E → E →L[ℝ] (E →L[ℝ] E)}
  {B1 B2 : ℝ}

/-- The truncated augmented field `(x, w) ↦ (f t x, Df t x (W w))` on `E × E`. -/
def augField (f : ℝ → E → E) (Df : ℝ → E → E →L[ℝ] E) (W : E → E) : ℝ → E × E → E × E :=
  fun t p => (f t p.1, Df t p.1 (W p.2))

/-- Its spatial derivative. -/
noncomputable def augDeriv (Df : ℝ → E → E →L[ℝ] E) (D2f : ℝ → E → E →L[ℝ] (E →L[ℝ] E))
    (W : E → E) : ℝ → E × E → (E × E →L[ℝ] E × E) :=
  fun t p => ((Df t p.1).comp (ContinuousLinearMap.fst ℝ E E)).prod
    ((Df t p.1).comp ((fderiv ℝ W p.2).comp (ContinuousLinearMap.snd ℝ E E)) +
      ((D2f t p.1).comp (ContinuousLinearMap.fst ℝ E E)).flip (W p.2))

theorem IsC2Field.isC1Field_augField (hf : IsC2Field f Df D2f B1 B2) {W : E → E} {C : ℝ} {L : ℝ≥0}
    (hW : ContDiff ℝ 1 W) (hC : ∀ w, ‖W w‖ ≤ C) (hL : LipschitzWith L W) :
    IsC1Field (augField f Df W) (augDeriv Df D2f W) := by
  have hB1 := hf.B1_nonneg
  have hB2 := hf.B2_nonneg
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0)
  have hWc : Continuous W := hW.continuous
  have hDW : Continuous (fderiv ℝ W) := hW.continuous_fderiv one_ne_zero
  refine ⟨⟨?_, fun T => ⟨Real.toNNReal (B1 + B2 * C + B1 * L), fun t _ => ?_⟩⟩, fun t p => ?_, ?_⟩
  · exact (hf.c1.lip.continuous.comp (continuous_fst.prodMk (continuous_fst.comp continuous_snd))).prodMk
      ((hf.c1.continuous_deriv.comp (continuous_fst.prodMk
        (continuous_fst.comp continuous_snd))).clm_apply
        (hWc.comp (continuous_snd.comp continuous_snd)))
  · refine LipschitzWith.of_dist_le_mul fun p q => ?_
    rw [Real.coe_toNNReal _ (by positivity), Prod.dist_eq, Prod.dist_eq]
    simp only [augField, dist_eq_norm]
    have h1 : ‖p.1 - q.1‖ ≤ max ‖p.1 - q.1‖ ‖p.2 - q.2‖ := le_max_left _ _
    have h2 : ‖p.2 - q.2‖ ≤ max ‖p.1 - q.1‖ ‖p.2 - q.2‖ := le_max_right _ _
    set δ := max ‖p.1 - q.1‖ ‖p.2 - q.2‖
    have hδ : 0 ≤ δ := (norm_nonneg _).trans h1
    refine max_le ?_ ?_
    · have := (hf.lipschitz_f t).dist_le_mul p.1 q.1
      rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal _ hB1] at this
      refine this.trans ?_
      have : 0 ≤ B2 * C := by positivity
      have : 0 ≤ B1 * L := by positivity
      nlinarith [mul_le_mul_of_nonneg_left h1 hB1]
    · have e : Df t p.1 (W p.2) - Df t q.1 (W q.2) =
          (Df t p.1 - Df t q.1) (W p.2) + Df t q.1 (W p.2 - W q.2) := by simp
      rw [e]
      refine (norm_add_le _ _).trans ?_
      have a1 : ‖(Df t p.1 - Df t q.1) (W p.2)‖ ≤ B2 * δ * C := by
        refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
        have := (hf.lipschitz_Df t).dist_le_mul p.1 q.1
        rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal _ hB2] at this
        exact mul_le_mul ((this.trans (mul_le_mul_of_nonneg_left h1 hB2))) (hC _)
          (norm_nonneg _) (by positivity)
      have a2 : ‖Df t q.1 (W p.2 - W q.2)‖ ≤ B1 * (L * δ) := by
        refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
        have := hL.dist_le_mul p.2 q.2
        rw [dist_eq_norm, dist_eq_norm] at this
        refine mul_le_mul (hf.b1 _ _) (this.trans (mul_le_mul_of_nonneg_left h2 L.2)) (norm_nonneg _) hB1
      nlinarith [mul_nonneg hB2 hδ, mul_nonneg hB1 hδ]
  · -- derivative
    have h1 : HasFDerivAt (fun p : E × E => f t p.1)
        ((Df t p.1).comp (ContinuousLinearMap.fst ℝ E E)) p :=
      (hf.c1.hasFDerivAt t p.1).comp p (hasFDerivAt_fst)
    have hc : HasFDerivAt (fun p : E × E => Df t p.1)
        ((D2f t p.1).comp (ContinuousLinearMap.fst ℝ E E)) p :=
      (hf.d2 t p.1).comp p (hasFDerivAt_fst)
    have hu : HasFDerivAt (fun p : E × E => W p.2)
        ((fderiv ℝ W p.2).comp (ContinuousLinearMap.snd ℝ E E)) p :=
      ((hW.differentiable one_ne_zero p.2).hasFDerivAt).comp p (hasFDerivAt_snd)
    exact h1.prodMk (hc.clm_apply hu)
  · refine continuous_clm_apply.2 fun q => ?_
    simp only [uncurry, augDeriv, ContinuousLinearMap.prod_apply, ContinuousLinearMap.comp_apply,
      add_apply, ContinuousLinearMap.flip_apply,
      ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd']
    have cDf : Continuous fun r : ℝ × (E × E) => Df r.1 r.2.1 :=
      hf.c1.continuous_deriv.comp (continuous_fst.prodMk (continuous_fst.comp continuous_snd))
    have cD2 : Continuous fun r : ℝ × (E × E) => D2f r.1 r.2.1 :=
      hf.cont2.comp (continuous_fst.prodMk (continuous_fst.comp continuous_snd))
    have cW : Continuous fun r : ℝ × (E × E) => W r.2.2 := hWc.comp (continuous_snd.comp continuous_snd)
    have cDW : Continuous fun r : ℝ × (E × E) => fderiv ℝ W r.2.2 :=
      hDW.comp (continuous_snd.comp continuous_snd)
    exact (cDf.clm_apply continuous_const).prodMk
      ((cDf.clm_apply (cDW.clm_apply continuous_const)).add
        ((cD2.clm_apply continuous_const).clm_apply cW))


/-- **`C¹` dependence of the Jacobian on the initial point**, by applying the first-order
theorem to the truncated augmented system `(x, w)' = (f(x), Df(x) W(w))`. -/
theorem IsC2Field.contDiff_jac (hf : IsC2Field f Df D2f B1 B2) (t₀ s : ℝ) :
    ContDiff ℝ 1 (fun x => hf.c1.jac t₀ x s) := by
  rw [contDiff_clm_apply_iff]
  intro h₀
  set R := Real.exp (B1 * |s - t₀|) * ‖h₀‖ with hR
  obtain ⟨W, C, L, hW, hWid, hC, hL⟩ := exists_cutoffMap (E := E) R
  have hΘ := hf.isC1Field_augField hW hC hL
  have ht₀ : t₀ ∈ Icc (min t₀ s) (max t₀ s) := ⟨min_le_left _ _, le_max_left _ _⟩
  have hs : s ∈ Icc (min t₀ s) (max t₀ s) := ⟨min_le_right _ _, le_max_right _ _⟩
  have claim : ∀ x, hf.c1.jac t₀ x s h₀ = (hΘ.lip.flow t₀ (x, h₀) s).2 := by
    intro x
    have hγ : ∀ r ∈ Icc (min t₀ s) (max t₀ s), HasDerivWithinAt
        (fun r => (hf.c1.lip.flow t₀ x r, hf.c1.jac t₀ x r h₀))
        (augField f Df W r (hf.c1.lip.flow t₀ x r, hf.c1.jac t₀ x r h₀))
        (Icc (min t₀ s) (max t₀ s)) r := by
      intro r hr
      have hJ : ‖hf.c1.jac t₀ x r h₀‖ ≤ R := by
        refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
        exact mul_le_mul_of_nonneg_right ((hf.norm_jac_le t₀ x r).trans
          (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (hf.abs_sub_le_of_mem hr)
            hf.B1_nonneg))) (norm_nonneg _)
      have h1 := (hf.c1.lip.hasDerivAt_flow t₀ x r).prodMk
        ((hf.c1.hasDerivAt_jac t₀ x r).clm_apply (hasDerivAt_const r h₀))
      refine h1.hasDerivWithinAt.congr_deriv ?_
      simp only [augField, hWid _ hJ, map_zero, add_zero, ContinuousLinearMap.comp_apply]
    have := hΘ.lip.eq_flow_of_Icc (x₀ := (x, h₀)) ht₀ hγ (by simp) s hs
    rw [← this]
  have hflow : ContDiff ℝ 1 (fun z : E × E => hΘ.lip.flow t₀ z s) := by
    rw [contDiff_one_iff_fderiv]
    refine ⟨fun z => (hΘ.hasFDerivAt_flow t₀ z s).differentiableAt, ?_⟩
    have : fderiv ℝ (fun z : E × E => hΘ.lip.flow t₀ z s) = fun z => hΘ.jac t₀ z s :=
      funext fun z => (hΘ.hasFDerivAt_flow t₀ z s).fderiv
    rw [this]
    exact hΘ.continuous_jac.comp (continuous_const.prodMk (continuous_id.prodMk continuous_const))
  have hcd : ContDiff ℝ 1 (fun x : E => (hΘ.lip.flow t₀ (x, h₀) s).2) :=
    contDiff_snd.comp (hflow.comp (contDiff_id.prodMk contDiff_const))
  have : (fun x => hf.c1.jac t₀ x s h₀) = fun x => (hΘ.lip.flow t₀ (x, h₀) s).2 := funext claim
  simp only [this]
  exact hcd

/-- **The flow is `C²` in its initial point.** -/
theorem IsC2Field.contDiff_two_flow (hf : IsC2Field f Df D2f B1 B2) (t₀ s : ℝ) :
    ContDiff ℝ 2 (fun x => hf.c1.lip.flow t₀ x s) := by
  have hd : fderiv ℝ (fun x => hf.c1.lip.flow t₀ x s) = fun x => hf.c1.jac t₀ x s :=
    funext fun x => (hf.c1.hasFDerivAt_flow t₀ x s).fderiv
  have := (contDiff_succ_iff_fderiv (n := 1) (𝕜 := ℝ) (f := fun x => hf.c1.lip.flow t₀ x s)).2
    ⟨fun x => (hf.c1.hasFDerivAt_flow t₀ x s).differentiableAt, by simp, by rw [hd]; exact hf.contDiff_jac t₀ s⟩
  exact this

/-- First-order bound on the derivative of the flow. -/
theorem IsC2Field.norm_fderiv_flow_le (hf : IsC2Field f Df D2f B1 B2) (t₀ s : ℝ) (x : E) :
    ‖fderiv ℝ (fun x => hf.c1.lip.flow t₀ x s) x‖ ≤ Real.exp (B1 * |s - t₀|) := by
  rw [(hf.c1.hasFDerivAt_flow t₀ x s).fderiv]
  exact hf.norm_jac_le t₀ x s

/-- Second-order bound on the derivative of the flow, uniform in the initial point. -/
theorem IsC2Field.norm_fderiv_fderiv_flow_le
    (hf : IsC2Field f Df D2f B1 B2) (t₀ s : ℝ) (x : E) :
    ‖fderiv ℝ (fderiv ℝ (fun x => hf.c1.lip.flow t₀ x s)) x‖ ≤
      B2 * |s - t₀| * Real.exp (3 * B1 * |s - t₀|) := by
  have hd : fderiv ℝ (fun x => hf.c1.lip.flow t₀ x s) = fun x => hf.c1.jac t₀ x s :=
    funext fun x => (hf.c1.hasFDerivAt_flow t₀ x s).fderiv
  have hK : 0 ≤ B2 * |s - t₀| * Real.exp (3 * B1 * |s - t₀|) := by
    have := hf.B2_nonneg; positivity
  have hl : LipschitzWith (Real.toNNReal (B2 * |s - t₀| * Real.exp (3 * B1 * |s - t₀|)))
      (fun x => hf.c1.jac t₀ x s) := by
    refine LipschitzWith.of_dist_le_mul fun x y => ?_
    rw [Real.coe_toNNReal _ hK, dist_eq_norm, dist_eq_norm]
    exact hf.norm_jac_sub_le t₀ x y s
  rw [hd]
  have := norm_fderiv_le_of_lipschitz ℝ hl (x₀ := x)
  rwa [Real.coe_toNNReal _ hK] at this


section Interval

/-- **Second-order regularity and bounds of the flow, bounds only on a time window** `[a, b]`:
for an `IsC1Field` with a jointly continuous second derivative and `‖Df‖ ≤ B₁`, `‖D²f‖ ≤ B₂`
for `t ∈ [a, b]`, the flow map `x ↦ flow t₀ x s` (`t₀, s ∈ [a, b]`) is `C²`, with
`‖Dφ‖ ≤ e^{B₁|s−t₀|}` and `‖D²φ‖ ≤ B₂ |s−t₀| e^{3B₁|s−t₀|}` uniformly in `x`. -/
theorem flow_contDiff_two_of_bounds_on_Icc (hf : IsC1Field f Df)
    (hd2 : ∀ t x, HasFDerivAt (Df t) (D2f t x) x) (hc2 : Continuous (uncurry D2f))
    {a b B1 B2 : ℝ} (hb1 : ∀ t ∈ Icc a b, ∀ x, ‖Df t x‖ ≤ B1)
    (hb2 : ∀ t ∈ Icc a b, ∀ x, ‖D2f t x‖ ≤ B2) {t₀ s : ℝ} (ht₀ : t₀ ∈ Icc a b)
    (hs : s ∈ Icc a b) :
    ContDiff ℝ 2 (fun x => hf.lip.flow t₀ x s) ∧
      (∀ x, ‖fderiv ℝ (fun x => hf.lip.flow t₀ x s) x‖ ≤ Real.exp (B1 * |s - t₀|)) ∧
      ∀ x, ‖fderiv ℝ (fderiv ℝ (fun x => hf.lip.flow t₀ x s)) x‖ ≤
        B2 * |s - t₀| * Real.exp (3 * B1 * |s - t₀|) := by
  have hab : a ≤ b := ht₀.1.trans ht₀.2
  set c : ℝ → ℝ := fun t => max a (min b t) with hc
  have hcm : ∀ t, c t ∈ Icc a b := fun t => ⟨le_max_left _ _, max_le hab (min_le_left _ _)⟩
  have hcid : ∀ t ∈ Icc a b, c t = t := fun t ht => by
    simp only [hc, min_eq_right ht.2, max_eq_right ht.1]
  have hcc : Continuous c := continuous_const.max (continuous_const.min continuous_id)
  set f' : ℝ → E → E := fun t => f (c t) with hf'
  set Df' : ℝ → E → E →L[ℝ] E := fun t => Df (c t)
  set D2f' : ℝ → E → E →L[ℝ] (E →L[ℝ] E) := fun t => D2f (c t)
  have hc1 : IsC1Field f' Df' := by
    refine ⟨⟨?_, fun T => ?_⟩, fun t x => hf.hasFDerivAt (c t) x, ?_⟩
    · exact hf.lip.continuous.comp ((hcc.comp continuous_fst).prodMk continuous_snd)
    · obtain ⟨K, hK⟩ := hf.lip.lipschitz (max |a| |b|)
      refine ⟨K, fun t _ => hK (c t) ?_⟩
      have h1 := hcm t
      rw [mem_Icc]
      constructor <;> [skip; skip] <;>
        linarith [h1.1, h1.2, neg_abs_le a, le_abs_self b, le_max_left |a| |b|,
          le_max_right |a| |b|, neg_abs_le b, le_abs_self a]
    · exact hf.continuous_deriv.comp ((hcc.comp continuous_fst).prodMk continuous_snd)
  have hC2 : IsC2Field f' Df' D2f' B1 B2 :=
    ⟨hc1, fun t x => hd2 (c t) x, hc2.comp ((hcc.comp continuous_fst).prodMk continuous_snd),
      fun t x => hb1 _ (hcm t) x, fun t x => hb2 _ (hcm t) x⟩
  have he : (fun x => hf.lip.flow t₀ x s) = fun x => hc1.lip.flow t₀ x s := by
    funext x
    have := hc1.lip.eq_flow_of_Icc (x₀ := x) ht₀ (γ := hf.lip.flow t₀ x)
      (fun r hr => by
        have := (hf.lip.hasDerivAt_flow t₀ x r).hasDerivWithinAt (s := Icc a b)
        simpa only [hf', hcid r hr] using this) (by simp) s hs
    exact this
  rw [he]
  exact ⟨hC2.contDiff_two_flow t₀ s, hC2.norm_fderiv_flow_le t₀ s,
    hC2.norm_fderiv_fderiv_flow_le t₀ s⟩

end Interval

end Augmented

end TerminalFieldCoulomb.Hierarchy
