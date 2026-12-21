module

public import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Normed.Operator.Prod

/-!
# lem:fieldder, conjunct 1: families that are `C¹` in the state, continuously in time

Consumer: lem:fieldder conjunct 1. Write `w` for the time variable of the integrals defining
`U_i^{ij}` and `E_i^{ij}` and `v` for an endpoint velocity. `IsParamC1On S Ψ` says that
`Ψ w` is differentiable for `w ∈ S` and that `Ψ` and its state derivative are jointly continuous on
`S × E`. The class is closed under composition and sums, and the time integral of a member over an
interval inside `S` is differentiable in the state (differentiation under the integral sign,
dominated on a compact neighbourhood).
-/

set_option autoImplicit false

public section

open Set Filter Topology MeasureTheory Metric
open scoped Interval

namespace KineticRiesz.Impl.LaneC.LemFieldderAux

variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- `Ψ w` is differentiable for `w ∈ S`, and `Ψ` and `D_v Ψ` are jointly continuous on `S × E`. -/
@[expose] def IsParamC1On (S : Set ℝ) (Ψ : ℝ → E → F) : Prop :=
  ContinuousOn (fun q : ℝ × E => Ψ q.1 q.2) (S ×ˢ univ) ∧ (∀ w ∈ S, Differentiable ℝ (Ψ w)) ∧
    ContinuousOn (fun q : ℝ × E => fderiv ℝ (Ψ q.1) q.2) (S ×ˢ univ)

theorem IsParamC1On.comp {S : Set ℝ} {Γ : ℝ → F → G} {Ψ : ℝ → E → F} (hΓ : IsParamC1On S Γ)
    (hΨ : IsParamC1On S Ψ) : IsParamC1On S fun w v => Γ w (Ψ w v) := by
  obtain ⟨hΓc, hΓd, hΓf⟩ := hΓ
  obtain ⟨hΨc, hΨd, hΨf⟩ := hΨ
  have hmap : ContinuousOn (fun q : ℝ × E => (q.1, Ψ q.1 q.2)) (S ×ˢ univ) :=
    continuousOn_fst.prodMk hΨc
  have hmt : MapsTo (fun q : ℝ × E => (q.1, Ψ q.1 q.2)) (S ×ˢ univ) (S ×ˢ univ) :=
    fun q hq => ⟨hq.1, mem_univ _⟩
  refine ⟨hΓc.comp hmap hmt, fun w hw => (hΓd w hw).comp (hΨd w hw), ?_⟩
  have e : ∀ q ∈ S ×ˢ (univ : Set E), fderiv ℝ (fun v => Γ q.1 (Ψ q.1 v)) q.2 =
      (fderiv ℝ (Γ q.1) (Ψ q.1 q.2)).comp (fderiv ℝ (Ψ q.1) q.2) := fun q hq =>
    fderiv_comp q.2 (hΓd q.1 hq.1 _) (hΨd q.1 hq.1 _)
  refine ContinuousOn.congr ?_ e
  exact (hΓf.comp hmap hmt).clm_comp hΨf

theorem IsParamC1On.of_contDiff {S : Set ℝ} {g : E → F} (hg : ContDiff ℝ 1 g) :
    IsParamC1On S fun _ v => g v :=
  ⟨(hg.continuous.comp continuous_snd).continuousOn, fun _ _ => hg.differentiable one_ne_zero,
    ((hg.continuous_fderiv one_ne_zero).comp continuous_snd).continuousOn⟩

theorem IsParamC1On.const {S : Set ℝ} {g : ℝ → F} (hg : ContinuousOn g S) :
    IsParamC1On S fun w (_ : E) => g w := by
  refine ⟨hg.comp continuousOn_fst fun q hq => hq.1, fun w _ => differentiable_const (g w), ?_⟩
  have e : (fun q : ℝ × E => fderiv ℝ (fun _ : E => g q.1) q.2) = fun _ => 0 := by
    funext q; exact fderiv_const_apply _
  rw [e]
  exact continuousOn_const

theorem IsParamC1On.prodMk {S : Set ℝ} {Ψ₁ : ℝ → E → F} {Ψ₂ : ℝ → E → G}
    (h₁ : IsParamC1On S Ψ₁) (h₂ : IsParamC1On S Ψ₂) :
    IsParamC1On S fun w v => (Ψ₁ w v, Ψ₂ w v) := by
  obtain ⟨h1c, h1d, h1f⟩ := h₁
  obtain ⟨h2c, h2d, h2f⟩ := h₂
  refine ⟨h1c.prodMk h2c, fun w hw => (h1d w hw).prodMk (h2d w hw), ?_⟩
  have e : ∀ q ∈ S ×ˢ (univ : Set E), fderiv ℝ (fun v => (Ψ₁ q.1 v, Ψ₂ q.1 v)) q.2 =
      (fderiv ℝ (Ψ₁ q.1) q.2).prod (fderiv ℝ (Ψ₂ q.1) q.2) := fun q hq =>
    DifferentiableAt.fderiv_prodMk (h1d q.1 hq.1 _) (h2d q.1 hq.1 _)
  refine ContinuousOn.congr ?_ e
  exact (ContinuousLinearMap.prodₗᵢ ℝ).continuous.comp_continuousOn (h1f.prodMk h2f)

theorem IsParamC1On.add {S : Set ℝ} {Ψ₁ Ψ₂ : ℝ → E → F} (h₁ : IsParamC1On S Ψ₁)
    (h₂ : IsParamC1On S Ψ₂) : IsParamC1On S fun w v => Ψ₁ w v + Ψ₂ w v :=
  (IsParamC1On.of_contDiff (S := S) (contDiff_fst.add contDiff_snd :
    ContDiff ℝ 1 fun p : F × F => p.1 + p.2)).comp (h₁.prodMk h₂)

theorem IsParamC1On.sub {S : Set ℝ} {Ψ₁ Ψ₂ : ℝ → E → F} (h₁ : IsParamC1On S Ψ₁)
    (h₂ : IsParamC1On S Ψ₂) : IsParamC1On S fun w v => Ψ₁ w v - Ψ₂ w v :=
  (IsParamC1On.of_contDiff (S := S) (contDiff_fst.sub contDiff_snd :
    ContDiff ℝ 1 fun p : F × F => p.1 - p.2)).comp (h₁.prodMk h₂)

theorem IsParamC1On.zero {S : Set ℝ} : IsParamC1On S fun (_ : ℝ) (_ : E) => (0 : F) :=
  IsParamC1On.const continuousOn_const

theorem IsParamC1On.sum {S : Set ℝ} {ι : Type*} (s : Finset ι) {Ψ : ι → ℝ → E → F}
    (h : ∀ k ∈ s, IsParamC1On S (Ψ k)) : IsParamC1On S fun w v => ∑ k ∈ s, Ψ k w v := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (IsParamC1On.zero (S := S) (E := E) (F := F))
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a s)).add
      (ih fun k hk => h k (Finset.mem_insert_of_mem hk))

/-- Multiplication by a continuous scalar function of time. -/
theorem IsParamC1On.smul_time {S : Set ℝ} {c : ℝ → ℝ} (hc : ContinuousOn c S) {Ψ : ℝ → E → F}
    (h : IsParamC1On S Ψ) : IsParamC1On S fun w v => c w • Ψ w v := by
  have hc' : IsParamC1On S fun w (_ : E) => c w := IsParamC1On.const hc
  exact (IsParamC1On.of_contDiff (S := S) (contDiff_fst.smul contDiff_snd :
    ContDiff ℝ 1 fun p : ℝ × F => p.1 • p.2)).comp (hc'.prodMk h)

/-- Application of a continuous family of linear maps of time. -/
theorem IsParamC1On.clm_apply {S : Set ℝ} {A : ℝ → F →L[ℝ] G} (hA : ContinuousOn A S)
    {Ψ : ℝ → E → F} (h : IsParamC1On S Ψ) : IsParamC1On S fun w v => A w (Ψ w v) := by
  have hA' : IsParamC1On S fun w (_ : E) => A w := IsParamC1On.const hA
  have hev : ContDiff ℝ 1 fun p : (F →L[ℝ] G) × F => p.1 p.2 := isBoundedBilinearMap_apply.contDiff
  exact (IsParamC1On.of_contDiff (S := S) hev).comp (hA'.prodMk h)

/-- Differentiation under the time integral, for an interval inside `S`. -/
theorem IsParamC1On.hasFDerivAt_integral [FiniteDimensional ℝ E] {S : Set ℝ} {Ψ : ℝ → E → F}
    (h : IsParamC1On S Ψ) {a b : ℝ} (hab : uIcc a b ⊆ S) (v₀ : E) :
    HasFDerivAt (fun v => ∫ w in a..b, Ψ w v) (∫ w in a..b, fderiv ℝ (Ψ w) v₀) v₀ := by
  obtain ⟨hc, hd, hf⟩ := h
  have hK : IsCompact (uIcc a b ×ˢ closedBall v₀ 1) := isCompact_uIcc.prod (isCompact_closedBall _ _)
  have hKS : uIcc a b ×ˢ closedBall v₀ 1 ⊆ S ×ˢ (univ : Set E) :=
    prod_mono hab (subset_univ _)
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn (hf.mono hKS)
  have hslice : ∀ v, ContinuousOn (fun w => Ψ w v) (uIcc a b) := fun v =>
    hc.comp (continuous_id.prodMk continuous_const).continuousOn fun w hw => ⟨hab hw, mem_univ _⟩
  have hslice' : ContinuousOn (fun w => fderiv ℝ (Ψ w) v₀) (uIcc a b) :=
    hf.comp (continuous_id.prodMk continuous_const).continuousOn fun w hw => ⟨hab hw, mem_univ _⟩
  have hsub : Ι a b ⊆ uIcc a b := uIoc_subset_uIcc
  refine intervalIntegral.hasFDerivAt_integral_of_dominated_of_fderiv_le (bound := fun _ => C)
    (F := fun v w => Ψ w v) (F' := fun v w => fderiv ℝ (Ψ w) v)
    (ball_mem_nhds v₀ zero_lt_one) (Eventually.of_forall fun v => ?_) ((hslice v₀).intervalIntegrable) ?_ ?_
    intervalIntegrable_const ?_
  · exact ((hslice v).mono hsub).aestronglyMeasurable measurableSet_uIoc
  · exact (hslice'.mono hsub).aestronglyMeasurable measurableSet_uIoc
  · refine Eventually.of_forall fun w hw v hv => hC (w, v) ⟨hsub hw, ?_⟩
    exact ball_subset_closedBall hv
  · exact Eventually.of_forall fun w hw v _ => (hd w (hab (hsub hw)) v).hasFDerivAt

end KineticRiesz.Impl.LaneC.LemFieldderAux
