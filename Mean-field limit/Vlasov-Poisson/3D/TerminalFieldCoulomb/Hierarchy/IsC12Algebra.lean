import Mathlib
import TerminalFieldCoulomb.Hierarchy.AuxDynkin

/-!
# `C^{1,2}` tests: products, linear substitutions, and their generators (general HRS layer)

Used for the marked tests `φ(s, Z_k) ∏_{j>k} w(s, z_j)` of the corresponding source passage (`cmp_marked_eq`).

* `IsC12On.mul`, `IsC12On.comp_clm`: `C^{1,2}([0, T] × E)` (`HRS.IsC12On`, `T > 0`) is closed under
  products and under substitution of a continuous linear map in the space variable.
* `genDrift_mul`: `L(fg) = f L g + g L f + ∑_k D f[σ_k] D g[σ_k]` (carré du champ);
  `genDrift_comp_clm`: the generator of `g(s, A y)`.
-/

namespace TerminalFieldCoulomb.Hierarchy

open Set Function Filter Topology

variable {ι : Type*} [Fintype ι]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {T : ℝ} {f g : ℝ → E → ℝ}

theorem isC12On_fderiv_mul_eq (hf : HRS.IsC12On T univ f) (hg : HRS.IsC12On T univ g) {t : ℝ}
    (ht : t ∈ Icc 0 T) (y : E) :
    fderiv ℝ (fun y => f t y * g t y) y = f t y • fderiv ℝ (g t) y + g t y • fderiv ℝ (f t) y :=
  ((hf.hasFDerivAt t ht y trivial).mul (hg.hasFDerivAt t ht y trivial)).fderiv

theorem isC12On_hasFDerivAt_fderiv_mul (hf : HRS.IsC12On T univ f) (hg : HRS.IsC12On T univ g)
    {t : ℝ} (ht : t ∈ Icc 0 T) (y : E) :
    HasFDerivAt (fderiv ℝ (fun y => f t y * g t y))
      (f t y • fderiv ℝ (fderiv ℝ (g t)) y + (fderiv ℝ (f t) y).smulRight (fderiv ℝ (g t) y) +
        (g t y • fderiv ℝ (fderiv ℝ (f t)) y +
          (fderiv ℝ (g t) y).smulRight (fderiv ℝ (f t) y))) y := by
  have e : fderiv ℝ (fun y => f t y * g t y) =
      fun y => f t y • fderiv ℝ (g t) y + g t y • fderiv ℝ (f t) y :=
    funext (isC12On_fderiv_mul_eq hf hg ht)
  rw [e]
  exact ((hf.hasFDerivAt t ht y trivial).smul (hg.hasFDerivAt_fderiv t ht y trivial)).add
    ((hg.hasFDerivAt t ht y trivial).smul (hf.hasFDerivAt_fderiv t ht y trivial))

theorem isC12On_fderiv_fderiv_mul_eq (hf : HRS.IsC12On T univ f) (hg : HRS.IsC12On T univ g)
    {t : ℝ} (ht : t ∈ Icc 0 T) (y : E) :
    fderiv ℝ (fderiv ℝ (fun y => f t y * g t y)) y =
      f t y • fderiv ℝ (fderiv ℝ (g t)) y + (fderiv ℝ (f t) y).smulRight (fderiv ℝ (g t) y) +
        (g t y • fderiv ℝ (fderiv ℝ (f t)) y +
          (fderiv ℝ (g t) y).smulRight (fderiv ℝ (f t) y)) :=
  (isC12On_hasFDerivAt_fderiv_mul hf hg ht y).fderiv

theorem isC12On_derivWithin_mul (hT : 0 < T) (hf : HRS.IsC12On T univ f)
    (hg : HRS.IsC12On T univ g) {t : ℝ} (ht : t ∈ Icc 0 T) (y : E) :
    derivWithin (fun r => f r y * g r y) (Icc 0 T) t =
      derivWithin (fun r => f r y) (Icc 0 T) t * g t y +
        f t y * derivWithin (fun r => g r y) (Icc 0 T) t :=
  ((hf.hasDerivWithinAt y trivial t ht).mul (hg.hasDerivWithinAt y trivial t ht)).derivWithin
    (uniqueDiffOn_Icc hT t ht)

/-- **Products of `C^{1,2}` functions are `C^{1,2}`.** -/
theorem isC12On_mul (hT : 0 < T) (hf : HRS.IsC12On T univ f) (hg : HRS.IsC12On T univ g) :
    HRS.IsC12On T univ (fun s y => f s y * g s y) where
  cont := hf.cont.mul hg.cont
  hasFDerivAt t ht x _ :=
    ((hf.hasFDerivAt t ht x trivial).mul (hg.hasFDerivAt t ht x trivial)).differentiableAt
      |>.hasFDerivAt
  hasFDerivAt_fderiv t ht x _ :=
    (isC12On_hasFDerivAt_fderiv_mul hf hg ht x).differentiableAt.hasFDerivAt
  cont_fderiv := by
    refine ContinuousOn.congr ((hf.cont.smul hg.cont_fderiv).add (hg.cont.smul hf.cont_fderiv))
      fun p hp => isC12On_fderiv_mul_eq hf hg hp.1 p.2
  cont_fderiv₂ := by
    have hsr : ∀ {a b : ℝ × E → E →L[ℝ] ℝ}, ContinuousOn a (Icc 0 T ×ˢ univ) →
        ContinuousOn b (Icc 0 T ×ˢ univ) →
        ContinuousOn (fun p => (a p).smulRight (b p)) (Icc 0 T ×ˢ univ) := fun ha hb =>
      isBoundedBilinearMap_smulRight.continuous.comp_continuousOn (ha.prodMk hb)
    refine ContinuousOn.congr (((hf.cont.smul hg.cont_fderiv₂).add
      (hsr hf.cont_fderiv hg.cont_fderiv)).add ((hg.cont.smul hf.cont_fderiv₂).add
      (hsr hg.cont_fderiv hf.cont_fderiv))) fun p hp => isC12On_fderiv_fderiv_mul_eq hf hg hp.1 p.2
  hasDerivWithinAt x _ t ht := by
    have h := (hf.hasDerivWithinAt x trivial t ht).mul (hg.hasDerivWithinAt x trivial t ht)
    rw [isC12On_derivWithin_mul hT hf hg ht x]
    exact h
  cont_deriv := by
    refine ContinuousOn.congr ((hf.cont_deriv.mul hg.cont).add (hf.cont.mul hg.cont_deriv))
      fun p hp => isC12On_derivWithin_mul hT hf hg hp.1 p.2

section Comp

variable {g : ℝ → F → ℝ} (A : E →L[ℝ] F)

theorem isC12On_fderiv_comp_clm_eq (hg : HRS.IsC12On T univ g) {t : ℝ} (ht : t ∈ Icc 0 T)
    (y : E) : fderiv ℝ (fun y => g t (A y)) y = (fderiv ℝ (g t) (A y)).comp A :=
  ((hg.hasFDerivAt t ht (A y) trivial).comp y A.hasFDerivAt).fderiv

/-- The linear map `ℓ ↦ ℓ ∘ A`. -/
noncomputable def precompL : (F →L[ℝ] ℝ) →L[ℝ] (E →L[ℝ] ℝ) :=
  (ContinuousLinearMap.compL ℝ E F ℝ).flip A

theorem precompL_apply (ℓ : F →L[ℝ] ℝ) : precompL A ℓ = ℓ.comp A := rfl

theorem isC12On_hasFDerivAt_fderiv_comp_clm (hg : HRS.IsC12On T univ g) {t : ℝ}
    (ht : t ∈ Icc 0 T) (y : E) :
    HasFDerivAt (fderiv ℝ (fun y => g t (A y)))
      ((precompL A).comp ((fderiv ℝ (fderiv ℝ (g t)) (A y)).comp A)) y := by
  have e : fderiv ℝ (fun y => g t (A y)) = fun y => precompL A (fderiv ℝ (g t) (A y)) :=
    funext (isC12On_fderiv_comp_clm_eq A hg ht)
  rw [e]
  exact (precompL A).hasFDerivAt.comp y
    ((hg.hasFDerivAt_fderiv t ht (A y) trivial).comp y A.hasFDerivAt)

theorem isC12On_fderiv_fderiv_comp_clm_apply (hg : HRS.IsC12On T univ g) {t : ℝ}
    (ht : t ∈ Icc 0 T) (y e e' : E) :
    fderiv ℝ (fderiv ℝ (fun y => g t (A y))) y e e' =
      fderiv ℝ (fderiv ℝ (g t)) (A y) (A e) (A e') := by
  rw [(isC12On_hasFDerivAt_fderiv_comp_clm A hg ht y).fderiv]
  rfl

/-- **Linear substitution in the space variable preserves `C^{1,2}`.** -/
theorem isC12On_comp_clm (hg : HRS.IsC12On T univ g) :
    HRS.IsC12On T univ (fun s y => g s (A y)) where
  cont := hg.cont.comp (continuous_fst.prodMk (A.continuous.comp continuous_snd)).continuousOn
    fun p hp => ⟨hp.1, trivial⟩
  hasFDerivAt t ht x _ :=
    ((hg.hasFDerivAt t ht (A x) trivial).comp x A.hasFDerivAt).differentiableAt.hasFDerivAt
  hasFDerivAt_fderiv t ht x _ :=
    (isC12On_hasFDerivAt_fderiv_comp_clm A hg ht x).differentiableAt.hasFDerivAt
  cont_fderiv := by
    have hc : ContinuousOn (fun p : ℝ × E => fderiv ℝ (g p.1) (A p.2)) (Icc 0 T ×ˢ univ) :=
      hg.cont_fderiv.comp (continuous_fst.prodMk (A.continuous.comp continuous_snd)).continuousOn
        fun p hp => ⟨hp.1, trivial⟩
    exact ((precompL A).continuous.comp_continuousOn hc).congr fun p hp =>
      isC12On_fderiv_comp_clm_eq A hg hp.1 p.2
  cont_fderiv₂ := by
    have hc : ContinuousOn (fun p : ℝ × E => fderiv ℝ (fderiv ℝ (g p.1)) (A p.2))
        (Icc 0 T ×ˢ univ) :=
      hg.cont_fderiv₂.comp (continuous_fst.prodMk (A.continuous.comp continuous_snd)).continuousOn
        fun p hp => ⟨hp.1, trivial⟩
    have hΛ : Continuous fun B : F →L[ℝ] F →L[ℝ] ℝ => (precompL A).comp (B.comp A) :=
      ((ContinuousLinearMap.compL ℝ E (F →L[ℝ] ℝ) (E →L[ℝ] ℝ)) (precompL A)).continuous.comp
        ((ContinuousLinearMap.compL ℝ E F (F →L[ℝ] ℝ)).flip A).continuous
    exact (hΛ.comp_continuousOn hc).congr fun p hp =>
      (isC12On_hasFDerivAt_fderiv_comp_clm A hg hp.1 p.2).fderiv
  hasDerivWithinAt x _ t ht := hg.hasDerivWithinAt (A x) trivial t ht
  cont_deriv := hg.cont_deriv.comp
    (continuous_fst.prodMk (A.continuous.comp continuous_snd)).continuousOn
    fun p hp => ⟨hp.1, trivial⟩

end Comp

section Gen

variable {b : ℝ → E → E} {σ : ι → E}

/-- **Generator of a product** (carré du champ). -/
theorem genDrift_mul (hT : 0 < T) (hf : HRS.IsC12On T univ f) (hg : HRS.IsC12On T univ g)
    {s : ℝ} (hs : s ∈ Icc 0 T) (y : E) :
    genDrift T (fun s y => f s y * g s y) b σ s y =
      f s y * genDrift T g b σ s y + g s y * genDrift T f b σ s y +
        ∑ k, fderiv ℝ (f s) y (σ k) * fderiv ℝ (g s) y (σ k) := by
  unfold genDrift
  rw [isC12On_derivWithin_mul hT hf hg hs y, isC12On_fderiv_mul_eq hf hg hs y, isC12On_fderiv_fderiv_mul_eq hf hg hs y]
  simp only [FunLike.coe_add, FunLike.coe_smul, Pi.add_apply,
    Pi.smul_apply, ContinuousLinearMap.smulRight_apply, smul_eq_mul, Finset.mul_sum, mul_add,
    Finset.sum_add_distrib]
  ring_nf
  rw [show (∑ x, (fderiv ℝ (g s) y) (σ x) * (fderiv ℝ (f s) y) (σ x) * (1 / 2)) =
      ∑ x, (fderiv ℝ (f s) y) (σ x) * (fderiv ℝ (g s) y) (σ x) * (1 / 2) from
    Finset.sum_congr rfl fun x _ => by ring]
  simp only [← Finset.sum_mul]
  ring

/-- **Generator of a linear substitution.** -/
theorem genDrift_comp_clm {g : ℝ → F → ℝ} (A : E →L[ℝ] F) (hg : HRS.IsC12On T univ g)
    {s : ℝ} (hs : s ∈ Icc 0 T) (y : E) :
    genDrift T (fun s y => g s (A y)) b σ s y =
      derivWithin (fun r => g r (A y)) (Icc 0 T) s + fderiv ℝ (g s) (A y) (A (b s y)) +
        (1 / 2) * ∑ k, fderiv ℝ (fderiv ℝ (g s)) (A y) (A (σ k)) (A (σ k)) := by
  unfold genDrift
  rw [isC12On_fderiv_comp_clm_eq A hg hs y]
  simp only [isC12On_fderiv_fderiv_comp_clm_apply A hg hs y, ContinuousLinearMap.comp_apply]

end Gen

end TerminalFieldCoulomb.Hierarchy
