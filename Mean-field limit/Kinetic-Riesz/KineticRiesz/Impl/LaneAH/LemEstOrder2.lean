module

public import KineticRiesz.Impl.LaneA.LemEstFieldC2
public import KineticRiesz.Impl.LaneF.FieldUnif
public import KineticRiesz.Impl.LaneF.GridConv

/-!
# lem:est LE-8e (lane AH, helper for lane A): order 2 and order (2,1) for the field convolution and for `f ∘ A`

Proves `le8e_conv` and `le8e_comp` (statements byte-copied from Workers/A/shared/LE8e_order2.lean.txt, sha256 e0cd62f5)
as `le8e_conv_holds` and `le8e_comp_holds`. Joint time continuity (U4) is NOT part of this file (see le8e_t).
* `le8e_comp`: the second derivative of `f ∘ A` is `D²f(A)[DA, DA] + Df(A) D²A` (`comp_second_deriv`); the five-term
  difference gives the constant `H₃ ℓ³ + 3 H₂ ℓ M + H₁ M₃`.
* `le8e_conv`: derivatives move onto the density (`hasFDerivAt_convolution_right`, as in `LemEstFieldC2.kTilConv_C11`);
  the Lipschitz bound of `K̃ ⋆ D²g` uses the shifted difference `h y = D²g y - D²g (y - (p - q))`, supported in radius
  `R + 1` when `‖p - q‖ ≤ 1`, and the plain sup bound twice otherwise.
-/

set_option autoImplicit false

public section

open Set

namespace KineticRiesz.Impl.LaneAH.LemEstOrder2

theorem lip_of_fderiv_bound {X Z : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] {F : X → Z} {DF : X → X →L[ℝ] Z} {c : ℝ}
    (hd : ∀ x, HasFDerivAt F (DF x) x) (hb : ∀ x, ‖DF x‖ ≤ c) (x y : X) :
    ‖F x - F y‖ ≤ c * ‖x - y‖ :=
  Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le (𝕜 := ℝ) (f := F) (f' := DF)
    (s := univ) (C := c) (fun x _ => (hd x).hasFDerivWithinAt) (fun x _ => hb x)
    convex_univ (mem_univ y) (mem_univ x)

theorem nonneg_of_mul_pos' {a b : ℝ} (h : 0 ≤ a * b) (hb : 0 < b) : 0 ≤ a := by
  by_contra hc
  have hc' := not_le.1 hc
  nlinarith [mul_neg_of_neg_of_pos hc' hb]

/-- `‖Φ a b‖ ≤ ‖Φ‖ ‖a‖ ‖b‖` for a bilinear form. -/
theorem norm_bil2_le {X Z : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] (Φ : X →L[ℝ] X →L[ℝ] Z) (a b : X) :
    ‖Φ a b‖ ≤ ‖Φ‖ * ‖a‖ * ‖b‖ :=
  ((Φ a).le_opNorm b).trans (mul_le_mul_of_nonneg_right (Φ.le_opNorm a) (norm_nonneg _))

/-- Second derivative of a composition. -/
theorem comp_second_deriv {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] {f : X → ℝ}
    {A : X → X} (hf : ContDiff ℝ 2 f) (hA : ContDiff ℝ 2 A) (x u v : X) :
    fderiv ℝ (fderiv ℝ (f ∘ A)) x u v =
      fderiv ℝ (fderiv ℝ f) (A x) (fderiv ℝ A x u) (fderiv ℝ A x v) +
        fderiv ℝ f (A x) (fderiv ℝ (fderiv ℝ A) x u v) := by
  have hf1 : Differentiable ℝ f := hf.differentiable (by norm_num)
  have hA1 : Differentiable ℝ A := hA.differentiable (by norm_num)
  have hDf : ContDiff ℝ 1 (fderiv ℝ f) := hf.fderiv_right (m := 1) (by norm_num)
  have hDA : ContDiff ℝ 1 (fderiv ℝ A) := hA.fderiv_right (m := 1) (by norm_num)
  have hDf' : Differentiable ℝ (fderiv ℝ f) := hDf.differentiable (by norm_num)
  have hDA' : Differentiable ℝ (fderiv ℝ A) := hDA.differentiable (by norm_num)
  have hfd : fderiv ℝ (f ∘ A) = fun y => (fderiv ℝ f (A y)).comp (fderiv ℝ A y) := by
    funext y; exact fderiv_comp y (hf1 (A y)) (hA1 y)
  have hc : HasFDerivAt (fun y => fderiv ℝ f (A y))
      ((fderiv ℝ (fderiv ℝ f) (A x)).comp (fderiv ℝ A x)) x :=
    (hDf' (A x)).hasFDerivAt.comp x (hA1 x).hasFDerivAt
  have hd : HasFDerivAt (fun y => fderiv ℝ A y) (fderiv ℝ (fderiv ℝ A) x) x :=
    (hDA' x).hasFDerivAt
  have h := hc.clm_comp hd
  rw [hfd, h.fderiv]
  simp
  exact add_comm _ _

theorem norm_add5_le' {V : Type*} [NormedAddCommGroup V] (a b c d e : V) :
    ‖a + b + c + d + e‖ ≤ ‖a‖ + ‖b‖ + ‖c‖ + ‖d‖ + ‖e‖ := by
  have h1 := norm_add_le (a + b + c + d) e
  have h2 := norm_add_le (a + b + c) d
  have h3 := norm_add_le (a + b) c
  have h4 := norm_add_le a b
  linarith

theorem le8e_comp_core {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] (f : X → ℝ) (A : X → X)
    (H₁ H₂ H₃ ℓ M M₃ : ℝ) (hf : ContDiff ℝ 2 f) (hA : ContDiff ℝ 2 A)
    (hf1 : ∀ x, ‖fderiv ℝ f x‖ ≤ H₁) (hf2 : ∀ x, ‖fderiv ℝ (fderiv ℝ f) x‖ ≤ H₂)
    (hf3 : ∀ x x', ‖fderiv ℝ (fderiv ℝ f) x - fderiv ℝ (fderiv ℝ f) x'‖ ≤ H₃ * ‖x - x'‖)
    (hA1 : ∀ x, ‖fderiv ℝ A x‖ ≤ ℓ) (hA2 : ∀ x, ‖fderiv ℝ (fderiv ℝ A) x‖ ≤ M)
    (hA3 : ∀ x x', ‖fderiv ℝ (fderiv ℝ A) x - fderiv ℝ (fderiv ℝ A) x'‖ ≤ M₃ * ‖x - x'‖)
    (x x' : X) :
    ‖fderiv ℝ (fderiv ℝ (f ∘ A)) x - fderiv ℝ (fderiv ℝ (f ∘ A)) x'‖ ≤
      (H₃ * ℓ ^ 3 + 3 * H₂ * ℓ * M + H₁ * M₃) * ‖x - x'‖ := by
  by_cases hxx : x = x'
  · subst hxx
    simp only [sub_self]
    rw [ContinuousLinearMap.opNorm_zero]
    simp
  have hd : 0 < ‖x - x'‖ := norm_pos_iff.2 (sub_ne_zero.2 hxx)
  have hH₁ : 0 ≤ H₁ := (ContinuousLinearMap.opNorm_nonneg _).trans (hf1 0)
  have hH₂ : 0 ≤ H₂ := (ContinuousLinearMap.opNorm_nonneg _).trans (hf2 0)
  have hℓ : 0 ≤ ℓ := (ContinuousLinearMap.opNorm_nonneg _).trans (hA1 0)
  have hM : 0 ≤ M := (ContinuousLinearMap.opNorm_nonneg _).trans (hA2 0)
  have hH₃ : 0 ≤ H₃ := nonneg_of_mul_pos' ((ContinuousLinearMap.opNorm_nonneg _).trans (hf3 x x')) hd
  have hM₃ : 0 ≤ M₃ := nonneg_of_mul_pos' ((ContinuousLinearMap.opNorm_nonneg _).trans (hA3 x x')) hd
  have hfD : ∀ y, HasFDerivAt (fderiv ℝ f) (fderiv ℝ (fderiv ℝ f) y) y := fun y =>
    ((hf.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num) y).hasFDerivAt
  have hAD : ∀ y, HasFDerivAt A (fderiv ℝ A y) y := fun y =>
    ((hA.differentiable (by norm_num)) y).hasFDerivAt
  have hDAD : ∀ y, HasFDerivAt (fderiv ℝ A) (fderiv ℝ (fderiv ℝ A) y) y := fun y =>
    ((hA.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num) y).hasFDerivAt
  have hAxx : ‖A x - A x'‖ ≤ ℓ * ‖x - x'‖ := lip_of_fderiv_bound hAD hA1 x x'
  have hDAxx : ‖fderiv ℝ A x - fderiv ℝ A x'‖ ≤ M * ‖x - x'‖ :=
    lip_of_fderiv_bound hDAD hA2 x x'
  have hDfxx : ‖fderiv ℝ f (A x) - fderiv ℝ f (A x')‖ ≤ H₂ * ‖A x - A x'‖ :=
    lip_of_fderiv_bound hfD hf2 _ _
  have hAu : ∀ y (u : X), ‖fderiv ℝ A y u‖ ≤ ℓ * ‖u‖ := fun y u =>
    ((fderiv ℝ A y).le_opNorm u).trans (mul_le_mul_of_nonneg_right (hA1 y) (norm_nonneg u))
  have hdu : ∀ (u : X), ‖(fderiv ℝ A x - fderiv ℝ A x') u‖ ≤ M * ‖x - x'‖ * ‖u‖ := fun u =>
    ((fderiv ℝ A x - fderiv ℝ A x').le_opNorm u).trans
      (mul_le_mul_of_nonneg_right hDAxx (norm_nonneg u))
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun u =>
    ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
  have e : ((fderiv ℝ (fderiv ℝ (f ∘ A)) x - fderiv ℝ (fderiv ℝ (f ∘ A)) x') u) v =
      fderiv ℝ (fderiv ℝ (f ∘ A)) x u v - fderiv ℝ (fderiv ℝ (f ∘ A)) x' u v := rfl
  rw [e, comp_second_deriv hf hA x u v, comp_second_deriv hf hA x' u v]
  have dec : fderiv ℝ (fderiv ℝ f) (A x) (fderiv ℝ A x u) (fderiv ℝ A x v) +
        fderiv ℝ f (A x) (fderiv ℝ (fderiv ℝ A) x u v) -
      (fderiv ℝ (fderiv ℝ f) (A x') (fderiv ℝ A x' u) (fderiv ℝ A x' v) +
        fderiv ℝ f (A x') (fderiv ℝ (fderiv ℝ A) x' u v)) =
      (fderiv ℝ (fderiv ℝ f) (A x) - fderiv ℝ (fderiv ℝ f) (A x')) (fderiv ℝ A x u) (fderiv ℝ A x v) +
        fderiv ℝ (fderiv ℝ f) (A x') ((fderiv ℝ A x - fderiv ℝ A x') u) (fderiv ℝ A x v) +
        fderiv ℝ (fderiv ℝ f) (A x') (fderiv ℝ A x' u) ((fderiv ℝ A x - fderiv ℝ A x') v) +
        (fderiv ℝ f (A x) - fderiv ℝ f (A x')) (fderiv ℝ (fderiv ℝ A) x u v) +
        fderiv ℝ f (A x') ((fderiv ℝ (fderiv ℝ A) x - fderiv ℝ (fderiv ℝ A) x') u v) := by
    simp only [map_sub, sub_apply]
    ring
  rw [dec]
  have t1 : ‖(fderiv ℝ (fderiv ℝ f) (A x) - fderiv ℝ (fderiv ℝ f) (A x')) (fderiv ℝ A x u)
      (fderiv ℝ A x v)‖ ≤ (H₃ * (ℓ * ‖x - x'‖)) * (ℓ * ‖u‖) * (ℓ * ‖v‖) := by
    refine (norm_bil2_le _ _ _).trans ?_
    have h1 : ‖fderiv ℝ (fderiv ℝ f) (A x) - fderiv ℝ (fderiv ℝ f) (A x')‖ ≤
        H₃ * (ℓ * ‖x - x'‖) :=
      (hf3 _ _).trans (mul_le_mul_of_nonneg_left hAxx hH₃)
    gcongr
    · exact hAu x u
    · exact hAu x v
  have t2 : ‖fderiv ℝ (fderiv ℝ f) (A x') ((fderiv ℝ A x - fderiv ℝ A x') u) (fderiv ℝ A x v)‖ ≤
      H₂ * (M * ‖x - x'‖ * ‖u‖) * (ℓ * ‖v‖) := by
    refine (norm_bil2_le _ _ _).trans ?_
    have := hf2 (A x')
    have h2 := hdu u
    have h3 := hAu x v
    gcongr
  have t3 : ‖fderiv ℝ (fderiv ℝ f) (A x') (fderiv ℝ A x' u) ((fderiv ℝ A x - fderiv ℝ A x') v)‖ ≤
      H₂ * (ℓ * ‖u‖) * (M * ‖x - x'‖ * ‖v‖) := by
    refine (norm_bil2_le _ _ _).trans ?_
    have := hf2 (A x')
    have h2 := hdu v
    have h3 := hAu x' u
    gcongr
  have t4 : ‖(fderiv ℝ f (A x) - fderiv ℝ f (A x')) (fderiv ℝ (fderiv ℝ A) x u v)‖ ≤
      (H₂ * (ℓ * ‖x - x'‖)) * (M * ‖u‖ * ‖v‖) := by
    refine ((fderiv ℝ f (A x) - fderiv ℝ f (A x')).le_opNorm _).trans ?_
    have h1 : ‖fderiv ℝ f (A x) - fderiv ℝ f (A x')‖ ≤ H₂ * (ℓ * ‖x - x'‖) :=
      hDfxx.trans (mul_le_mul_of_nonneg_left hAxx hH₂)
    have h2 : ‖fderiv ℝ (fderiv ℝ A) x u v‖ ≤ M * ‖u‖ * ‖v‖ :=
      (norm_bil2_le _ _ _).trans (by gcongr; exact hA2 x)
    gcongr
  have t5 : ‖fderiv ℝ f (A x') ((fderiv ℝ (fderiv ℝ A) x - fderiv ℝ (fderiv ℝ A) x') u v)‖ ≤
      H₁ * (M₃ * ‖x - x'‖ * ‖u‖ * ‖v‖) := by
    refine ((fderiv ℝ f (A x')).le_opNorm _).trans ?_
    have h2 : ‖(fderiv ℝ (fderiv ℝ A) x - fderiv ℝ (fderiv ℝ A) x') u v‖ ≤
        M₃ * ‖x - x'‖ * ‖u‖ * ‖v‖ :=
      (norm_bil2_le _ _ _).trans (by gcongr; exact hA3 x x')
    gcongr
    exact hf1 _
  refine (norm_add5_le' _ _ _ _ _).trans ?_
  have hsum : (H₃ * (ℓ * ‖x - x'‖)) * (ℓ * ‖u‖) * (ℓ * ‖v‖) +
      H₂ * (M * ‖x - x'‖ * ‖u‖) * (ℓ * ‖v‖) + H₂ * (ℓ * ‖u‖) * (M * ‖x - x'‖ * ‖v‖) +
      (H₂ * (ℓ * ‖x - x'‖)) * (M * ‖u‖ * ‖v‖) + H₁ * (M₃ * ‖x - x'‖ * ‖u‖ * ‖v‖) =
      (H₃ * ℓ ^ 3 + 3 * H₂ * ℓ * M + H₁ * M₃) * ‖x - x'‖ * ‖u‖ * ‖v‖ := by ring
  linarith [t1, t2, t3, t4, t5, hsum]

section Conv

open MeasureTheory Filter Topology Metric
open scoped Convolution ENNReal NNReal
open KineticRiesz KineticRiesz.Impl.LaneF KineticRiesz.Impl.LaneA.LemEstFieldC2

variable {d : ℕ}

attribute [local instance] phase_isNegInvariant phase_isAddLeftInvariant

noncomputable local instance instAH₁ : NormedAddCommGroup (Phase d →L[ℝ] Phase d →L[ℝ] Pos d) :=
  inferInstance
noncomputable local instance instAH₂ : NormedSpace ℝ (Phase d →L[ℝ] Phase d →L[ℝ] Pos d) :=
  inferInstance
noncomputable local instance instAH₃ : NormedAddCommGroup (Phase d →L[ℝ] Phase d →L[ℝ] ℝ) :=
  inferInstance
noncomputable local instance instAH₄ : NormedSpace ℝ (Phase d →L[ℝ] Phase d →L[ℝ] ℝ) :=
  inferInstance
noncomputable local instance instAH₅ : NormedAddCommGroup (Phase d →L[ℝ] Pos d) := inferInstance
noncomputable local instance instAH₆ : NormedSpace ℝ (Phase d →L[ℝ] Pos d) := inferInstance
noncomputable local instance instAH₇ : NormedAddCommGroup (Phase d →L[ℝ] ℝ) := inferInstance
noncomputable local instance instAH₈ : NormedSpace ℝ (Phase d →L[ℝ] ℝ) := inferInstance

/-- The first bilinear pairing used for `D (K̃ ⋆ g)`. -/
noncomputable def L1d (d : ℕ) : Pos d →L[ℝ] (Phase d →L[ℝ] ℝ) →L[ℝ] (Phase d →L[ℝ] Pos d) :=
  ContinuousLinearMap.precompR (Phase d) (smulBil d)

/-- The second bilinear pairing used for `D² (K̃ ⋆ g)`. -/
noncomputable def L2d (d : ℕ) :
    Pos d →L[ℝ] (Phase d →L[ℝ] Phase d →L[ℝ] ℝ) →L[ℝ] (Phase d →L[ℝ] Phase d →L[ℝ] Pos d) :=
  ContinuousLinearMap.precompR (Phase d) (L1d d)

theorem norm_L2d_le : ‖L2d d‖ ≤ 1 :=
  (ContinuousLinearMap.norm_precompR_le (Phase d) (L1d d)).trans
    ((ContinuousLinearMap.norm_precompR_le (Phase d) (smulBil d)).trans norm_smulBil_le)

/-- Translating the argument of a compactly supported continuous density. -/
theorem conv_shift {s : ℝ} {φ : Phase d → (Phase d →L[ℝ] Phase d →L[ℝ] ℝ)}
    (hK : LocallyIntegrable (kTil (d := d) s)) (hc : HasCompactSupport φ) (hφ : Continuous φ)
    (p q : Phase d) :
    (kTil s ⋆[L2d d, volume] φ) p - (kTil s ⋆[L2d d, volume] φ) q =
      (kTil s ⋆[L2d d, volume] fun y => φ y - φ (y - (p - q))) p := by
  have hex : ConvolutionExists (kTil s) φ (L2d d) volume := hc.convolutionExists_right _ hK hφ
  simp only [convolution_def]
  rw [← integral_sub (hex p).integrable (hex q).integrable]
  refine integral_congr_ae (Eventually.of_forall fun t => ?_)
  have e : p - t - (p - q) = q - t := by abel
  simp only [e, map_sub]

/-- Lipschitz bound of `K̃ ⋆ φ` for a Lipschitz density supported in a ball, nearby points. -/
theorem shift_bound (hd : 1 ≤ d) {s : ℝ} (hs : 0 ≤ s) (hsd : s + 1 < d)
    {φ : Phase d → (Phase d →L[ℝ] Phase d →L[ℝ] ℝ)} {R B₃ : ℝ}
    (hK : LocallyIntegrable (kTil (d := d) s)) (hc : HasCompactSupport φ) (hφ : Continuous φ)
    (hR : ∀ y, φ y ≠ 0 → ‖y‖ ≤ R) (hB₃ : 0 ≤ B₃)
    (hB3 : ∀ y y', ‖φ y - φ y'‖ ≤ B₃ * ‖y - y'‖) (p q : Phase d) (hpq : ‖p - q‖ ≤ 1) :
    ‖(kTil s ⋆[L2d d, volume] φ) p - (kTil s ⋆[L2d d, volume] φ) q‖ ≤
      B₃ * fieldConst d s (R + 1) * ‖p - q‖ := by
  rw [conv_shift hK hc hφ p q]
  refine (norm_kTilConv_le hd hs hsd (L2d d) (A := B₃ * ‖p - q‖) (R := R + 1) ?_ ?_ p).trans ?_
  · intro y
    refine (hB3 y (y - (p - q))).trans ?_
    rw [show y - (y - (p - q)) = p - q by abel]
  · intro y hy
    by_contra hlt
    have hlt' := not_le.1 hlt
    apply hy
    have h1 : φ y = 0 := by
      by_contra hne; exact absurd (hR y hne) (by linarith)
    have h2 : φ (y - (p - q)) = 0 := by
      by_contra hne
      have h3 := hR _ hne
      have hn : ‖y‖ ≤ ‖y - (p - q)‖ + ‖p - q‖ := by
        calc ‖y‖ = ‖(y - (p - q)) + (p - q)‖ := by rw [sub_add_cancel]
          _ ≤ _ := norm_add_le _ _
      linarith
    rw [h1, h2, sub_zero]
  · have hc1 := fieldConst_nonneg hsd (R + 1)
    calc ‖L2d d‖ * (B₃ * ‖p - q‖ * fieldConst d s (R + 1))
        ≤ 1 * (B₃ * ‖p - q‖ * fieldConst d s (R + 1)) :=
          mul_le_mul_of_nonneg_right norm_L2d_le (by positivity)
      _ = B₃ * fieldConst d s (R + 1) * ‖p - q‖ := by ring

theorem le8e_conv_core (hd : 1 ≤ d) {s : ℝ} (hs : 0 ≤ s) (hsd : s + 1 < d) {g : Phase d → ℝ}
    {R B₂ B₃ : ℝ} (hg : ContDiff ℝ 2 g) (hR : ∀ y, g y ≠ 0 → ‖y‖ ≤ R)
    (hB2 : ∀ y, ‖fderiv ℝ (fderiv ℝ g) y‖ ≤ B₂)
    (hB3 : ∀ y y', ‖fderiv ℝ (fderiv ℝ g) y - fderiv ℝ (fderiv ℝ g) y'‖ ≤ B₃ * ‖y - y'‖) :
    ContDiff ℝ 2 (kTil s ⋆[smulBil d, volume] g) ∧
    (∀ p, ‖fderiv ℝ (fderiv ℝ (kTil s ⋆[smulBil d, volume] g)) p‖ ≤ B₂ * fieldConst d s R) ∧
    ∀ p q, ‖fderiv ℝ (fderiv ℝ (kTil s ⋆[smulBil d, volume] g)) p -
        fderiv ℝ (fderiv ℝ (kTil s ⋆[smulBil d, volume] g)) q‖ ≤
      (B₃ * fieldConst d s (R + 1) + 2 * B₂ * fieldConst d s R) * ‖p - q‖ := by
  have hK := locallyIntegrable_kTil hd s hsd
  have hts : tsupport g ⊆ closedBall 0 R :=
    closure_minimal (fun y hy => mem_closedBall_zero_iff.2 (hR y hy)) isClosed_closedBall
  have hcg : HasCompactSupport g :=
    IsCompact.of_isClosed_subset (isCompact_closedBall _ _) (isClosed_tsupport _) hts
  have hg1 : ContDiff ℝ 1 g := hg.of_le (by norm_num)
  have hdg : ContDiff ℝ 1 (fderiv ℝ g) := hg.fderiv_right (by norm_num)
  have hcg1 : HasCompactSupport (fderiv ℝ g) := hcg.fderiv (𝕜 := ℝ)
  have hcg2 : HasCompactSupport (fderiv ℝ (fderiv ℝ g)) := hcg1.fderiv (𝕜 := ℝ)
  have hφc : Continuous (fderiv ℝ (fderiv ℝ g)) := hdg.continuous_fderiv one_ne_zero
  have hR2 : ∀ y, fderiv ℝ (fderiv ℝ g) y ≠ 0 → ‖y‖ ≤ R := fun y hy =>
    mem_closedBall_zero_iff.1 (hts (tsupport_fderiv_subset ℝ (support_fderiv_subset ℝ hy)))
  have hc0 := fieldConst_nonneg hsd R
  have hB₂ : 0 ≤ B₂ := (ContinuousLinearMap.opNorm_nonneg _).trans (hB2 0)
  have hF1 : ∀ p, HasFDerivAt (kTil s ⋆[smulBil d, volume] g)
      ((kTil s ⋆[L1d d, volume] fderiv ℝ g) p) p := fun p =>
    hcg.hasFDerivAt_convolution_right (smulBil d) hK hg1 p
  have hF2 : ∀ p, HasFDerivAt (kTil s ⋆[L1d d, volume] fderiv ℝ g)
      ((kTil s ⋆[L2d d, volume] fderiv ℝ (fderiv ℝ g)) p) p := fun p =>
    hcg1.hasFDerivAt_convolution_right (L1d d) hK hdg p
  have hfd1 : fderiv ℝ (kTil s ⋆[smulBil d, volume] g) = kTil s ⋆[L1d d, volume] fderiv ℝ g :=
    funext fun p => (hF1 p).fderiv
  have hfd2 : fderiv ℝ (fderiv ℝ (kTil s ⋆[smulBil d, volume] g)) =
      kTil s ⋆[L2d d, volume] fderiv ℝ (fderiv ℝ g) := by
    rw [hfd1]; funext p; exact (hF2 p).fderiv
  have hsup : ∀ p, ‖(kTil s ⋆[L2d d, volume] fderiv ℝ (fderiv ℝ g)) p‖ ≤
      B₂ * fieldConst d s R := by
    intro p
    refine (norm_kTilConv_le hd hs hsd (L2d d) hB2 hR2 p).trans ?_
    calc ‖L2d d‖ * (B₂ * fieldConst d s R) ≤ 1 * (B₂ * fieldConst d s R) :=
          mul_le_mul_of_nonneg_right norm_L2d_le (by positivity)
      _ = _ := one_mul _
  have hcd : ContDiff ℝ 2 (kTil s ⋆[smulBil d, volume] g) := by
    have := hcg.contDiff_convolution_right (n := 2) (smulBil d) hK (by exact_mod_cast hg)
    exact_mod_cast this
  refine ⟨hcd, fun p => ?_, fun p q => ?_⟩
  · rw [hfd2]; exact hsup p
  · rw [hfd2]
    by_cases hpq : p = q
    · subst hpq
      simp only [sub_self]
      rw [ContinuousLinearMap.opNorm_zero]
      simp
    have hdpos : 0 < ‖p - q‖ := norm_pos_iff.2 (sub_ne_zero.2 hpq)
    have hB₃ : 0 ≤ B₃ :=
      nonneg_of_mul_pos' ((ContinuousLinearMap.opNorm_nonneg _).trans (hB3 p q)) hdpos
    have hc1 := fieldConst_nonneg hsd (R + 1)
    by_cases hd1 : ‖p - q‖ ≤ 1
    · refine (shift_bound hd hs hsd hK hcg2 hφc hR2 hB₃ hB3 p q hd1).trans ?_
      gcongr
      have : 0 ≤ 2 * B₂ * fieldConst d s R := by positivity
      linarith
    · have hd1' := not_le.1 hd1
      calc ‖(kTil s ⋆[L2d d, volume] fderiv ℝ (fderiv ℝ g)) p -
            (kTil s ⋆[L2d d, volume] fderiv ℝ (fderiv ℝ g)) q‖
          ≤ B₂ * fieldConst d s R + B₂ * fieldConst d s R :=
            (norm_sub_le _ _).trans (add_le_add (hsup p) (hsup q))
        _ = 2 * B₂ * fieldConst d s R * 1 := by ring
        _ ≤ 2 * B₂ * fieldConst d s R * ‖p - q‖ := by gcongr
        _ ≤ (B₃ * fieldConst d s (R + 1) + 2 * B₂ * fieldConst d s R) * ‖p - q‖ := by
            gcongr
            have : 0 ≤ B₃ * fieldConst d s (R + 1) := by positivity
            linarith

end Conv

end KineticRiesz.Impl.LaneAH.LemEstOrder2

open Set MeasureTheory
open scoped Convolution
open KineticRiesz KineticRiesz.Impl.LaneF KineticRiesz.Impl.LaneA.LemEstFieldC2

@[expose]
def le8e_conv : Prop :=
  ∀ (d : ℕ) (s : ℝ), 1 ≤ d → 0 ≤ s → s + 1 < d →
  ∀ (g : Phase d → ℝ) (R B₂ B₃ : ℝ), ContDiff ℝ 2 g → (∀ y, g y ≠ 0 → ‖y‖ ≤ R) →
    (∀ y, ‖fderiv ℝ (fderiv ℝ g) y‖ ≤ B₂) →
    (∀ y y', ‖fderiv ℝ (fderiv ℝ g) y - fderiv ℝ (fderiv ℝ g) y'‖ ≤ B₃ * ‖y - y'‖) →
    ContDiff ℝ 2 (kTil s ⋆[smulBil d, volume] g) ∧
    (∀ p, ‖fderiv ℝ (fderiv ℝ (kTil s ⋆[smulBil d, volume] g)) p‖ ≤ B₂ * fieldConst d s R) ∧
    ∀ p q, ‖fderiv ℝ (fderiv ℝ (kTil s ⋆[smulBil d, volume] g)) p -
        fderiv ℝ (fderiv ℝ (kTil s ⋆[smulBil d, volume] g)) q‖ ≤
      (B₃ * fieldConst d s (R + 1) + 2 * B₂ * fieldConst d s R) * ‖p - q‖

@[expose]
def le8e_comp : Prop :=
  ∀ {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] (f : X → ℝ) (A : X → X)
    (H₁ H₂ H₃ ℓ M M₃ : ℝ), ContDiff ℝ 2 f → ContDiff ℝ 2 A →
    (∀ x, ‖fderiv ℝ f x‖ ≤ H₁) → (∀ x, ‖fderiv ℝ (fderiv ℝ f) x‖ ≤ H₂) →
    (∀ x x', ‖fderiv ℝ (fderiv ℝ f) x - fderiv ℝ (fderiv ℝ f) x'‖ ≤ H₃ * ‖x - x'‖) →
    (∀ x, ‖fderiv ℝ A x‖ ≤ ℓ) → (∀ x, ‖fderiv ℝ (fderiv ℝ A) x‖ ≤ M) →
    (∀ x x', ‖fderiv ℝ (fderiv ℝ A) x - fderiv ℝ (fderiv ℝ A) x'‖ ≤ M₃ * ‖x - x'‖) →
    ∀ x x', ‖fderiv ℝ (fderiv ℝ (f ∘ A)) x - fderiv ℝ (fderiv ℝ (f ∘ A)) x'‖ ≤
      (H₃ * ℓ ^ 3 + 3 * H₂ * ℓ * M + H₁ * M₃) * ‖x - x'‖

/-- **LE-8e (conv).** Order 2 and order (2,1) of the phase-space field convolution. -/
theorem le8e_conv_holds : le8e_conv := by
  intro d s hd hs hsd g R B₂ B₃ hg hR hB2 hB3
  exact KineticRiesz.Impl.LaneAH.LemEstOrder2.le8e_conv_core hd hs hsd hg hR hB2 hB3

/-- **LE-8e (comp).** The `(2,1)` bound for `f ∘ A`. -/
theorem le8e_comp_holds : le8e_comp := by
  intro X _ _ f A H₁ H₂ H₃ ℓ M M₃ hf hA hf1 hf2 hf3 hA1 hA2 hA3 x x'
  exact KineticRiesz.Impl.LaneAH.LemEstOrder2.le8e_comp_core f A H₁ H₂ H₃ ℓ M M₃ hf hA hf1 hf2 hf3
    hA1 hA2 hA3 x x'
