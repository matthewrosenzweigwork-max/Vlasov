module

public import KineticRiesz.Impl.LaneA.LocalFlowJC
public import KineticRiesz.Impl.Holtsmark.FlowDiffM
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-!
# A, L1 (lem:local): bounded smooth fields, the bridge to `IsC1FieldM`, and the lifted field

* `HasDerivBounds Cs G`: `‖D^j (G t) y‖ ≤ Cs j` for every `j ≥ 1`.
* `isC1FieldM_of_isJC`: an `IsJC` field with bounded first derivative is a Holtsmark `IsC1FieldM`
  (provenance: `KineticRiesz.Impl.Holtsmark.FlowDiffM`, ported by D from Holtsmark 64101df0).
* `liftF H R`: the variational field `(y, ξ) ↦ (H t y, D(H t)(y) ∘ cut R ξ)` on `B × (B →L B)`. Here
  `cut R ξ = φ_R(ξ) • ξ`, with `φ_R` a smooth bump that is `1` on `‖ξ‖ ≤ R`. The lifted field is `IsJC`,
  and its derivative bounds `liftBounds` depend only on `Cs` and `R`.
-/

set_option autoImplicit false

public section

namespace KineticRiesz.LaneA.LocalFlow

open Set
open scoped ContDiff

section Bounds

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup X]
  [NormedSpace ℝ X]

/-- Bounds on the state derivatives of positive order. -/
@[expose] def HasDerivBounds (Cs : ℕ → ℝ) (G : ℝ → E → X) : Prop :=
  ∀ j : ℕ, 1 ≤ j → ∀ t y, ‖iteratedFDeriv ℝ j (G t) y‖ ≤ Cs j

theorem norm_fderiv_eq_norm_iteratedFDeriv_one' (f : E → X) (x : E) :
    ‖fderiv ℝ f x‖ = ‖iteratedFDeriv ℝ 1 f x‖ := by
  have := norm_iteratedFDeriv_fderiv (𝕜 := ℝ) (f := f) (x := x) (n := 0)
  rw [norm_iteratedFDeriv_zero] at this
  exact this

theorem HasDerivBounds.fderiv_le {Cs : ℕ → ℝ} {G : ℝ → E → X} (h : HasDerivBounds Cs G)
    (t : ℝ) (y : E) : ‖fderiv ℝ (G t) y‖ ≤ Cs 1 := by
  rw [norm_fderiv_eq_norm_iteratedFDeriv_one']; exact h 1 le_rfl t y

theorem HasDerivBounds.nonneg {Cs : ℕ → ℝ} {G : ℝ → E → X} (h : HasDerivBounds Cs G) {j : ℕ}
    (hj : 1 ≤ j) : 0 ≤ Cs j :=
  (norm_nonneg _).trans (h j hj 0 0)

theorem HasDerivBounds.lipschitz {Cs : ℕ → ℝ} {G : ℝ → E → X} (h : HasDerivBounds Cs G)
    (hd : ∀ t, Differentiable ℝ (G t)) (t : ℝ) (y y' : E) :
    ‖G t y - G t y'‖ ≤ Cs 1 * ‖y - y'‖ :=
  Convex.norm_image_sub_le_of_norm_fderiv_le (fun x _ => hd t x) (fun x _ => h.fderiv_le t x)
    convex_univ (mem_univ _) (mem_univ _)

end Bounds

section Bridge

variable {B : Type} [NormedAddCommGroup B] [NormedSpace ℝ B] [MeasurableSpace B] [BorelSpace B]
  [FiniteDimensional ℝ B]

theorem isC1FieldM_of_isJC {Cs : ℕ → ℝ} {H : ℝ → B → B} (hH : IsJC H) (hb : HasDerivBounds Cs H) :
    Impl.Holtsmark.IsC1FieldM H (fun s y => fderiv ℝ (H s) y) (Cs 1) where
  cont := hH.continuous
  hasDeriv s y := ((hH.1 s).differentiable (by simp) y).hasFDerivAt
  dmeas := (isJC_fderiv hH).continuous.measurable
  dcont_y s := (hH.1 s).continuous_fderiv (by simp)
  bound s y := hb.fderiv_le s y

end Bridge

section Lift

variable {B : Type} [NormedAddCommGroup B] [NormedSpace ℝ B] [FiniteDimensional ℝ B]

/-- The smooth bump on `B →L B`, equal to `1` on `closedBall 0 R` (`R > 0`). -/
@[expose] noncomputable def liftBump (R : ℝ) (hR : 0 < R) : ContDiffBump (0 : B →L[ℝ] B) :=
  ⟨R, R + 1, hR, by linarith⟩

/-- `cut R ξ = φ_R(ξ) • ξ`; it is the identity on `closedBall 0 R` (for `R > 0`; `ξ` otherwise). -/
@[expose] noncomputable def cut (R : ℝ) (ξ : B →L[ℝ] B) : B →L[ℝ] B :=
  if hR : 0 < R then (liftBump (B := B) R hR) ξ • ξ else ξ

theorem cut_eq_self {R : ℝ} (hR : 0 < R) {ξ : B →L[ℝ] B} (hξ : ‖ξ‖ ≤ R) : cut R ξ = ξ := by
  rw [cut, dif_pos hR, (liftBump (B := B) R hR).one_of_mem_closedBall
    (mem_closedBall_zero_iff.2 (show ‖ξ‖ ≤ (liftBump (B := B) R hR).rIn from hξ)), one_smul]

theorem contDiff_cut {R : ℝ} (hR : 0 < R) : ContDiff ℝ ∞ (cut (B := B) R) := by
  have : cut (B := B) R = fun ξ => (liftBump (B := B) R hR) ξ • ξ := by
    funext ξ; rw [cut, dif_pos hR]
  rw [this]; exact (liftBump (B := B) R hR).contDiff.smul contDiff_id

theorem hasCompactSupport_cut {R : ℝ} (hR : 0 < R) : HasCompactSupport (cut (B := B) R) := by
  have : cut (B := B) R = fun ξ => (liftBump (B := B) R hR) ξ • ξ := by
    funext ξ; rw [cut, dif_pos hR]
  rw [this]; exact (liftBump (B := B) R hR).hasCompactSupport.smul_right

theorem exists_cut_bounds {R : ℝ} (hR : 0 < R) :
    ∃ Cc : ℕ → ℝ, ∀ j ξ, ‖iteratedFDeriv ℝ j (cut (B := B) R) ξ‖ ≤ Cc j := by
  have h : ∀ j : ℕ, ∃ C, ∀ ξ, ‖iteratedFDeriv ℝ j (cut (B := B) R) ξ‖ ≤ C := fun j =>
    ((hasCompactSupport_cut hR).iteratedFDeriv j).exists_bound_of_continuous
      ((contDiff_cut hR).continuous_iteratedFDeriv (by exact_mod_cast le_top))
  choose Cc hCc using h
  exact ⟨Cc, hCc⟩

/-- The lifted (variational) field on `B × (B →L B)`. -/
@[expose] noncomputable def liftF (H : ℝ → B → B) (R : ℝ) (t : ℝ) (p : B × (B →L[ℝ] B)) :
    B × (B →L[ℝ] B) :=
  (H t p.1, (fderiv ℝ (H t) p.1).comp (cut R p.2))

theorem liftF_eq (H : ℝ → B → B) (R : ℝ) :
    liftF H R = fun t p =>
      ContinuousLinearMap.inl ℝ B (B →L[ℝ] B) (H t (ContinuousLinearMap.fst ℝ B (B →L[ℝ] B) p)) +
        ContinuousLinearMap.inr ℝ B (B →L[ℝ] B)
          (ContinuousLinearMap.compL ℝ B B B
            (fderiv ℝ (H t) (ContinuousLinearMap.fst ℝ B (B →L[ℝ] B) p))
            (cut R (ContinuousLinearMap.snd ℝ B (B →L[ℝ] B) p))) := by
  funext t p
  simp [liftF, ContinuousLinearMap.compL_apply]

theorem isJC_liftF {H : ℝ → B → B} (hH : IsJC H) {R : ℝ} (hR : 0 < R) : IsJC (liftF H R) := by
  rw [liftF_eq]
  exact isJC_add (isJC_clm_comp _ (isJC_comp_clm _ hH))
    (isJC_clm_comp _ (isJC_bilinear _ (isJC_comp_clm _ (isJC_fderiv hH))
      (isJC_comp_clm _ (isJC_const (contDiff_cut hR)))))

/-- Derivative bounds of the lifted field in terms of `Cs` and the bump bounds `Cc`. -/
@[expose] noncomputable def liftBounds (Cs Cc : ℕ → ℝ) (j : ℕ) : ℝ :=
  Cs j + ∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) * Cs (i + 1) * Cc (j - i)

theorem hasDerivBounds_liftF {H : ℝ → B → B} (hH : IsJC H) {Cs : ℕ → ℝ}
    (hb : HasDerivBounds Cs H) {R : ℝ} (hR : 0 < R) {Cc : ℕ → ℝ}
    (hCc : ∀ j ξ, ‖iteratedFDeriv ℝ j (cut (B := B) R) ξ‖ ≤ Cc j) :
    HasDerivBounds (liftBounds Cs Cc) (liftF H R) := by
  intro j hj t p
  set fs := ContinuousLinearMap.fst ℝ B (B →L[ℝ] B)
  set sn := ContinuousLinearMap.snd ℝ B (B →L[ℝ] B)
  set il := ContinuousLinearMap.inl ℝ B (B →L[ℝ] B)
  set ir := ContinuousLinearMap.inr ℝ B (B →L[ℝ] B)
  set Bl := ContinuousLinearMap.compL ℝ B B B
  have hk : ∀ k : ℕ, ((k : ℕ) : WithTop ℕ∞) ≤ ∞ := fun k => by exact_mod_cast le_top
  have hj' : ((j : ℕ) : WithTop ℕ∞) ≤ ∞ := hk j
  have hA : ContDiff ℝ ∞ (fun p : B × (B →L[ℝ] B) => H t (fs p)) := (hH.1 t).comp fs.contDiff
  have hDA : ContDiff ℝ ∞ (fun p : B × (B →L[ℝ] B) => fderiv ℝ (H t) (fs p)) :=
    ((isJC_fderiv hH).1 t).comp fs.contDiff
  have hC : ContDiff ℝ ∞ (fun p : B × (B →L[ℝ] B) => cut R (sn p)) := (contDiff_cut hR).comp sn.contDiff
  have hBm : ContDiff ℝ ∞ (fun p : B × (B →L[ℝ] B) => Bl (fderiv ℝ (H t) (fs p)) (cut R (sn p))) :=
    Bl.isBoundedBilinearMap.contDiff.comp (hDA.prodMk hC)
  have e : liftF H R t = (fun p => il (H t (fs p))) + fun p => ir (Bl (fderiv ℝ (H t) (fs p))
      (cut R (sn p))) := by
    rw [liftF_eq]; rfl
  rw [e, iteratedFDeriv_add_apply (f := fun p => il (H t (fs p)))
    (g := fun p => ir (Bl (fderiv ℝ (H t) (fs p)) (cut R (sn p))))
    ((il.contDiff.comp hA).contDiffAt.of_le hj') ((ir.contDiff.comp hBm).contDiffAt.of_le hj')]
  have hil : ‖il‖ ≤ 1 := ContinuousLinearMap.norm_inl_le_one ℝ _ _
  have hir : ‖ir‖ ≤ 1 := ContinuousLinearMap.norm_inr_le_one ℝ _ _
  have hBl : ‖Bl‖ ≤ 1 := ContinuousLinearMap.norm_compL_le ℝ B B B
  rw [liftBounds]
  have hsum := norm_add_le (iteratedFDeriv ℝ j (fun p => il (H t (fs p))) p)
    (iteratedFDeriv ℝ j (fun p => ir (Bl (fderiv ℝ (H t) (fs p)) (cut R (sn p)))) p)
  refine hsum.trans (add_le_add ?_ ?_)
  · -- first component
    refine (il.norm_iteratedFDeriv_comp_left (f := fun p => H t (fs p)) hA.contDiffAt hj').trans ?_
    rw [show (fun p => H t (fs p)) = H t ∘ fs from rfl, fs.iteratedFDeriv_comp_right (hH.1 t) p hj']
    refine le_trans (mul_le_of_le_one_left
      (norm_nonneg ((iteratedFDeriv ℝ j (H t) (fs p)).compContinuousLinearMap fun _ => fs)) hil) ?_
    refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
    have hprod : ∏ _i : Fin j, ‖fs‖ ≤ 1 :=
      by rw [Finset.prod_const]; exact pow_le_one₀ (norm_nonneg fs) (ContinuousLinearMap.norm_fst_le ℝ _ _)
    calc ‖iteratedFDeriv ℝ j (H t) (fs p)‖ * ∏ _i : Fin j, ‖fs‖
        ≤ ‖iteratedFDeriv ℝ j (H t) (fs p)‖ * 1 :=
          mul_le_mul_of_nonneg_left hprod (norm_nonneg _)
      _ ≤ Cs j := by rw [mul_one]; exact hb j hj t _
  · -- second component: Leibniz
    refine (ir.norm_iteratedFDeriv_comp_left (f := fun p => Bl (fderiv ℝ (H t) (fs p))
      (cut R (sn p))) hBm.contDiffAt hj').trans ?_
    refine le_trans (mul_le_of_le_one_left (norm_nonneg (iteratedFDeriv ℝ j
      (fun p => Bl (fderiv ℝ (H t) (fs p)) (cut R (sn p))) p)) hir) ?_
    refine (Bl.norm_iteratedFDeriv_le_of_bilinear hDA hC p hj').trans ?_
    refine le_trans (mul_le_of_le_one_left (Finset.sum_nonneg fun i _ => by positivity)
      hBl) ?_
    refine Finset.sum_le_sum fun i hi => ?_
    have h1 : ‖iteratedFDeriv ℝ i (fun p : B × (B →L[ℝ] B) => fderiv ℝ (H t) (fs p)) p‖ ≤ Cs (i + 1) := by
      rw [show (fun p => fderiv ℝ (H t) (fs p)) = fderiv ℝ (H t) ∘ fs from rfl,
        fs.iteratedFDeriv_comp_right ((isJC_fderiv hH).1 t) p (hk _)]
      refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
      have hprod : ∏ _i : Fin i, ‖fs‖ ≤ 1 :=
        by rw [Finset.prod_const]; exact pow_le_one₀ (norm_nonneg fs) (ContinuousLinearMap.norm_fst_le ℝ _ _)
      calc ‖iteratedFDeriv ℝ i (fderiv ℝ (H t)) (fs p)‖ * ∏ _i : Fin i, ‖fs‖
          ≤ ‖iteratedFDeriv ℝ i (fderiv ℝ (H t)) (fs p)‖ * 1 :=
            mul_le_mul_of_nonneg_left hprod (norm_nonneg _)
        _ ≤ Cs (i + 1) := by
          rw [mul_one, norm_iteratedFDeriv_fderiv]; exact hb (i + 1) (by omega) t _
    have h2 : ‖iteratedFDeriv ℝ (j - i) (fun p : B × (B →L[ℝ] B) => cut R (sn p)) p‖ ≤ Cc (j - i) := by
      rw [show (fun p => cut R (sn p)) = cut R ∘ sn from rfl,
        sn.iteratedFDeriv_comp_right (contDiff_cut hR) p (hk _)]
      refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
      have hprod : ∏ _i : Fin (j - i), ‖sn‖ ≤ 1 :=
        by rw [Finset.prod_const]; exact pow_le_one₀ (norm_nonneg sn) (ContinuousLinearMap.norm_snd_le ℝ _ _)
      calc ‖iteratedFDeriv ℝ (j - i) (cut R) (sn p)‖ * ∏ _i : Fin (j - i), ‖sn‖
          ≤ ‖iteratedFDeriv ℝ (j - i) (cut R) (sn p)‖ * 1 :=
            mul_le_mul_of_nonneg_left hprod (norm_nonneg _)
        _ ≤ Cc (j - i) := by rw [mul_one]; exact hCc _ _
    have hCs0 : 0 ≤ Cs (i + 1) := hb.nonneg (by omega)
    calc (j.choose i : ℝ) * ‖iteratedFDeriv ℝ i (fun p : B × (B →L[ℝ] B) => fderiv ℝ (H t) (fs p)) p‖ *
          ‖iteratedFDeriv ℝ (j - i) (fun p : B × (B →L[ℝ] B) => cut R (sn p)) p‖
        ≤ (j.choose i : ℝ) * Cs (i + 1) * Cc (j - i) := by
          gcongr

end Lift

end KineticRiesz.LaneA.LocalFlow
