module

public import KineticRiesz.Impl.LaneA.LocalFlowSmooth

/-!
# B2 / O1 (core): finite-order `C^k` dependence of flows on the initial point, uniform constants

`flow_contDiff_fin k`: for a field `H` whose state derivatives up to order `k + 1` exist, are jointly
continuous in `(t, y)` (`IsJCn (k+1) H`) and are bounded for orders `1 … k+1` (`HasDBn (k+1) Cs H`), every
solution family of `y' = H(t, y)` on `[0, T]` from time `0` has the following properties:
- `z ↦ u z t` is `C^{k+1}`;
- `(t, z) ↦ D^j (u · t) z` is continuous on `[0,T] × B` for `j ≤ k`;
- `‖D^j (u · t)‖ ≤ C j` for `1 ≤ j ≤ k + 1`, where `C` depends only on `(B, T, Cs)`.

The induction uses order `k + 2` of the field to reach a flow of class `C^{k+2}`, and never more:
the lifted field `liftF H R` loses exactly one order.

Provenance (route (a), approved by the coordinator 2026-12-14, PRD for B2/O1):
a finite-order adaptation of lane A's staged `KineticRiesz.LaneA.LocalFlow` files.
- `IsJCn`/`HasDBn` and their closure lemmas adapt `IsJC`/`HasDerivBounds` (LocalFlowJC 095a27e8…,
  LocalFlowLift 1de18947…).
- `flow_contDiff_fin` adapts `flow_contDiff_nat` (LocalFlowSmooth 787cf27d…).
- The definitions `liftF`, `cut`, `liftBounds`, `readOff` and the lemmas `exists_cut_bounds`,
  `iteratedFDeriv_snd_iota`, `norm_readOff_apply_le` are imported unchanged.
- Holtsmark port: `IsC1FieldM.flow_c1`, `IsC1FieldM.exists_flow` and `volterra_unique`.
-/

set_option autoImplicit false

@[expose] public section

namespace KineticRiesz.Impl.LaneE.FlowFin

open Set MeasureTheory KineticRiesz.LaneA.LocalFlow
open scoped ContDiff NNReal

section JC

variable {E E' X Y : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup E']
  [NormedSpace ℝ E'] [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y]
  [NormedSpace ℝ Y]

/-- Every `G t` is `C^n` and every state derivative of order `≤ n` is jointly continuous. -/
def IsJCn (n : ℕ) (G : ℝ → E → X) : Prop :=
  (∀ t, ContDiff ℝ n (G t)) ∧
    ∀ j ≤ n, Continuous (fun p : ℝ × E => iteratedFDeriv ℝ j (G p.1) p.2)

/-- Bounds on the state derivatives of orders `1 … n`. -/
def HasDBn (n : ℕ) (Cs : ℕ → ℝ) (G : ℝ → E → X) : Prop :=
  ∀ j, 1 ≤ j → j ≤ n → ∀ t y, ‖iteratedFDeriv ℝ j (G t) y‖ ≤ Cs j

theorem IsJCn.continuous {n : ℕ} {G : ℝ → E → X} (hG : IsJCn n G) :
    Continuous (fun p : ℝ × E => G p.1 p.2) := by
  have h := hG.2 0 (Nat.zero_le _)
  have e : (fun p : ℝ × E => G p.1 p.2) =
      fun p => (continuousMultilinearCurryFin0 ℝ E X) (iteratedFDeriv ℝ 0 (G p.1) p.2) := by
    funext p; simp
  rw [e]; exact (continuousMultilinearCurryFin0 ℝ E X).continuous.comp h

theorem IsJCn.mono {n m : ℕ} {G : ℝ → E → X} (hG : IsJCn n G) (h : m ≤ n) : IsJCn m G :=
  ⟨fun t => (hG.1 t).of_le (by exact_mod_cast h), fun j hj => hG.2 j (hj.trans h)⟩

theorem isJCn_clm_comp (L : X →L[ℝ] Y) {n : ℕ} {G : ℝ → E → X} (hG : IsJCn n G) :
    IsJCn n (fun t y => L (G t y)) := by
  refine ⟨fun t => L.contDiff.comp (hG.1 t), fun j hj => ?_⟩
  have e : (fun p : ℝ × E => iteratedFDeriv ℝ j (fun y => L (G p.1 y)) p.2) =
      fun p => ContinuousLinearMap.compContinuousMultilinearMapL ℝ (fun _ : Fin j => E) X Y L
        (iteratedFDeriv ℝ j (G p.1) p.2) := by
    funext p
    rw [ContinuousLinearMap.compContinuousMultilinearMapL_apply]
    exact L.iteratedFDeriv_comp_left (hG.1 p.1).contDiffAt (by exact_mod_cast hj)
  rw [e]; exact (ContinuousLinearMap.continuous _).comp (hG.2 j hj)

theorem isJCn_add {n : ℕ} {G G' : ℝ → E → X} (hG : IsJCn n G) (hG' : IsJCn n G') :
    IsJCn n (fun t y => G t y + G' t y) := by
  refine ⟨fun t => (hG.1 t).add (hG'.1 t), fun j hj => ?_⟩
  have e : (fun p : ℝ × E => iteratedFDeriv ℝ j (fun y => G p.1 y + G' p.1 y) p.2) =
      fun p => iteratedFDeriv ℝ j (G p.1) p.2 + iteratedFDeriv ℝ j (G' p.1) p.2 := by
    funext p
    exact iteratedFDeriv_add_apply ((hG.1 p.1).contDiffAt.of_le (by exact_mod_cast hj))
      ((hG'.1 p.1).contDiffAt.of_le (by exact_mod_cast hj))
  rw [e]; exact (hG.2 j hj).add (hG'.2 j hj)

theorem isJCn_comp_clm (π : E' →L[ℝ] E) {n : ℕ} {G : ℝ → E → X} (hG : IsJCn n G) :
    IsJCn n (fun t p => G t (π p)) := by
  refine ⟨fun t => (hG.1 t).comp π.contDiff, fun j hj => ?_⟩
  have e : (fun p : ℝ × E' => iteratedFDeriv ℝ j (fun y => G p.1 (π y)) p.2) =
      fun p => ContinuousMultilinearMap.compContinuousLinearMapL (fun _ : Fin j => π)
        (iteratedFDeriv ℝ j (G p.1) (π p.2)) := by
    funext p
    rw [ContinuousMultilinearMap.compContinuousLinearMapL_apply]
    exact π.iteratedFDeriv_comp_right (hG.1 p.1) p.2 (by exact_mod_cast hj)
  rw [e]
  exact (ContinuousLinearMap.continuous _).comp
    ((hG.2 j hj).comp (continuous_fst.prodMk (π.continuous.comp continuous_snd)))

theorem isJCn_const {n : ℕ} {c : E → X} (hc : ContDiff ℝ n c) : IsJCn n (fun _ : ℝ => c) :=
  ⟨fun _ => hc, fun j hj =>
    (hc.continuous_iteratedFDeriv (by exact_mod_cast hj)).comp continuous_snd⟩

theorem isJCn_fderiv {n : ℕ} {G : ℝ → E → X} (hG : IsJCn (n + 1) G) :
    IsJCn n (fun t => fderiv ℝ (G t)) := by
  refine ⟨fun t => (hG.1 t).fderiv_right (by push_cast; exact le_rfl), fun j hj => ?_⟩
  have e : (fun p : ℝ × E => iteratedFDeriv ℝ j (fderiv ℝ (G p.1)) p.2) =
      fun p => continuousMultilinearCurryRightEquiv' ℝ j E X
        (iteratedFDeriv ℝ (j + 1) (G p.1) p.2) := by
    funext p
    rw [iteratedFDeriv_succ_eq_comp_right, Function.comp_apply, LinearIsometryEquiv.apply_symm_apply]
  rw [e]; exact (LinearIsometryEquiv.continuous _).comp (hG.2 (j + 1) (by omega))

/-- Bilinear combinations of `IsJCn` maps, at a fixed order `j ≤ n` (induction on `j`). -/
theorem continuous_iteratedFDeriv_bilinear_n (j : ℕ) :
    ∀ {X₁ X₂ Z : Type} [NormedAddCommGroup X₁] [NormedSpace ℝ X₁] [NormedAddCommGroup X₂]
      [NormedSpace ℝ X₂] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
      (Bl : X₁ →L[ℝ] X₂ →L[ℝ] Z) {G₁ : ℝ → E → X₁} {G₂ : ℝ → E → X₂} (n : ℕ), j ≤ n →
      IsJCn n G₁ → IsJCn n G₂ →
        Continuous (fun p : ℝ × E => iteratedFDeriv ℝ j (fun y => Bl (G₁ p.1 y) (G₂ p.1 y)) p.2) := by
  induction j with
  | zero =>
    intro X₁ X₂ Z _ _ _ _ _ _ Bl G₁ G₂ n _ h₁ h₂
    have e : (fun p : ℝ × E => iteratedFDeriv ℝ 0 (fun y => Bl (G₁ p.1 y) (G₂ p.1 y)) p.2) =
        fun p => (continuousMultilinearCurryFin0 ℝ E Z).symm (Bl (G₁ p.1 p.2) (G₂ p.1 p.2)) := by
      funext p; rfl
    rw [e]
    exact (LinearIsometryEquiv.continuous _).comp
      (Bl.isBoundedBilinearMap.continuous.comp (h₁.continuous.prodMk h₂.continuous))
  | succ j ih =>
    intro X₁ X₂ Z _ _ _ _ _ _ Bl G₁ G₂ n hj h₁ h₂
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    have hd₁ : ∀ t, Differentiable ℝ (G₁ t) := fun t => (h₁.1 t).differentiable (by simp)
    have hd₂ : ∀ t, Differentiable ℝ (G₂ t) := fun t => (h₂.1 t).differentiable (by simp)
    have hfd : ∀ t, fderiv ℝ (fun y => Bl (G₁ t y) (G₂ t y)) =
        fun y => Bl.precompR E (G₁ t y) (fderiv ℝ (G₂ t) y) +
          Bl.precompL E (fderiv ℝ (G₁ t) y) (G₂ t y) := fun t => by
      funext y; exact Bl.fderiv_of_bilinear (hd₁ t y) (hd₂ t y)
    have h₁m := h₁.mono (Nat.le_succ m)
    have h₂m := h₂.mono (Nat.le_succ m)
    have hR := ih (Bl.precompR E) m (by omega) h₁m (isJCn_fderiv h₂)
    have hL := ih (Bl.precompL E) m (by omega) (isJCn_fderiv h₁) h₂m
    have hsm : ∀ t, ContDiff ℝ m (fun y => Bl.precompR E (G₁ t y) (fderiv ℝ (G₂ t) y)) ∧
        ContDiff ℝ m (fun y => Bl.precompL E (fderiv ℝ (G₁ t) y) (G₂ t y)) := fun t =>
      ⟨(Bl.precompR E).isBoundedBilinearMap.contDiff.comp
          ((h₁m.1 t).prodMk ((isJCn_fderiv h₂).1 t)),
        (Bl.precompL E).isBoundedBilinearMap.contDiff.comp
          (((isJCn_fderiv h₁).1 t).prodMk (h₂m.1 t))⟩
    have hjm : ((j : ℕ) : WithTop ℕ∞) ≤ (m : WithTop ℕ∞) := by exact_mod_cast (by omega : j ≤ m)
    have e : (fun p : ℝ × E =>
        iteratedFDeriv ℝ (j + 1) (fun y => Bl (G₁ p.1 y) (G₂ p.1 y)) p.2) =
        fun p => (continuousMultilinearCurryRightEquiv' ℝ j E Z).symm
          (iteratedFDeriv ℝ j (fun y => Bl.precompR E (G₁ p.1 y) (fderiv ℝ (G₂ p.1) y)) p.2 +
            iteratedFDeriv ℝ j (fun y => Bl.precompL E (fderiv ℝ (G₁ p.1) y) (G₂ p.1 y)) p.2) := by
      funext p
      rw [iteratedFDeriv_succ_eq_comp_right, Function.comp_apply]
      congr 1
      have h := hfd p.1
      rw [show (fun y => fderiv ℝ (fun y => Bl (G₁ p.1 y) (G₂ p.1 y)) y) =
        fderiv ℝ (fun y => Bl (G₁ p.1 y) (G₂ p.1 y)) from rfl, h]
      exact iteratedFDeriv_add_apply ((hsm p.1).1.contDiffAt.of_le hjm)
        ((hsm p.1).2.contDiffAt.of_le hjm)
    rw [e]
    exact (LinearIsometryEquiv.continuous _).comp (hR.add hL)

theorem isJCn_bilinear {X₁ X₂ Z : Type} [NormedAddCommGroup X₁] [NormedSpace ℝ X₁]
    [NormedAddCommGroup X₂] [NormedSpace ℝ X₂] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (Bl : X₁ →L[ℝ] X₂ →L[ℝ] Z) {n : ℕ} {G₁ : ℝ → E → X₁} {G₂ : ℝ → E → X₂} (h₁ : IsJCn n G₁)
    (h₂ : IsJCn n G₂) : IsJCn n (fun t y => Bl (G₁ t y) (G₂ t y)) :=
  ⟨fun t => Bl.isBoundedBilinearMap.contDiff.comp ((h₁.1 t).prodMk (h₂.1 t)),
    fun j hj => continuous_iteratedFDeriv_bilinear_n j Bl n hj h₁ h₂⟩

theorem HasDBn.nonneg {n : ℕ} {Cs : ℕ → ℝ} {G : ℝ → E → X} (h : HasDBn n Cs G) {j : ℕ}
    (hj : 1 ≤ j) (hjn : j ≤ n) : 0 ≤ Cs j :=
  (norm_nonneg _).trans (h j hj hjn 0 0)

theorem HasDBn.fderiv_le {n : ℕ} {Cs : ℕ → ℝ} {G : ℝ → E → X} (h : HasDBn n Cs G) (hn : 1 ≤ n)
    (t : ℝ) (y : E) : ‖fderiv ℝ (G t) y‖ ≤ Cs 1 := by
  rw [norm_fderiv_eq_norm_iteratedFDeriv_one']; exact h 1 le_rfl hn t y

theorem HasDBn.lipschitz {n : ℕ} {Cs : ℕ → ℝ} {G : ℝ → E → X} (h : HasDBn n Cs G) (hn : 1 ≤ n)
    (hd : ∀ t, Differentiable ℝ (G t)) (t : ℝ) (y y' : E) :
    ‖G t y - G t y'‖ ≤ Cs 1 * ‖y - y'‖ :=
  Convex.norm_image_sub_le_of_norm_fderiv_le (fun x _ => hd t x) (fun x _ => h.fderiv_le hn t x)
    convex_univ (mem_univ _) (mem_univ _)

end JC

section Bridge

variable {B : Type} [NormedAddCommGroup B] [NormedSpace ℝ B] [MeasurableSpace B] [BorelSpace B]
  [FiniteDimensional ℝ B]

theorem isC1FieldM_of_isJCn {n : ℕ} {Cs : ℕ → ℝ} {H : ℝ → B → B} (hH : IsJCn (n + 1) H)
    (hb : HasDBn (n + 1) Cs H) :
    Impl.Holtsmark.IsC1FieldM H (fun s y => fderiv ℝ (H s) y) (Cs 1) where
  cont := hH.continuous
  hasDeriv s y := ((hH.1 s).differentiable (by simp) y).hasFDerivAt
  dmeas := (isJCn_fderiv hH).continuous.measurable
  dcont_y s := (hH.1 s).continuous_fderiv (by simp)
  bound s y := hb.fderiv_le (by omega) s y

end Bridge

section Lift

variable {B : Type} [NormedAddCommGroup B] [NormedSpace ℝ B] [FiniteDimensional ℝ B]

theorem isJCn_liftF {n : ℕ} {H : ℝ → B → B} (hH : IsJCn (n + 1) H) {R : ℝ} (hR : 0 < R) :
    IsJCn n (liftF H R) := by
  rw [liftF_eq]
  exact isJCn_add (isJCn_clm_comp _ (isJCn_comp_clm _ (hH.mono (Nat.le_succ n))))
    (isJCn_clm_comp _ (isJCn_bilinear _ (isJCn_comp_clm _ (isJCn_fderiv hH))
      (isJCn_comp_clm _ (isJCn_const ((contDiff_cut hR).of_le (by exact_mod_cast le_top))))))

theorem hasDBn_liftF {n : ℕ} {H : ℝ → B → B} (hH : IsJCn (n + 1) H) {Cs : ℕ → ℝ}
    (hb : HasDBn (n + 1) Cs H) {R : ℝ} (hR : 0 < R) {Cc : ℕ → ℝ}
    (hCc : ∀ j ξ, ‖iteratedFDeriv ℝ j (cut (B := B) R) ξ‖ ≤ Cc j) :
    HasDBn n (liftBounds Cs Cc) (liftF H R) := by
  intro j hj hjn t p
  set fs := ContinuousLinearMap.fst ℝ B (B →L[ℝ] B)
  set sn := ContinuousLinearMap.snd ℝ B (B →L[ℝ] B)
  set il := ContinuousLinearMap.inl ℝ B (B →L[ℝ] B)
  set ir := ContinuousLinearMap.inr ℝ B (B →L[ℝ] B)
  set Bl := ContinuousLinearMap.compL ℝ B B B
  have hk : ∀ k : ℕ, ((k : ℕ) : WithTop ℕ∞) ≤ ∞ := fun k => by exact_mod_cast le_top
  have hj' : ((j : ℕ) : WithTop ℕ∞) ≤ (n : WithTop ℕ∞) := by exact_mod_cast hjn
  have hj1 : ((j : ℕ) : WithTop ℕ∞) ≤ ((n + 1 : ℕ) : WithTop ℕ∞) := by exact_mod_cast (by omega : j ≤ n + 1)
  have hA : ContDiff ℝ (n + 1 : ℕ) (fun p : B × (B →L[ℝ] B) => H t (fs p)) := (hH.1 t).comp fs.contDiff
  have hDA : ContDiff ℝ n (fun p : B × (B →L[ℝ] B) => fderiv ℝ (H t) (fs p)) :=
    ((isJCn_fderiv hH).1 t).comp fs.contDiff
  have hC : ContDiff ℝ n (fun p : B × (B →L[ℝ] B) => cut R (sn p)) :=
    ((contDiff_cut hR).comp sn.contDiff).of_le (by exact_mod_cast le_top)
  have hBm : ContDiff ℝ n (fun p : B × (B →L[ℝ] B) => Bl (fderiv ℝ (H t) (fs p)) (cut R (sn p))) :=
    Bl.isBoundedBilinearMap.contDiff.comp (hDA.prodMk hC)
  have e : liftF H R t = (fun p => il (H t (fs p))) + fun p => ir (Bl (fderiv ℝ (H t) (fs p))
      (cut R (sn p))) := by
    rw [liftF_eq]; rfl
  rw [e, iteratedFDeriv_add_apply (f := fun p => il (H t (fs p)))
    (g := fun p => ir (Bl (fderiv ℝ (H t) (fs p)) (cut R (sn p))))
    ((il.contDiff.comp hA).contDiffAt.of_le hj1) ((ir.contDiff.comp hBm).contDiffAt.of_le hj')]
  have hil : ‖il‖ ≤ 1 := ContinuousLinearMap.norm_inl_le_one ℝ _ _
  have hir : ‖ir‖ ≤ 1 := ContinuousLinearMap.norm_inr_le_one ℝ _ _
  have hBl : ‖Bl‖ ≤ 1 := ContinuousLinearMap.norm_compL_le ℝ B B B
  rw [liftBounds]
  have hsum := norm_add_le (iteratedFDeriv ℝ j (fun p => il (H t (fs p))) p)
    (iteratedFDeriv ℝ j (fun p => ir (Bl (fderiv ℝ (H t) (fs p)) (cut R (sn p)))) p)
  refine hsum.trans (add_le_add ?_ ?_)
  · refine (il.norm_iteratedFDeriv_comp_left (f := fun p => H t (fs p)) hA.contDiffAt hj1).trans ?_
    rw [show (fun p => H t (fs p)) = H t ∘ fs from rfl, fs.iteratedFDeriv_comp_right (hH.1 t) p hj1]
    refine le_trans (mul_le_of_le_one_left
      (norm_nonneg ((iteratedFDeriv ℝ j (H t) (fs p)).compContinuousLinearMap fun _ => fs)) hil) ?_
    refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
    have hprod : ∏ _i : Fin j, ‖fs‖ ≤ 1 :=
      by rw [Finset.prod_const]; exact pow_le_one₀ (norm_nonneg fs) (ContinuousLinearMap.norm_fst_le ℝ _ _)
    calc ‖iteratedFDeriv ℝ j (H t) (fs p)‖ * ∏ _i : Fin j, ‖fs‖
        ≤ ‖iteratedFDeriv ℝ j (H t) (fs p)‖ * 1 :=
          mul_le_mul_of_nonneg_left hprod (norm_nonneg _)
      _ ≤ Cs j := by rw [mul_one]; exact hb j hj (by omega) t _
  · refine (ir.norm_iteratedFDeriv_comp_left (f := fun p => Bl (fderiv ℝ (H t) (fs p))
      (cut R (sn p))) hBm.contDiffAt hj').trans ?_
    refine le_trans (mul_le_of_le_one_left (norm_nonneg (iteratedFDeriv ℝ j
      (fun p => Bl (fderiv ℝ (H t) (fs p)) (cut R (sn p))) p)) hir) ?_
    refine (Bl.norm_iteratedFDeriv_le_of_bilinear hDA hC p hj').trans ?_
    refine le_trans (mul_le_of_le_one_left (Finset.sum_nonneg fun i _ => by positivity)
      hBl) ?_
    refine Finset.sum_le_sum fun i hi => ?_
    have hin : i ≤ n := by have := Finset.mem_range.1 hi; omega
    have h1 : ‖iteratedFDeriv ℝ i (fun p : B × (B →L[ℝ] B) => fderiv ℝ (H t) (fs p)) p‖ ≤
        Cs (i + 1) := by
      rw [show (fun p => fderiv ℝ (H t) (fs p)) = fderiv ℝ (H t) ∘ fs from rfl,
        fs.iteratedFDeriv_comp_right ((isJCn_fderiv hH).1 t) p (by exact_mod_cast hin)]
      refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
      have hprod : ∏ _i : Fin i, ‖fs‖ ≤ 1 :=
        by rw [Finset.prod_const]; exact pow_le_one₀ (norm_nonneg fs) (ContinuousLinearMap.norm_fst_le ℝ _ _)
      calc ‖iteratedFDeriv ℝ i (fderiv ℝ (H t)) (fs p)‖ * ∏ _i : Fin i, ‖fs‖
          ≤ ‖iteratedFDeriv ℝ i (fderiv ℝ (H t)) (fs p)‖ * 1 :=
            mul_le_mul_of_nonneg_left hprod (norm_nonneg _)
        _ ≤ Cs (i + 1) := by
          rw [mul_one, norm_iteratedFDeriv_fderiv]; exact hb (i + 1) (by omega) (by omega) t _
    have h2 : ‖iteratedFDeriv ℝ (j - i) (fun p : B × (B →L[ℝ] B) => cut R (sn p)) p‖ ≤
        Cc (j - i) := by
      rw [show (fun p => cut R (sn p)) = cut R ∘ sn from rfl,
        sn.iteratedFDeriv_comp_right (contDiff_cut hR) p (hk _)]
      refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
      have hprod : ∏ _i : Fin (j - i), ‖sn‖ ≤ 1 :=
        by rw [Finset.prod_const]; exact pow_le_one₀ (norm_nonneg sn) (ContinuousLinearMap.norm_snd_le ℝ _ _)
      calc ‖iteratedFDeriv ℝ (j - i) (cut R) (sn p)‖ * ∏ _i : Fin (j - i), ‖sn‖
          ≤ ‖iteratedFDeriv ℝ (j - i) (cut R) (sn p)‖ * 1 :=
            mul_le_mul_of_nonneg_left hprod (norm_nonneg _)
        _ ≤ Cc (j - i) := by rw [mul_one]; exact hCc _ _
    have hCs0 : 0 ≤ Cs (i + 1) := hb.nonneg (by omega) (by omega)
    calc (j.choose i : ℝ) * ‖iteratedFDeriv ℝ i (fun p : B × (B →L[ℝ] B) => fderiv ℝ (H t) (fs p)) p‖ *
          ‖iteratedFDeriv ℝ (j - i) (fun p : B × (B →L[ℝ] B) => cut R (sn p)) p‖
        ≤ (j.choose i : ℝ) * Cs (i + 1) * Cc (j - i) := by
          gcongr

end Lift

section Basic

variable {B : Type} [NormedAddCommGroup B] [NormedSpace ℝ B] [MeasurableSpace B] [BorelSpace B]
  [FiniteDimensional ℝ B]

/-- First-order package from Holtsmark `flow_c1`. -/
theorem flow_first_n {n : ℕ} {Cs : ℕ → ℝ} {H : ℝ → B → B} (hH : IsJCn (n + 1) H)
    (hb : HasDBn (n + 1) Cs H) {T : ℝ} (hT : 0 ≤ T) {u : B → ℝ → B} (hu : IsSolFam H T u) :
    ∃ Φ : B → ℝ → (B →L[ℝ] B),
      (∀ z, Continuous (Φ z) ∧ ∀ t ∈ Icc (0 : ℝ) T,
        Φ z t = ContinuousLinearMap.id ℝ B +
          ∫ s in (0 : ℝ)..t, (fderiv ℝ (H s) (u z s)).comp (Φ z s)) ∧
      ∀ t ∈ Icc (0 : ℝ) T,
        (∀ z, HasFDerivAt (fun z => u z t) (Φ z t) z) ∧ ContDiff ℝ 1 (fun z => u z t) ∧
        ∀ z, ‖Φ z t‖ ≤ Real.exp (|Cs 1| * T) := by
  obtain ⟨Φ, h1, h2⟩ := (isC1FieldM_of_isJCn hH hb).flow_c1 hT hu
  refine ⟨Φ, h1, fun t ht => ⟨(h2 t ht).1, (h2 t ht).2.2.1, fun z => ?_⟩⟩
  refine ((h2 t ht).2.2.2 z).trans (Real.exp_le_exp.2 ?_)
  calc Cs 1 * t ≤ |Cs 1| * t := mul_le_mul_of_nonneg_right (le_abs_self _) ht.1
    _ ≤ |Cs 1| * T := mul_le_mul_of_nonneg_left ht.2 (abs_nonneg _)

theorem flow_jointCont_n {n : ℕ} {Cs : ℕ → ℝ} {H : ℝ → B → B} (hH : IsJCn (n + 1) H)
    (hb : HasDBn (n + 1) Cs H) {T : ℝ} (hT : 0 ≤ T) {u : B → ℝ → B} (hu : IsSolFam H T u) :
    ContinuousOn (fun p : ℝ × B => u p.2 p.1) (Icc 0 T ×ˢ univ) := by
  obtain ⟨Φ, -, h2⟩ := flow_first_n hH hb hT hu
  set K : ℝ≥0 := ⟨Real.exp (|Cs 1| * T), (Real.exp_pos _).le⟩
  refine continuousOn_prod_of_continuousOn_lipschitzOnWith' (fun p : ℝ × B => u p.2 p.1) K
    (fun t ht => ?_) (fun z _ => (hu z).1)
  refine LipschitzOnWith.of_dist_le_mul fun z _ z' _ => ?_
  rw [dist_eq_norm, dist_eq_norm]
  have hfd : ∀ x, fderiv ℝ (fun z => u z t) x = Φ x t := fun x => ((h2 t ht).1 x).fderiv
  exact Convex.norm_image_sub_le_of_norm_fderiv_le
    (fun x _ => ((h2 t ht).1 x).differentiableAt) (fun x _ => by rw [hfd]; exact (h2 t ht).2.2 x)
    convex_univ (mem_univ z') (mem_univ z)

theorem flow_jointCont_zero_n {n : ℕ} {Cs : ℕ → ℝ} {H : ℝ → B → B} (hH : IsJCn (n + 1) H)
    (hb : HasDBn (n + 1) Cs H) {T : ℝ} (hT : 0 ≤ T) {u : B → ℝ → B} (hu : IsSolFam H T u) :
    ContinuousOn (fun p : ℝ × B => iteratedFDeriv ℝ 0 (fun z => u z p.1) p.2)
      (Icc 0 T ×ˢ univ) := by
  simp_rw [iteratedFDeriv_zero_flow]
  exact (LinearIsometryEquiv.continuous _).comp_continuousOn (flow_jointCont_n hH hb hT hu)

/-- The lifted solution from `(z, id)` carries the derivative of the flow (identification by
Holtsmark `volterra_unique`; adapted from the inline argument of A's `flow_contDiff_nat`). -/
theorem lift_fderiv {k : ℕ} {Cs : ℕ → ℝ} {H : ℝ → B → B} (hH : IsJCn (k + 1 + 1) H)
    (hb : HasDBn (k + 1 + 1) Cs H) {T : ℝ} (hT : 0 ≤ T) {u : B → ℝ → B} (hu : IsSolFam H T u)
    {R : ℝ} (hR : 0 < R) (hRE : Real.exp (|Cs 1| * T) ≤ R) :
    ∃ ut : B × (B →L[ℝ] B) → ℝ → B × (B →L[ℝ] B), IsSolFam (liftF H R) T ut ∧
      ∀ t ∈ Icc (0 : ℝ) T, fderiv ℝ (fun z => u z t) =
        fun z => (ut (z, ContinuousLinearMap.id ℝ B) t).2 := by
  obtain ⟨Cc, hCc⟩ := exists_cut_bounds (B := B) hR
  obtain ⟨Φ, hΦ1, hΦ2⟩ := flow_first_n hH hb hT hu
  set G := liftF H R with hGdef
  have hGJ : IsJCn (k + 1) G := isJCn_liftF hH hR
  have hGb : HasDBn (k + 1) (liftBounds Cs Cc) G := hasDBn_liftF hH hb hR hCc
  obtain ⟨Y, hY⟩ := (isC1FieldM_of_isJCn hGJ hGb).exists_flow hT
  set ut : B × (B →L[ℝ] B) → ℝ → B × (B →L[ℝ] B) := fun p t => Y 0 t p with hutdef
  have hut : IsSolFam G T ut := fun p => hY 0 ⟨le_rfl, hT⟩ p
  have hGc : Continuous (fun p : ℝ × (B × (B →L[ℝ] B)) => G p.1 p.2) := hGJ.continuous
  have hGl : ∀ s y y', ‖G s y - G s y'‖ ≤ liftBounds Cs Cc 1 * ‖y - y'‖ :=
    hGb.lipschitz (by omega)
      (fun s => (hGJ.1 s).differentiable (by simp))
  have hident : ∀ z, ∀ t ∈ Icc (0 : ℝ) T,
      (u z t, Φ z t) = ut (z, ContinuousLinearMap.id ℝ B) t := by
    intro z
    have hwc : ContinuousOn (fun t => (u z t, Φ z t)) (Icc 0 T) :=
      (hu z).1.prodMk (hΦ1 z).1.continuousOn
    refine Impl.Holtsmark.volterra_unique (G := G) (a := fun _ => (z, ContinuousLinearMap.id ℝ B))
      (hGb.nonneg le_rfl (by omega)) hGc hGl hwc (hut _).1 (fun t ht => ?_)
      (fun t ht => (hut _).2 t ht)
    have hsub : uIcc (0 : ℝ) t ⊆ Icc 0 T := by
      rw [uIcc_of_le ht.1]; exact Icc_subset_Icc_right ht.2
    have hint : IntervalIntegrable (fun s => G s (u z s, Φ z s)) volume 0 t :=
      (hGc.comp_continuousOn ((continuousOn_id.prodMk hwc).mono hsub)).intervalIntegrable
    have hcut : ∀ s ∈ uIcc (0 : ℝ) t, G s (u z s, Φ z s) =
        (H s (u z s), (fderiv ℝ (H s) (u z s)).comp (Φ z s)) := by
      intro s hs
      have hs' := hsub hs
      simp only [hGdef, liftF]
      rw [cut_eq_self hR (((hΦ2 s hs').2.2 z).trans hRE)]
    have hint1 := hint.1
    ext1
    · simp only [Prod.fst_add]
      rw [intervalIntegral.integral_of_le ht.1, fst_integral hint1,
        ← intervalIntegral.integral_of_le ht.1,
        intervalIntegral.integral_congr (g := fun s => H s (u z s)) (fun s hs => by
          simp only; rw [hcut s hs])]
      exact (hu z).2 t ht
    · simp only [Prod.snd_add]
      rw [intervalIntegral.integral_of_le ht.1, snd_integral hint1,
        ← intervalIntegral.integral_of_le ht.1,
        intervalIntegral.integral_congr (g := fun s => (fderiv ℝ (H s) (u z s)).comp (Φ z s))
          (fun s hs => by simp only; rw [hcut s hs])]
      exact (hΦ1 z).2 t ht
  have hfd : ∀ t ∈ Icc (0 : ℝ) T, fderiv ℝ (fun z => u z t) =
      fun z => (ut (z, ContinuousLinearMap.id ℝ B) t).2 := by
    intro t ht; funext z
    rw [((hΦ2 t ht).1 z).fderiv, ← hident z t ht]
  exact ⟨ut, hut, hfd⟩

end Basic

/-- **O1 core.** Uniform-constant `C^{k+1}` dependence on `[0, T]` for a field of order `k + 1`. -/
theorem flow_contDiff_fin (k : ℕ) :
    ∀ {B : Type} [NormedAddCommGroup B] [NormedSpace ℝ B] [FiniteDimensional ℝ B]
      (T : ℝ) (Cs : ℕ → ℝ), 0 ≤ T → ∃ C : ℕ → ℝ, ∀ (H : ℝ → B → B) (u : B → ℝ → B),
        IsJCn (k + 1) H → HasDBn (k + 1) Cs H → IsSolFam H T u →
        (∀ t ∈ Icc (0 : ℝ) T, ContDiff ℝ (k + 1 : ℕ) (fun z => u z t)) ∧
        (∀ j ≤ k, ContinuousOn (fun p : ℝ × B => iteratedFDeriv ℝ j (fun z => u z p.1) p.2)
          (Icc 0 T ×ˢ univ)) ∧
        (∀ j, 1 ≤ j → j ≤ k + 1 → ∀ t ∈ Icc (0 : ℝ) T, ∀ z,
          ‖iteratedFDeriv ℝ j (fun z => u z t) z‖ ≤ C j) := by
  induction k with
  | zero =>
    intro B _ _ _ T Cs hT
    let _ : MeasurableSpace B := borel B
    have : BorelSpace B := ⟨rfl⟩
    refine ⟨fun _ => Real.exp (|Cs 1| * T), fun H u hH hb hu =>
      ⟨fun t ht => ?_, fun j hj => ?_, fun j h1 h2 t ht z => ?_⟩⟩
    · obtain ⟨Φ, -, h2⟩ := flow_first_n hH hb hT hu
      simpa using (h2 t ht).2.1
    · obtain rfl : j = 0 := by omega
      exact flow_jointCont_zero_n hH hb hT hu
    · obtain rfl : j = 1 := by omega
      obtain ⟨Φ, -, h2⟩ := flow_first_n hH hb hT hu
      rw [← norm_fderiv_eq_norm_iteratedFDeriv_one', ((h2 t ht).1 z).fderiv]
      exact (h2 t ht).2.2 z
  | succ k ih =>
    intro B _ _ _ T Cs hT
    let _ : MeasurableSpace B := borel B
    have : BorelSpace B := ⟨rfl⟩
    set E : ℝ := Real.exp (|Cs 1| * T) with hE
    set R : ℝ := E + 1 with hRdef
    have hR : 0 < R := by positivity
    obtain ⟨Cc, hCc⟩ := exists_cut_bounds (B := B) hR
    obtain ⟨Ct, hCt⟩ := ih (B := B × (B →L[ℝ] B)) T (liftBounds Cs Cc) hT
    refine ⟨fun n => if n ≤ 1 then E else Ct (n - 1), fun H u hH hb hu => ?_⟩
    obtain ⟨Φ, hΦ1, hΦ2⟩ := flow_first_n hH hb hT hu
    set G := liftF H R with hGdef
    have hGJ : IsJCn (k + 1) G := isJCn_liftF hH hR
    have hGb : HasDBn (k + 1) (liftBounds Cs Cc) G := hasDBn_liftF hH hb hR hCc
    obtain ⟨ut, hut, hfd⟩ := lift_fderiv hH hb hT hu hR (by linarith)
    obtain ⟨hIc, hIj, hIb⟩ := hCt G ut hGJ hGb hut
    have hD : ∀ t ∈ Icc (0 : ℝ) T, ∀ j ≤ k + 1, ∀ z,
        iteratedFDeriv ℝ (j + 1) (fun z => u z t) z =
          (continuousMultilinearCurryRightEquiv' ℝ j B B).symm
            (readOff j (iteratedFDeriv ℝ j (fun p => ut p t) (z, ContinuousLinearMap.id ℝ B))) := by
      intro t ht j hj z
      rw [iteratedFDeriv_succ_eq_comp_right, Function.comp_apply]
      congr 1
      rw [show (fun y => fderiv ℝ (fun z => u z t) y) = fderiv ℝ (fun z => u z t) from rfl,
        hfd t ht]
      exact iteratedFDeriv_snd_iota (hIc t ht) hj z
    refine ⟨fun t ht => ?_, fun j hj => ?_, fun j h1 h2 t ht z => ?_⟩
    · rw [show ((k + 1 + 1 : ℕ) : WithTop ℕ∞) = ((k + 1 : ℕ) : WithTop ℕ∞) + 1 by push_cast; rfl,
        contDiff_succ_iff_fderiv]
      refine ⟨(hΦ2 t ht).2.1.differentiable (by norm_num), by simp, ?_⟩
      rw [hfd t ht]
      exact ContinuousLinearMap.contDiff (ContinuousLinearMap.snd ℝ B (B →L[ℝ] B)) |>.comp
        ((hIc t ht).comp (contDiff_id.prodMk contDiff_const))
    · rcases j with _ | j
      · exact flow_jointCont_zero_n hH hb hT hu
      · have hj' : j ≤ k := by omega
        have hcont := hIj j hj'
        refine ContinuousOn.congr (f := fun p : ℝ × B =>
            (continuousMultilinearCurryRightEquiv' ℝ j B B).symm
              (readOff j (iteratedFDeriv ℝ j (fun q => ut q p.1)
                (p.2, ContinuousLinearMap.id ℝ B)))) ?_
            (fun p hp => hD p.1 (mem_prod.1 hp).1 j (by omega) p.2)
        refine (LinearIsometryEquiv.continuous _).comp_continuousOn
          ((ContinuousLinearMap.continuous _).comp_continuousOn ?_)
        refine hcont.comp (continuous_fst.prodMk (continuous_snd.prodMk continuous_const)).continuousOn
          (fun p hp => ⟨(mem_prod.1 hp).1, mem_univ _⟩)
    · rcases j with _ | j
      · omega
      · rcases j with _ | j
        · simp only [zero_add, le_refl, ite_true]
          rw [← norm_fderiv_eq_norm_iteratedFDeriv_one', ((hΦ2 t ht).1 z).fderiv]
          exact (hΦ2 t ht).2.2 z
        · have hj' : j + 1 ≤ k + 1 := by omega
          rw [hD t ht (j + 1) hj' z, LinearIsometryEquiv.norm_map]
          refine (norm_readOff_apply_le (j + 1) _).trans ?_
          have : ¬ (j + 1 + 1 ≤ 1) := by omega
          simp only [this, ite_false, Nat.add_sub_cancel]
          exact hIb (j + 1) (by omega) hj' t ht _

end KineticRiesz.Impl.LaneE.FlowFin
