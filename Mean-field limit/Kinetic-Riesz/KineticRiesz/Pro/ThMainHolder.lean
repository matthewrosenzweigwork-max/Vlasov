module

public import KineticRiesz.Frozen.LaneF.LocHolderCk
public import Mathlib.Analysis.Calculus.ContDiff.RCLike
public import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Local Hölder regularity on configuration spaces

The derivative of a smooth postcomposition is itself a smooth function of
the value and first derivative of its argument.
-/
set_option autoImplicit false

@[expose] public section
open Set Metric
open scoped ENNReal NNReal
namespace KineticRiesz.Pro.ThMain.Holder

open KineticRiesz.LaneF
variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
  {k : ℕ} {η : ℝ≥0}

theorem lower {f : E → F} (hf : ContDiff ℝ (k + 1 : ℕ) f) (he : η ≤ 1) :
    LocHolderCk k η f := by
  refine ⟨hf.of_le (Nat.cast_le.mpr (Nat.le_succ _)), fun S hS => ?_⟩
  have hc : ContDiff ℝ 1 (iteratedFDeriv ℝ k f) :=
    hf.iteratedFDeriv_right (by rw [Nat.cast_add, Nat.cast_one, add_comm])
  obtain ⟨C, hC⟩ := hc.locallyLipschitz.locallyLipschitzOn.exists_lipschitzOnWith_of_compact hS
  have hD : ∀ x ∈ S, ∀ y ∈ S, edist x y ≤ ((ediam S).toNNReal : ℝ≥0∞) := by
    intro x hx y hy
    rw [ENNReal.coe_toNNReal hS.isBounded.ediam_ne_top]
    exact edist_le_ediam_of_mem hx hy
  exact ⟨_, hC.holderOnWith.of_le hD he⟩

theorem smooth {f : E → F} (hf : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f) (he : η ≤ 1) :
    LocHolderCk k η f :=
  lower (hf.of_le (by exact_mod_cast (show (↑(k + 1) : ℕ∞) ≤ ⊤ from le_top))) he

theorem pair {f : E → F} {g : E → G} (hf : LocHolderCk k η f) (hg : LocHolderCk k η g) :
    LocHolderCk k η (fun x => (f x, g x)) := by
  refine ⟨hf.1.prodMk hg.1, fun S hS => ?_⟩
  obtain ⟨C, hC⟩ := hf.2 S hS
  obtain ⟨D, hD⟩ := hg.2 S hS
  refine ⟨max C D, ?_⟩
  let L := ContinuousMultilinearMap.prodL ℝ (fun _ : Fin k => E) F G
  have heq : ∀ x, iteratedFDeriv ℝ k (fun x => (f x, g x)) x =
      L (iteratedFDeriv ℝ k f x, iteratedFDeriv ℝ k g x) :=
    fun _ => iteratedFDeriv_prodMk hf.1.contDiffAt hg.1.contDiffAt le_rfl
  intro x hx y hy
  rw [heq, heq, L.isometry.edist_eq, Prod.edist_eq]
  exact max_le ((hC.mono_const (le_max_left _ _)).edist_le hx hy)
    ((hD.mono_const (le_max_right _ _)).edist_le hx hy)

theorem zero_iff {f : E → F} : LocHolderCk 0 η f ↔
    Continuous f ∧ ∀ S, IsCompact S → ∃ C, HolderOnWith C η f S := by
  unfold LocHolderCk HolderOnWith
  simp only [Nat.cast_zero, contDiff_zero, iteratedFDeriv_zero_eq_comp, Function.comp_apply,
    (continuousMultilinearCurryFin0 ℝ E F).symm.isometry.edist_eq]

theorem succ_iff {f : E → F} : LocHolderCk (k + 1) η f ↔
    ContDiff ℝ (k + 1 : ℕ) f ∧ LocHolderCk k η (fderiv ℝ f) := by
  have heq : ∀ x y, edist (iteratedFDeriv ℝ (k + 1) f x) (iteratedFDeriv ℝ (k + 1) f y) =
      edist (iteratedFDeriv ℝ k (fderiv ℝ f) x) (iteratedFDeriv ℝ k (fderiv ℝ f) y) := by
    intro x y
    rw [iteratedFDeriv_succ_eq_comp_right, iteratedFDeriv_succ_eq_comp_right,
      Function.comp_apply, Function.comp_apply,
      (continuousMultilinearCurryRightEquiv' ℝ k E F).symm.isometry.edist_eq]
  unfold LocHolderCk HolderOnWith
  simp only [heq]
  constructor
  · rintro ⟨h, h'⟩
    refine ⟨h, ?_, h'⟩
    rw [Nat.cast_add, Nat.cast_one] at h
    exact (contDiff_succ_iff_fderiv.mp h).2.2
  · exact fun h => ⟨h.1, h.2.2⟩

theorem post {f : E → F} {g : F → G} (he : η ≤ 1) (hf : LocHolderCk k η f)
    (hg : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) g) : LocHolderCk k η (g ∘ f) := by
  induction k generalizing F G with
  | zero =>
    obtain ⟨hc, h⟩ := zero_iff.mp hf
    refine zero_iff.mpr ⟨hg.continuous.comp hc, fun S hS => ?_⟩
    obtain ⟨C, hC⟩ := h S hS
    have hg1 : ContDiff ℝ 1 g := hg.of_le (by exact_mod_cast (show (1 : ℕ∞) ≤ ⊤ from le_top))
    obtain ⟨D, hD⟩ := hg1.locallyLipschitz.locallyLipschitzOn.exists_lipschitzOnWith_of_compact
      (hS.image hc)
    have hcomp := hD.holderOnWith.comp hC (mapsTo_image f S)
    rw [one_mul] at hcomp
    exact ⟨_, hcomp⟩
  | succ k ih =>
    refine succ_iff.mpr ⟨(smooth hg he : LocHolderCk (k+1) η g).1.comp hf.1, ?_⟩
    let H := fun p : F × (E →L[ℝ] F) => (fderiv ℝ g p.1).comp p.2
    have hH : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) H :=
      ((contDiff_infty_iff_fderiv.mp hg).2.comp contDiff_fst).clm_comp contDiff_snd
    have hf' := succ_iff.mp hf
    have heq : fderiv ℝ (g ∘ f) = H ∘ (fun x => (f x, fderiv ℝ f x)) := by
      funext x
      exact fderiv_comp x ((contDiff_infty_iff_fderiv.mp hg).1 _) (hf.1.differentiable (by simp) x)
    rw [heq]
    exact ih (pair (lower hf'.1 he) hf'.2) hH

theorem pre {f : E → F} (he : η ≤ 1) (hf : LocHolderCk k η f) (L : G →L[ℝ] E) :
    LocHolderCk k η (f ∘ L) := by
  induction k generalizing F with
  | zero =>
    obtain ⟨hc, h⟩ := zero_iff.mp hf
    refine zero_iff.mpr ⟨hc.comp L.continuous, fun S hS => ?_⟩
    obtain ⟨C, hC⟩ := h _ (hS.image L.continuous)
    have hcomp := hC.comp L.lipschitzWith.lipschitzOnWith.holderOnWith (mapsTo_image L S)
    rw [mul_one] at hcomp
    exact ⟨_, hcomp⟩
  | succ k ih =>
    refine succ_iff.mpr ⟨hf.1.comp L.contDiff, ?_⟩
    let H := fun A : E →L[ℝ] F => A.comp L
    have hH : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) H :=
      contDiff_id.clm_comp contDiff_const
    have heq : fderiv ℝ (f ∘ L) = H ∘ (fderiv ℝ f ∘ L) := by
      funext x
      rw [fderiv_comp x (hf.1.differentiable (by simp) _) (L.differentiable _), L.fderiv]
      rfl
    rw [heq]
    exact post he (ih (succ_iff.mp hf).2) hH

end KineticRiesz.Pro.ThMain.Holder
