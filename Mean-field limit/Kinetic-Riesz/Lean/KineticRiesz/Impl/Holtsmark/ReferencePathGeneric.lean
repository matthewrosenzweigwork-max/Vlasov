module

public import Mathlib

/- Provenance: ported by lane D (APPROVED by coordinator as l.14-80 verbatim). Lines 14-80 of Holtsmark commit 64101df08f34530bccdaaeb276df60b1aee1cf0c,
   file lean/CoulombTracking/LaneA/ReferencePath.lean, source sha256 37620b26b90e0961d1e90df87ceae71a812aac6afb8ef302f96e8025311d5463: the generic
   declarations liftedField, clamp_mem, clamp_eq, liftedField_eq, liftedField_continuous,
   liftedField_lipschitz, intervalIntegral_prodMk. Lines 1-2 (imports: Mathlib, LaneA.Volterra,
   unused here) and 81-186 (pathLift, forcing, RefPathEq and the reference-path equivalence) are
   NOT ported. Same mechanical changes as the other Holtsmark ports. -/

/-! # Generic time-clamp and lifted-field lemmas (from Holtsmark ReferencePath.lean l.14-80) -/

set_option autoImplicit false

public section

open MeasureTheory Set Filter Topology intervalIntegral
open scoped Interval NNReal

set_option linter.unusedSectionVars false

namespace KineticRiesz.Impl.Holtsmark

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The lifted field `G s (x, v) = (v, E (clamp s) x)`, time clamped to `[0,T]`. -/
@[expose] def liftedField (E : ℝ → V → V) (T : ℝ) (s : ℝ) (y : V × V) : V × V :=
  (y.2, E (max 0 (min s T)) y.1)

lemma clamp_mem {T : ℝ} (hT : 0 ≤ T) (s : ℝ) : max 0 (min s T) ∈ Icc (0 : ℝ) T :=
  ⟨le_max_left _ _, max_le hT (min_le_right _ _)⟩

lemma clamp_eq {T s : ℝ} (hs : s ∈ Icc (0 : ℝ) T) : max 0 (min s T) = s := by
  rw [min_eq_left hs.2, max_eq_right hs.1]

lemma liftedField_eq {E : ℝ → V → V} {T s : ℝ} (hs : s ∈ Icc (0 : ℝ) T) (y : V × V) :
    liftedField E T s y = (y.2, E s y.1) := by
  simp [liftedField, clamp_eq hs]

lemma liftedField_continuous {E : ℝ → V → V} {T : ℝ} {M : ℝ≥0} (hT : 0 ≤ T)
    (hlip : ∀ s ∈ Icc (0 : ℝ) T, LipschitzWith M (E s))
    (hcont : ∀ x, ContinuousOn (fun s => E s x) (Icc 0 T)) :
    Continuous (fun p : ℝ × (V × V) => liftedField E T p.1 p.2) := by
  have h : Continuous (fun p : ℝ × V => E (max 0 (min p.1 T)) p.2) :=
    continuous_prod_of_continuous_lipschitzWith' _ M
      (fun a => hlip _ (clamp_mem hT a))
      (fun b => (hcont b).comp_continuous (by fun_prop) (fun a => clamp_mem hT a))
  exact (continuous_snd.comp continuous_snd).prodMk
    (h.comp (continuous_fst.prodMk (continuous_fst.comp continuous_snd)))

lemma liftedField_lipschitz {E : ℝ → V → V} {T : ℝ} {M : ℝ≥0} (hT : 0 ≤ T)
    (hlip : ∀ s ∈ Icc (0 : ℝ) T, LipschitzWith M (E s)) (s : ℝ) (y y' : V × V) :
    ‖liftedField E T s y - liftedField E T s y'‖ ≤ (max 1 (M : ℝ)) * ‖y - y'‖ := by
  have h1 : ‖y.2 - y'.2‖ ≤ ‖y - y'‖ := by
    rw [Prod.norm_def]; exact le_max_right _ _
  have h2 : ‖y.1 - y'.1‖ ≤ ‖y - y'‖ := by
    rw [Prod.norm_def]; exact le_max_left _ _
  have h3 : ‖E (max 0 (min s T)) y.1 - E (max 0 (min s T)) y'.1‖ ≤ M * ‖y.1 - y'.1‖ := by
    have := (hlip _ (clamp_mem hT s)).dist_le_mul y.1 y'.1
    simpa [dist_eq_norm] using this
  have hn : 0 ≤ ‖y - y'‖ := norm_nonneg _
  simp only [liftedField, Prod.fst_sub, Prod.snd_sub, Prod.norm_def]
  refine max_le ?_ ?_
  · calc ‖y.2 - y'.2‖ ≤ ‖y - y'‖ := h1
      _ = 1 * ‖y - y'‖ := (one_mul _).symm
      _ ≤ max 1 (M : ℝ) * ‖y - y'‖ := mul_le_mul_of_nonneg_right (le_max_left _ _) hn
  · calc _ ≤ (M : ℝ) * ‖y.1 - y'.1‖ := h3
      _ ≤ (M : ℝ) * ‖y - y'‖ := mul_le_mul_of_nonneg_left h2 M.2
      _ ≤ max 1 (M : ℝ) * ‖y - y'‖ := mul_le_mul_of_nonneg_right (le_max_right _ _) hn

/-- Pair integral. -/
lemma intervalIntegral_prodMk {f g : ℝ → V} {a b : ℝ} [CompleteSpace V]
    (hf : IntervalIntegrable f volume a b) (hg : IntervalIntegrable g volume a b) :
    ∫ s in a..b, (f s, g s) = (∫ s in a..b, f s, ∫ s in a..b, g s) := by
  have hp : IntervalIntegrable (fun s => (f s, g s)) volume a b := by
    rw [intervalIntegrable_iff] at hf hg ⊢
    exact hf.prodMk hg
  ext
  · have := (ContinuousLinearMap.fst ℝ V V).intervalIntegral_comp_comm hp
    simpa using this.symm
  · have := (ContinuousLinearMap.snd ℝ V V).intervalIntegral_comp_comm hp
    simpa using this.symm

end KineticRiesz.Impl.Holtsmark
