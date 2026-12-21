module

public import KineticRiesz.Impl.LaneG.FailEntGrpExch
public import KineticRiesz.Impl.LaneA.ThClassBlocks
public import Mathlib.Probability.ProductMeasure

/-!
# th:failure (iv), node Fiv4-B2r: the law of `k` groups costs at most `1/⌊n/k⌋` of the full-law entropy

Source l.6474-6497 (fixed marginals, repeated-group part): "the groups are exchangeable, so the relative entropy of the
law of `k` fixed groups is at most `k/n` (up to rounding) of the full relative entropy" (eq:blocks, l.4914-4928, applied
to group blocks). Reshape `Config d (m n) ≅ (Fin n → Config d m)` (`grpBlocks`), under which `(f)^{⊗mn}` becomes
`((f)^{⊗m})^{⊗n}` (`prodLaw_map_grpBlocks`), and group exchangeability (`failMix_map_grpLift`) becomes coordinate
exchangeability; then A's staged `ThClass.nat_div_mul_klDiv_marg_le` (TC-21, provenance A; reuse ACCEPTED,
REUSE_LEDGER) and data processing.

UNCONDITIONAL. Author F. Consumers: Fiv4-B5.
-/

set_option autoImplicit false

public section
noncomputable section

namespace KineticRiesz.Impl.LaneG.FailEnt

open MeasureTheory ProbabilityTheory InformationTheory KineticRiesz KineticRiesz.LaneG
open KineticRiesz.Impl.LaneG.Failure
open scoped ENNReal

variable {d : ℕ}

/-- Particle index of member `a` of group `i`, indexed as `(i, a)`. -/
@[expose] def grpIdx2 {m n : ℕ} (p : Fin n × Fin m) : Fin (m * n) := finProdFinEquiv (p.2, p.1)

theorem grpIdx2_injective {m n : ℕ} : Function.Injective (grpIdx2 (m := m) (n := n)) := by
  intro p q h
  have h' := finProdFinEquiv.injective h
  simp only [Prod.mk.injEq] at h'
  exact Prod.ext h'.2 h'.1

theorem pi_map_curry_eq {α : Type*} [MeasurableSpace α] (q : Measure α) [IsProbabilityMeasure q] (n m : ℕ) :
    (Measure.pi fun _ : Fin n × Fin m => q).map (MeasurableEquiv.curry (Fin n) (Fin m) α) =
      Measure.pi fun _ : Fin n => Measure.pi fun _ : Fin m => q := by
  have h := Measure.infinitePi_map_curry (fun (_ : Fin n) (_ : Fin m) => q)
  simpa only [Measure.infinitePi_eq_pi] using h

/-- `(f)^{⊗mn}` in group blocks is `((f)^{⊗m})^{⊗n}`. -/
theorem prodLaw_map_grpBlocks (f : Phase d → ℝ) [IsProbabilityMeasure (densMeas f)] (m n : ℕ) :
    (prodLaw f (m * n)).map grpBlocks = Measure.pi fun _ : Fin n => prodLaw f m := by
  have hg : (grpBlocks : Config d (m * n) → Fin n → Config d m) =
      (MeasurableEquiv.curry (Fin n) (Fin m) (Phase d)) ∘ fun Z => Z ∘ grpIdx2 := rfl
  have hm : Measurable fun Z : Config d (m * n) => Z ∘ grpIdx2 (m := m) (n := n) :=
    measurable_pi_iff.mpr fun p => measurable_pi_apply (grpIdx2 p)
  unfold prodLaw
  rw [hg, ← Measure.map_map (MeasurableEquiv.curry _ _ _).measurable hm,
    KineticRiesz.Impl.LaneA.ThClass.pi_map_comp_of_injective (densMeas f) grpIdx2_injective,
    pi_map_curry_eq]

theorem grpBlocks_comp_perm {m n : ℕ} (τ : Equiv.Perm (Fin n)) (Z : Config d (m * n)) :
    grpBlocks (compPerm (grpLift τ) Z) = grpBlocks Z ∘ τ := by
  funext i a
  simp [grpBlocks, compPerm_apply, grpLift]

/-- **Fiv4-B2r.** For a law of `m n` particles that is exchangeable in the `n` groups:
`⌊n/k⌋ · KL(law of the first k groups | ((f)^{⊗m})^{⊗k}) ≤ KL(P | (f)^{⊗mn})`. -/
theorem nat_div_mul_klDiv_grpMarg_le {m n k : ℕ} (hk : k ≤ n) (f : Phase d → ℝ)
    [IsProbabilityMeasure (densMeas f)] (P : Measure (Config d (m * n))) [IsProbabilityMeasure P]
    (hP : ∀ τ : Equiv.Perm (Fin n), P.map (compPerm (grpLift τ)) = P) :
    ((n / k : ℕ) : ℝ≥0∞) *
        klDiv (P.map fun Z (i : Fin k) => grpBlocks Z (Fin.castLE hk i))
          (Measure.pi fun _ : Fin k => prodLaw f m) ≤
      klDiv P (prodLaw f (m * n)) := by
  have hpm : IsProbabilityMeasure (prodLaw f m) := by unfold prodLaw; infer_instance
  have hpN : IsProbabilityMeasure (prodLaw f (m * n)) := by unfold prodLaw; infer_instance
  set P' := P.map (grpBlocks (X := Phase d) (m := m) (n := n)) with hP'def
  have hP'p : IsProbabilityMeasure P' := inferInstance
  have hP' : ∀ σ : Equiv.Perm (Fin n), P'.map (fun W => W ∘ σ) = P' := by
    intro σ
    have hσ : Measurable fun W : Fin n → Config d m => W ∘ σ :=
      measurable_pi_iff.mpr fun i => measurable_pi_apply (σ i)
    rw [hP'def, Measure.map_map hσ measurable_grpBlocks]
    have : (fun W : Fin n → Config d m => W ∘ σ) ∘ grpBlocks =
        grpBlocks ∘ compPerm (α := Phase d) (grpLift (m := m) σ) :=
      funext fun Z => (grpBlocks_comp_perm σ Z).symm
    rw [this, ← Measure.map_map measurable_grpBlocks (compPerm _).measurable, hP σ]
  have hA := KineticRiesz.Impl.LaneA.ThClass.nat_div_mul_klDiv_marg_le hk P' hP' (prodLaw f m)
  have hk' : Measurable fun W : Fin n → Config d m => fun i : Fin k => W (Fin.castLE hk i) :=
    measurable_pi_iff.mpr fun i => measurable_pi_apply _
  have hmap : P'.map (fun W (i : Fin k) => W (Fin.castLE hk i)) =
      P.map fun Z (i : Fin k) => grpBlocks Z (Fin.castLE hk i) := by
    rw [hP'def, Measure.map_map hk' measurable_grpBlocks]
    rfl
  have hdp : klDiv P' (Measure.pi fun _ : Fin n => prodLaw f m) ≤ klDiv P (prodLaw f (m * n)) := by
    rw [← prodLaw_map_grpBlocks f m n]
    exact klDiv_map_le P (prodLaw f (m * n)) measurable_grpBlocks
  rw [← hmap]
  exact hA.trans hdp

/-- **Fiv4-B2r for `failMix`.** -/
theorem nat_div_mul_klDiv_grpMarg_failMix_le {s : ℝ} (hs : (0 < s ∧ s < d) ∨ (s = 0 ∧ 2 ≤ d)) {lam : ℝ}
    (hlam : 0 < lam) (δ : FailData d) (j n k : ℕ) (hk : k ≤ n)
    [SigmaFinite (cpLaw δ j)] [SigmaFinite (internalLaw δ s lam (grpSize d * n))]
    [IsProbabilityMeasure (failMix δ s j lam n)] (f : Phase d → ℝ) [IsProbabilityMeasure (densMeas f)] :
    ((n / k : ℕ) : ℝ≥0∞) *
        klDiv ((failMix δ s j lam n).map fun Z (i : Fin k) => grpBlocks Z (Fin.castLE hk i))
          (Measure.pi fun _ : Fin k => prodLaw f (grpSize d)) ≤
      klDiv (failMix δ s j lam n) (prodLaw f (grpSize d * n)) :=
  nat_div_mul_klDiv_grpMarg_le hk f _ (failMix_map_grpLift hs hlam δ j n)

end KineticRiesz.Impl.LaneG.FailEnt
