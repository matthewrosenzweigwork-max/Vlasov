module

public import KineticRiesz.Impl.LaneC.PropGradientInterEnd2

/-!
# prop:gradient, G5-T `retain` clause, part 1: the generic `Zdel` transfer

Author M (Lane M). The frozen `T` clause of `prop_gradient` (third range, `retain`) evaluates `Tfine` at
`Zdel Z = fun k => if k ∈ del then Zfix k else Z k` (deleted labels held at fixed values), integrated against the
product law `densAtN f t N = Measure.pi (fun _ => densAt f t)` over all labels.
B's G5-T chain (`tPair_intersecting_le`, requires `src ⊆ keep`) integrates the deleted labels instead.
The bounds `one_shared_end`/`two_shared_end` hold at any values off `ext ∪ S`, so the only thing that changes is the
good/bad split of the product-law integral: `F ∘ zdMap` instead of `F`. This file supplies that generic step and nothing
else: `lmarginal (F ∘ zdMap) x = lmarginal F (zdMap x)` for `S ∩ del = ∅`, and `lintegral_pi_zd_le_good_split`.
-/

set_option autoImplicit false

public section
noncomputable section

namespace KineticRiesz.Impl.LaneM.Grad

open MeasureTheory Set Filter Topology KineticRiesz KineticRiesz.LaneC.Sec2 KineticRiesz.Exponents
open KineticRiesz.Impl.LaneC.LemFieldderAux KineticRiesz.Impl.LaneC.ShiftsAux
open KineticRiesz.Impl.LaneC.PropGradientAux
open scoped ENNReal NNReal

section Generic

variable {ι X : Type*} [DecidableEq ι]

/-- The `Zdel` map of the frozen `retain` clause: labels in `del` are replaced by the fixed values `z`. -/
@[expose] def zdMap (del : Finset ι) (z : ι → X) (x : ι → X) : ι → X :=
  fun k => if k ∈ del then z k else x k

theorem zdMap_apply (del : Finset ι) (z x : ι → X) (k : ι) :
    zdMap del z x k = if k ∈ del then z k else x k := rfl

theorem zdMap_of_mem {del : Finset ι} {k : ι} (hk : k ∈ del) (z x : ι → X) : zdMap del z x k = z k := by
  simp [zdMap, hk]

theorem zdMap_of_notMem {del : Finset ι} {k : ι} (hk : k ∉ del) (z x : ι → X) : zdMap del z x k = x k := by
  simp [zdMap, hk]

theorem measurable_zdMap [MeasurableSpace X] (del : Finset ι) (z : ι → X) : Measurable (zdMap del z) := by
  refine measurable_pi_iff.2 fun k => ?_
  by_cases hk : k ∈ del
  · simp only [zdMap, hk, ite_true]; exact measurable_const
  · simp only [zdMap, hk, ite_false]; exact measurable_pi_apply k

/-- Integrating the labels of `S` (disjoint from `del`) commutes with the `Zdel` substitution. -/
theorem lmarginal_comp_zdMap [MeasurableSpace X] (μ : ι → Measure X) (S del : Finset ι) (z : ι → X)
    (F : (ι → X) → ℝ≥0∞) (hS : ∀ k ∈ S, k ∉ del) (x : ι → X) :
    (∫⋯∫⁻_S, (fun y => F (zdMap del z y)) ∂μ) x = (∫⋯∫⁻_S, F ∂μ) (zdMap del z x) := by
  unfold lmarginal
  refine lintegral_congr fun y => ?_
  show F (zdMap del z (Function.updateFinset x S y)) = F (Function.updateFinset (zdMap del z x) S y)
  congr 1
  funext k
  by_cases hk : k ∈ S
  · have hkd : k ∉ del := hS k hk
    simp [zdMap, Function.updateFinset, hk, hkd]
  · simp [zdMap, Function.updateFinset, hk]

/-- Good/bad splitting of the product-law integral of `F ∘ zdMap` through an `S`-marginal of `F`:
the marginal is `≤ A` at good points and `≤ B` everywhere. `Good` need only be preserved by `zdMap`. -/
theorem lintegral_pi_zd_le_good_split [MeasurableSpace X] [Fintype ι] (μ : ι → Measure X) [∀ i, IsProbabilityMeasure (μ i)]
    (S del : Finset ι) (z : ι → X) {F : (ι → X) → ℝ≥0∞} (hF : Measurable F) (hS : ∀ k ∈ S, k ∉ del)
    (Good : (ι → X) → Prop) (hGood : ∀ x, Good x → Good (zdMap del z x)) (A B : ℝ≥0∞)
    (hA : ∀ x, Good x → (∫⋯∫⁻_S, F ∂μ) x ≤ A) (hB : ∀ x, (∫⋯∫⁻_S, F ∂μ) x ≤ B) :
    ∫⁻ x, F (zdMap del z x) ∂Measure.pi μ ≤ A + B * Measure.pi μ {x | ¬ Good x} :=
  lintegral_pi_le_good_split μ S (F := fun x => F (zdMap del z x)) (hF.comp (measurable_zdMap del z)) Good A B
    (fun x hx => by rw [lmarginal_comp_zdMap μ S del z F hS x]; exact hA _ (hGood x hx))
    (fun x => by rw [lmarginal_comp_zdMap μ S del z F hS x]; exact hB _)

end Generic

variable {d : ℕ}

/-- The good event of `ext` only reads labels of `ext`, so it is unchanged by the `Zdel` substitution off `ext`. -/
theorem goodEvent_zdMap {a e r₀ δ H M : ℝ} {T : ℝ≥0}
    {Zf : Icc (0 : ℝ) T → Icc (0 : ℝ) T → Phase d → Phase d} {t : ℝ} {N : ℕ} {ext del : Finset (Fin N)}
    (hed : ∀ k ∈ ext, k ∉ del) (Zfix Z : Config d N) :
    GoodEvent a e r₀ δ H M Zf t ext (zdMap del Zfix Z) ↔ GoodEvent a e r₀ δ H M Zf t ext Z := by
  have h : ∀ k ∈ ext, zdMap del Zfix Z k = Z k := fun k hk => zdMap_of_notMem (hed k hk) _ _
  have e1 : ∀ z, ∑ k ∈ ext, Jmaj N δ H (alpha d e) M r₀ Zf t z (zdMap del Zfix Z k) =
      ∑ k ∈ ext, Jmaj N δ H (alpha d e) M r₀ Zf t z (Z k) :=
    fun z => Finset.sum_congr rfl fun k hk => by rw [h k hk]
  have e2 : ∀ z, ∑ k ∈ ext, Jfar H (alpha d e) r₀ Zf t z (zdMap del Zfix Z k) =
      ∑ k ∈ ext, Jfar H (alpha d e) r₀ Zf t z (Z k) :=
    fun z => Finset.sum_congr rfl fun k hk => by rw [h k hk]
  unfold GoodEvent
  simp only [e1, e2]

open Classical in
/-- The `zdMap` is the `Zdel` lambda of the frozen `retain` clause (instance check). -/
theorem zdMap_eq_frozen {N : ℕ} (del : Finset (Fin N)) (Zfix Z : Config d N) :
    zdMap del Zfix Z = fun k => if k ∈ del then Zfix k else Z k := rfl

open Classical in
/-- The frozen `retain` clause: `Tfine` at the `Zdel` lambda `fun k => if k ∈ del then Zfix k else Z k` is the sum over
`keep` of the pair terms `tPair` at `zdMap del Zfix Z` (the form the G5-T chain bounds). -/
theorem Tfine_zd_eq_sum_tPair (K : Pos d → Pos d) (χ : Pos d → ℝ) (ψ : ℝ → ℝ)
    (r₀ M δ H α r b h u₀ t : ℝ) (f : ℝ → Phase d → ℝ) (a₀ : Phase d → ℝ) {T : ℝ≥0}
    (Zf : Icc (0 : ℝ) T → Icc (0 : ℝ) T → Phase d → Phase d) {N : ℕ}
    (keep src del : Finset (Fin N)) (ξ : ℝ → ℝ) (Zfix Z : Config d N) :
    Tfine K χ ψ r₀ M δ H α r b h u₀ t f a₀ Zf keep src ξ (fun k => if k ∈ del then Zfix k else Z k) =
      ∑ i ∈ keep, ∑ j ∈ keep.filter (fun j => j ≠ i),
        tPair K χ ψ r₀ M δ H α r b h u₀ t f a₀ Zf src ξ (zdMap del Zfix Z) i j :=
  Tfine_eq_sum_tPair K χ ψ r₀ M δ H α r b h u₀ t f a₀ Zf keep src ξ (zdMap del Zfix Z)

end KineticRiesz.Impl.LaneM.Grad
