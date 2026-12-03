import Mathlib
import TerminalFieldCoulomb.Hierarchy.MarkedBounded
import TerminalFieldCoulomb.Hierarchy.FlowC2
import TerminalFieldCoulomb.Hierarchy.ParamDeriv
import TerminalFieldCoulomb.Hierarchy.ZetaFlowC2
import TerminalFieldCoulomb.Hierarchy.PhaseDeriv

/-!
# `C²` regularity of the marked marginals `H_k` with bounds uniform in time (`hier_smooth_regularity`, A37 (1b), items (a), (1a)-support)

Source (the corresponding source passage): the density given the noise history is the transported initial density, bounded
with its phase derivatives and supported in boxes of deterministic volume; hence the marginals
`H_k` over the omitted labels are `C²` in the retained variables, with first and second derivatives
bounded uniformly for `t ≤ T`.

* `markSplitL`: the splitting `markSplit` as a continuous linear equivalence;
* `expect_contDiff_two_dom`: differentiation under an integral with integrable dominating bounds;
* `contDiff_two_comp_affine_bounds`: composition with an affine map;
* `marginal_stage1`: the omitted-label integral of a `C²` function supported in a box.
-/

set_option linter.unusedSectionVars false

namespace TerminalFieldCoulomb.Hierarchy

open Set Function Filter Topology MeasureTheory Metric
open scoped ENNReal NNReal
open TerminalFieldCoulomb.Existence TerminalFieldCoulomb.Potential TerminalFieldCoulomb.Glassey

variable (k m : ℕ)

theorem markSplit_add (z z' : PS (k + m)) :
    markSplit k m (z + z') = markSplit k m z + markSplit k m z' := by
  refine Prod.ext (funext fun j => ?_) (funext fun j => ?_)
  · simp [markSplit, splitEquiv_apply_fst, labelEquiv_apply]
  · simp [markSplit, splitEquiv_apply_snd, labelEquiv_apply]

theorem markSplit_smul (c : ℝ) (z : PS (k + m)) :
    markSplit k m (c • z) = c • markSplit k m z := by
  refine Prod.ext (funext fun j => ?_) (funext fun j => ?_)
  · simp [markSplit, splitEquiv_apply_fst, labelEquiv_apply]
  · simp [markSplit, splitEquiv_apply_snd, labelEquiv_apply]

/-- The splitting `markSplit` as a continuous linear equivalence. -/
noncomputable def markSplitL : PS (k + m) ≃L[ℝ] (Fin k → Phase1) × (Fin m → Phase1) :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := markSplit k m
      map_add' := markSplit_add k m
      map_smul' := fun c z => markSplit_smul k m c z
      invFun := (markSplit k m).symm
      left_inv := (markSplit k m).symm_apply_apply
      right_inv := (markSplit k m).apply_symm_apply }

theorem markSplitL_apply (z : PS (k + m)) : markSplitL k m z = markSplit k m z := rfl

theorem markSplitL_symm_apply (q : (Fin k → Phase1) × (Fin m → Phase1)) :
    (markSplitL k m).symm q = (markSplit k m).symm q := rfl


section ExpectationDom

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

theorem norm_integral_le_of_integrable_bound {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {F : Ω → E} {b : Ω → ℝ} (hb : Integrable b P) (h : ∀ ω, ‖F ω‖ ≤ b ω) :
    ‖∫ ω, F ω ∂P‖ ≤ ∫ ω, b ω ∂P :=
  norm_integral_le_of_norm_le hb (Eventually.of_forall h)

/-- **Expectation of a `C²` random function with integrable dominating bounds** (generalisation
of `expect_contDiff_two` to an arbitrary measure and ω-dependent integrable bounds
`‖g ω z‖ ≤ b₀ ω`, `‖Dg ω z‖ ≤ b₁ ω`, `‖D²g ω z‖ ≤ b₂ ω` uniform in `z`). -/
theorem expect_contDiff_two_dom [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]
    [MeasurableSpace (X →L[ℝ] ℝ)] [BorelSpace (X →L[ℝ] ℝ)]
    [MeasurableSpace (X →L[ℝ] (X →L[ℝ] ℝ))] [BorelSpace (X →L[ℝ] (X →L[ℝ] ℝ))]
    {g : Ω → X → ℝ} (hm : Measurable fun p : Ω × X => g p.1 p.2)
    (hC : ∀ ω, ContDiff ℝ 2 (g ω)) {b₀ b₁ b₂ : Ω → ℝ} (hb₀ : Integrable b₀ P)
    (hb₁ : Integrable b₁ P) (hb₂ : Integrable b₂ P) (h0 : ∀ ω z, ‖g ω z‖ ≤ b₀ ω)
    (h1 : ∀ ω z, ‖fderiv ℝ (g ω) z‖ ≤ b₁ ω)
    (h2 : ∀ ω z, ‖fderiv ℝ (fderiv ℝ (g ω)) z‖ ≤ b₂ ω) :
    ContDiff ℝ 2 (fun z => ∫ ω, g ω z ∂P) ∧
      (∀ z, fderiv ℝ (fun z => ∫ ω, g ω z ∂P) z = ∫ ω, fderiv ℝ (g ω) z ∂P) ∧
      (∀ z, fderiv ℝ (fderiv ℝ (fun z => ∫ ω, g ω z ∂P)) z =
        ∫ ω, fderiv ℝ (fderiv ℝ (g ω)) z ∂P) ∧
      (∀ z, ‖fderiv ℝ (fun z => ∫ ω, g ω z ∂P) z‖ ≤ ∫ ω, b₁ ω ∂P) ∧
      (∀ z, ‖fderiv ℝ (fderiv ℝ (fun z => ∫ ω, g ω z ∂P)) z‖ ≤ ∫ ω, b₂ ω ∂P) := by
  have hd1 : ∀ ω z, DifferentiableAt ℝ (g ω) z := fun ω z =>
    ((hC ω).differentiable (by norm_num)) z
  have hC1 : ∀ ω, ContDiff ℝ 1 (fderiv ℝ (g ω)) := fun ω =>
    (hC ω).fderiv_right (m := 1) (by norm_num)
  have hd2 : ∀ ω z, DifferentiableAt ℝ (fderiv ℝ (g ω)) z := fun ω z =>
    ((hC1 ω).differentiable (by norm_num)) z
  have m0 : ∀ z, Measurable fun ω => g ω z := fun z => hm.comp (measurable_id.prodMk measurable_const)
  have mj1 : Measurable fun p : Ω × X => fderiv ℝ (g p.1) p.2 := measurable_fderiv_joint hm hd1
  have m1 : ∀ z, Measurable fun ω => fderiv ℝ (g ω) z := fun z =>
    mj1.comp (measurable_id.prodMk measurable_const)
  have mj2 : Measurable fun p : Ω × X => fderiv ℝ (fderiv ℝ (g p.1)) p.2 :=
    measurable_fderiv_joint (Φ := fun ω => fderiv ℝ (g ω)) mj1 hd2
  have m2 : ∀ z, Measurable fun ω => fderiv ℝ (fderiv ℝ (g ω)) z := fun z =>
    mj2.comp (measurable_id.prodMk measurable_const)
  have i0 : ∀ z, Integrable (fun ω => g ω z) P := fun z =>
    Integrable.mono' hb₀ (m0 z).aestronglyMeasurable (Eventually.of_forall (h0 · z))
  have i1 : ∀ z, Integrable (fun ω => fderiv ℝ (g ω) z) P := fun z =>
    Integrable.mono' hb₁ (m1 z).aestronglyMeasurable (Eventually.of_forall (h1 · z))
  have D1 : ∀ z, HasFDerivAt (fun z => ∫ ω, g ω z ∂P) (∫ ω, fderiv ℝ (g ω) z ∂P) z := fun z =>
    hasFDerivAt_integral_of_dominated_of_fderiv_le (s := Set.univ) (bound := b₁)
      Filter.univ_mem (Eventually.of_forall fun z => (m0 z).aestronglyMeasurable) (i0 z)
      (m1 z).aestronglyMeasurable (Eventually.of_forall fun ω x _ => h1 ω x) hb₁
      (Eventually.of_forall fun ω x _ => (hd1 ω x).hasFDerivAt)
  have D2 : ∀ z, HasFDerivAt (fun z => ∫ ω, fderiv ℝ (g ω) z ∂P)
      (∫ ω, fderiv ℝ (fderiv ℝ (g ω)) z ∂P) z := fun z =>
    hasFDerivAt_integral_of_dominated_of_fderiv_le (s := Set.univ) (bound := b₂)
      Filter.univ_mem (Eventually.of_forall fun z => (m1 z).aestronglyMeasurable) (i1 z)
      (m2 z).aestronglyMeasurable (Eventually.of_forall fun ω x _ => h2 ω x) hb₂
      (Eventually.of_forall fun ω x _ => (hd2 ω x).hasFDerivAt)
  have f1 : fderiv ℝ (fun z => ∫ ω, g ω z ∂P) = fun z => ∫ ω, fderiv ℝ (g ω) z ∂P :=
    funext fun z => (D1 z).fderiv
  have f2 : ∀ z, fderiv ℝ (fderiv ℝ (fun z => ∫ ω, g ω z ∂P)) z =
      ∫ ω, fderiv ℝ (fderiv ℝ (g ω)) z ∂P := fun z => by rw [f1]; exact (D2 z).fderiv
  have cont2 : Continuous fun z => ∫ ω, fderiv ℝ (fderiv ℝ (g ω)) z ∂P := by
    refine continuous_of_dominated (bound := b₂) (fun z => (m2 z).aestronglyMeasurable)
      (fun z => Eventually.of_forall fun ω => h2 ω z) hb₂ (Eventually.of_forall fun ω => ?_)
    exact ((hC1 ω).continuous_fderiv (by norm_num))
  refine ⟨?_, fun z => by rw [f1], f2, fun z => ?_, fun z => ?_⟩
  · refine (contDiff_succ_iff_fderiv (n := 1)).2 ⟨fun z => (D1 z).differentiableAt, by simp, ?_⟩
    rw [f1]
    refine contDiff_one_iff_fderiv.2 ⟨fun z => (D2 z).differentiableAt, ?_⟩
    have : fderiv ℝ (fun z => ∫ ω, fderiv ℝ (g ω) z ∂P) =
        fun z => ∫ ω, fderiv ℝ (fderiv ℝ (g ω)) z ∂P := funext fun z => (D2 z).fderiv
    rw [this]; exact cont2
  · rw [f1]; exact norm_integral_le_of_integrable_bound hb₁ (h1 · z)
  · rw [f2]; exact norm_integral_le_of_integrable_bound hb₂ (h2 · z)

end ExpectationDom


/-- Composition with an affine map: `φ x = f (ℓ x + c)` is `C²` with `‖Dφ‖ ≤ b₁‖ℓ‖`,
`‖D²φ‖ ≤ b₂‖ℓ‖²`. -/
theorem contDiff_two_comp_affine_bounds {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : F → ℝ} (hf : ContDiff ℝ 2 f)
    (ℓ : E →L[ℝ] F) (c : F) {b₁ b₂ : ℝ} (h1 : ∀ y, ‖fderiv ℝ f y‖ ≤ b₁)
    (h2 : ∀ y, ‖fderiv ℝ (fderiv ℝ f) y‖ ≤ b₂) :
    ContDiff ℝ 2 (fun x => f (ℓ x + c)) ∧ (∀ x, ‖fderiv ℝ (fun x => f (ℓ x + c)) x‖ ≤ b₁ * ‖ℓ‖) ∧
      ∀ x, ‖fderiv ℝ (fderiv ℝ (fun x => f (ℓ x + c))) x‖ ≤ b₂ * ‖ℓ‖ * ‖ℓ‖ := by
  have hfd : Differentiable ℝ f := hf.differentiable (by norm_num)
  have hf1 : ContDiff ℝ 1 (fderiv ℝ f) := hf.fderiv_right (m := 1) (by norm_num)
  have hf1d : Differentiable ℝ (fderiv ℝ f) := hf1.differentiable (by norm_num)
  have hb₂ : 0 ≤ b₂ := (norm_nonneg (fderiv ℝ (fderiv ℝ f) 0)).trans (h2 0)
  have hl0 : 0 ≤ ‖ℓ‖ := norm_nonneg _
  have haff : ContDiff ℝ 2 (fun x : E => ℓ x + c) := ℓ.contDiff.add contDiff_const
  have hd : fderiv ℝ (fun x => f (ℓ x + c)) = fun x => (fderiv ℝ f (ℓ x + c)).comp ℓ := by
    funext x
    have := (hfd (ℓ x + c)).hasFDerivAt.comp x (ℓ.hasFDerivAt.add_const c)
    exact this.fderiv
  refine ⟨hf.comp haff, fun x => ?_, fun x => ?_⟩
  · rw [hd]
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_mul (h1 _) le_rfl hl0 ((norm_nonneg (fderiv ℝ f 0)).trans (h1 0)))
  · have hGL : LipschitzWith (Real.toNNReal b₂) (fderiv ℝ f) :=
      lipschitzWith_of_hasFDerivAt_bound (fun z => (hf1d z).hasFDerivAt) h2
    have hK : 0 ≤ b₂ * ‖ℓ‖ * ‖ℓ‖ := by positivity
    have hHL : LipschitzWith (Real.toNNReal (b₂ * ‖ℓ‖ * ‖ℓ‖))
        (fun x => (fderiv ℝ f (ℓ x + c)).comp ℓ) := by
      refine LipschitzWith.of_dist_le_mul fun x x' => ?_
      rw [Real.coe_toNNReal _ hK, dist_eq_norm, dist_eq_norm]
      have e : (fderiv ℝ f (ℓ x + c)).comp ℓ - (fderiv ℝ f (ℓ x' + c)).comp ℓ =
          (fderiv ℝ f (ℓ x + c) - fderiv ℝ f (ℓ x' + c)).comp ℓ := by ext v; simp
      rw [e]
      refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
      have h3 := hGL.dist_le_mul (ℓ x + c) (ℓ x' + c)
      rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal _ hb₂] at h3
      have h4 : ‖ℓ x + c - (ℓ x' + c)‖ ≤ ‖ℓ‖ * ‖x - x'‖ := by
        have : ℓ x + c - (ℓ x' + c) = ℓ (x - x') := by simp
        rw [this]; exact ℓ.le_opNorm _
      calc ‖fderiv ℝ f (ℓ x + c) - fderiv ℝ f (ℓ x' + c)‖ * ‖ℓ‖
          ≤ (b₂ * (‖ℓ‖ * ‖x - x'‖)) * ‖ℓ‖ :=
            mul_le_mul (h3.trans (mul_le_mul_of_nonneg_left h4 hb₂)) le_rfl hl0 (by positivity)
        _ = b₂ * ‖ℓ‖ * ‖ℓ‖ * ‖x - x'‖ := by ring
    rw [hd]
    have := norm_fderiv_le_of_lipschitz ℝ hHL (x₀ := x)
    rwa [Real.coe_toNNReal _ hK] at this



section Stage1

variable (k m : ℕ)

/-- Embedding of the retained labels: `Zk ↦ markSplit⁻¹ (Zk, 0)`. -/
noncomputable def markEmbed : (Fin k → Phase1) →L[ℝ] PS (k + m) :=
  ((markSplitL k m).symm : _ →L[ℝ] _).comp (ContinuousLinearMap.inl ℝ _ (Fin m → Phase1))

theorem markSplit_symm_eq (Zk : Fin k → Phase1) (Z' : Fin m → Phase1) :
    (markSplit k m).symm (Zk, Z') = markEmbed k m Zk + (markSplit k m).symm (0, Z') := by
  have : (Zk, Z') = ((Zk, (0 : Fin m → Phase1)) + ((0 : Fin k → Phase1), Z')) := by simp
  rw [← markSplitL_symm_apply, this, map_add]
  rfl

variable {k m}

/-- **Omitted-label integral of a `C²` function supported in a box** (stage 1 of the `C²`
regularity of `H_k`). -/
theorem marginal_stage1 {g : PS (k + m) → ℝ} (hg : ContDiff ℝ 2 g) {a₀ a₁ a₂ : ℝ}
    (h0 : ∀ z, ‖g z‖ ≤ a₀) (h1 : ∀ z, ‖fderiv ℝ g z‖ ≤ a₁)
    (h2 : ∀ z, ‖fderiv ℝ (fderiv ℝ g) z‖ ≤ a₂) {S : Set (Fin m → Phase1)}
    (hS : MeasurableSet S) (hSf : volume S < ∞)
    (hbox : ∀ Zk Z', g ((markSplit k m).symm (Zk, Z')) ≠ 0 → Z' ∈ S)
    {u : (Fin m → Phase1) → ℝ} (hu : Measurable u) {cu : ℝ} (hucu : ∀ Z', |u Z'| ≤ cu) :
    ContDiff ℝ 2 (fun Zk => ∫ Z', g ((markSplit k m).symm (Zk, Z')) * u Z') ∧
      (∀ Zk, ‖∫ Z', g ((markSplit k m).symm (Zk, Z')) * u Z'‖ ≤ a₀ * cu * (volume S).toReal) ∧
      (∀ Zk, ‖fderiv ℝ (fun Zk => ∫ Z', g ((markSplit k m).symm (Zk, Z')) * u Z') Zk‖ ≤
        a₁ * ‖markEmbed k m‖ * cu * (volume S).toReal) ∧
      (∀ Zk, ‖fderiv ℝ (fderiv ℝ (fun Zk => ∫ Z', g ((markSplit k m).symm (Zk, Z')) * u Z')) Zk‖ ≤
        a₂ * ‖markEmbed k m‖ * ‖markEmbed k m‖ * cu * (volume S).toReal) := by
  have hc0 : 0 ≤ cu := (abs_nonneg _).trans (hucu 0)
  have ha₀ : 0 ≤ a₀ := (norm_nonneg (g 0)).trans (h0 0)
  have ha₁ : 0 ≤ a₁ := (norm_nonneg (fderiv ℝ g 0)).trans (h1 0)
  have ha₂ : 0 ≤ a₂ := (norm_nonneg (fderiv ℝ (fderiv ℝ g) 0)).trans (h2 0)
  set ℓ := markEmbed k m with hℓ
  set f : (Fin m → Phase1) → (Fin k → Phase1) → ℝ := fun Z' Zk =>
    g ((markSplit k m).symm (Zk, Z')) * u Z' with hf
  have hrw : ∀ Z' Zk, (markSplit k m).symm (Zk, Z') = ℓ Zk + (markSplit k m).symm (0, Z') :=
    fun Z' Zk => markSplit_symm_eq k m Zk Z'
  have hcomp : ∀ Z', ContDiff ℝ 2 (fun Zk => g (ℓ Zk + (markSplit k m).symm (0, Z'))) ∧
      (∀ Zk, ‖fderiv ℝ (fun Zk => g (ℓ Zk + (markSplit k m).symm (0, Z'))) Zk‖ ≤ a₁ * ‖ℓ‖) ∧
      ∀ Zk, ‖fderiv ℝ (fderiv ℝ (fun Zk => g (ℓ Zk + (markSplit k m).symm (0, Z')))) Zk‖ ≤
        a₂ * ‖ℓ‖ * ‖ℓ‖ := fun Z' =>
    contDiff_two_comp_affine_bounds hg ℓ _ h1 h2
  have hfe : ∀ Z', f Z' = fun Zk => g (ℓ Zk + (markSplit k m).symm (0, Z')) * u Z' := fun Z' => by
    funext Zk; show g _ * u Z' = _; rw [hrw]
  have hfC : ∀ Z', ContDiff ℝ 2 (f Z') := fun Z' => by
    rw [hfe]; exact (hcomp Z').1.mul contDiff_const
  have hd1 : ∀ Z' Zk, fderiv ℝ (f Z') Zk =
      u Z' • fderiv ℝ (fun Zk => g (ℓ Zk + (markSplit k m).symm (0, Z'))) Zk := fun Z' Zk => by
    rw [hfe]
    exact fderiv_mul_const (((hcomp Z').1.differentiable (by norm_num)) Zk) _
  have hd2 : ∀ Z', fderiv ℝ (fderiv ℝ (f Z')) = fun Zk =>
      u Z' • fderiv ℝ (fderiv ℝ (fun Zk => g (ℓ Zk + (markSplit k m).symm (0, Z')))) Zk := by
    intro Z'
    have : fderiv ℝ (f Z') = fun Zk => u Z' • fderiv ℝ (fun Zk => g (ℓ Zk + (markSplit k m).symm (0, Z'))) Zk :=
      funext (hd1 Z')
    rw [this]
    funext Zk
    have hC1 : ContDiff ℝ 1 (fderiv ℝ (fun Zk => g (ℓ Zk + (markSplit k m).symm (0, Z')))) :=
      (hcomp Z').1.fderiv_right (m := 1) (by norm_num)
    exact fderiv_const_smul ((hC1.differentiable (by norm_num)) Zk) (u Z')
  have hzero : ∀ Z' ∉ S, f Z' = fun _ => 0 := by
    intro Z' hZ'
    funext Zk
    by_contra hne
    apply hZ'
    refine hbox Zk Z' fun hg0 => hne ?_
    simp [hf, hg0]
  set ind : (Fin m → Phase1) → ℝ := fun Z' => S.indicator (fun _ => (1 : ℝ)) Z' with hind
  have hindint : Integrable ind volume :=
    (integrable_indicator_iff hS).2 (integrableOn_const hSf.ne)
  have hb0 : ∀ Z' Zk, ‖f Z' Zk‖ ≤ (a₀ * cu) * ind Z' := by
    intro Z' Zk
    by_cases hZ : Z' ∈ S
    · simp only [hind, indicator_of_mem hZ, mul_one]
      simp only [hf, norm_mul]
      exact mul_le_mul (h0 _) (by simpa using hucu Z') (norm_nonneg _) ha₀
    · simp [hind, indicator_of_notMem hZ, hzero Z' hZ]
  have hb1 : ∀ Z' Zk, ‖fderiv ℝ (f Z') Zk‖ ≤ (a₁ * ‖ℓ‖ * cu) * ind Z' := by
    intro Z' Zk
    by_cases hZ : Z' ∈ S
    · simp only [hind, indicator_of_mem hZ, mul_one]
      rw [hd1]
      refine (ContinuousLinearMap.opNorm_smul_le _ _).trans ?_
      rw [Real.norm_eq_abs]
      calc |u Z'| * ‖fderiv ℝ (fun Zk => g (ℓ Zk + (markSplit k m).symm (0, Z'))) Zk‖
          ≤ cu * (a₁ * ‖ℓ‖) := mul_le_mul (hucu Z') ((hcomp Z').2.1 Zk) (norm_nonneg _) hc0
        _ = a₁ * ‖ℓ‖ * cu := by ring
    · rw [hzero Z' hZ]; simp [hind, indicator_of_notMem hZ]
  have hb2 : ∀ Z' Zk, ‖fderiv ℝ (fderiv ℝ (f Z')) Zk‖ ≤ (a₂ * ‖ℓ‖ * ‖ℓ‖ * cu) * ind Z' := by
    intro Z' Zk
    by_cases hZ : Z' ∈ S
    · simp only [hind, indicator_of_mem hZ, mul_one]
      rw [hd2]
      show ‖u Z' • fderiv ℝ (fderiv ℝ (fun Zk => g (ℓ Zk + (markSplit k m).symm (0, Z')))) Zk‖ ≤ _
      refine (ContinuousLinearMap.opNorm_smul_le _ _).trans ?_
      rw [Real.norm_eq_abs]
      calc |u Z'| * ‖fderiv ℝ (fderiv ℝ (fun Zk => g (ℓ Zk + (markSplit k m).symm (0, Z')))) Zk‖
          ≤ cu * (a₂ * ‖ℓ‖ * ‖ℓ‖) := mul_le_mul (hucu Z') ((hcomp Z').2.2 Zk) (ContinuousLinearMap.opNorm_nonneg _) hc0
        _ = a₂ * ‖ℓ‖ * ‖ℓ‖ * cu := by ring
    · rw [hzero Z' hZ]; simp [hind, indicator_of_notMem hZ]
      exact ContinuousLinearMap.opNorm_zero.le
  have hm : Measurable fun p : (Fin m → Phase1) × (Fin k → Phase1) => f p.1 p.2 := by
    have : Measurable fun p : (Fin m → Phase1) × (Fin k → Phase1) =>
        g ((markSplit k m).symm (p.2, p.1)) :=
      hg.continuous.measurable.comp ((markSplit k m).symm.measurable.comp
        (measurable_snd.prodMk measurable_fst))
    exact this.mul (hu.comp measurable_fst)
  have key := expect_contDiff_two_dom (P := (volume : Measure (Fin m → Phase1))) hm hfC
    (b₀ := fun Z' => (a₀ * cu) * ind Z') (b₁ := fun Z' => (a₁ * ‖ℓ‖ * cu) * ind Z')
    (b₂ := fun Z' => (a₂ * ‖ℓ‖ * ‖ℓ‖ * cu) * ind Z') (hindint.const_mul _) (hindint.const_mul _)
    (hindint.const_mul _) hb0 hb1 hb2
  have hvolI : ∫ Z', ind Z' = (volume S).toReal := by
    simp only [hind]
    rw [integral_indicator_const _ hS]; simp [Measure.real]
  obtain ⟨k1, -, -, k4, k5⟩ := key
  refine ⟨k1, fun Zk => ?_, fun Zk => ?_, fun Zk => ?_⟩
  · refine (norm_integral_le_of_norm_le (hindint.const_mul (a₀ * cu))
      (Eventually.of_forall fun Z' => hb0 Z' Zk)).trans ?_
    rw [integral_const_mul, hvolI]
  · refine (k4 Zk).trans ?_
    rw [integral_const_mul, hvolI]
  · refine (k5 Zk).trans ?_
    rw [integral_const_mul, hvolI]

end Stage1


section Unif

variable {N : ℕ} {ψ : Space → ℝ} {ξ : ℝ → ℝ}

/-- **Support box uniform in `t ≤ T`** (A37 (1b); the corresponding source passage): the box radius of
`zetaAux_support_box_of_bounded`, with the force bound taken on `[0, T]`, serves every `t ∈ [0, T]`. -/
theorem zetaAux_support_box_unif (hψ : IsRadialMollifier ψ) (hξ : IsClipProfile ξ)
    {ζ a : ℝ} (hζ : 0 < ζ) (ha : 0 < a) {b : ℝ → ℝ} (hb : Continuous b) (hbpos : ∀ s, 0 < b s)
    {E : ℝ → Space → Space} (hE : IsLipSpaceField E) {M : ℝ} (hEM : ∀ s x, ‖E s x‖ ≤ M)
    (ν : ℝ) {T R : ℝ} (hT : 0 ≤ T) (hR : 0 ≤ R) :
    ∃ ρ : ℝ, 0 ≤ ρ ∧ ∀ {t : ℝ}, t ∈ Icc 0 T → ∀ {w : ℝ≥0 → Fin N × Fin 3 → ℝ}, Continuous w →
      w 0 = 0 → ∀ (Ψ : PS N ≃ₜ PS N),
      (∀ y, Ψ (HRS.picardLim (zetaAuxDrift ψ ξ ζ a b E N) (noiseVec N ν) w y t) = y) →
      ∀ {G₀ : PS N → ℝ}, (∀ y, G₀ y ≠ 0 → ‖y‖ ≤ R) → ∀ {z : PS N}, G₀ (Ψ z) ≠ 0 →
        ‖z.2 - noiseVel ν w t‖ ≤ ρ ∧ ‖z.1 - ∫ s in Icc 0 t, noiseVel ν w s‖ ≤ ρ := by
  obtain ⟨C, hC0, hC⟩ := exists_bound_zetaAuxForce hψ hξ
  obtain ⟨B, hB⟩ := (isCompact_Icc : IsCompact (Icc (0 : ℝ) T)).exists_bound_of_continuousOn
    hb.continuousOn
  set CF := C * ((ζ ^ 2)⁻¹ + (a ^ 2)⁻¹) + M + 2 * B with hCF
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hEM 0 0)
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0 ⟨le_rfl, hT⟩)
  have hCF0 : 0 ≤ CF := by positivity
  have hF : ∀ s ∈ Icc 0 T, ∀ x : Cfg N,
      ‖(fun i => zetaAuxForce ψ ξ ζ a b E N s x i)‖ ≤ CF := by
    intro s hs x
    refine (pi_norm_le_iff_of_nonneg hCF0).2 fun i =>
      (hC ζ a hζ ha b E M hEM N s (hbpos s) x i).trans ?_
    have : b s ≤ B := (le_abs_self _).trans (by simpa [Real.norm_eq_abs] using hB s hs)
    rw [hCF]; linarith
  refine ⟨R + T * R + CF * T + CF * T * T, by positivity, fun {t} ht {w} hw hw0 Ψ hΨ G₀ hsupp z hz => ?_⟩
  obtain ⟨h1, h2⟩ := zetaAux_transported_support_box hψ hξ hζ ha hb hbpos hE hw hw0 ht.1
    (fun s hs x => hF s ⟨hs.1, hs.2.trans ht.2⟩ x) Ψ hΨ hsupp hz
  have e1 : 0 ≤ t * R := by have := ht.1; positivity
  have e2 : t * R ≤ T * R := mul_le_mul_of_nonneg_right ht.2 hR
  have e3 : CF * t ≤ CF * T := mul_le_mul_of_nonneg_left ht.2 hCF0
  have e4 : CF * t * t ≤ CF * T * T :=
    mul_le_mul (mul_le_mul_of_nonneg_left ht.2 hCF0) ht.2 ht.1 (by positivity)
  have e5 : 0 ≤ CF * T := by positivity
  have e6 : 0 ≤ CF * t := by have := ht.1; positivity
  have e7 : 0 ≤ CF * T * T := by positivity
  have e8 : 0 ≤ T * R := by positivity
  exact ⟨by linarith, by linarith⟩

end Unif


section Stage1Box

variable {k m : ℕ}

/-- **Stage 1 for a function supported in a translated box of radius `ρ`**: the bounds depend on
the box only through the deterministic volume `((V_ρ)²)^m`. -/
theorem marginal_stage1_box {g : PS (k + m) → ℝ} (hg : ContDiff ℝ 2 g) {a₀ a₁ a₂ : ℝ}
    (h0 : ∀ z, ‖g z‖ ≤ a₀) (h1 : ∀ z, ‖fderiv ℝ g z‖ ≤ a₁)
    (h2 : ∀ z, ‖fderiv ℝ (fderiv ℝ g) z‖ ≤ a₂) {ρ : ℝ} (a c : Cfg (k + m))
    (hbox : ∀ z, g z ≠ 0 → ‖z.2 - a‖ ≤ ρ ∧ ‖z.1 - c‖ ≤ ρ)
    {u : (Fin m → Phase1) → ℝ} (hu : Measurable u) {cu : ℝ} (hucu : ∀ Z', |u Z'| ≤ cu) :
    ContDiff ℝ 2 (fun Zk => ∫ Z', g ((markSplit k m).symm (Zk, Z')) * u Z') ∧
      (∀ Zk, ‖∫ Z', g ((markSplit k m).symm (Zk, Z')) * u Z'‖ ≤
        a₀ * cu * (((volume (closedBall (0 : Space) ρ)) * volume (closedBall (0 : Space) ρ)) ^ m).toReal) ∧
      (∀ Zk, ‖fderiv ℝ (fun Zk => ∫ Z', g ((markSplit k m).symm (Zk, Z')) * u Z') Zk‖ ≤
        a₁ * ‖markEmbed k m‖ * cu *
          (((volume (closedBall (0 : Space) ρ)) * volume (closedBall (0 : Space) ρ)) ^ m).toReal) ∧
      (∀ Zk, ‖fderiv ℝ (fderiv ℝ (fun Zk => ∫ Z', g ((markSplit k m).symm (Zk, Z')) * u Z')) Zk‖ ≤
        a₂ * ‖markEmbed k m‖ * ‖markEmbed k m‖ * cu *
          (((volume (closedBall (0 : Space) ρ)) * volume (closedBall (0 : Space) ρ)) ^ m).toReal) ∧
      (∀ Zk, Integrable (fun Z' => g ((markSplit k m).symm (Zk, Z')) * u Z')) ∧
      (∀ Zk, ∫ Z', ‖g ((markSplit k m).symm (Zk, Z')) * u Z'‖ ≤
        a₀ * cu * (((volume (closedBall (0 : Space) ρ)) * volume (closedBall (0 : Space) ρ)) ^ m).toReal) := by
  have := sigmaFinite_volume_pi m
  set V : ℝ≥0∞ := volume (closedBall (0 : Space) ρ) with hV
  have hVfin : V < ∞ := measure_closedBall_lt_top
  set S : Set (Fin m → Phase1) := Set.pi univ fun j =>
    closedBall (c (Fin.natAdd k j)) ρ ×ˢ closedBall (a (Fin.natAdd k j)) ρ with hS
  have hSm : MeasurableSet S :=
    MeasurableSet.univ_pi fun j => measurableSet_closedBall.prod measurableSet_closedBall
  have hSvol : volume S ≤ (V * V) ^ m := by
    rw [hS, volume_pi, Measure.pi_pi]
    calc ∏ j : Fin m, volume (closedBall (c (Fin.natAdd k j)) ρ ×ˢ closedBall (a (Fin.natAdd k j)) ρ)
        = ∏ _j : Fin m, (V * V) := by
          refine Finset.prod_congr rfl fun j _ => ?_
          rw [Measure.volume_eq_prod, Measure.prod_prod,
            Measure.addHaar_closedBall_center volume (c (Fin.natAdd k j)) ρ,
            Measure.addHaar_closedBall_center volume (a (Fin.natAdd k j)) ρ]
      _ ≤ (V * V) ^ m := by simp
  have hfin : (V * V) ^ m < ∞ := ENNReal.pow_lt_top (ENNReal.mul_lt_top hVfin hVfin)
  have hbx : ∀ Zk Z', g ((markSplit k m).symm (Zk, Z')) ≠ 0 → Z' ∈ S := by
    intro Zk Z' hne
    obtain ⟨h1', h2'⟩ := hbox _ hne
    refine mem_univ_pi.2 fun j => ?_
    obtain ⟨hp, hv⟩ := markSplit_symm_snd_pos k m Zk Z' j
    refine ⟨?_, ?_⟩
    · show (Z' j).1 ∈ closedBall (c (Fin.natAdd k j)) ρ
      rw [mem_closedBall, dist_eq_norm, ← hp]
      exact (norm_le_pi_norm _ (Fin.natAdd k j)).trans h2'
    · show (Z' j).2 ∈ closedBall (a (Fin.natAdd k j)) ρ
      rw [mem_closedBall, dist_eq_norm, ← hv]
      exact (norm_le_pi_norm _ (Fin.natAdd k j)).trans h1'
  have hc0 : 0 ≤ cu := (abs_nonneg _).trans (hucu 0)
  have ha₀ : 0 ≤ a₀ := (norm_nonneg (g 0)).trans (h0 0)
  have ha₁ : 0 ≤ a₁ := (norm_nonneg (fderiv ℝ g 0)).trans (h1 0)
  have ha₂ : 0 ≤ a₂ := (norm_nonneg (fderiv ℝ (fderiv ℝ g) 0)).trans (h2 0)
  have hvr : (volume S).toReal ≤ ((V * V) ^ m).toReal := ENNReal.toReal_mono hfin.ne hSvol
  obtain ⟨k1, k2, k3, k4⟩ := marginal_stage1 hg h0 h1 h2 hSm
    (lt_of_le_of_lt hSvol hfin) hbx hu hucu
  have hl : 0 ≤ ‖markEmbed k m‖ := norm_nonneg _
  have hind : Integrable (S.indicator fun _ => (1 : ℝ)) volume :=
    (integrable_indicator_iff hSm).2 (integrableOn_const (lt_of_le_of_lt hSvol hfin).ne)
  have hpt : ∀ Zk Z', ‖g ((markSplit k m).symm (Zk, Z')) * u Z'‖ ≤
      (a₀ * cu) * S.indicator (fun _ => (1 : ℝ)) Z' := by
    intro Zk Z'
    by_cases hZ : Z' ∈ S
    · rw [indicator_of_mem hZ, mul_one, norm_mul]
      exact mul_le_mul (h0 _) (by simpa using hucu Z') (norm_nonneg _) ha₀
    · have : g ((markSplit k m).symm (Zk, Z')) = 0 := by
        by_contra hne; exact hZ (hbx Zk Z' hne)
      rw [this, zero_mul, norm_zero]
      exact mul_nonneg (mul_nonneg ha₀ hc0) (indicator_nonneg (fun _ _ => zero_le_one) _)
  have hmeas : ∀ Zk, Measurable fun Z' => g ((markSplit k m).symm (Zk, Z')) * u Z' := fun Zk =>
    (hg.continuous.measurable.comp ((markSplit k m).symm.measurable.comp
      (measurable_const.prodMk measurable_id))).mul hu
  have hintg : ∀ Zk, Integrable (fun Z' => g ((markSplit k m).symm (Zk, Z')) * u Z') := fun Zk =>
    Integrable.mono' (hind.const_mul (a₀ * cu)) (hmeas Zk).aestronglyMeasurable
      (Eventually.of_forall (hpt Zk))
  have hvolI : ∫ Z', S.indicator (fun _ => (1 : ℝ)) Z' = (volume S).toReal := by
    rw [integral_indicator_const _ hSm]; simp [Measure.real]
  refine ⟨k1, fun Zk => (k2 Zk).trans ?_, fun Zk => (k3 Zk).trans ?_, fun Zk => (k4 Zk).trans ?_,
    hintg, fun Zk => ?_⟩
  · exact mul_le_mul_of_nonneg_left hvr (by positivity)
  · exact mul_le_mul_of_nonneg_left hvr (by positivity)
  · exact mul_le_mul_of_nonneg_left hvr (by positivity)
  · calc ∫ Z', ‖g ((markSplit k m).symm (Zk, Z')) * u Z'‖
        ≤ ∫ Z', (a₀ * cu) * S.indicator (fun _ => (1 : ℝ)) Z' :=
          integral_mono (hintg Zk).norm (hind.const_mul _) (hpt Zk)
      _ = a₀ * cu * (volume S).toReal := by rw [integral_const_mul, hvolI]
      _ ≤ _ := mul_le_mul_of_nonneg_left hvr (by positivity)

end Stage1Box


section Main

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ mΩ}
  {ψ : Space → ℝ} {ξ : ℝ → ℝ}

set_option maxHeartbeats 1600000 in
/-- **`H_k` is `C²` with first and second derivatives bounded uniformly in `t ∈ [0, T]`**
(the corresponding source passage; A37 (1b), item (a) space regularity).  For a `C²_c` initial density `G₀`, the
regularized auxiliary system at fixed `N = k + m, ζ`, a bounded measurable mark `|w| ≤ B`, and any
family `Ψ` of inverse path maps at a time `t ∈ [0, T]`, the marked marginal
`Z_k ↦ ∫ (∫ G₀(Ψ_ω(Z_k, Z')) dP) ∏ w(z'_j) dZ'` is `C²` and bounded together with its first and
second derivatives; the constants do not depend on `t`, `Ψ`, `w` (only on `B`). -/
theorem zetaAux_markedMarginal_C2 [IsProbabilityMeasure P] (k m : ℕ)
    {W' : ℝ≥0 → Ω → Fin (k + m) × Fin 3 → ℝ} (hW' : HRS.IsBrownianFiltration P ℱ W')
    (hψ : IsRadialMollifier ψ) (hξ : IsClipProfile ξ) {ζ a : ℝ} (hζ : 0 < ζ) (ha : 0 < a)
    {b : ℝ → ℝ} (hb : Continuous b) (hbpos : ∀ s, 0 < b s) {E : ℝ → Space → Space}
    {DE : ℝ → Space → Space →L[ℝ] Space} {D2E : ℝ → Space → Space →L[ℝ] (Space →L[ℝ] Space)}
    (hE : IsC1SpaceField E DE) (hE2 : ∀ t x, HasFDerivAt (DE t) (D2E t x) x)
    (hD2Ec : Continuous (uncurry D2E)) {BE₁ BE₂ : ℝ} (hBE₁ : ∀ t x, ‖DE t x‖ ≤ BE₁)
    (hBE₂ : ∀ t x, ‖D2E t x‖ ≤ BE₂) {ME : ℝ} (hEM : ∀ s x, ‖E s x‖ ≤ ME) (ν : ℝ)
    {G₀ : PS (k + m) → ℝ} (hG₀ : ContDiff ℝ 2 G₀) (hG₀s : HasCompactSupport G₀) {T : ℝ}
    (hT : 0 ≤ T) (B : ℝ) :
    ∃ c₀ c₁ c₂ : ℝ, ∀ {t : ℝ}, t ∈ Icc 0 T → ∀ (Ψ : Ω → PS (k + m) ≃ₜ PS (k + m)),
      (∀ ω y, Ψ ω (HRS.picardLim (zetaAuxDrift ψ ξ ζ a b E (k + m)) (noiseVec (k + m) ν)
        (fun s => W' s ω) y t) = y) →
      (Measurable fun p : Ω × PS (k + m) => Ψ p.1 p.2) →
      ∀ {w : Phase1 → ℝ}, Measurable w → (∀ z, |w z| ≤ B) →
        ContDiff ℝ 2 (markedMarginal k m (fun z => ∫ ω, G₀ (Ψ ω z) ∂P) w) ∧
        (∀ Zk, ‖markedMarginal k m (fun z => ∫ ω, G₀ (Ψ ω z) ∂P) w Zk‖ ≤ c₀) ∧
        (∀ Zk, ‖fderiv ℝ (markedMarginal k m (fun z => ∫ ω, G₀ (Ψ ω z) ∂P) w) Zk‖ ≤ c₁) ∧
        (∀ Zk, ‖fderiv ℝ (fderiv ℝ (markedMarginal k m (fun z => ∫ ω, G₀ (Ψ ω z) ∂P) w)) Zk‖ ≤
          c₂) := by
  obtain ⟨B₁, B₂, hBΨ⟩ := exists_zetaAux_Psi_C2 hψ hξ hζ ha hb hbpos hE hE2 hD2Ec hBE₁ hBE₂
    (k + m) T
  obtain ⟨a₀, a₁, a₂, h₀, h₁, h₂⟩ := exists_bound_contDiff_two_compactSupport hG₀ hG₀s
  obtain ⟨R, hR0, hRsupp⟩ : ∃ R : ℝ, 0 ≤ R ∧ ∀ y, G₀ y ≠ 0 → ‖y‖ ≤ R := by
    obtain ⟨R, hR⟩ := hG₀s.isCompact.isBounded.exists_norm_le
    exact ⟨max R 0, le_max_right _ _, fun y hy =>
      (hR y (subset_tsupport _ hy)).trans (le_max_left _ _)⟩
  obtain ⟨ρ, hρ0, hbox⟩ := zetaAux_support_box_unif (N := k + m) hψ hξ hζ ha hb hbpos
    hE.toIsLipSpaceField hEM ν hT hR0
  set Abar : ℝ := Real.exp (|B₁| * T) with hAbar
  set Lbar : ℝ := |B₂| * T * Real.exp (3 * |B₁| * T) with hLbar
  set Vm : ℝ := (((volume (closedBall (0 : Space) ρ)) * volume (closedBall (0 : Space) ρ)) ^ m).toReal
    with hVm
  set ℓn : ℝ := ‖markEmbed k m‖ with hℓn
  set cu : ℝ := |B| ^ m with hcu
  have ha₁ : 0 ≤ a₁ := (norm_nonneg (fderiv ℝ G₀ 0)).trans (h₁ 0)
  have ha₂ : 0 ≤ a₂ := (norm_nonneg (fderiv ℝ (fderiv ℝ G₀) 0)).trans (h₂ 0)
  have ha₀ : 0 ≤ a₀ := (norm_nonneg (G₀ 0)).trans (h₀ 0)
  have hAbar0 : 0 ≤ Abar := (Real.exp_pos _).le
  have hLbar0 : 0 ≤ Lbar := by positivity
  refine ⟨a₀ * cu * Vm, a₁ * Abar * ℓn * cu * Vm,
    (a₂ * Abar * Abar + a₁ * Lbar) * ℓn * ℓn * cu * Vm, ?_⟩
  intro t ht Ψ hΨ hjm w hw hwB
  have hu : Measurable fun Z' : Fin m → Phase1 => ∏ j, w (Z' j) := measurable_prod_mark hw
  have hucu : ∀ Z' : Fin m → Phase1, |∏ j, w (Z' j)| ≤ cu := fun Z' => by
    have := abs_prod_mark_le (m := m) hwB Z'
    exact this.trans (pow_le_pow_left₀ ((abs_nonneg _).trans (hwB 0)) (le_abs_self B) m)
  have hexp1 : Real.exp (B₁ * t) ≤ Abar := Real.exp_le_exp.2 (by
    have := ht.1; have := ht.2
    nlinarith [le_abs_self B₁, abs_nonneg B₁])
  have hexp3 : Real.exp (3 * B₁ * t) ≤ Real.exp (3 * |B₁| * T) := Real.exp_le_exp.2 (by
    have := ht.1; have := ht.2
    nlinarith [le_abs_self B₁, abs_nonneg B₁])
  have hLt : B₂ * t * Real.exp (3 * B₁ * t) ≤ Lbar := by
    have h1 : B₂ * t ≤ |B₂| * T := by
      have := ht.1; have := ht.2
      nlinarith [le_abs_self B₂, abs_nonneg B₂]
    calc B₂ * t * Real.exp (3 * B₁ * t) ≤ |B₂| * T * Real.exp (3 * B₁ * t) :=
          mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
      _ ≤ Lbar := mul_le_mul_of_nonneg_left hexp3 (by positivity)
  have hper : ∀ ω, ContDiff ℝ 2 (fun z => Ψ ω z) ∧
      (∀ z, ‖fderiv ℝ (fun z => Ψ ω z) z‖ ≤ Abar) ∧
      ∀ z, ‖fderiv ℝ (fderiv ℝ (fun z => Ψ ω z)) z‖ ≤ Lbar := fun ω => by
    obtain ⟨c1, c2, c3⟩ := hBΨ (hW'.cont ω) (hW'.zero ω) ht (Ψ ω) (hΨ ω)
    exact ⟨c1, fun z => (c2 z).trans hexp1, fun z => (c3 z).trans hLt⟩
  have hcomp := fun ω => contDiff_two_comp_bounds (hper ω).1 hG₀ (hper ω).2.1 (hper ω).2.2 h₁ h₂
  have hst := fun ω => marginal_stage1_box (k := k) (m := m)
    (g := fun z => G₀ (Ψ ω z)) (hcomp ω).1 (a₀ := a₀) (fun z => h₀ _)
    (a₁ := a₁ * Abar) (a₂ := a₂ * Abar * Abar + a₁ * Lbar) (hcomp ω).2.1 (hcomp ω).2.2
    (ρ := ρ) (noiseVel ν (fun s => W' s ω) t) (∫ s in Icc 0 t, noiseVel ν (fun s => W' s ω) s)
    (fun z hz => let h := hbox ht (hW'.cont ω) (hW'.zero ω) (Ψ ω) (hΨ ω) hRsupp hz; ⟨h.1, h.2⟩)
    hu hucu
  -- stage 2: the expectation over the noise
  set hω : Ω → (Fin k → Phase1) → ℝ := fun ω Zk =>
    ∫ Z', G₀ (Ψ ω ((markSplit k m).symm (Zk, Z'))) * ∏ j, w (Z' j) with hhω
  have hmeasF : Measurable fun q : (Ω × (Fin k → Phase1)) × (Fin m → Phase1) =>
      G₀ (Ψ q.1.1 ((markSplit k m).symm (q.1.2, q.2))) * ∏ j, w (q.2 j) :=
    (hG₀.continuous.measurable.comp (hjm.comp (measurable_fst.comp measurable_fst |>.prodMk
      ((markSplit k m).symm.measurable.comp
        ((measurable_snd.comp measurable_fst).prodMk measurable_snd))))).mul
      (hu.comp measurable_snd)
  have := sigmaFinite_volume_pi m
  have hmω : Measurable fun p : Ω × (Fin k → Phase1) => hω p.1 p.2 :=
    (hmeasF.stronglyMeasurable.integral_prod_right' (ν := (volume : Measure (Fin m → Phase1)))).measurable
  obtain ⟨e1, -, -, e4, e5⟩ := expect_contDiff_two (P := P) (g := hω) hmω
    (fun ω => (hst ω).1) (M₀ := a₀ * cu * Vm) (M₁ := a₁ * Abar * ℓn * cu * Vm)
    (M₂ := (a₂ * Abar * Abar + a₁ * Lbar) * ℓn * ℓn * cu * Vm) (fun ω Zk => (hst ω).2.1 Zk)
    (fun ω Zk => (hst ω).2.2.1 Zk) (fun ω Zk => (hst ω).2.2.2.1 Zk)
  -- Fubini: `H_k = E_ω hω`
  have hfub : ∀ Zk, markedMarginal k m (fun z => ∫ ω, G₀ (Ψ ω z) ∂P) w Zk = ∫ ω, hω ω Zk ∂P := by
    intro Zk
    have := sigmaFinite_volume_pi m
    set F : (Fin m → Phase1) → Ω → ℝ := fun Z' ω =>
      G₀ (Ψ ω ((markSplit k m).symm (Zk, Z'))) * ∏ j, w (Z' j) with hF
    have hFm : Measurable (Function.uncurry F) := by
      have := hmeasF.comp (show Measurable fun p : (Fin m → Phase1) × Ω => ((p.2, Zk), p.1) from
        (measurable_snd.prodMk measurable_const).prodMk measurable_fst)
      exact this
    have hint : Integrable (Function.uncurry F) ((volume : Measure (Fin m → Phase1)).prod P) := by
      rw [integrable_prod_iff' hFm.aestronglyMeasurable]
      refine ⟨Eventually.of_forall fun ω => (hst ω).2.2.2.2.1 Zk, ?_⟩
      refine Integrable.mono' (integrable_const (a₀ * cu * Vm))
        ((hFm.norm.stronglyMeasurable.integral_prod_left' (μ := (volume : Measure (Fin m → Phase1)))
          ).aestronglyMeasurable) (Eventually.of_forall fun ω => ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
      exact (hst ω).2.2.2.2.2 Zk
    have hsw := integral_integral_swap hint
    calc markedMarginal k m (fun z => ∫ ω, G₀ (Ψ ω z) ∂P) w Zk
        = ∫ Z', ∫ ω, F Z' ω ∂P := by
          unfold markedMarginal
          refine integral_congr_ae (Eventually.of_forall fun Z' => ?_)
          simp only [hF]
          rw [integral_mul_const]
      _ = ∫ ω, (∫ Z', F Z' ω) ∂P := hsw
      _ = ∫ ω, hω ω Zk ∂P := rfl
  have hHfun : markedMarginal k m (fun z => ∫ ω, G₀ (Ψ ω z) ∂P) w =
      fun Zk => ∫ ω, hω ω Zk ∂P := funext hfub
  rw [hHfun]
  refine ⟨e1, fun Zk => ?_, e4, e5⟩
  exact norm_integral_le_of_bound (fun ω => (hst ω).2.1 Zk)

end Main

end TerminalFieldCoulomb.Hierarchy
