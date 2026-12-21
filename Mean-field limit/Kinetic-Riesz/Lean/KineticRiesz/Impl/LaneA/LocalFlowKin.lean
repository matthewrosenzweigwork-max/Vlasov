module

public import KineticRiesz.Impl.LaneA.LocalFlowFlow
public import KineticRiesz.Frozen.Shared.Phase

/-!
# A, L1 (lem:local): the mollified kinetic field is smooth with bounded derivatives

`convF c y W x = ∫ z', c z' • W (x - y z')`. Here `c` is integrable and `W` is `C^∞` with all derivatives
bounded.
- `convF` is `C^∞`, with `fderiv (convF c y W) = convF c y (fderiv W)`.
- `‖D^j convF‖ ≤ (∫ |c|) * sup ‖D^j W‖`.
- `D^j` is jointly continuous in `(t, x)` when `y = y t` is jointly continuous.

`kinField_isSmoothBddField`: the kinetic field `(x, v) ↦ (v, κ • convF f₀ (fst ∘ Φ t) W x)` satisfies
`IsSmoothBddField` for every jointly continuous `Φ`.
-/

set_option autoImplicit false

public section

namespace KineticRiesz.LaneA.LocalFlow

open Set MeasureTheory Filter Topology
open scoped ContDiff NNReal

section Conv

variable {d : ℕ}

/-- `x ↦ ∫ z', c z' • W (x - y z')`. -/
@[expose] noncomputable def convF {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (c : Phase d → ℝ) (y : Phase d → Pos d) (W : Pos d → E) (x : Pos d) : E :=
  ∫ z', c z' • W (x - y z')

/-- Smooth, with every derivative bounded. -/
@[expose] def IsBddSmooth {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (W : Pos d → E) : Prop :=
  ContDiff ℝ ∞ W ∧ ∀ j : ℕ, ∃ C : ℝ, ∀ x, ‖iteratedFDeriv ℝ j W x‖ ≤ C

theorem IsBddSmooth.bound0 {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {W : Pos d → E}
    (hW : IsBddSmooth W) : ∃ C : ℝ, ∀ x, ‖W x‖ ≤ C := by
  obtain ⟨C, hC⟩ := hW.2 0
  exact ⟨C, fun x => by simpa [norm_iteratedFDeriv_zero] using hC x⟩

theorem IsBddSmooth.fderiv {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {W : Pos d → E}
    (hW : IsBddSmooth W) : IsBddSmooth (fderiv ℝ W) := by
  refine ⟨hW.1.fderiv_right (by exact_mod_cast le_top), fun j => ?_⟩
  obtain ⟨C, hC⟩ := hW.2 (j + 1)
  exact ⟨C, fun x => by rw [norm_iteratedFDeriv_fderiv]; exact hC x⟩

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {c : Phase d → ℝ}

theorem conv_bound0 (hc : Integrable c) {y : Phase d → Pos d} {W : Pos d → E} {C : ℝ}
    (hW : ∀ x, ‖W x‖ ≤ C) (x : Pos d) : ‖convF c y W x‖ ≤ (∫ z, |c z|) * C := by
  rw [← integral_mul_const]
  refine norm_integral_le_of_norm_le (hc.abs.mul_const C) (ae_of_all _ fun z => ?_)
  rw [norm_smul, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (hW _) (abs_nonneg _)

theorem conv_continuous (hc : Integrable c) {y : ℝ → Phase d → Pos d}
    (hy : Continuous (fun q : ℝ × Phase d => y q.1 q.2)) {W : Pos d → E} (hW : Continuous W) {C : ℝ}
    (hWb : ∀ x, ‖W x‖ ≤ C) : Continuous (fun p : ℝ × Pos d => convF c (y p.1) W p.2) := by
  refine continuous_of_dominated (bound := fun z => |c z| * C) (fun p => ?_) (fun p => ?_)
    (hc.abs.mul_const C) (ae_of_all _ fun z => ?_)
  · exact hc.aestronglyMeasurable.smul
      (hW.comp (continuous_const.sub (hy.comp (continuous_const.prodMk continuous_id)))).aestronglyMeasurable
  · refine ae_of_all _ fun z => ?_
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (hWb _) (abs_nonneg _)
  · exact continuous_const.smul
      (hW.comp (continuous_snd.sub (hy.comp (continuous_fst.prodMk continuous_const))))

theorem conv_continuous_x (hc : Integrable c) {y : Phase d → Pos d} (hy : Continuous y) {W : Pos d → E}
    (hW : Continuous W) {C : ℝ} (hWb : ∀ x, ‖W x‖ ≤ C) : Continuous (convF c y W) := by
  have h := conv_continuous (y := fun _ : ℝ => y) hc (hy.comp continuous_snd) hW hWb
  exact h.comp ((continuous_const : Continuous fun _ : Pos d => (0 : ℝ)).prodMk continuous_id)

theorem conv_hasFDerivAt (hc : Integrable c) {y : Phase d → Pos d} (hy : Continuous y)
    {W : Pos d → E} (hW : IsBddSmooth W) (x₀ : Pos d) :
    HasFDerivAt (convF c y W) (convF c y (fderiv ℝ W) x₀) x₀ := by
  obtain ⟨C0, hC0⟩ := hW.bound0
  obtain ⟨C1, hC1⟩ := hW.fderiv.bound0
  have hWc : Continuous W := hW.1.continuous
  have hW'c : Continuous (fderiv ℝ W) := hW.fderiv.1.continuous
  refine hasFDerivAt_integral_of_dominated_of_fderiv_le (F := fun x z => c z • W (x - y z))
    (F' := fun x z => c z • fderiv ℝ W (x - y z)) (bound := fun z => |c z| * C1)
    (Metric.ball_mem_nhds x₀ one_pos)
    (Eventually.of_forall fun x => ?_) ?_ ?_ (ae_of_all _ fun z x _ => ?_) (hc.abs.mul_const C1)
    (ae_of_all _ fun z x _ => ?_)
  · exact hc.aestronglyMeasurable.smul (hWc.comp (continuous_const.sub hy)).aestronglyMeasurable
  · refine Integrable.mono' (hc.abs.mul_const C0)
      (hc.aestronglyMeasurable.smul (hWc.comp (continuous_const.sub hy)).aestronglyMeasurable)
      (ae_of_all _ fun z => ?_)
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (hC0 _) (abs_nonneg _)
  · exact hc.aestronglyMeasurable.smul (hW'c.comp (continuous_const.sub hy)).aestronglyMeasurable
  · rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (hC1 _) (abs_nonneg _)
  · have hd : HasFDerivAt (fun x => W (x - y z)) (fderiv ℝ W (x - y z)) x := by
      have := ((hW.1.differentiable (by simp)) (x - y z)).hasFDerivAt.comp x
        ((hasFDerivAt_id x).sub_const (y z))
      exact this.congr_fderiv (ContinuousLinearMap.comp_id _)
    exact hd.const_smul (c z)

theorem conv_fderiv (hc : Integrable c) {y : Phase d → Pos d} (hy : Continuous y) {W : Pos d → E}
    (hW : IsBddSmooth W) : fderiv ℝ (convF c y W) = convF c y (fderiv ℝ W) :=
  funext fun x => (conv_hasFDerivAt hc hy hW x).fderiv

theorem conv_contDiff_nat (hc : Integrable c) {y : Phase d → Pos d} (hy : Continuous y) (n : ℕ) :
    ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (W : Pos d → E), IsBddSmooth W →
      ContDiff ℝ n (convF c y W) := by
  induction n with
  | zero =>
    intro E _ _ W hW
    obtain ⟨C0, hC0⟩ := hW.bound0
    exact contDiff_zero.2 (conv_continuous_x hc hy hW.1.continuous hC0)
  | succ n ih =>
    intro E _ _ W hW
    rw [show ((n + 1 : ℕ) : WithTop ℕ∞) = (n : WithTop ℕ∞) + 1 by push_cast; rfl,
      contDiff_succ_iff_fderiv]
    refine ⟨fun x => (conv_hasFDerivAt hc hy hW x).differentiableAt, by simp, ?_⟩
    rw [conv_fderiv hc hy hW]
    exact ih _ hW.fderiv

theorem conv_contDiff (hc : Integrable c) {y : Phase d → Pos d} (hy : Continuous y) {W : Pos d → E}
    (hW : IsBddSmooth W) : ContDiff ℝ ∞ (convF c y W) :=
  contDiff_infty.2 fun n => conv_contDiff_nat hc hy n W hW

theorem conv_bound (hc : Integrable c) {y : Phase d → Pos d} (hy : Continuous y) (j : ℕ) :
    ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (W : Pos d → E), IsBddSmooth W →
      ∀ C : ℝ, (∀ x, ‖iteratedFDeriv ℝ j W x‖ ≤ C) →
        ∀ x, ‖iteratedFDeriv ℝ j (convF c y W) x‖ ≤ (∫ z, |c z|) * C := by
  induction j with
  | zero =>
    intro E _ _ W _ C hC x
    rw [norm_iteratedFDeriv_zero]
    exact conv_bound0 hc (fun x => by simpa [norm_iteratedFDeriv_zero] using hC x) x
  | succ j ih =>
    intro E _ _ W hW C hC x
    rw [← norm_iteratedFDeriv_fderiv, conv_fderiv hc hy hW]
    exact ih _ hW.fderiv C (fun x => by rw [norm_iteratedFDeriv_fderiv]; exact hC x) x

theorem conv_jointCont (hc : Integrable c) {y : ℝ → Phase d → Pos d}
    (hy : Continuous (fun q : ℝ × Phase d => y q.1 q.2)) (j : ℕ) :
    ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (W : Pos d → E), IsBddSmooth W →
      Continuous (fun p : ℝ × Pos d => iteratedFDeriv ℝ j (convF c (y p.1) W) p.2) := by
  have hyt : ∀ t, Continuous (y t) := fun t => hy.comp (continuous_const.prodMk continuous_id)
  induction j with
  | zero =>
    intro E _ _ W hW
    obtain ⟨C0, hC0⟩ := hW.bound0
    have e : (fun p : ℝ × Pos d => iteratedFDeriv ℝ 0 (convF c (y p.1) W) p.2) =
        fun p => (continuousMultilinearCurryFin0 ℝ (Pos d) E).symm (convF c (y p.1) W p.2) := by
      funext p; rfl
    rw [e]
    exact (LinearIsometryEquiv.continuous _).comp (conv_continuous hc hy hW.1.continuous hC0)
  | succ j ih =>
    intro E _ _ W hW
    have e : (fun p : ℝ × Pos d => iteratedFDeriv ℝ (j + 1) (convF c (y p.1) W) p.2) =
        fun p : ℝ × Pos d => (continuousMultilinearCurryRightEquiv' ℝ j (Pos d) E).symm
          (iteratedFDeriv ℝ j (convF c (y p.1) (fderiv ℝ W)) p.2) := by
      funext p
      rw [iteratedFDeriv_succ_eq_comp_right, Function.comp_apply]
      congr 2
      exact conv_fderiv hc (hyt p.1) hW
    rw [e]
    exact (LinearIsometryEquiv.continuous _).comp (ih _ hW.fderiv)

end Conv

section Kin

variable {d : ℕ}

theorem norm_iteratedFDeriv_clm_le_one {P Q : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup Q] [NormedSpace ℝ Q] (L : P →L[ℝ] Q) {j : ℕ} (hj : 1 ≤ j) (x : P) :
    ‖iteratedFDeriv ℝ j L x‖ ≤ ‖L‖ := by
  obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
  rw [← norm_iteratedFDeriv_fderiv]
  have hf : fderiv ℝ L = fun _ => L := funext fun _ => L.fderiv
  rw [hf]
  rcases Nat.eq_zero_or_pos i with h | h
  · subst h; rw [norm_iteratedFDeriv_zero]
  · rw [iteratedFDeriv_const_of_ne (by omega)]
    simp

/-- The kinetic field built from a jointly continuous `Φ` satisfies `IsSmoothBddField`. -/
theorem kinField_isSmoothBddField {W : Pos d → Pos d} (hW : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) W)
    (hWb : ∀ j : ℕ, ∃ C : ℝ, ∀ x, ‖iteratedFDeriv ℝ j W x‖ ≤ C)
    {f₀ : Phase d → ℝ} (hf₀ : Integrable f₀) (κ : ℝ) {Φ : ℝ → Phase d → Phase d}
    (hΦ : Continuous (fun p : ℝ × Phase d => Φ p.1 p.2)) :
    IsSmoothBddField (fun t (p : Phase d) => (p.2, κ • ∫ z', f₀ z' • W (p.1 - (Φ t z').1))) := by
  have hWs : IsBddSmooth W := ⟨hW, hWb⟩
  have hy : Continuous (fun q : ℝ × Phase d => (Φ q.1 q.2).1) := continuous_fst.comp hΦ
  have hyt : ∀ t, Continuous (fun z' => (Φ t z').1) := fun t =>
    hy.comp (continuous_const.prodMk continuous_id)
  set g : ℝ → Pos d → Pos d := fun t => convF f₀ (fun z' => (Φ t z').1) W with hg
  have hgJ : IsJC g := ⟨fun t => conv_contDiff hf₀ (hyt t) hWs,
    fun j => conv_jointCont (y := fun t z' => (Φ t z').1) hf₀ hy j W hWs⟩
  let L₁ : Phase d →L[ℝ] Phase d :=
    (ContinuousLinearMap.inl ℝ (Pos d) (Pos d)).comp (ContinuousLinearMap.snd ℝ (Pos d) (Pos d))
  let L₂ : Pos d →L[ℝ] Phase d := κ • ContinuousLinearMap.inr ℝ (Pos d) (Pos d)
  let π : Phase d →L[ℝ] Pos d := ContinuousLinearMap.fst ℝ (Pos d) (Pos d)
  have e : (fun t (p : Phase d) => (p.2, κ • ∫ z', f₀ z' • W (p.1 - (Φ t z').1))) =
      fun t p => L₁ p + L₂ (g t (π p)) := by
    funext t p
    refine Prod.ext ?_ ?_ <;> simp [L₁, L₂, π, hg, convF]
  have hA : IsJC (fun (_ : ℝ) (p : Phase d) => L₁ p) := isJC_const L₁.contDiff
  have hB : IsJC (fun t (p : Phase d) => L₂ (g t (π p))) := isJC_clm_comp L₂ (isJC_comp_clm π hgJ)
  have hJ := isJC_add hA hB
  rw [e]
  refine ⟨hJ.1, hJ.2, fun j hj => ?_⟩
  obtain ⟨Cj, hCj⟩ := hWb j
  refine ⟨‖L₁‖ + ‖L₂‖ * ((∫ z, |f₀ z|) * Cj), fun t p => ?_⟩
  have hj' : (j : WithTop ℕ∞) ≤ ∞ := by exact_mod_cast le_top
  show ‖iteratedFDeriv ℝ j ((fun p => L₁ p) + fun p => L₂ (g t (π p))) p‖ ≤ _
  rw [iteratedFDeriv_add_apply (f := fun p => L₁ p) (g := fun p => L₂ (g t (π p)))
    (L₁.contDiff.contDiffAt.of_le hj') ((hB.1 t).contDiffAt.of_le hj')]
  refine (norm_add_le _ _).trans (add_le_add (norm_iteratedFDeriv_clm_le_one L₁ hj p) ?_)
  refine (L₂.norm_iteratedFDeriv_comp_left (f := fun p => g t (π p))
    ((hgJ.1 t).comp π.contDiff).contDiffAt hj').trans ?_
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  rw [show (fun p => g t (π p)) = g t ∘ π from rfl, π.iteratedFDeriv_comp_right (hgJ.1 t) p hj']
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  have hprod : ∏ _i : Fin j, ‖π‖ ≤ 1 := by
    rw [Finset.prod_const]
    exact pow_le_one₀ (norm_nonneg π) (ContinuousLinearMap.norm_fst_le ℝ _ _)
  have hb := conv_bound hf₀ (hyt t) j W hWs Cj hCj (π p)
  calc ‖iteratedFDeriv ℝ j (g t) (π p)‖ * ∏ _i : Fin j, ‖π‖
      ≤ ‖iteratedFDeriv ℝ j (g t) (π p)‖ * 1 := mul_le_mul_of_nonneg_left hprod (norm_nonneg _)
    _ ≤ (∫ z, |f₀ z|) * Cj := by rw [mul_one]; exact hb

end Kin

end KineticRiesz.LaneA.LocalFlow
