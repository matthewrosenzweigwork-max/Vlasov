import Mathlib
import TerminalFieldCoulomb.Hierarchy.JLimitPresGrad
import TerminalFieldCoulomb.Hierarchy.PresMark
import TerminalFieldCoulomb.Hierarchy.NormFluxBridge
import TerminalFieldCoulomb.Prescribed.TestC2

/-!
# The prescribed test marks pass to the limit `j → ∞` (`hier_j_limit`, barrier branch;
the corresponding source passage, the corresponding source passage, the corresponding source passage)

Source (the corresponding source passage): "use `E_j` … in the prescribed tests, and … mollifications `f_{0,j}` in the …
initial mark normalizer". (the corresponding source passage): "Thus the normalizers, terminal mass and the bounded test
gradients used below pass to the limit at fixed `N, ζ`."

For fields `E_j → E` as in `tendsto_presTransition_fields` and launch densities `f_{0,j} → f₀`
in `L¹`, with `w_j = P^j_{s,t} e^{dh} / Z_j`, `Z_j = ∫ f_{0,j} P^j_{0,t} e^{dh}` (`testW`, `testZ`):

* `presTransition_expTestH_ge`: `P_{s,t} e^{dh} ≥ e^{-K}`, `K = |d| C a⁻²` (any Lipschitz field);
  hence `testZ_ge`: `Z ≥ e^{-K}` for every probability density;
* `tendsto_testZ_fields`: `Z_j → Z`;
* `tendsto_testW_fields`: `w_j(s, z) → w(s, z)`;
* `tendsto_velGradVec_testW_fields`, `norm_velGradVec_testW_le`: `∇_v w_j(s, ·) → ∇_v w(s, ·)`
  pointwise on `Phase1`, with a `j`-uniform bound.
-/

namespace TerminalFieldCoulomb.Hierarchy

open Set Function Filter Topology Metric MeasureTheory
open scoped NNReal
open TerminalFieldCoulomb.Prescribed TerminalFieldCoulomb.Glassey TerminalFieldCoulomb.Potential

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {Bm : ℝ≥0 → Ω → Space}

/-- The test `e^{dh}` is bounded below by `e^{-K}`, `K = |d| C a⁻²`. -/
theorem expTestH_ge {ψ : Space → ℝ} {C a : ℝ} {x : Space} {ℓ : Fin 3}
    (hC : ∀ d z, |Real.exp (d * testH ψ a x ℓ z)| ≤ Real.exp (|d| * (C * (a ^ 2)⁻¹)))
    (d : ℝ) (z : Phase) :
    Real.exp (-(|d| * (C * (a ^ 2)⁻¹))) ≤ Real.exp (d * testH ψ a x ℓ z) := by
  have h := hC (-d) z
  rw [abs_of_pos (Real.exp_pos _), abs_neg] at h
  rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (Real.exp_pos _), ← Real.exp_neg,
    ← neg_mul]
  exact h

/-- **Lower bound of the transition function of the exponential test.** -/
theorem presTransition_expTestH_ge (hBm : IsBrownian3 P Bm) (ν : ℝ) {ψ : Space → ℝ}
    (hψ : IsRadialMollifier ψ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {E : ℝ → Space → Space}, IsLipSpaceField E →
      ∀ a : ℝ, 0 < a → ∀ (x : Space) (ℓ : Fin 3) (d s t : ℝ) (z : Phase),
      Real.exp (-(|d| * (C * (a ^ 2)⁻¹))) ≤
        presTransition P Bm ν E s t (fun z => Real.exp (d * testH ψ a x ℓ z)) z ∧
      presTransition P Bm ν E s t (fun z => Real.exp (d * testH ψ a x ℓ z)) z ≤
        Real.exp (|d| * (C * (a ^ 2)⁻¹)) := by
  obtain ⟨C, hC0, hC⟩ := expTestH_C2 hψ
  refine ⟨C, hC0, fun {E} hE a ha x ℓ d s t z => ?_⟩
  have hb := fun d => (hC a ha x ℓ d).2.1
  have hc : Continuous fun z => Real.exp (d * testH ψ a x ℓ z) :=
    (hC a ha x ℓ d).1.continuous
  have hint : Integrable (fun ω => Real.exp (d * testH ψ a x ℓ
      (presFlow E (noisePath Bm ν ω) s z t))) P :=
    Integrable.of_bound (aestronglyMeasurable_presFlow hE hBm.1 hBm.ae_continuous hc s t z) _
      (Eventually.of_forall fun ω => by rw [Real.norm_eq_abs]; exact hb d _)
  unfold presTransition
  constructor
  · calc Real.exp (-(|d| * (C * (a ^ 2)⁻¹))) = ∫ _ω, Real.exp (-(|d| * (C * (a ^ 2)⁻¹))) ∂P := by
          simp
      _ ≤ ∫ ω, Real.exp (d * testH ψ a x ℓ (presFlow E (noisePath Bm ν ω) s z t)) ∂P :=
          integral_mono (integrable_const _) hint fun ω =>
            expTestH_ge (ψ := ψ) (C := C) (a := a) (x := x) (ℓ := ℓ) hb d _
  · calc _ ≤ ∫ _ω, Real.exp (|d| * (C * (a ^ 2)⁻¹)) ∂P :=
          integral_mono hint (integrable_const _) fun ω => (le_abs_self _).trans (hb d _)
      _ = _ := by simp

/-- **Positivity of the normalizer**: `Z ≥ e^{-K}` for every probability density `f`. -/
theorem testZ_ge (hBm : IsBrownian3 P Bm) (ν : ℝ) {ψ : Space → ℝ} (hψ : IsRadialMollifier ψ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {E : ℝ → Space → Space}, IsLipSpaceField E →
      ∀ a : ℝ, 0 < a → ∀ (x : Space) (ℓ : Fin 3) (d t : ℝ) {f : Phase → ℝ},
      (∀ z, 0 ≤ f z) → Integrable f → ∫ z, f z = 1 →
      Real.exp (-(|d| * (C * (a ^ 2)⁻¹))) ≤ testZ P Bm ν E f ψ a x ℓ d t := by
  obtain ⟨C, hC0, hC⟩ := presTransition_expTestH_ge hBm ν hψ
  obtain ⟨C', -, hC'⟩ := expTestH_C2 hψ
  refine ⟨C, hC0, fun {E} hE a ha x ℓ d t f hf0 hfi hf1 => ?_⟩
  have hcont := continuous_presTransition_initial hBm ν hE (hC' a ha x ℓ d).1.continuous
    (hC' a ha x ℓ d).2.1 0 t
  have hint : Integrable fun z => f z * presTransition P Bm ν E 0 t
      (fun z => Real.exp (d * testH ψ a x ℓ z)) z :=
    hfi.mul_bdd (c := Real.exp (|d| * (C * (a ^ 2)⁻¹))) hcont.aestronglyMeasurable
      (Eventually.of_forall fun z => by
        rw [Real.norm_eq_abs, abs_of_pos ((Real.exp_pos _).trans_le (hC hE a ha x ℓ d 0 t z).1)]
        exact (hC hE a ha x ℓ d 0 t z).2)
  unfold testZ
  calc Real.exp (-(|d| * (C * (a ^ 2)⁻¹))) = ∫ z, f z * Real.exp (-(|d| * (C * (a ^ 2)⁻¹))) := by
        rw [integral_mul_const, hf1, one_mul]
    _ ≤ _ := integral_mono (hfi.mul_const _) hint fun z =>
        mul_le_mul_of_nonneg_left (hC hE a ha x ℓ d 0 t z).1 (hf0 z)

variable {E : ℝ → Space → Space} {DE : ℝ → Space → Space →L[ℝ] Space}
  {Ej : ℕ → ℝ → Space → Space} {DEj : ℕ → ℝ → Space → Space →L[ℝ] Space}

/-- **The normalizers converge** (the corresponding source passage): `Z_j = ∫ f_{0,j} P^j_{0,t} e^{dh} → Z = ∫ f₀ P_{0,t} e^{dh}`
if `f_{0,j} → f₀` in `L¹` and `E_j → E` as in `tendsto_presTransition_fields`. -/
theorem tendsto_testZ_fields (hBm : IsBrownian3 P Bm) (ν : ℝ)
    (hE : IsC1SpaceField E DE) (hEj : ∀ j, IsC1SpaceField (Ej j) (DEj j)) {T B : ℝ}
    (hT : 0 ≤ T) (hB : 0 ≤ B) (hDE : ∀ r x, ‖DE r x‖ ≤ B) (hDEj : ∀ j r x, ‖DEj j r x‖ ≤ B)
    (hconvE : TendstoUniformlyOn (fun j (p : ℝ × Space) => Ej j p.1 p.2) (uncurry E) atTop
      (Icc 0 T ×ˢ univ))
    (hconvD : TendstoUniformlyOn (fun j (p : ℝ × Space) => DEj j p.1 p.2) (uncurry DE) atTop
      (Icc 0 T ×ˢ univ))
    (huc : ∀ ε > 0, ∃ δ > 0, ∀ r ∈ Icc 0 T, ∀ x x', dist x x' < δ → ‖DE r x - DE r x'‖ < ε)
    {ψ : Space → ℝ} (hψ : IsRadialMollifier ψ) {a : ℝ} (ha : 0 < a) (x : Space) (ℓ : Fin 3)
    (d : ℝ) {t : ℝ} (ht : 0 ≤ t) (htT : t ≤ T) {f₀ : Phase → ℝ} {fj : ℕ → Phase → ℝ}
    (hf₀ : Integrable f₀) (hfj : ∀ j, Integrable (fj j))
    (hL1 : Tendsto (fun j => ∫ z, |fj j z - f₀ z|) atTop (𝓝 0)) :
    Tendsto (fun j => testZ P Bm ν (Ej j) (fj j) ψ a x ℓ d t) atTop
      (𝓝 (testZ P Bm ν E f₀ ψ a x ℓ d t)) := by
  obtain ⟨C, -, hC⟩ := expTestH_C2 hψ
  obtain ⟨hφ, hφb, -, -⟩ := hC a ha x ℓ d
  set A : ℝ := Real.exp (|d| * (C * (a ^ 2)⁻¹))
  set φ : Phase → ℝ := fun z => Real.exp (d * testH ψ a x ℓ z)
  have hub : ∀ (E' : ℝ → Space → Space) z, ‖presTransition P Bm ν E' 0 t φ z‖ ≤ A := by
    intro E' z
    unfold presTransition
    exact norm_integral_le_of_norm_le_const (C := A) (Eventually.of_forall fun ω => by
      rw [Real.norm_eq_abs]; exact hφb _) |>.trans (by simp)
  have hum : ∀ {E' : ℝ → Space → Space}, IsLipSpaceField E' →
      AEStronglyMeasurable (presTransition P Bm ν E' 0 t φ) :=
    fun hE' => (continuous_presTransition_initial hBm ν hE' hφ.continuous hφb 0 t).aestronglyMeasurable
  have hint : ∀ {g : Phase → ℝ} {E' : ℝ → Space → Space}, Integrable g → IsLipSpaceField E' →
      Integrable fun z => g z * presTransition P Bm ν E' 0 t φ z :=
    fun hg hE' => hg.mul_bdd (hum hE') (Eventually.of_forall (hub _))
  have e : ∀ j, testZ P Bm ν (Ej j) (fj j) ψ a x ℓ d t =
      (∫ z, (fj j z - f₀ z) * presTransition P Bm ν (Ej j) 0 t φ z) +
        ∫ z, f₀ z * presTransition P Bm ν (Ej j) 0 t φ z := by
    intro j
    unfold testZ
    have h1 : Integrable fun z => (fj j z - f₀ z) * presTransition P Bm ν (Ej j) 0 t φ z :=
      hint ((hfj j).sub hf₀) (hEj j).toIsLipSpaceField
    rw [← integral_add h1 (hint hf₀ (hEj j).toIsLipSpaceField)]
    congr 1; funext z; ring
  simp only [e]
  rw [show testZ P Bm ν E f₀ ψ a x ℓ d t = 0 + ∫ z, f₀ z * presTransition P Bm ν E 0 t φ z by
    rw [zero_add]; rfl]
  refine Tendsto.add ?_ ?_
  · refine squeeze_zero_norm (fun j => ?_) (by simpa using hL1.const_mul A)
    calc ‖∫ z, (fj j z - f₀ z) * presTransition P Bm ν (Ej j) 0 t φ z‖
        ≤ ∫ z, |fj j z - f₀ z| * A := norm_integral_le_of_norm_le
          (((hfj j).sub hf₀).abs.mul_const A) (Eventually.of_forall fun z => by
            rw [norm_mul, Real.norm_eq_abs]
            exact mul_le_mul_of_nonneg_left (hub _ z) (abs_nonneg _))
      _ = A * ∫ z, |fj j z - f₀ z| := by rw [integral_mul_const, mul_comm]
  · refine tendsto_integral_of_dominated_convergence (fun z => ‖f₀ z‖ * A)
      (fun j => hf₀.aestronglyMeasurable.mul (hum (hEj j).toIsLipSpaceField))
      (hf₀.norm.mul_const A)
      (fun j => Eventually.of_forall fun z => by
        rw [norm_mul]; exact mul_le_mul_of_nonneg_left (hub _ z) (norm_nonneg _))
      (Eventually.of_forall fun z => (tendsto_presTransition_fields hBm ν hE hEj hT hB hDE hDEj
        hconvE hconvD huc hφ.continuous hφb le_rfl ht htT z).const_mul (f₀ z))

/-- Bound on the gradient of the transition function of a `C¹` test, for a `C¹` field. -/
theorem norm_fderiv_presTransition_le (hBm : IsBrownian3 P Bm) (ν : ℝ)
    (hE : IsC1SpaceField E DE) {B : ℝ} (hB : 0 ≤ B) (hDE : ∀ r x, ‖DE r x‖ ≤ B)
    {φ : Phase → ℝ} (hφ : ContDiff ℝ 1 φ) {A₀ A₁ : ℝ} (hφ0 : ∀ z, |φ z| ≤ A₀)
    (hφ1 : ∀ z, ‖fderiv ℝ φ z‖ ≤ A₁) {s t : ℝ} (hst : s ≤ t) (z : Phase) :
    HasFDerivAt (presTransition P Bm ν E s t φ) (fderiv ℝ (presTransition P Bm ν E s t φ) z) z ∧
      ‖fderiv ℝ (presTransition P Bm ν E s t φ) z‖ ≤ A₁ * Real.exp ((1 + B) * (t - s)) := by
  obtain ⟨gp, hgp, hgpe⟩ := exists_measurable_path (P := P) hBm.1 hBm.ae_continuous ν
  have hA₁ : 0 ≤ A₁ := (norm_nonneg _).trans (hφ1 0)
  have h := hasFDerivAt_presTransition_gp hgp hgpe hE hB hDE hφ hφ0 hφ1 hst z
  refine ⟨h.differentiableAt.hasFDerivAt, ?_⟩
  rw [h.fderiv]
  refine (norm_integral_le_of_norm_le_const (C := A₁ * Real.exp ((1 + B) * (t - s)))
    (Eventually.of_forall fun ω => ?_)).trans (by simp)
  rw [fderiv_presFlow_eq hE (gp ω).continuous]
  exact (ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul (hφ1 _)
    (norm_jac_le hE (gp ω).continuous hB hDE hst z t ⟨hst, le_rfl⟩) (norm_nonneg _) hA₁)

/-- The phase-space gradient of the transported test mark `z ↦ w(s, toPhaseL z)`. -/
theorem hasFDerivAt_testW_mark (hBm : IsBrownian3 P Bm) (ν : ℝ)
    (hE : IsC1SpaceField E DE) {B : ℝ} (hB : 0 ≤ B) (hDE : ∀ r x, ‖DE r x‖ ≤ B)
    {f : Phase → ℝ} {ψ : Space → ℝ} (hψ : IsRadialMollifier ψ) {a : ℝ} (ha : 0 < a) (x : Space)
    (ℓ : Fin 3) (d : ℝ) {s t : ℝ} (hst : s ≤ t) (z : Phase1) :
    HasFDerivAt (fun z' => testW P Bm ν E f ψ a x ℓ d t s (toPhaseL z'))
      ((testZ P Bm ν E f ψ a x ℓ d t)⁻¹ •
        (fderiv ℝ (presTransition P Bm ν E s t fun z => Real.exp (d * testH ψ a x ℓ z))
          (toPhaseL z)).comp toPhaseL) z := by
  obtain ⟨C, -, hC⟩ := expTestH_C2 hψ
  obtain ⟨hφ, hφ0, hφ1, -⟩ := hC a ha x ℓ d
  have h := (norm_fderiv_presTransition_le hBm ν hE hB hDE (hφ.of_le (by norm_num)) hφ0 hφ1 hst
    (toPhaseL z)).1
  have e : (fun z' => testW P Bm ν E f ψ a x ℓ d t s (toPhaseL z')) = fun z' =>
      (testZ P Bm ν E f ψ a x ℓ d t)⁻¹ *
        presTransition P Bm ν E s t (fun z => Real.exp (d * testH ψ a x ℓ z)) (toPhaseL z') :=
    funext fun z' => div_eq_inv_mul _ _
  rw [e]
  exact (h.comp z toPhaseL.hasFDerivAt).const_mul _

/-- `∇_v` of the transported test mark. -/
theorem velGradVec_testW_eq (hBm : IsBrownian3 P Bm) (ν : ℝ)
    (hE : IsC1SpaceField E DE) {B : ℝ} (hB : 0 ≤ B) (hDE : ∀ r x, ‖DE r x‖ ≤ B)
    {f : Phase → ℝ} {ψ : Space → ℝ} (hψ : IsRadialMollifier ψ) {a : ℝ} (ha : 0 < a) (x : Space)
    (ℓ : Fin 3) (d : ℝ) {s t : ℝ} (hst : s ≤ t) (z : Phase1) :
    velGradVec (fun z' => testW P Bm ν E f ψ a x ℓ d t s (toPhaseL z')) z =
      (InnerProductSpace.toDual ℝ Space).symm
        ((((testZ P Bm ν E f ψ a x ℓ d t)⁻¹ •
          (fderiv ℝ (presTransition P Bm ν E s t fun z => Real.exp (d * testH ψ a x ℓ z))
            (toPhaseL z)).comp toPhaseL)).comp (ContinuousLinearMap.inr ℝ Space Space)) := by
  rw [velGradVec, (hasFDerivAt_testW_mark hBm ν hE hB hDE hψ ha x ℓ d hst z).fderiv]

/-- **Convergence of the test marks** (the corresponding source passage): `w_j(s, z) → w(s, z)` for `0 ≤ s ≤ t ≤ T`. -/
theorem tendsto_testW_fields (hBm : IsBrownian3 P Bm) (ν : ℝ)
    (hE : IsC1SpaceField E DE) (hEj : ∀ j, IsC1SpaceField (Ej j) (DEj j)) {T B : ℝ}
    (hT : 0 ≤ T) (hB : 0 ≤ B) (hDE : ∀ r x, ‖DE r x‖ ≤ B) (hDEj : ∀ j r x, ‖DEj j r x‖ ≤ B)
    (hconvE : TendstoUniformlyOn (fun j (p : ℝ × Space) => Ej j p.1 p.2) (uncurry E) atTop
      (Icc 0 T ×ˢ univ))
    (hconvD : TendstoUniformlyOn (fun j (p : ℝ × Space) => DEj j p.1 p.2) (uncurry DE) atTop
      (Icc 0 T ×ˢ univ))
    (huc : ∀ ε > 0, ∃ δ > 0, ∀ r ∈ Icc 0 T, ∀ x x', dist x x' < δ → ‖DE r x - DE r x'‖ < ε)
    {ψ : Space → ℝ} (hψ : IsRadialMollifier ψ) {a : ℝ} (ha : 0 < a) (x : Space) (ℓ : Fin 3)
    (d : ℝ) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (htT : t ≤ T) {f₀ : Phase → ℝ}
    {fj : ℕ → Phase → ℝ} (hf₀0 : ∀ z, 0 ≤ f₀ z) (hf₀ : Integrable f₀) (hf₀1 : ∫ z, f₀ z = 1)
    (hfj : ∀ j, Integrable (fj j))
    (hL1 : Tendsto (fun j => ∫ z, |fj j z - f₀ z|) atTop (𝓝 0)) (z : Phase) :
    Tendsto (fun j => testW P Bm ν (Ej j) (fj j) ψ a x ℓ d t s z) atTop
      (𝓝 (testW P Bm ν E f₀ ψ a x ℓ d t s z)) := by
  obtain ⟨C, -, hC⟩ := expTestH_C2 hψ
  obtain ⟨C', -, hZ⟩ := testZ_ge hBm ν hψ
  have hZ0 : testZ P Bm ν E f₀ ψ a x ℓ d t ≠ 0 :=
    ((Real.exp_pos _).trans_le (hZ hE.toIsLipSpaceField a ha x ℓ d t hf₀0 hf₀ hf₀1)).ne'
  obtain ⟨-, hφb, -, -⟩ := hC a ha x ℓ d
  exact (tendsto_presTransition_fields hBm ν hE hEj hT hB hDE hDEj hconvE hconvD huc
    (hC a ha x ℓ d).1.continuous hφb hs hst htT z).div
    (tendsto_testZ_fields hBm ν hE hEj hT hB hDE hDEj hconvE hconvD huc hψ ha x ℓ d
      (hs.trans hst) htT hf₀ hfj hL1) hZ0

/-- **Convergence of the velocity gradients of the test marks** (the corresponding source passage): `∇_v w_j(s, ·) →
∇_v w(s, ·)` pointwise on `Phase1`, for `0 ≤ s ≤ t ≤ T`. -/
theorem tendsto_velGradVec_testW_fields (hBm : IsBrownian3 P Bm) (ν : ℝ)
    (hE : IsC1SpaceField E DE) (hEj : ∀ j, IsC1SpaceField (Ej j) (DEj j)) {T B : ℝ}
    (hT : 0 ≤ T) (hB : 0 ≤ B) (hDE : ∀ r x, ‖DE r x‖ ≤ B) (hDEj : ∀ j r x, ‖DEj j r x‖ ≤ B)
    (hconvE : TendstoUniformlyOn (fun j (p : ℝ × Space) => Ej j p.1 p.2) (uncurry E) atTop
      (Icc 0 T ×ˢ univ))
    (hconvD : TendstoUniformlyOn (fun j (p : ℝ × Space) => DEj j p.1 p.2) (uncurry DE) atTop
      (Icc 0 T ×ˢ univ))
    (huc : ∀ ε > 0, ∃ δ > 0, ∀ r ∈ Icc 0 T, ∀ x x', dist x x' < δ → ‖DE r x - DE r x'‖ < ε)
    {ψ : Space → ℝ} (hψ : IsRadialMollifier ψ) {a : ℝ} (ha : 0 < a) (x : Space) (ℓ : Fin 3)
    (d : ℝ) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (htT : t ≤ T) {f₀ : Phase → ℝ}
    {fj : ℕ → Phase → ℝ} (hf₀0 : ∀ z, 0 ≤ f₀ z) (hf₀ : Integrable f₀) (hf₀1 : ∫ z, f₀ z = 1)
    (hfj : ∀ j, Integrable (fj j))
    (hL1 : Tendsto (fun j => ∫ z, |fj j z - f₀ z|) atTop (𝓝 0)) (z : Phase1) :
    Tendsto (fun j => velGradVec
        (fun z' => testW P Bm ν (Ej j) (fj j) ψ a x ℓ d t s (toPhaseL z')) z) atTop
      (𝓝 (velGradVec (fun z' => testW P Bm ν E f₀ ψ a x ℓ d t s (toPhaseL z')) z)) := by
  obtain ⟨C, -, hC⟩ := expTestH_C2 hψ
  obtain ⟨C', -, hZ⟩ := testZ_ge hBm ν hψ
  have hZ0 : testZ P Bm ν E f₀ ψ a x ℓ d t ≠ 0 :=
    ((Real.exp_pos _).trans_le (hZ hE.toIsLipSpaceField a ha x ℓ d t hf₀0 hf₀ hf₀1)).ne'
  obtain ⟨hφ, hφb, hφ1, -⟩ := hC a ha x ℓ d
  set Θ : ℝ × (Phase →L[ℝ] ℝ) → Space := fun p =>
    (InnerProductSpace.toDual ℝ Space).symm
      ((p.1 • p.2.comp toPhaseL).comp (ContinuousLinearMap.inr ℝ Space Space)) with hΘ
  have hcont : Continuous Θ :=
    (InnerProductSpace.toDual ℝ Space).symm.continuous.comp
      ((continuous_fst.smul (continuous_snd.clm_comp continuous_const)).clm_comp continuous_const)
  have e1 : (fun j => velGradVec
      (fun z' => testW P Bm ν (Ej j) (fj j) ψ a x ℓ d t s (toPhaseL z')) z) = fun j =>
      Θ ((testZ P Bm ν (Ej j) (fj j) ψ a x ℓ d t)⁻¹,
        fderiv ℝ (presTransition P Bm ν (Ej j) s t fun z => Real.exp (d * testH ψ a x ℓ z))
          (toPhaseL z)) :=
    funext fun j => velGradVec_testW_eq hBm ν (hEj j) hB (hDEj j) hψ ha x ℓ d hst z
  have e2 : velGradVec (fun z' => testW P Bm ν E f₀ ψ a x ℓ d t s (toPhaseL z')) z =
      Θ ((testZ P Bm ν E f₀ ψ a x ℓ d t)⁻¹,
        fderiv ℝ (presTransition P Bm ν E s t fun z => Real.exp (d * testH ψ a x ℓ z))
          (toPhaseL z)) :=
    velGradVec_testW_eq hBm ν hE hB hDE hψ ha x ℓ d hst z
  rw [e1, e2]
  have hZ := (tendsto_testZ_fields hBm ν hE hEj hT hB hDE hDEj hconvE hconvD huc hψ ha x ℓ d
      (hs.trans hst) htT hf₀ hfj hL1).inv₀ hZ0
  have hD := tendsto_fderiv_presTransition_fields hBm ν hE hEj hT hB hDE hDEj hconvE hconvD huc
    (hφ.of_le (by norm_num)) hφb hφ1 hs hst htT (toPhaseL z)
  exact (hcont.tendsto _).comp (hZ.prodMk_nhds hD)

end TerminalFieldCoulomb.Hierarchy
