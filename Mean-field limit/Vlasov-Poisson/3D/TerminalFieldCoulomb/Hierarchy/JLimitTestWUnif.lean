import Mathlib
import TerminalFieldCoulomb.Hierarchy.JLimitTestW
import TerminalFieldCoulomb.Hierarchy.TestWVelSup

/-!
# Mark bounds uniform over the launch approximations (`hier_j_limit`, barrier branch;
edge `prop_prescribed`; the corresponding source passage, the corresponding source passage, the corresponding source passage)

Source (the corresponding source passage): "The constants in eq:barrier … only used the uniform boundedness of the prescribed
field and, for the mark bounds, its first spatial derivative." DEPGRAPH edge `prop_prescribed`:
"bounds on `w` uniform in `j`".

At level `j` the test mark is normalized with the mollified launch `f_{0,j}`
(`w_j = P^j_{s,t} e^{dh} / Z_j(f_{0,j})`, the corresponding source passage). `pres_w_estimates` / `testW_velSupA1_le` fix the
launch density before their constants; here the dependence on the normalizing density is removed:
`w_f = (Z(f_ref)/Z(f)) w_{f_ref}` (`testW_eq_ratio_mul`) and `e^{-K} ≤ Z(f) ≤ e^{K}`,
`K = |d| C a⁻² ≤ C`, for every probability density `f` (`testZ_ge`, `testZ_le`).

* `testW_mark_unif`: `∃ C_w C_A ≥ 1` (depending on `T, φ, M_E, B_E` and a reference admissible
  density) such that for every admissible normalizing density `f`, `0 ≤ w_f ≤ C_w` and
  `|∇_v w_f(s)| ≤ C_A |d| t a⁻³`, `A₁(w_f(s)) ≤ C_A |d| t a⁻³` on `[0, t]`.
-/

namespace TerminalFieldCoulomb.Hierarchy

open Set Function Filter Topology Metric MeasureTheory
open scoped NNReal
open TerminalFieldCoulomb.Prescribed TerminalFieldCoulomb.Glassey TerminalFieldCoulomb.Potential

universe u

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {Bm : ℝ≥0 → Ω → Space}

/-- **Two-sided bounds of the transition function and the normalizer**, for any constant `C`
bounding the exponential test as in `expTestH_C2`: `e^{-K} ≤ P_{s,t} e^{dh} ≤ e^{K}` and
`e^{-K} ≤ Z(f) ≤ e^{K}` for every probability density `f`, `K = |d| C a⁻²`. -/
theorem testZ_bounds_of (hBm : IsBrownian3 P Bm) (ν : ℝ) {E : ℝ → Space → Space}
    (hE : IsLipSpaceField E) {ψ : Space → ℝ} {a C : ℝ} {x : Space} {ℓ : Fin 3}
    (hφc : ∀ d, Continuous fun z => Real.exp (d * testH ψ a x ℓ z))
    (hC : ∀ d z, |Real.exp (d * testH ψ a x ℓ z)| ≤ Real.exp (|d| * (C * (a ^ 2)⁻¹))) (d : ℝ) :
    (∀ s t z, Real.exp (-(|d| * (C * (a ^ 2)⁻¹))) ≤
          presTransition P Bm ν E s t (fun z => Real.exp (d * testH ψ a x ℓ z)) z ∧
        presTransition P Bm ν E s t (fun z => Real.exp (d * testH ψ a x ℓ z)) z ≤
          Real.exp (|d| * (C * (a ^ 2)⁻¹))) ∧
      ∀ (t : ℝ) {f : Phase → ℝ}, (∀ z, 0 ≤ f z) → Integrable f → ∫ z, f z = 1 →
        Real.exp (-(|d| * (C * (a ^ 2)⁻¹))) ≤ testZ P Bm ν E f ψ a x ℓ d t ∧
        testZ P Bm ν E f ψ a x ℓ d t ≤ Real.exp (|d| * (C * (a ^ 2)⁻¹)) := by
  have hu : ∀ s t z, Real.exp (-(|d| * (C * (a ^ 2)⁻¹))) ≤
        presTransition P Bm ν E s t (fun z => Real.exp (d * testH ψ a x ℓ z)) z ∧
      presTransition P Bm ν E s t (fun z => Real.exp (d * testH ψ a x ℓ z)) z ≤
        Real.exp (|d| * (C * (a ^ 2)⁻¹)) := by
    intro s t z
    have hint : Integrable (fun ω => Real.exp (d * testH ψ a x ℓ
        (presFlow E (noisePath Bm ν ω) s z t))) P :=
      Integrable.of_bound (aestronglyMeasurable_presFlow hE hBm.1 hBm.ae_continuous (hφc d) s t z)
        _ (Eventually.of_forall fun ω => by rw [Real.norm_eq_abs]; exact hC d _)
    unfold presTransition
    constructor
    · calc Real.exp (-(|d| * (C * (a ^ 2)⁻¹))) =
            ∫ _ω, Real.exp (-(|d| * (C * (a ^ 2)⁻¹))) ∂P := by simp
        _ ≤ ∫ ω, Real.exp (d * testH ψ a x ℓ (presFlow E (noisePath Bm ν ω) s z t)) ∂P :=
            integral_mono (integrable_const _) hint fun ω =>
              expTestH_ge (ψ := ψ) (C := C) (a := a) (x := x) (ℓ := ℓ) hC d _
    · calc _ ≤ ∫ _ω, Real.exp (|d| * (C * (a ^ 2)⁻¹)) ∂P :=
            integral_mono hint (integrable_const _) fun ω => (le_abs_self _).trans (hC d _)
        _ = _ := by simp
  refine ⟨hu, fun t f hf0 hfi hf1 => ?_⟩
  have hcont := continuous_presTransition_initial hBm ν hE (hφc d) (hC d) 0 t
  have hint : Integrable fun z => f z * presTransition P Bm ν E 0 t
      (fun z => Real.exp (d * testH ψ a x ℓ z)) z :=
    hfi.mul_bdd (c := Real.exp (|d| * (C * (a ^ 2)⁻¹))) hcont.aestronglyMeasurable
      (Eventually.of_forall fun z => by
        rw [Real.norm_eq_abs, abs_of_pos ((Real.exp_pos _).trans_le (hu 0 t z).1)]
        exact (hu 0 t z).2)
  unfold testZ
  constructor
  · calc Real.exp (-(|d| * (C * (a ^ 2)⁻¹))) =
          ∫ z, f z * Real.exp (-(|d| * (C * (a ^ 2)⁻¹))) := by
          rw [integral_mul_const, hf1, one_mul]
      _ ≤ _ := integral_mono (hfi.mul_const _) hint fun z =>
          mul_le_mul_of_nonneg_left (hu 0 t z).1 (hf0 z)
  · calc _ ≤ ∫ z, f z * Real.exp (|d| * (C * (a ^ 2)⁻¹)) :=
          integral_mono hint (hfi.mul_const _) fun z =>
            mul_le_mul_of_nonneg_left (hu 0 t z).2 (hf0 z)
      _ = _ := by rw [integral_mul_const, hf1, one_mul]

/-- Change of normalizing density: `w_f = (Z(f_ref)/Z(f)) w_{f_ref}`. -/
theorem testW_eq_ratio_mul {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (Bm : ℝ≥0 → Ω → Space) (ν : ℝ) (E : ℝ → Space → Space) {f fr : Phase → ℝ}
    (ψ : Space → ℝ) (a : ℝ) (x : Space) (ℓ : Fin 3) (d t : ℝ)
    (hZ : testZ P Bm ν E fr ψ a x ℓ d t ≠ 0) (s : ℝ) (z : Phase) :
    testW P Bm ν E f ψ a x ℓ d t s z = testZ P Bm ν E fr ψ a x ℓ d t /
      testZ P Bm ν E f ψ a x ℓ d t * testW P Bm ν E fr ψ a x ℓ d t s z := by
  unfold testW
  field_simp

/-- `|∇_v (c w)| = |c| |∇_v w|` at a point of differentiability. -/
theorem velDerivNorm_const_mul {g : Phase1 → ℝ} {z : Phase1} (hg : DifferentiableAt ℝ g z)
    (c : ℝ) : velDerivNorm (fun z' => c * g z') z = |c| * velDerivNorm g z := by
  unfold velDerivNorm
  rw [fderiv_const_mul hg, ContinuousLinearMap.smul_comp, norm_smul, Real.norm_eq_abs]

/-- **Mark bounds uniform over the normalizing density** (the corresponding source passage, the corresponding source passage, the corresponding source passage). -/
theorem testW_mark_unif {T : ℝ} (hT : 0 ≤ T) {fr : Phase → ℝ} (hfr : IsAdmissibleDatum fr)
    {ψ : Space → ℝ} (hψ : IsRadialMollifier ψ) (M B : ℝ) (hB : 0 ≤ B) :
    ∃ Cw CA : ℝ, 1 ≤ Cw ∧ 1 ≤ CA ∧ ∀ {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω)
      [IsProbabilityMeasure P] (Bm : ℝ≥0 → Ω → Space), IsBrownian3 P Bm → ∀ ν ∈ Icc (0 : ℝ) 1,
      ∀ (E : ℝ → Space → Space) (DE : ℝ → Space → Space →L[ℝ] Space)
        (D2E : ℝ → Space → Space →L[ℝ] (Space →L[ℝ] Space)) (B₂ : ℝ), IsC1SpaceField E DE →
      (∀ r x, HasFDerivAt (DE r) (D2E r x) x) → Continuous (uncurry D2E) →
      (∀ r x, ‖E r x‖ ≤ M) → (∀ r x, ‖DE r x‖ ≤ B) → (∀ r x, ‖D2E r x‖ ≤ B₂) →
      ∀ a : ℝ, 0 < a → a < 1 → ∀ t ∈ Ioc 0 T, ∀ (x : Space) (ℓ : Fin 3) (d : ℝ),
      |d| * (a ^ 2)⁻¹ ≤ 1 → ∀ {f : Phase → ℝ}, IsAdmissibleDatum f → ∀ s ∈ Icc 0 t,
        (∀ z, 0 ≤ testW P Bm ν E f ψ a x ℓ d t s z ∧ testW P Bm ν E f ψ a x ℓ d t s z ≤ Cw) ∧
        (∀ z, velDerivNorm (fun z' => testW P Bm ν E f ψ a x ℓ d t s (toPhaseL z')) z ≤
          CA * |d| * t * (a ^ 3)⁻¹) ∧
        velSupA1 (fun z' => testW P Bm ν E f ψ a x ℓ d t s (toPhaseL z')) ≤
          CA * |d| * t * (a ^ 3)⁻¹ := by
  obtain ⟨CA, hCA1, hCA⟩ := testW_velSupA1_le.{u} hT hfr hψ M B hB
  obtain ⟨C, hC0, hC⟩ := expTestH_C2 hψ
  have hE1 : 1 ≤ Real.exp (2 * C) := Real.one_le_exp (by positivity)
  refine ⟨Real.exp (2 * C), Real.exp (2 * C) * CA, hE1, one_le_mul_of_one_le_of_one_le hE1 hCA1,
    ?_⟩
  intro Ω _ P _ Bm hBm ν hν E DE D2E B₂ hE hD2 hD2c hM hDE hD2E a ha ha1 t ht x ℓ d hd f hf s hs
  have hK : |d| * (C * (a ^ 2)⁻¹) ≤ C := by
    calc |d| * (C * (a ^ 2)⁻¹) = C * (|d| * (a ^ 2)⁻¹) := by ring
      _ ≤ C * 1 := mul_le_mul_of_nonneg_left hd hC0
      _ = C := mul_one C
  obtain ⟨hu, hZ⟩ := testZ_bounds_of hBm ν hE.toIsLipSpaceField
    (fun d => (hC a ha x ℓ d).1.continuous) (fun d => (hC a ha x ℓ d).2.1) d
  obtain ⟨hf0, hfc, hfs, hf1⟩ := hf
  have hfi : Integrable f := hfc.continuous.integrable_of_hasCompactSupport hfs
  obtain ⟨hZf1, hZf2⟩ := hZ t hf0 hfi hf1
  obtain ⟨hr0, hrc, hrs, hr1⟩ := hfr
  have hri : Integrable fr := hrc.continuous.integrable_of_hasCompactSupport hrs
  obtain ⟨hZr1, hZr2⟩ := hZ t hr0 hri hr1
  have hZfpos : 0 < testZ P Bm ν E f ψ a x ℓ d t := (Real.exp_pos _).trans_le hZf1
  have hZrpos : 0 < testZ P Bm ν E fr ψ a x ℓ d t := (Real.exp_pos _).trans_le hZr1
  set r := testZ P Bm ν E fr ψ a x ℓ d t / testZ P Bm ν E f ψ a x ℓ d t with hr
  have hr0' : 0 ≤ r := (div_pos hZrpos hZfpos).le
  have hrle : r ≤ Real.exp (2 * C) := by
    rw [hr, div_le_iff₀ hZfpos]
    calc testZ P Bm ν E fr ψ a x ℓ d t ≤ Real.exp (|d| * (C * (a ^ 2)⁻¹)) := hZr2
      _ ≤ Real.exp (2 * C) * Real.exp (-(|d| * (C * (a ^ 2)⁻¹))) := by
          rw [← Real.exp_add]; exact Real.exp_le_exp.2 (by linarith)
      _ ≤ _ := mul_le_mul_of_nonneg_left hZf1 (Real.exp_pos _).le
  obtain ⟨hdiff, hvel, -⟩ := hCA P Bm hBm ν hν E DE D2E B₂ hE hD2 hD2c hM hDE hD2E a ha ha1 t ht
    x ℓ d hd s hs
  have heq : (fun z' => testW P Bm ν E f ψ a x ℓ d t s (toPhaseL z')) =
      fun z' => r * testW P Bm ν E fr ψ a x ℓ d t s (toPhaseL z') :=
    funext fun z' => testW_eq_ratio_mul P Bm ν E ψ a x ℓ d t hZrpos.ne' s _
  have hvel' : ∀ z, velDerivNorm (fun z' => testW P Bm ν E f ψ a x ℓ d t s (toPhaseL z')) z ≤
      Real.exp (2 * C) * CA * |d| * t * (a ^ 3)⁻¹ := by
    intro z
    rw [heq, velDerivNorm_const_mul (hdiff z), abs_of_nonneg hr0']
    have h0 : 0 ≤ CA * |d| * t * (a ^ 3)⁻¹ := by
      have := ht.1; positivity
    calc r * velDerivNorm _ z ≤ Real.exp (2 * C) * (CA * |d| * t * (a ^ 3)⁻¹) :=
          mul_le_mul hrle (hvel z) (by unfold velDerivNorm; positivity) (by positivity)
      _ = _ := by ring
  refine ⟨fun z => ⟨?_, ?_⟩, hvel', velSupA1_le hvel'⟩
  · unfold testW
    exact div_nonneg ((Real.exp_pos _).le.trans (hu s t z).1) hZfpos.le
  · unfold testW
    rw [div_le_iff₀ hZfpos]
    calc presTransition P Bm ν E s t (fun z => Real.exp (d * testH ψ a x ℓ z)) z
        ≤ Real.exp (|d| * (C * (a ^ 2)⁻¹)) := (hu s t z).2
      _ ≤ Real.exp (2 * C) * Real.exp (-(|d| * (C * (a ^ 2)⁻¹))) := by
          rw [← Real.exp_add]; exact Real.exp_le_exp.2 (by linarith)
      _ ≤ _ := mul_le_mul_of_nonneg_left hZf1 (Real.exp_pos _).le

end TerminalFieldCoulomb.Hierarchy
