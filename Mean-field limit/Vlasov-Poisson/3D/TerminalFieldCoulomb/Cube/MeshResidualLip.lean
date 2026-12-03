import Mathlib
import TerminalFieldCoulomb.Cube.TestHC3
import TerminalFieldCoulomb.Cube.Dec.LimitsPotential
import TerminalFieldCoulomb.Cube.RieszIdentity
import TerminalFieldCoulomb.Hierarchy.JLimitTestW
import TerminalFieldCoulomb.Cube.ResidualGlue
import TerminalFieldCoulomb.Prescribed.FlowMarginal
import TerminalFieldCoulomb.Prescribed.FieldRegularity

/-!
# Deterministic Lipschitz bounds for the cube residual in `x` (`cube_mesh_residual`, the corresponding source passage)

Source (the corresponding source passage): "Both the field and its signed response are Lipschitz in `x` with deterministic
polynomial bounds.  Indeed the derivative of the field is bounded by `C a⁻³`, and the derivative of
the response integrand is bounded by `C_T b τ a⁻⁴` using the prescribed first variation".

* `testH_sub_lip`: `|h_x - h_y| ≤ C a⁻³ ‖x-y‖`, `‖D(h_x - h_y)‖ ≤ C a⁻⁴ ‖x-y‖` (translation of `h`).
* `rieszT_lip_x`: the response integrand `rieszT` is `C a⁻⁴ e^{(1+B)(t-s)} β ‖x-y‖`-Lipschitz in `x`
  (linearity of `P_{s,t}` and `norm_fderiv_presTransition_le`).
* `f_mass_bound`: `|∫ f_t u| ≤ K_f δ` for `|u| ≤ δ`, uniformly in `t ∈ [0,T]`.
* `intervalIntegrable_rieszT_path`: along a path continuous on `[0,t]` the response integrand is
  interval integrable (through `presPathPotential`).
* `residual_lip_x`: the whole residual of `cube:residual` is `C a⁻⁴`-Lipschitz in `x`.
-/

namespace TerminalFieldCoulomb.Cube

open Set Function Filter Topology Metric MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal
open TerminalFieldCoulomb.Hierarchy TerminalFieldCoulomb.Existence TerminalFieldCoulomb.Glassey
  TerminalFieldCoulomb.Potential TerminalFieldCoulomb.Prescribed TerminalFieldCoulomb.Prep

universe u


theorem testH_shift {φ : Space → ℝ} {a : ℝ} (x y : Space) (ℓ : Fin 3) (z : Phase) :
    testH φ a x ℓ z = testH φ a y ℓ (z - phase (x - y) 0) := by
  have hp : (z - phase (x - y) 0).pos = z.pos - (x - y) := by simp [Phase.pos, phase]
  have h2 : y - (z.pos - (x - y)) = x - z.pos := by abel
  simp only [testH, kernelComponent, hp, h2]

theorem testH_sub_lip {φ : Space → ℝ} (hφ : IsRadialMollifier φ) :
    ∃ Ch : ℝ, 0 ≤ Ch ∧ ∀ a : ℝ, 0 < a → ∀ (x y : Space) (ℓ : Fin 3),
      (∀ z, |testH φ a x ℓ z - testH φ a y ℓ z| ≤ Ch * (a ^ 3)⁻¹ * ‖x - y‖) ∧
      ContDiff ℝ 1 (fun z => testH φ a x ℓ z - testH φ a y ℓ z) ∧
      (∀ z, ‖fderiv ℝ (fun z => testH φ a x ℓ z - testH φ a y ℓ z) z‖ ≤
        Ch * (a ^ 4)⁻¹ * ‖x - y‖) := by
  obtain ⟨Ch, hCh0, hCh⟩ := testH_C3 hφ
  refine ⟨Ch, hCh0, fun a ha x y ℓ => ?_⟩
  obtain ⟨h3, -, h1, h2, -⟩ := hCh a ha y ℓ
  obtain ⟨h3x, -, -, -, -⟩ := hCh a ha x ℓ
  set u := testH φ a y ℓ with hu
  set s : Phase := phase (x - y) 0 with hs
  have hsn : ‖s‖ ≤ ‖x - y‖ := by
    have := norm_phase_le (x - y) 0
    simpa using this
  have hdiff : Differentiable ℝ u := h3.differentiable (by norm_num)
  have hdiff1 : Differentiable ℝ (fderiv ℝ u) :=
    (h3.fderiv_right (m := 2) (by norm_num)).differentiable (by norm_num)
  have hux : testH φ a x ℓ = fun z => u (z - s) := funext fun z => testH_shift x y ℓ z
  refine ⟨fun z => ?_, ?_, fun z => ?_⟩
  · rw [hux]
    have := Convex.norm_image_sub_le_of_norm_fderiv_le (f := u) (s := univ) (C := Ch * (a ^ 3)⁻¹)
      (fun w _ => hdiff w) (fun w _ => h1 w) convex_univ (mem_univ z) (mem_univ (z - s))
    rw [Real.norm_eq_abs] at this
    calc _ = |u (z - s) - u z| := rfl
      _ ≤ _ := this
      _ ≤ _ := by
        have : ‖z - s - z‖ = ‖s‖ := by simp
        rw [this]; exact mul_le_mul_of_nonneg_left hsn (by positivity)
  · exact h3x.of_le (by norm_num) |>.sub (h3.of_le (by norm_num))
  · have hd : ∀ w, HasFDerivAt (fun z => testH φ a x ℓ z - u z)
        (fderiv ℝ u (w - s) - fderiv ℝ u w) w := by
      intro w
      rw [hux]
      have h := (hdiff (w - s)).hasFDerivAt.comp w ((hasFDerivAt_id w).sub_const s)
      convert h.sub (hdiff w).hasFDerivAt using 1 <;> first | (funext _; rfl) | simp
    rw [(hd z).fderiv]
    have := Convex.norm_image_sub_le_of_norm_fderiv_le (f := fderiv ℝ u) (s := univ)
      (C := Ch * (a ^ 4)⁻¹) (fun w _ => hdiff1 w) (fun w _ => h2 w) convex_univ (mem_univ z)
      (mem_univ (z - s))
    calc _ ≤ _ := this
      _ ≤ _ := by
        have : ‖z - s - z‖ = ‖s‖ := by simp
        rw [this]; exact mul_le_mul_of_nonneg_left hsn (by positivity)



/-- **`x`-Lipschitz bound for the response integrand** (the corresponding source passage, via the first variation):
`|(rieszT)(x) - (rieszT)(y)| ≤ C a⁻⁴ e^{(1+B)(t-s)} β ‖x - y‖` for `‖cᵢ‖ ≤ β`. -/
theorem rieszT_lip_x {φ : Space → ℝ} (hφ : IsRadialMollifier φ) :
    ∃ Ch : ℝ, 0 ≤ Ch ∧ ∀ {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω)
      [IsProbabilityMeasure P] (Bm : NNReal → Ω → Space), IsBrownian3 P Bm → ∀ (ν : ℝ)
      {E : ℝ → Space → Space} {DE : ℝ → Space → Space →L[ℝ] Space}, IsC1SpaceField E DE →
      ∀ {B : ℝ}, 0 ≤ B → (∀ r x, ‖DE r x‖ ≤ B) → ∀ {a : ℝ}, 0 < a → ∀ {s t : ℝ}, s ≤ t →
      ∀ (N : ℕ) (Z : Fin N → Phase) (c : Fin N → Space) {β : ℝ}, 0 ≤ β → (∀ i, ‖c i‖ ≤ β) →
      ∀ (x y : Space) (ℓ : Fin 3),
        |rieszT P Bm ν E φ a s t N Z c x ℓ - rieszT P Bm ν E φ a s t N Z c y ℓ| ≤
          Ch * (a ^ 4)⁻¹ * Real.exp ((1 + B) * (t - s)) * β * ‖x - y‖ := by
  obtain ⟨Ch, hCh0, hCh⟩ := testH_sub_lip hφ
  obtain ⟨Cg, hCg0, hCg⟩ := testH_C3 hφ
  refine ⟨Ch, hCh0, fun {Ω} _ P _ Bm hBm ν E DE hE B hB hDE a ha s t hst N Z c β hβ hc x y ℓ => ?_⟩
  obtain ⟨hl0, hl1, hl2⟩ := hCh a ha x y ℓ
  obtain ⟨hx3, hx0, hx1, -⟩ := hCg a ha x ℓ
  obtain ⟨hy3, hy0, hy1, -⟩ := hCg a ha y ℓ
  set h : Phase → ℝ := fun z => testH φ a x ℓ z - testH φ a y ℓ z with hh
  have hfl : ∀ z, ∀ g : Phase → ℝ, Continuous g → (∀ w, |g w| ≤ Cg * (a ^ 2)⁻¹) →
      Integrable (fun ω => g (presFlow E (noisePath Bm ν ω) s z t)) P := fun z g hg hb =>
    Integrable.of_bound (aestronglyMeasurable_presFlow (P := P) (B := Bm) (ν := ν)
      hE.toIsLipSpaceField hBm.1 hBm.ae_continuous hg s t z) (Cg * (a ^ 2)⁻¹)
      (Filter.Eventually.of_forall fun ω => by rw [Real.norm_eq_abs]; exact hb _)
  have hPsub : presTransition P Bm ν E s t h =
      fun z => presTransition P Bm ν E s t (testH φ a x ℓ) z -
        presTransition P Bm ν E s t (testH φ a y ℓ) z := by
    funext z
    unfold presTransition
    rw [← integral_sub (hfl z _ hx3.continuous hx0) (hfl z _ hy3.continuous hy0)]
  have hA0 : ∀ z, |h z| ≤ Ch * (a ^ 3)⁻¹ * ‖x - y‖ := hl0
  have hx1' : ContDiff ℝ 1 (testH φ a x ℓ) := hx3.of_le (by norm_num)
  have hy1' : ContDiff ℝ 1 (testH φ a y ℓ) := hy3.of_le (by norm_num)
  have hKe : 0 ≤ Real.exp ((1 + B) * (t - s)) := (Real.exp_pos _).le
  have hterm : ∀ i : Fin N, |fderiv ℝ (presTransition P Bm ν E s t (testH φ a x ℓ)) (Z i) (velIn (c i)) -
      fderiv ℝ (presTransition P Bm ν E s t (testH φ a y ℓ)) (Z i) (velIn (c i))| ≤
      Ch * (a ^ 4)⁻¹ * ‖x - y‖ * Real.exp ((1 + B) * (t - s)) * β := fun i => by
    obtain ⟨hDx, -⟩ := norm_fderiv_presTransition_le hBm ν hE hB hDE hx1' hx0 hx1 hst (Z i)
    obtain ⟨hDy, -⟩ := norm_fderiv_presTransition_le hBm ν hE hB hDE hy1' hy0 hy1 hst (Z i)
    obtain ⟨-, hDh⟩ := norm_fderiv_presTransition_le hBm ν hE hB hDE hl1 hA0 hl2 hst (Z i)
    have hsub := hDx.sub hDy
    have hEq : fderiv ℝ (presTransition P Bm ν E s t h) (Z i) =
        fderiv ℝ (presTransition P Bm ν E s t (testH φ a x ℓ)) (Z i) -
          fderiv ℝ (presTransition P Bm ν E s t (testH φ a y ℓ)) (Z i) := by
      rw [hPsub]; exact hsub.fderiv
    rw [← sub_apply, ← hEq, ← Real.norm_eq_abs]
    refine ((fderiv ℝ (presTransition P Bm ν E s t h) (Z i)).le_opNorm _).trans ?_
    have hv : ‖velIn (c i)‖ ≤ β := (velIn.le_of_opNorm_le norm_velIn_le _).trans (by rw [one_mul]; exact hc i)
    calc _ ≤ (Ch * (a ^ 4)⁻¹ * ‖x - y‖ * Real.exp ((1 + B) * (t - s))) * β :=
          mul_le_mul hDh hv (norm_nonneg _) (by positivity)
      _ = _ := by ring
  unfold rieszT
  rw [← mul_sub, ← Finset.sum_sub_distrib, abs_mul]
  rcases Nat.eq_zero_or_pos N with hN | hN
  · subst hN; simp; positivity
  have hNp : (0 : ℝ) < N := by exact_mod_cast hN
  rw [abs_of_pos (inv_pos.2 hNp)]
  calc (N : ℝ)⁻¹ * |∑ i, _| ≤ (N : ℝ)⁻¹ * ∑ i : Fin N, (Ch * (a ^ 4)⁻¹ * ‖x - y‖ *
        Real.exp ((1 + B) * (t - s)) * β) :=
        mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
          (Finset.sum_le_sum fun i _ => hterm i)) (by positivity)
    _ = _ := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        field_simp




theorem intervalIntegrable_rieszT_path {φ ψ : Space → ℝ} (hφ : IsRadialMollifier φ)
    (hψ : IsRadialMollifier ψ) {ξ : ℝ → ℝ} (hξ : IsClipProfile ξ) {Ω : Type u}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {Bm : NNReal → Ω → Space}
    (hBm : IsBrownian3 P Bm) (ν : ℝ) {E : ℝ → Space → Space}
    {DE : ℝ → Space → Space →L[ℝ] Space} (hE : IsC1SpaceField E DE) {B : ℝ} (hB0 : 0 ≤ B)
    (hB : ∀ r x, ‖DE r x‖ ≤ B) {a β : ℝ} (ha : 0 < a) (hβ : 0 < β) {N : ℕ} (hN : 1 ≤ N)
    {t : ℝ} (ht : 0 ≤ t) {Yp : ℝ → PS N} (hY : ContinuousOn Yp (Icc 0 t)) (x : Space)
    (ℓ : Fin 3) :
    IntervalIntegrable (fun s => rieszT P Bm ν E φ a s t N
      (fun i => toPhaseL ((Yp s).1 i, (Yp s).2 i))
      (fun i => clipTerm ψ ξ a (fun _ => β) E N s (Yp s).1 i) x ℓ) volume 0 t := by
  obtain ⟨Cg, -, hCg⟩ := testH_C3 hφ
  obtain ⟨h3, h0, h1, -⟩ := hCg a ha x ℓ
  have h1' : ContDiff ℝ 1 (testH φ a x ℓ) := h3.of_le (by norm_num)
  set V := presPathPotential ψ ξ a (fun _ => β) E N P Bm ν (testH φ a x ℓ) t with hV
  have hVm : Measurable (uncurry V) := measurable_presPathPotential hBm ν hξ hψ ha
    continuous_const (fun _ => hβ) hE.toIsLipSpaceField h3.continuous h0 N t
  set c₀ := (N : ℝ) * (Cg * (a ^ 3)⁻¹ * Real.exp ((1 + B) * t) * ‖toPhaseL‖ * (2 * β)) with hc₀
  have hV0 : ∀ σ ∈ Icc 0 t, ∀ y, |V σ y| ≤ c₀ := fun σ hσ y =>
    abs_presPathPotential_le hBm ν hξ (fun _ => hβ) hE hB0 hB h1' h0 h1
      (fun _ _ => le_rfl) N σ hσ y
  have hmP : AEMeasurable (fun s => (s, Yp s)) (volume.restrict (Icc 0 t)) :=
    (continuousOn_id.prodMk hY).aemeasurable measurableSet_Icc
  have hmV : AEMeasurable (fun s => V s (Yp s)) (volume.restrict (Ioc 0 t)) :=
    (hVm.comp_aemeasurable hmP).mono_measure (Measure.restrict_mono Ioc_subset_Icc_self le_rfl)
  have hint : IntervalIntegrable (fun s => V s (Yp s)) volume 0 t := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ht]
    refine Integrable.mono' (integrable_const c₀) hmV.aestronglyMeasurable ?_
    rw [ae_restrict_iff' measurableSet_Ioc]
    exact Filter.Eventually.of_forall fun s hs => by
      rw [Real.norm_eq_abs]; exact hV0 s ⟨hs.1.le, hs.2⟩ _
  have hN0 : (N : ℝ) ≠ 0 := by positivity
  refine (hint.const_mul (N : ℝ)⁻¹).congr fun s hs => ?_
  have hs : s ∈ Ioc 0 t := by rwa [uIoc_of_le ht] at hs
  show (N : ℝ)⁻¹ * V s (Yp s) = _
  rw [hV, presPathPotential_eq_mul_rieszT hN P Bm ν x ℓ ⟨hs.1.le, hs.2⟩ (Yp s)]
  field_simp



/-- Uniform `L¹`-type bound for the solution on `[0,T]` (continuous, bounded, compactly
supported in a ball): `|∫ f_t u| ≤ K_f δ` for continuous `u` with `|u| ≤ δ`. -/
theorem f_mass_bound {f₀ : Phase → ℝ} {f : ℝ → Phase → ℝ}
    (hf : IsC1VlasovPoissonSolution 1 f₀ f) (hfs : HasLocallyBoundedSupport f) (T : ℝ) :
    ∃ Kf : ℝ, 0 ≤ Kf ∧ ∀ t ∈ Icc 0 T, ∀ u : Phase → ℝ, Continuous u → ∀ δ : ℝ,
      (∀ z, |u z| ≤ δ) → Integrable (fun z => f t z * u z) ∧ |∫ z, f t z * u z| ≤ Kf * δ := by
  obtain ⟨R, -, hB⟩ := exists_isC1Bounded hf hfs T
  obtain ⟨M, hM0, hM⟩ := hB.exists_bound
  set S : ℝ := (volume (closedBall (0 : Phase) (2 * R))).toReal with hS
  refine ⟨M * S, mul_nonneg hM0 ENNReal.toReal_nonneg, fun t ht u hu δ hδ => ?_⟩
  have hδ0 : 0 ≤ δ := (abs_nonneg _).trans (hδ 0)
  have hfin : volume (closedBall (0 : Phase) (2 * R)) < ⊤ := isCompact_closedBall _ _ |>.measure_lt_top
  set g : Phase → ℝ := (closedBall (0 : Phase) (2 * R)).indicator (fun _ => M * δ) with hg
  have hgi : Integrable g :=
    (integrableOn_const hfin.ne).integrable_indicator measurableSet_closedBall
  have hbd : ∀ z, ‖f t z * u z‖ ≤ g z := fun z => by
    by_cases hz : z ∈ closedBall (0 : Phase) (2 * R)
    · rw [hg, indicator_of_mem hz, Real.norm_eq_abs, abs_mul]
      exact mul_le_mul (hM t ht z) (hδ z) (abs_nonneg _) hM0
    · rw [hg, indicator_of_notMem hz]
      have : f t z = 0 := hB.eq_zero_of_norm_gt ht (by
        simpa [mem_closedBall, dist_zero_right] using hz)
      simp [this]
  have hmeas : AEStronglyMeasurable (fun z => f t z * u z) volume :=
    ((hB.continuous_slice ht.1).mul hu).aestronglyMeasurable
  have hi : Integrable (fun z => f t z * u z) := Integrable.mono' hgi hmeas
    (Filter.Eventually.of_forall hbd)
  refine ⟨hi, ?_⟩
  rw [← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le hgi (Filter.Eventually.of_forall hbd)).trans ?_
  rw [hg, integral_indicator measurableSet_closedBall, setIntegral_const, smul_eq_mul]
  rw [measureReal_def]
  nlinarith [mul_nonneg hM0 hδ0]


set_option maxSynthPendingDepth 4 in
/-- **`x`-Lipschitz bound for the residual of `cube:residual`** (the corresponding source passage): the field term, its
`∫ f_t · h` counterpart and the signed response integral are jointly `C a⁻⁴`-Lipschitz in `x`, with
`C` depending only on `(f, T, φ)` (not on `ξ`, `ψ`-clip data or the path); `0 < a ≤ 1`, `0 < β ≤ 1`, and the path is continuous on `[0,t]`. -/
theorem residual_lip_x {f₀ : Phase → ℝ} {f : ℝ → Phase → ℝ}
    (hf : IsC1VlasovPoissonSolution 1 f₀ f) (hfs : HasLocallyBoundedSupport f) {T : ℝ}
    (hT : 0 ≤ T) {φ ψ : Space → ℝ} (hφ : IsRadialMollifier φ) (hψ : IsRadialMollifier ψ) :
    ∃ CL : ℝ, 0 ≤ CL ∧ ∀ {ξ : ℝ → ℝ}, IsClipProfile ξ → ∀ {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω)
      [IsProbabilityMeasure P] (Bm : NNReal → Ω → Space), IsBrownian3 P Bm → ∀ (ν : ℝ)
      {a β : ℝ}, 0 < a → a ≤ 1 → 0 < β → β ≤ 1 → ∀ {N : ℕ}, 1 ≤ N → ∀ {t : ℝ}, t ∈ Icc 0 T →
      ∀ (X : Fin N → Space) (Yp : ℝ → PS N), ContinuousOn Yp (Icc 0 t) →
      ∀ (x y : Space) (ℓ : Fin 3),
        |(((N : ℝ)⁻¹ * ∑ j : Fin N, kernelComponent φ a x ℓ (X j) -
            ∫ z, f t z * testH φ a x ℓ z) -
          ∫ s in (0 : ℝ)..t, rieszT P Bm ν (clampField 1 f T) φ a s t N
            (fun i => toPhaseL ((Yp s).1 i, (Yp s).2 i))
            (fun i => clipTerm ψ ξ a (fun _ => β) (clampField 1 f T) N s (Yp s).1 i) x ℓ) -
        (((N : ℝ)⁻¹ * ∑ j : Fin N, kernelComponent φ a y ℓ (X j) -
            ∫ z, f t z * testH φ a y ℓ z) -
          ∫ s in (0 : ℝ)..t, rieszT P Bm ν (clampField 1 f T) φ a s t N
            (fun i => toPhaseL ((Yp s).1 i, (Yp s).2 i))
            (fun i => clipTerm ψ ξ a (fun _ => β) (clampField 1 f T) N s (Yp s).1 i) y ℓ)| ≤
        CL * (a ^ 4)⁻¹ * ‖x - y‖ := by
  obtain ⟨C₁, hC₁, hC₁'⟩ := testH_sub_lip hφ
  obtain ⟨C₂, hC₂, hC₂'⟩ := rieszT_lip_x.{u} hφ
  obtain ⟨Kf, hKf, hKf'⟩ := f_mass_bound hf hfs T
  obtain ⟨DE, hE, ⟨B, hB0, hB⟩, -, -⟩ := vpField_isC1SpaceField hT hf hfs
  obtain ⟨Cg, -, hCg⟩ := testH_C3 hφ
  refine ⟨C₁ + Kf * C₁ + T * (C₂ * Real.exp ((1 + B) * T) * 2), by positivity, ?_⟩
  intro ξ hξ Ω _ P _ Bm hBm ν a β ha ha1 hβ hβ1 N hN t ht X Yp hY x y ℓ
  have hinv : (a ^ 3)⁻¹ ≤ (a ^ 4)⁻¹ :=
    inv_anti₀ (pow_pos ha 4) (pow_le_pow_of_le_one ha.le ha1 (by norm_num))
  have hd0 : 0 ≤ ‖x - y‖ := norm_nonneg _
  have ha4 : 0 < (a ^ 4)⁻¹ := by positivity
  obtain ⟨hl0, hl1, hl2⟩ := hC₁' a ha x y ℓ
  set E := clampField 1 f T with hEdef
  -- the three differences
  have hCn : |(N : ℝ)⁻¹ * ∑ j : Fin N, kernelComponent φ a x ℓ (X j) -
      (N : ℝ)⁻¹ * ∑ j : Fin N, kernelComponent φ a y ℓ (X j)| ≤ C₁ * (a ^ 3)⁻¹ * ‖x - y‖ := by
    rw [← mul_sub, ← Finset.sum_sub_distrib, abs_mul, abs_of_nonneg (by positivity)]
    rcases Nat.eq_zero_or_pos N with h0 | h0
    · subst h0; simp; positivity
    have hNp : (0 : ℝ) < N := by exact_mod_cast h0
    calc (N : ℝ)⁻¹ * |∑ j, (kernelComponent φ a x ℓ (X j) - kernelComponent φ a y ℓ (X j))|
        ≤ (N : ℝ)⁻¹ * ∑ j : Fin N, (C₁ * (a ^ 3)⁻¹ * ‖x - y‖) :=
          mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
            (Finset.sum_le_sum fun j _ => hl0 (phase (X j) 0))) (by positivity)
      _ = _ := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          field_simp
  have hAρ : |(∫ z, f t z * testH φ a x ℓ z) - ∫ z, f t z * testH φ a y ℓ z| ≤
      Kf * (C₁ * (a ^ 3)⁻¹ * ‖x - y‖) := by
    obtain ⟨-, hx0, -, -⟩ := hCg a ha x ℓ
    obtain ⟨-, hy0, -, -⟩ := hCg a ha y ℓ
    obtain ⟨hx3, -, -, -, -⟩ := hCg a ha x ℓ
    obtain ⟨hy3, -, -, -, -⟩ := hCg a ha y ℓ
    obtain ⟨ix, -⟩ := hKf' t ht _ hx3.continuous _ hx0
    obtain ⟨iy, -⟩ := hKf' t ht _ hy3.continuous _ hy0
    have e : (∫ z, f t z * testH φ a x ℓ z) - ∫ z, f t z * testH φ a y ℓ z =
        ∫ z, (f t z * testH φ a x ℓ z - f t z * testH φ a y ℓ z) := by
      set_option pp.explicit true in exact (integral_sub ix iy).symm
    rw [e]
    have := (hKf' t ht (fun z => testH φ a x ℓ z - testH φ a y ℓ z)
      (hx3.continuous.sub hy3.continuous) _ hl0).2
    simpa only [mul_sub] using this
  have hI : |(∫ s in (0 : ℝ)..t, rieszT P Bm ν E φ a s t N
            (fun i => toPhaseL ((Yp s).1 i, (Yp s).2 i))
            (fun i => clipTerm ψ ξ a (fun _ => β) E N s (Yp s).1 i) x ℓ) -
      ∫ s in (0 : ℝ)..t, rieszT P Bm ν E φ a s t N
            (fun i => toPhaseL ((Yp s).1 i, (Yp s).2 i))
            (fun i => clipTerm ψ ξ a (fun _ => β) E N s (Yp s).1 i) y ℓ| ≤
      T * (C₂ * Real.exp ((1 + B) * T) * 2) * (a ^ 4)⁻¹ * ‖x - y‖ := by
    have ix := intervalIntegrable_rieszT_path.{u} hφ hψ hξ hBm ν hE hB0 hB ha hβ hN ht.1 hY x ℓ
    have iy := intervalIntegrable_rieszT_path.{u} hφ hψ hξ hBm ν hE hB0 hB ha hβ hN ht.1 hY y ℓ
    rw [← intervalIntegral.integral_sub ix iy, ← Real.norm_eq_abs]
    refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := C₂ * (a ^ 4)⁻¹ *
      Real.exp ((1 + B) * T) * (2 * β) * ‖x - y‖) fun s hs => ?_).trans ?_
    · rw [uIoc_of_le ht.1] at hs
      have hst : s ≤ t := hs.2
      have h := hC₂' P Bm hBm ν hE hB0 hB ha hst N
        (fun i => toPhaseL ((Yp s).1 i, (Yp s).2 i))
        (fun i => clipTerm ψ ξ a (fun _ => β) E N s (Yp s).1 i) (β := 2 * β) (by positivity)
        (fun i => norm_clipTerm_le hξ (b := fun _ => β) (s := s) hβ E a N (Yp s).1 i) x y ℓ
      rw [Real.norm_eq_abs]
      refine h.trans ?_
      have : Real.exp ((1 + B) * (t - s)) ≤ Real.exp ((1 + B) * T) :=
        Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (by linarith [hs.1, ht.2]) (by linarith))
      have h2 : 0 ≤ C₂ * (a ^ 4)⁻¹ := by positivity
      calc C₂ * (a ^ 4)⁻¹ * Real.exp ((1 + B) * (t - s)) * (2 * β) * ‖x - y‖
          ≤ C₂ * (a ^ 4)⁻¹ * Real.exp ((1 + B) * T) * (2 * β) * ‖x - y‖ := by gcongr
        _ = _ := by ring
    · have hβ2 : β ≤ 1 := hβ1
      have h2 : 0 ≤ C₂ * (a ^ 4)⁻¹ * Real.exp ((1 + B) * T) * ‖x - y‖ := by positivity
      rw [sub_zero, abs_of_nonneg ht.1]
      nlinarith [mul_le_mul_of_nonneg_left hβ2 h2, ht.2, mul_nonneg h2 hβ.le,
        mul_le_mul_of_nonneg_left ht.2 (mul_nonneg h2 hβ.le)]
  -- assembly
  have hsplit : (((N : ℝ)⁻¹ * ∑ j : Fin N, kernelComponent φ a x ℓ (X j) -
            ∫ z, f t z * testH φ a x ℓ z) - ∫ s in (0 : ℝ)..t, rieszT P Bm ν E φ a s t N
            (fun i => toPhaseL ((Yp s).1 i, (Yp s).2 i))
            (fun i => clipTerm ψ ξ a (fun _ => β) E N s (Yp s).1 i) x ℓ) -
        (((N : ℝ)⁻¹ * ∑ j : Fin N, kernelComponent φ a y ℓ (X j) -
            ∫ z, f t z * testH φ a y ℓ z) - ∫ s in (0 : ℝ)..t, rieszT P Bm ν E φ a s t N
            (fun i => toPhaseL ((Yp s).1 i, (Yp s).2 i))
            (fun i => clipTerm ψ ξ a (fun _ => β) E N s (Yp s).1 i) y ℓ) =
      ((N : ℝ)⁻¹ * ∑ j : Fin N, kernelComponent φ a x ℓ (X j) -
          (N : ℝ)⁻¹ * ∑ j : Fin N, kernelComponent φ a y ℓ (X j)) -
        ((∫ z, f t z * testH φ a x ℓ z) - ∫ z, f t z * testH φ a y ℓ z) -
        ((∫ s in (0 : ℝ)..t, rieszT P Bm ν E φ a s t N
            (fun i => toPhaseL ((Yp s).1 i, (Yp s).2 i))
            (fun i => clipTerm ψ ξ a (fun _ => β) E N s (Yp s).1 i) x ℓ) -
          ∫ s in (0 : ℝ)..t, rieszT P Bm ν E φ a s t N
            (fun i => toPhaseL ((Yp s).1 i, (Yp s).2 i))
            (fun i => clipTerm ψ ξ a (fun _ => β) E N s (Yp s).1 i) y ℓ) := by ring
  rw [hsplit]
  refine (abs_sub _ _).trans ((add_le_add ((abs_sub _ _).trans (add_le_add hCn hAρ)) hI).trans ?_)
  have e1 : C₁ * (a ^ 3)⁻¹ * ‖x - y‖ ≤ C₁ * (a ^ 4)⁻¹ * ‖x - y‖ := by gcongr
  have e2 : Kf * (C₁ * (a ^ 3)⁻¹ * ‖x - y‖) ≤ Kf * (C₁ * (a ^ 4)⁻¹ * ‖x - y‖) := by gcongr
  nlinarith [e1, e2]

end TerminalFieldCoulomb.Cube
