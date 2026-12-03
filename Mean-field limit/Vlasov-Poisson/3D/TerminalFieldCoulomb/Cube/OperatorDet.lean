import Mathlib
import TerminalFieldCoulomb.Cube.RieszQNorm
import TerminalFieldCoulomb.Cube.SignedEstimate
import TerminalFieldCoulomb.Prescribed.FlowMarginal

/-!
# The deterministic core of `cube_operator` (manuscript the corresponding source passage)

The source bounds the *vector* norm `‖T_{s,t}c‖_p`.  `rieszTVec` is the vector field whose
components are `rieszT … x ℓ` (the corresponding source passage), packed by `WithLp.toLp 2`; `‖v‖ ≤ ∑_ℓ |v^ℓ|` and the
per-component bound of `cube_riesz_repr` give the vector bound with constant `9Cp`.

* `eLpNorm_rieszTVec_le`: `‖T_{s,t}c‖_p ≤ 9Cp · C_Tτ A^{1-1/p} (N⁻¹∑|cᵢ|^p)^{1/p}` under the
  sup-form bound `A_{s,t} ≤ A`;
* `cube_operator_det` (the corresponding source passage, nonexceptional `s`): with `cᵢ = clipTerm` at time `s`,
  `Zᵢ` the particle phase at `s`, the prescribed field `E = clampField 1 f T` (`= K * ρ` on
  `[0,T]`) in both the clip and the flow, and the helper hypotheses `A_{s,s} ≤ 2C₁` and
  `A_{s,t} ≤ 2C₁` in sup form,
  `‖T_{s,t}c‖_p ≤ C_T p (t-s)(‖D_s‖_p + a²)`;
* `cube_operator_exceptional` (the corresponding source passage, exceptional `s`): with no occupation hypothesis
  (`A_{s,t} ≤ C a⁻³` is proved here from `‖φ_a‖_∞ = a⁻³‖φ‖_∞`) and `|cᵢ| ≤ 2b`,
  `‖T_{s,t}c‖_p ≤ C_T p (t-s) max(1, a⁻³) b(s)`; `cube_operator_exceptional_of_le_one` is the
  source form `C_T p a⁻³ b` for `a ≤ 1` (with the extra factor `t - s ≤ T`).

The `cube_operator` is not claimed here: the occupation bounds enter only as helper
hypotheses.  Owed downstream: measurability (and finiteness) in `s` of the time integrand.
-/

namespace TerminalFieldCoulomb.Cube

open MeasureTheory Set Metric
open scoped ENNReal NNReal
open TerminalFieldCoulomb TerminalFieldCoulomb.Potential TerminalFieldCoulomb.Prescribed
  TerminalFieldCoulomb.Glassey TerminalFieldCoulomb.Hierarchy

universe u

/-- `‖v‖ ≤ ∑_ℓ |v^ℓ|` on `Space = ℝ³` (Euclidean norm). -/
theorem norm_le_sum_abs_apply (v : Space) : ‖v‖ ≤ ∑ ℓ, |v ℓ| := by
  rw [EuclideanSpace.norm_eq, Real.sqrt_le_left (Finset.sum_nonneg fun _ _ => abs_nonneg _)]
  calc ∑ ℓ, ‖v ℓ‖ ^ 2 = ∑ ℓ, |v ℓ| ^ 2 := by simp [Real.norm_eq_abs]
    _ ≤ (∑ ℓ, |v ℓ|) ^ 2 :=
        Finset.sum_sq_le_sq_sum_of_nonneg fun _ _ => abs_nonneg _

/-- `x^e ≤ max 1 x` for `x ≥ 0`, `0 ≤ e ≤ 1`. -/
theorem rpow_le_max_one {x e : ℝ} (hx : 0 ≤ x) (he0 : 0 ≤ e) (he1 : e ≤ 1) :
    x ^ e ≤ max 1 x := by
  rcases le_total x 1 with h | h
  · exact (Real.rpow_le_one hx h he0).trans (le_max_left _ _)
  · calc x ^ e ≤ x ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le h he1
      _ = x := Real.rpow_one x
      _ ≤ _ := le_max_right _ _

section Flow

variable {Ω : Type*} [MeasurableSpace Ω]

/-- **The vector signed response** `T_{s,t}c(x) ∈ ℝ³` with components `rieszT … x ℓ` (the corresponding source passage). -/
noncomputable def rieszTVec (P : Measure Ω) (Bm : ℝ≥0 → Ω → Space) (ν : ℝ)
    (E : ℝ → Space → Space) (φ : Space → ℝ) (a s t : ℝ) (N : ℕ) (Z : Fin N → Phase)
    (c : Fin N → Space) (x : Space) : Space :=
  WithLp.toLp 2 (fun ℓ => rieszT P Bm ν E φ a s t N Z c x ℓ)

end Flow

/-- **Vector form of the Riesz bound**: with `C` from `cube_multiplier` (chosen first),
`‖T_{s,t}c‖_p ≤ 9Cp · (t-s)e^{(1+B)(t-s)} A^{1-1/p} (N⁻¹ ∑ᵢ |cᵢ|^p)^{1/p}` for `p ≥ 2`, whenever
`N⁻¹ ∑ᵢ wᵢ(x) ≤ A` for all `x`. -/
theorem eLpNorm_rieszTVec_le : ∃ C : ℝ, 0 ≤ C ∧
    ∀ {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (Bm : ℝ≥0 → Ω → Space) (ν : ℝ) (E : ℝ → Space → Space)
      (DE : ℝ → Space → Space →L[ℝ] Space), IsC1SpaceField E DE → ∀ B : ℝ, 0 ≤ B →
      (∀ r x, ‖DE r x‖ ≤ B) → (∀ r, Measurable (Bm r)) →
      (∀ᵐ ω ∂P, Continuous fun r => Bm r ω) → ∀ φ : Space → ℝ, IsRadialMollifier φ →
      ∀ a : ℝ, 0 < a → ∀ s t : ℝ, s ≤ t → ∀ (N : ℕ) (Z : Fin N → Phase) (c : Fin N → Space)
      (A : ℝ), (∀ x, (N : ℝ)⁻¹ * ∑ i, rieszWeight P Bm ν E φ a s t (Z i) x ≤ A) →
      ∀ p : ℝ, 2 ≤ p →
        eLpNorm (rieszTVec P Bm ν E φ a s t N Z c) (ENNReal.ofReal p) volume ≤
          ENNReal.ofReal (9 * (C * p) * ((t - s) * Real.exp ((1 + B) * (t - s)) *
            A ^ (1 - 1 / p) * ((N : ℝ)⁻¹ * ∑ i, ‖c i‖ ^ p) ^ (1 / p))) := by
  obtain ⟨C, hC0, hC⟩ := cube_riesz_repr.{u}
  obtain ⟨Cm, -, hCm⟩ := cube_multiplier
  refine ⟨C, hC0, ?_⟩
  intro Ω _ P _ Bm ν E DE hE B hB hDE hBm hBc φ hφ a ha s t hst N Z c A hA p hp
  have : Fact (1 ≤ ENNReal.ofReal p) := ⟨ENNReal.one_le_ofReal.2 (by linarith)⟩
  have hmeas : ∀ ℓ : Fin 3,
      AEStronglyMeasurable (fun x => rieszT P Bm ν E φ a s t N Z c x ℓ) volume := fun ℓ => by
    choose T hT _ _ using fun j => (hCm j ℓ p hp).2
    exact aestronglyMeasurable_rieszT hE hB hDE hBm hBc hφ ha hst N Z c ℓ hp T hT
  calc eLpNorm (rieszTVec P Bm ν E φ a s t N Z c) (ENNReal.ofReal p) volume
      ≤ eLpNorm (∑ ℓ : Fin 3, fun x => ‖rieszT P Bm ν E φ a s t N Z c x ℓ‖)
          (ENNReal.ofReal p) volume := by
        refine eLpNorm_mono (((PiLp.continuous_toLp 2 _).measurable.comp_aemeasurable
          (AEMeasurable.of_eval (fun ℓ => (hmeas ℓ).aemeasurable))).aestronglyMeasurable)
          fun x => ?_
        rw [Finset.sum_apply, Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ => norm_nonneg _)]
        exact (norm_le_sum_abs_apply _).trans (le_of_eq (by simp [rieszTVec, Real.norm_eq_abs]))
    _ ≤ ∑ ℓ : Fin 3, eLpNorm (fun x => ‖rieszT P Bm ν E φ a s t N Z c x ℓ‖)
          (ENNReal.ofReal p) volume :=
        eLpNorm_sum_le (ENNReal.one_le_ofReal.2 (by linarith))
    _ ≤ ∑ _ℓ : Fin 3, ENNReal.ofReal (3 * (C * p) * ((t - s) * Real.exp ((1 + B) * (t - s)) *
            A ^ (1 - 1 / p) * ((N : ℝ)⁻¹ * ∑ i, ‖c i‖ ^ p) ^ (1 / p))) := by
        refine Finset.sum_le_sum fun ℓ _ => ?_
        rw [eLpNorm_norm _ (hmeas ℓ)]
        exact hC P Bm ν E DE hE B hB hDE hBm hBc φ hφ a ha s t hst N Z c A hA p hp ℓ
    _ = _ := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by norm_num)]
        congr 1
        push_cast
        ring

/-- **Deterministic core of `cube_operator`** (the corresponding source passage, nonexceptional `s`).  For `φ` a radial
mollifier supported in `B_{1/2}`, the VP solution `f` and `T`, `C₁` fixed first, there is `C_T` such
that for all prescribed-flow data, `a > 0`, `0 ≤ s ≤ t ≤ T`, `b`, `N`, particle phases `Zᵢ` at
time `s` (positions `Xᵢ = (Zᵢ).pos`), with the clipped terms `cᵢ = clipTerm` at time `s` and the
same field `E = clampField 1 f T` (`= K * ρ` on `[0,T]`) in the clip and in the flow, and under the
helper hypotheses `A_{s,s} ≤ 2C₁` and `A_{s,t} ≤ 2C₁` (sup form), for every `p ≥ 2`:

  `‖T_{s,t}c‖_p ≤ C_T p (t-s) (‖D_s‖_p + a²)`,  `D_s = (K * φ_a) * (μ_s^x - ρ_s)`. -/
theorem cube_operator_det {f₀ : Phase → ℝ} {f : ℝ → Phase → ℝ}
    (hf : IsC1VlasovPoissonSolution 1 f₀ f) (hfs : HasLocallyBoundedSupport f)
    {φ : Space → ℝ} (hφ : IsRadialMollifier φ)
    (hφs : tsupport φ ⊆ closedBall (0 : Space) (1 / 2)) {ξ : ℝ → ℝ} (hξ : IsClipProfile ξ)
    (T C₁ : ℝ) :
    ∃ CT : ℝ, 0 ≤ CT ∧
    ∀ {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (Bm : ℝ≥0 → Ω → Space) (ν : ℝ), (∀ r, Measurable (Bm r)) →
      (∀ᵐ ω ∂P, Continuous fun r => Bm r ω) →
      ∀ a : ℝ, 0 < a → ∀ s t : ℝ, 0 ≤ s → s ≤ t → t ≤ T → ∀ (b : ℝ → ℝ) (N : ℕ)
      (Z : Fin N → Phase),
      (∀ y, (N : ℝ)⁻¹ * ∑ i, mollScale φ a (y - (Z i).pos) ≤ 2 * C₁) →
      (∀ x, (N : ℝ)⁻¹ * ∑ i, rieszWeight P Bm ν (clampField 1 f T) φ a s t (Z i) x ≤ 2 * C₁) →
      ∀ p : ℝ, 2 ≤ p →
        eLpNorm (rieszTVec P Bm ν (clampField 1 f T) φ a s t N Z
            (fun i => clipTerm (selfConv φ) ξ a b (clampField 1 f T) N s
              (fun j => (Z j).pos) i)) (ENNReal.ofReal p) volume ≤
          ENNReal.ofReal (CT * p * (t - s)) *
            (eLpNorm (cubeSignedD φ a N (fun j => (Z j).pos) (spatialDensity f s))
              (ENNReal.ofReal p) volume + ENNReal.ofReal (a ^ 2)) := by
  rcases lt_or_ge T 0 with hT | hT
  · refine ⟨0, le_rfl, ?_⟩
    intro Ω _ P _ Bm ν _ _ a _ s t hs hst htT
    exfalso; linarith
  obtain ⟨Cm, hCm0, hCm⟩ := eLpNorm_rieszTVec_le.{u}
  obtain ⟨DE, hE, ⟨B, hB, hDE⟩, -, -⟩ := vpField_isC1SpaceField hT hf hfs
  obtain ⟨Cs, hCs0, hCs⟩ := cube_signed_estimate_det hφ hφs hξ hf hfs T
  have hm1 : 1 ≤ max 1 (2 * C₁) := le_max_left _ _
  have hm0 : 0 ≤ max 1 (2 * C₁) := zero_le_one.trans hm1
  have hmm0 : 0 ≤ max (max 1 (2 * C₁)) Cs := hm0.trans (le_max_left _ _)
  refine ⟨9 * Cm * Real.exp ((1 + B) * T) * max 1 (2 * C₁) * max (max 1 (2 * C₁)) Cs,
    by positivity, ?_⟩
  intro Ω _ P _ Bm ν hBm hBc a ha s t hs hst htT b N Z hAss hAst p hp
  have hp0 : 0 < p := by linarith
  have hsT : s ∈ Icc 0 T := ⟨hs, hst.trans htT⟩
  have hMeq : (N : ℝ)⁻¹ * ∑ i, ‖clipTerm (selfConv φ) ξ a b (clampField 1 f T) N s
      (fun j => (Z j).pos) i‖ ^ p = (N : ℝ)⁻¹ * ∑ i, ‖clipTerm (selfConv φ) ξ a b
      (coulombField f) N s (fun j => (Z j).pos) i‖ ^ p := by
    simp only [clipTerm, clampField_of_mem hsT, one_smul]
  have hC10 : 0 ≤ 2 * C₁ := (mul_nonneg (by positivity)
    (Finset.sum_nonneg fun i _ => hφ.mollScale_nonneg ha _)).trans (hAss 0)
  have hK0 : 0 ≤ (t - s) * Real.exp ((1 + B) * (t - s)) :=
    mul_nonneg (by linarith) (Real.exp_pos _).le
  have hKle : (t - s) * Real.exp ((1 + B) * (t - s)) ≤ (t - s) * Real.exp ((1 + B) * T) :=
    mul_le_mul_of_nonneg_left (Real.exp_le_exp.2
      (mul_le_mul_of_nonneg_left (by linarith) (by linarith))) (by linarith)
  have hr1 : (2 * C₁) ^ (1 - 1 / p) ≤ max 1 (2 * C₁) :=
    rpow_le_max_one hC10 (by rw [sub_nonneg, div_le_one hp0]; linarith)
      (by have : 0 ≤ 1 / p := by positivity
          linarith)
  have hr2 : (2 * C₁) ^ (1 / p) ≤ max 1 (2 * C₁) :=
    rpow_le_max_one hC10 (by positivity) (by rw [div_le_one hp0]; linarith)
  have hX0 : 0 ≤ 9 * (Cm * p) * ((t - s) * Real.exp ((1 + B) * (t - s)) *
      (2 * C₁) ^ (1 - 1 / p)) := by positivity
  have h1 := hCm P Bm ν _ DE hE B hB hDE hBm hBc φ hφ a ha s t hst N Z
    (fun i => clipTerm (selfConv φ) ξ a b (clampField 1 f T) N s (fun j => (Z j).pos) i)
    (2 * C₁) hAst p hp
  have h2 := hCs a ha s hsT b N (fun j => (Z j).pos) p (by linarith) C₁ hAss
  rw [← hMeq] at h2
  calc _ ≤ _ := h1
    _ = ENNReal.ofReal (9 * (Cm * p) * ((t - s) * Real.exp ((1 + B) * (t - s)) *
          (2 * C₁) ^ (1 - 1 / p))) *
        ENNReal.ofReal (((N : ℝ)⁻¹ * ∑ i, ‖clipTerm (selfConv φ) ξ a b (clampField 1 f T) N s
          (fun j => (Z j).pos) i‖ ^ p) ^ (1 / p)) := by
        rw [← ENNReal.ofReal_mul hX0]; congr 1; ring
    _ ≤ ENNReal.ofReal (9 * (Cm * p) * ((t - s) * Real.exp ((1 + B) * (t - s)) *
          (2 * C₁) ^ (1 - 1 / p))) *
        (ENNReal.ofReal (max (max 1 (2 * C₁)) Cs) *
            eLpNorm (cubeSignedD φ a N (fun j => (Z j).pos) (spatialDensity f s))
              (ENNReal.ofReal p) volume +
          ENNReal.ofReal (max (max 1 (2 * C₁)) Cs) * ENNReal.ofReal (a ^ 2)) := by
        refine mul_le_mul_right (h2.trans (add_le_add ?_ ?_)) _
        · exact mul_le_mul_left (ENNReal.ofReal_le_ofReal (hr2.trans (le_max_left _ _))) _
        · rw [← ENNReal.ofReal_mul hmm0]
          exact ENNReal.ofReal_le_ofReal
            (mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg a))
    _ = ENNReal.ofReal (9 * (Cm * p) * ((t - s) * Real.exp ((1 + B) * (t - s)) *
          (2 * C₁) ^ (1 - 1 / p)) * max (max 1 (2 * C₁)) Cs) *
        (eLpNorm (cubeSignedD φ a N (fun j => (Z j).pos) (spatialDensity f s))
              (ENNReal.ofReal p) volume + ENNReal.ofReal (a ^ 2)) := by
        rw [ENNReal.ofReal_mul hX0]; ring
    _ ≤ _ := by
        refine mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _
        calc 9 * (Cm * p) * ((t - s) * Real.exp ((1 + B) * (t - s)) *
              (2 * C₁) ^ (1 - 1 / p)) * max (max 1 (2 * C₁)) Cs
            ≤ 9 * (Cm * p) * ((t - s) * Real.exp ((1 + B) * T) * max 1 (2 * C₁)) *
              max (max 1 (2 * C₁)) Cs := by gcongr
          _ = _ := by ring

/-- `max 1 (xy) ≤ max 1 x · max 1 y` for `y ≥ 0`. -/
theorem max_one_mul_le {x y : ℝ} (hy : 0 ≤ y) : max 1 (x * y) ≤ max 1 x * max 1 y :=
  max_le (one_le_mul_of_one_le_of_one_le (le_max_left _ _) (le_max_left _ _))
    (mul_le_mul (le_max_right _ _) (le_max_right _ _) hy (zero_le_one.trans (le_max_left _ _)))

/-- `A_{s,t} ≤ ‖φ_a‖_∞`: each weight `wᵢ(x) = 𝔼 φ_a(x - Y_t)` is at most `a⁻³ M₀` when
`φ ≤ M₀` (`φ_a(y) = a⁻³ φ(y/a)`). -/
theorem rieszWeight_le_inv_cube {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Bm : ℝ≥0 → Ω → Space} {ν : ℝ} {E : ℝ → Space → Space}
    {φ : Space → ℝ} (hφ : IsRadialMollifier φ) {M₀ : ℝ} (hM₀ : ∀ y, φ y ≤ M₀) {a : ℝ}
    (ha : 0 < a) (s t : ℝ) (z : Phase) (x : Space) :
    rieszWeight P Bm ν E φ a s t z x ≤ (a ^ 3)⁻¹ * M₀ := by
  have hb : ∀ ω, ‖mollScale φ a (x - (presFlow E (noisePath Bm ν ω) s z t).pos)‖ ≤
      (a ^ 3)⁻¹ * M₀ := fun ω => by
    rw [Real.norm_of_nonneg (hφ.mollScale_nonneg ha _)]
    exact mul_le_mul_of_nonneg_left (hM₀ _) (by positivity)
  have h := norm_integral_le_of_norm_le_const (μ := P) (Filter.Eventually.of_forall hb)
  rw [probReal_univ, mul_one] at h
  exact (le_abs_self _).trans h

/-- **Exceptional-time form of `cube_operator`** (the corresponding source passage).  No occupation hypothesis: the bound
`A_{s,t} ≤ C a⁻³` is `rieszWeight_le_inv_cube`, and `|cᵢ| ≤ 2b(s)` is the clip bound.  For the VP
solution `f` and `T` fixed first, there is `C_T` such that for all prescribed-flow data, `a > 0`,
`0 ≤ s ≤ t ≤ T`, `b` with `b(s) > 0`, `N`, `Zᵢ`, and `p ≥ 2`,

  `‖T_{s,t}c‖_p ≤ C_T p (t-s) max(1, a⁻³) b(s)`. -/
theorem cube_operator_exceptional {f₀ : Phase → ℝ} {f : ℝ → Phase → ℝ}
    (hf : IsC1VlasovPoissonSolution 1 f₀ f) (hfs : HasLocallyBoundedSupport f)
    {φ : Space → ℝ} (hφ : IsRadialMollifier φ) {ξ : ℝ → ℝ} (hξ : IsClipProfile ξ) (T : ℝ) :
    ∃ CT : ℝ, 0 ≤ CT ∧
    ∀ {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (Bm : ℝ≥0 → Ω → Space) (ν : ℝ), (∀ r, Measurable (Bm r)) →
      (∀ᵐ ω ∂P, Continuous fun r => Bm r ω) →
      ∀ a : ℝ, 0 < a → ∀ s t : ℝ, 0 ≤ s → s ≤ t → t ≤ T → ∀ (b : ℝ → ℝ), 0 < b s →
      ∀ (N : ℕ) (Z : Fin N → Phase) (ψ : Space → ℝ), ∀ p : ℝ, 2 ≤ p →
        eLpNorm (rieszTVec P Bm ν (clampField 1 f T) φ a s t N Z
            (fun i => clipTerm ψ ξ a b (clampField 1 f T) N s
              (fun j => (Z j).pos) i)) (ENNReal.ofReal p) volume ≤
          ENNReal.ofReal (CT * p * (t - s) * max 1 (a ^ 3)⁻¹ * b s) := by
  rcases lt_or_ge T 0 with hT | hT
  · refine ⟨0, le_rfl, ?_⟩
    intro Ω _ P _ Bm ν _ _ a _ s t hs hst htT
    exfalso; linarith
  obtain ⟨Cm, hCm0, hCm⟩ := eLpNorm_rieszTVec_le.{u}
  obtain ⟨DE, hE, ⟨B, hB, hDE⟩, -, -⟩ := vpField_isC1SpaceField hT hf hfs
  obtain ⟨M, hM⟩ := hφ.exists_bound_mollScale (a := 1) one_pos
  have hM₀ : ∀ y, φ y ≤ max M 0 := fun y => by
    have := hM y
    simp only [mollScale, one_pow, inv_one, one_smul, one_mul] at this
    exact (le_abs_self _).trans (this.trans (le_max_left _ _))
  have hM1 : 1 ≤ max 1 (max M 0) := le_max_left _ _
  refine ⟨9 * Cm * Real.exp ((1 + B) * T) * max 1 (max M 0) * 2, by positivity, ?_⟩
  intro Ω _ P _ Bm ν hBm hBc a ha s t hs hst htT b hb N Z ψ p hp
  have hp0 : 0 < p := by linarith
  set c : Fin N → Space := fun i => clipTerm ψ ξ a b (clampField 1 f T) N s
    (fun j => (Z j).pos) i with hc
  have hcb : ∀ i, ‖c i‖ ≤ 2 * b s := fun i => norm_clip_le_two_mul hξ hb _
  have hK0 : 0 ≤ (t - s) * Real.exp ((1 + B) * (t - s)) :=
    mul_nonneg (by linarith) (Real.exp_pos _).le
  have hKle : (t - s) * Real.exp ((1 + B) * (t - s)) ≤ (t - s) * Real.exp ((1 + B) * T) :=
    mul_le_mul_of_nonneg_left (Real.exp_le_exp.2
      (mul_le_mul_of_nonneg_left (by linarith) (by linarith))) (by linarith)
  have hA0 : 0 ≤ (a ^ 3)⁻¹ * max M 0 := by positivity
  have hr1 : ((a ^ 3)⁻¹ * max M 0) ^ (1 - 1 / p) ≤ max 1 (max M 0) * max 1 (a ^ 3)⁻¹ := by
    refine (rpow_le_max_one hA0 (by rw [sub_nonneg, div_le_one hp0]; linarith)
      (by have : 0 ≤ 1 / p := by positivity
          linarith)).trans ?_
    rw [mul_comm ((a ^ 3)⁻¹)]
    exact max_one_mul_le (by positivity)
  have hS0 : 0 ≤ (N : ℝ)⁻¹ * ∑ i, ‖c i‖ ^ p :=
    mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ => Real.rpow_nonneg (norm_nonneg _) _)
  have hS : (N : ℝ)⁻¹ * ∑ i, ‖c i‖ ^ p ≤ (2 * b s) ^ p := by
    calc (N : ℝ)⁻¹ * ∑ i, ‖c i‖ ^ p ≤ (N : ℝ)⁻¹ * ∑ _i : Fin N, (2 * b s) ^ p :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ =>
            Real.rpow_le_rpow (norm_nonneg _) (hcb i) hp0.le) (by positivity)
      _ = ((N : ℝ)⁻¹ * N) * (2 * b s) ^ p := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
      _ ≤ 1 * (2 * b s) ^ p := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          rcases Nat.eq_zero_or_pos N with h | h
          · simp [h]
          · rw [inv_mul_cancel₀ (by positivity)]
      _ = _ := one_mul _
  have hS' : ((N : ℝ)⁻¹ * ∑ i, ‖c i‖ ^ p) ^ (1 / p) ≤ 2 * b s := by
    calc _ ≤ ((2 * b s) ^ p) ^ (1 / p) := Real.rpow_le_rpow hS0 hS (by positivity)
      _ = 2 * b s := by rw [one_div, Real.rpow_rpow_inv (by positivity) hp0.ne']
  have h1 := hCm P Bm ν _ DE hE B hB hDE hBm hBc φ hφ a ha s t hst N Z c
    ((a ^ 3)⁻¹ * max M 0) (fun x => ?_) p hp
  · refine h1.trans (ENNReal.ofReal_le_ofReal ?_)
    calc 9 * (Cm * p) * ((t - s) * Real.exp ((1 + B) * (t - s)) *
          ((a ^ 3)⁻¹ * max M 0) ^ (1 - 1 / p) * ((N : ℝ)⁻¹ * ∑ i, ‖c i‖ ^ p) ^ (1 / p))
        ≤ 9 * (Cm * p) * ((t - s) * Real.exp ((1 + B) * T) *
          (max 1 (max M 0) * max 1 (a ^ 3)⁻¹) * (2 * b s)) := by gcongr
      _ = _ := by ring
  · calc (N : ℝ)⁻¹ * ∑ i, rieszWeight P Bm ν (clampField 1 f T) φ a s t (Z i) x
        ≤ (N : ℝ)⁻¹ * ∑ _i : Fin N, (a ^ 3)⁻¹ * max M 0 :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ =>
            rieszWeight_le_inv_cube hφ hM₀ ha s t (Z i) x) (by positivity)
      _ = ((N : ℝ)⁻¹ * N) * ((a ^ 3)⁻¹ * max M 0) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
      _ ≤ 1 * ((a ^ 3)⁻¹ * max M 0) := by
          refine mul_le_mul_of_nonneg_right ?_ hA0
          rcases Nat.eq_zero_or_pos N with h | h
          · simp [h]
          · rw [inv_mul_cancel₀ (by positivity)]
      _ = _ := one_mul _

/-- **Exceptional-time form, source shape** (the corresponding source passage): for `0 < a ≤ 1`,
`‖T_{s,t}c‖_p ≤ C_T p (t-s) a⁻³ b(s)`. -/
theorem cube_operator_exceptional_of_le_one {f₀ : Phase → ℝ} {f : ℝ → Phase → ℝ}
    (hf : IsC1VlasovPoissonSolution 1 f₀ f) (hfs : HasLocallyBoundedSupport f)
    {φ : Space → ℝ} (hφ : IsRadialMollifier φ) {ξ : ℝ → ℝ} (hξ : IsClipProfile ξ) (T : ℝ) :
    ∃ CT : ℝ, 0 ≤ CT ∧
    ∀ {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (Bm : ℝ≥0 → Ω → Space) (ν : ℝ), (∀ r, Measurable (Bm r)) →
      (∀ᵐ ω ∂P, Continuous fun r => Bm r ω) →
      ∀ a : ℝ, 0 < a → a ≤ 1 → ∀ s t : ℝ, 0 ≤ s → s ≤ t → t ≤ T → ∀ (b : ℝ → ℝ), 0 < b s →
      ∀ (N : ℕ) (Z : Fin N → Phase) (ψ : Space → ℝ), ∀ p : ℝ, 2 ≤ p →
        eLpNorm (rieszTVec P Bm ν (clampField 1 f T) φ a s t N Z
            (fun i => clipTerm ψ ξ a b (clampField 1 f T) N s
              (fun j => (Z j).pos) i)) (ENNReal.ofReal p) volume ≤
          ENNReal.ofReal (CT * p * (t - s) * (a ^ 3)⁻¹ * b s) := by
  obtain ⟨CT, hCT, h⟩ := cube_operator_exceptional.{u} hf hfs hφ hξ T
  refine ⟨CT, hCT, ?_⟩
  intro Ω _ P _ Bm ν hBm hBc a ha ha1 s t hs hst htT b hb N Z ψ p hp
  have e : max 1 (a ^ 3)⁻¹ = (a ^ 3)⁻¹ :=
    max_eq_right (one_le_inv₀ (by positivity) |>.2 (pow_le_one₀ ha.le ha1))
  simpa [e] using h P Bm ν hBm hBc a ha s t hs hst htT b hb N Z ψ p hp

end TerminalFieldCoulomb.Cube
