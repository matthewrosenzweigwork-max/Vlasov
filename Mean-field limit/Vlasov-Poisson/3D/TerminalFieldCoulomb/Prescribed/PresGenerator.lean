import Mathlib
import TerminalFieldCoulomb.Prescribed.PresIncrement
import TerminalFieldCoulomb.Prescribed.PresMoments
import TerminalFieldCoulomb.Prescribed.Taylor2

/-!
# The generator of the prescribed process (for `pres_backward_equation`, the corresponding source passage)

`gen_estimate`: for a twice differentiable `f` on phase space with `‖f'‖ ≤ C₁`, `‖f''‖ ≤ C₂` and
a modulus `ε₂` of `f''` on `closedBall z δ`, and `0 ≤ a < b ≤ a + 1`,

  `|(E f(Ψ_{a,b}(z)) - f(z)) / (b - a) - (f'(z)(v, E(s, y)) + ν Σᵢ f''(z)(eᵢ, eᵢ))|`

is bounded by `genBound`, explicitly small when `b - a`, `θ`, `ε₂` and `ε_E` are small. The proof
is the second-order Taylor expansion of the source: `Δ = Ψ - z = (0, N) + D` with the noise
increment `N` (`E N = 0`, `E N Nᵀ = 2ν (b - a) I`) and the drift part `D = (b - a)(v, E) + o(b - a)`
(`presFlow_incr_bound`), the moments of `N` and of `∫ ‖w - w_a‖`, and the Taylor remainder
`taylor2_remainder_split`.
-/

namespace TerminalFieldCoulomb.Prescribed

open Set Filter Topology Metric MeasureTheory ProbabilityTheory Function
open scoped NNReal ENNReal
open TerminalFieldCoulomb.Glassey

/-! ### Elementary inequalities -/

theorem le_add_pow_four_div {I l : ℝ} (hI : 0 ≤ I) (hl : 0 < l) : I ≤ l + I ^ 4 / l ^ 3 := by
  rcases le_total I l with h | h
  · have : 0 ≤ I ^ 4 / l ^ 3 := by positivity
    linarith
  · have : I ≤ I ^ 4 / l ^ 3 := by
      rw [le_div_iff₀ (by positivity)]
      have : l ^ 3 ≤ I ^ 3 := pow_le_pow_left₀ hl.le h 3
      nlinarith [pow_nonneg hI 3]
    linarith

theorem sq_le_add_pow_four_div {I m : ℝ} (hm : 0 < m) : I ^ 2 ≤ m + I ^ 4 / m := by
  rw [← sub_nonneg]
  have : m + I ^ 4 / m - I ^ 2 = (m - I ^ 2) ^ 2 / m + I ^ 2 := by field_simp; ring
  rw [this]; positivity

theorem two_mul_le_sq_div {x y θ : ℝ} (hθ : 0 < θ) : 2 * x * y ≤ θ * x ^ 2 + y ^ 2 / θ := by
  rw [← sub_nonneg]
  have : θ * x ^ 2 + y ^ 2 / θ - 2 * x * y = (θ * x - y) ^ 2 / θ := by field_simp; ring
  rw [this]; positivity

theorem add_sq_le {x y : ℝ} : (x + y) ^ 2 ≤ 2 * x ^ 2 + 2 * y ^ 2 := by
  nlinarith [sq_nonneg (x - y)]

theorem add_pow_four_le {x y : ℝ} : (x + y) ^ 4 ≤ 8 * x ^ 4 + 8 * y ^ 4 := by
  have h1 := add_sq_le (x := x) (y := y)
  have h2 := add_sq_le (x := x ^ 2) (y := y ^ 2)
  have h0 : 0 ≤ (x + y) ^ 2 := sq_nonneg _
  calc (x + y) ^ 4 = ((x + y) ^ 2) ^ 2 := by ring
    _ ≤ (2 * x ^ 2 + 2 * y ^ 2) ^ 2 := by gcongr
    _ = 4 * (x ^ 2 + y ^ 2) ^ 2 := by ring
    _ ≤ 4 * (2 * (x ^ 2) ^ 2 + 2 * (y ^ 2) ^ 2) := by gcongr
    _ = 8 * x ^ 4 + 8 * y ^ 4 := by ring

/-! ### Moments of the drift part -/

section Moments

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- Moments of the drift part `D` from those of the path integral `I`. -/
theorem drift_moments {I : Ω → ℝ} {D : Ω → Phase} (hIm : Measurable I) (hI0 : ∀ ω, 0 ≤ I ω)
    (hDm : Measurable D) {ν k θ K α e : ℝ} (hν : 0 ≤ ν) (hk : 0 < k) (hk1 : k ≤ 1) (hθ : 0 < θ)
    (hK : 0 ≤ K) (hα : 0 ≤ α) (he : 0 ≤ e)
    (hI4i : Integrable (fun ω => I ω ^ 4) P) (hI4 : ∫ ω, I ω ^ 4 ∂P ≤ 108 * ν ^ 2 * k ^ 6)
    (V : Phase) (hDV : ∀ ω, ‖D ω - k • V‖ ≤ k * e + (1 + K) * I ω)
    (hD : ∀ ω, ‖D ω‖ ≤ k * α + (1 + K) * I ω) :
    (Integrable (fun ω => ‖D ω - k • V‖) P ∧
      ∫ ω, ‖D ω - k • V‖ ∂P ≤ k * e + (1 + K) * (θ * k + 108 * ν ^ 2 * k ^ 3 / θ ^ 3)) ∧
    (Integrable (fun ω => ‖D ω‖ ^ 2) P ∧
      ∫ ω, ‖D ω‖ ^ 2 ∂P ≤ k ^ 2 * (2 * α ^ 2 + 2 * (1 + K) ^ 2 * (1 + 108 * ν ^ 2))) ∧
    (Integrable (fun ω => ‖D ω‖ ^ 4) P ∧
      ∫ ω, ‖D ω‖ ^ 4 ∂P ≤ k ^ 2 * (8 * α ^ 4 + 864 * (1 + K) ^ 4 * ν ^ 2)) := by
  have hl : 0 < θ * k := mul_pos hθ hk
  have hk3 : 0 < k ^ 3 := by positivity
  have hK1 : 0 ≤ 1 + K := by linarith
  -- the path integral
  have hI1 : ∀ ω, I ω ≤ θ * k + I ω ^ 4 / (θ * k) ^ 3 := fun ω => le_add_pow_four_div (hI0 ω) hl
  have hI2 : ∀ ω, I ω ^ 2 ≤ k ^ 3 + I ω ^ 4 / k ^ 3 := fun ω => sq_le_add_pow_four_div hk3
  have hJ1 : Integrable (fun ω => θ * k + I ω ^ 4 / (θ * k) ^ 3) P :=
    (integrable_const _).add (hI4i.div_const _)
  have hJ2 : Integrable (fun ω => k ^ 3 + I ω ^ 4 / k ^ 3) P :=
    (integrable_const _).add (hI4i.div_const _)
  have hIi : Integrable I P := hJ1.mono' hIm.aestronglyMeasurable
    (Eventually.of_forall fun ω => by rw [Real.norm_eq_abs, abs_of_nonneg (hI0 ω)]; exact hI1 ω)
  have hI2i : Integrable (fun ω => I ω ^ 2) P := hJ2.mono' (hIm.pow_const 2).aestronglyMeasurable
    (Eventually.of_forall fun ω => by rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]; exact hI2 ω)
  have hIint : ∫ ω, I ω ∂P ≤ θ * k + 108 * ν ^ 2 * k ^ 3 / θ ^ 3 := by
    refine (integral_mono hIi hJ1 hI1).trans ?_
    rw [integral_add (integrable_const _) (hI4i.div_const _), integral_const, integral_div]
    simp only [measure_univ, ENNReal.toReal_one, smul_eq_mul, one_mul, probReal_univ]
    have : (∫ ω, I ω ^ 4 ∂P) / (θ * k) ^ 3 ≤ 108 * ν ^ 2 * k ^ 6 / (θ * k) ^ 3 :=
      div_le_div_of_nonneg_right hI4 (by positivity)
    have e2 : 108 * ν ^ 2 * k ^ 6 / (θ * k) ^ 3 = 108 * ν ^ 2 * k ^ 3 / θ ^ 3 := by
      field_simp
    linarith
  have hI2int : ∫ ω, I ω ^ 2 ∂P ≤ k ^ 3 * (1 + 108 * ν ^ 2) := by
    refine (integral_mono hI2i hJ2 hI2).trans ?_
    rw [integral_add (integrable_const _) (hI4i.div_const _), integral_const, integral_div]
    simp only [measure_univ, ENNReal.toReal_one, smul_eq_mul, one_mul, probReal_univ]
    have : (∫ ω, I ω ^ 4 ∂P) / k ^ 3 ≤ 108 * ν ^ 2 * k ^ 6 / k ^ 3 :=
      div_le_div_of_nonneg_right hI4 hk3.le
    have e2 : 108 * ν ^ 2 * k ^ 6 / k ^ 3 = 108 * ν ^ 2 * k ^ 3 := by field_simp
    nlinarith
  refine ⟨?_, ?_, ?_⟩
  · -- `‖D - kV‖`
    have hdom : Integrable (fun ω => k * e + (1 + K) * I ω) P :=
      (integrable_const _).add (hIi.const_mul _)
    have hi : Integrable (fun ω => ‖D ω - k • V‖) P :=
      hdom.mono' ((hDm.sub measurable_const).norm).aestronglyMeasurable
        (Eventually.of_forall fun ω => by rw [Real.norm_eq_abs, abs_norm]; exact hDV ω)
    refine ⟨hi, (integral_mono hi hdom hDV).trans ?_⟩
    rw [integral_add (integrable_const _) (hIi.const_mul _), integral_const, integral_const_mul]
    simp only [measure_univ, ENNReal.toReal_one, smul_eq_mul, one_mul, probReal_univ]
    linarith [mul_le_mul_of_nonneg_left hIint hK1]
  · -- `‖D‖²`
    have hpt : ∀ ω, ‖D ω‖ ^ 2 ≤ 2 * (k * α) ^ 2 + 2 * (1 + K) ^ 2 * I ω ^ 2 := fun ω => by
      have h := pow_le_pow_left₀ (norm_nonneg _) (hD ω) 2
      have := add_sq_le (x := k * α) (y := (1 + K) * I ω)
      nlinarith
    have hdom : Integrable (fun ω => 2 * (k * α) ^ 2 + 2 * (1 + K) ^ 2 * I ω ^ 2) P :=
      (integrable_const _).add (hI2i.const_mul _)
    have hi : Integrable (fun ω => ‖D ω‖ ^ 2) P :=
      hdom.mono' (hDm.norm.pow_const 2).aestronglyMeasurable
        (Eventually.of_forall fun ω => by
          rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]; exact hpt ω)
    refine ⟨hi, (integral_mono hi hdom hpt).trans ?_⟩
    rw [integral_add (integrable_const _) (hI2i.const_mul _), integral_const, integral_const_mul]
    simp only [measure_univ, ENNReal.toReal_one, smul_eq_mul, one_mul, probReal_univ]
    have h1 : 2 * (1 + K) ^ 2 * ∫ ω, I ω ^ 2 ∂P ≤ 2 * (1 + K) ^ 2 * (k ^ 3 * (1 + 108 * ν ^ 2)) :=
      by gcongr
    have h2 : k ^ 3 ≤ k ^ 2 := pow_le_pow_of_le_one hk.le hk1 (by norm_num)
    have h3 : 0 ≤ 2 * (1 + K) ^ 2 * (1 + 108 * ν ^ 2) := by positivity
    nlinarith
  · -- `‖D‖⁴`
    have hpt : ∀ ω, ‖D ω‖ ^ 4 ≤ 8 * (k * α) ^ 4 + 8 * (1 + K) ^ 4 * I ω ^ 4 := fun ω => by
      have h := pow_le_pow_left₀ (norm_nonneg _) (hD ω) 4
      have := add_pow_four_le (x := k * α) (y := (1 + K) * I ω)
      nlinarith
    have hdom : Integrable (fun ω => 8 * (k * α) ^ 4 + 8 * (1 + K) ^ 4 * I ω ^ 4) P :=
      (integrable_const _).add (hI4i.const_mul _)
    have hi : Integrable (fun ω => ‖D ω‖ ^ 4) P :=
      hdom.mono' (hDm.norm.pow_const 4).aestronglyMeasurable
        (Eventually.of_forall fun ω => by
          rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]; exact hpt ω)
    refine ⟨hi, (integral_mono hi hdom hpt).trans ?_⟩
    rw [integral_add (integrable_const _) (hI4i.const_mul _), integral_const, integral_const_mul]
    simp only [measure_univ, ENNReal.toReal_one, smul_eq_mul, one_mul, probReal_univ]
    have h1 : 8 * (1 + K) ^ 4 * ∫ ω, I ω ^ 4 ∂P ≤ 8 * (1 + K) ^ 4 * (108 * ν ^ 2 * k ^ 6) :=
      by gcongr
    have h2 : k ^ 6 ≤ k ^ 2 := pow_le_pow_of_le_one hk.le hk1 (by norm_num)
    have h4 : k ^ 4 ≤ k ^ 2 := pow_le_pow_of_le_one hk.le hk1 (by norm_num)
    have h3 : 0 ≤ 8 * (1 + K) ^ 4 * (108 * ν ^ 2) := by positivity
    have h5 : 0 ≤ α ^ 4 := by positivity
    nlinarith

end Moments

/-! ### The generator estimate -/

/-- `α` of the generator bound. -/
noncomputable def genα (M K vn : ℝ) : ℝ := vn + M + (M + K * (vn + M)) + 1

/-- `β` of the generator bound (second moment of the drift part). -/
noncomputable def genβ (M K ν vn : ℝ) : ℝ :=
  2 * genα M K vn ^ 2 + 2 * (1 + K) ^ 2 * (1 + 108 * ν ^ 2)

/-- `γ` of the generator bound (fourth moment of the drift part). -/
noncomputable def genγ (M K ν vn : ℝ) : ℝ := 8 * genα M K vn ^ 4 + 864 * (1 + K) ^ 4 * ν ^ 2

/-- The explicit bound of `gen_estimate`. -/
noncomputable def genBound (M K ν vn C₁ C₂ θ δ ε₂ εE k : ℝ) : ℝ :=
  C₁ * (k * (M + K * (vn + M)) + εE + (1 + K) * (θ + 108 * ν ^ 2 * k ^ 2 / θ ^ 3)) +
    C₂ / 2 * (6 * ν * θ + (1 / θ + 1) * k * genβ M K ν vn) +
    ε₂ * (12 * ν + 2 * k * genβ M K ν vn) + 2 * C₂ * k * (864 * ν ^ 2 + 8 * genγ M K ν vn) / δ ^ 2

theorem norm_phase_zero_le (v : Space) : ‖phase 0 v‖ ≤ ‖v‖ :=
  (norm_phase_le 0 v).trans (by rw [norm_zero, zero_add])

section Generator

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {Bm : ℝ≥0 → Ω → Space}

set_option maxHeartbeats 1600000 in
/-- **Generator estimate** (second-order Taylor expansion of the source, the corresponding source passage). -/
theorem gen_estimate (hB : IsBrownian3 P Bm) {ν : ℝ} (hν : 0 ≤ ν)
    {gp : Ω → C(ℝ, Space)} (hgp : Measurable gp) (hgpe : ∀ᵐ ω ∂P, ⇑(gp ω) = noisePath Bm ν ω)
    {E : ℝ → Space → Space} (hE : IsLipSpaceField E) {M K : ℝ} (hM : ∀ r x, ‖E r x‖ ≤ M)
    (hK0 : 0 ≤ K) (hK : ∀ r x x', ‖E r x - E r x'‖ ≤ K * ‖x - x'‖)
    {f : Phase → ℝ} {f' : Phase → Phase →L[ℝ] ℝ} {f'' : Phase → Phase →L[ℝ] Phase →L[ℝ] ℝ}
    (hf : ∀ x, HasFDerivAt f (f' x) x) (hf' : ∀ x, HasFDerivAt f' (f'' x) x)
    {A₀ C₁ C₂ : ℝ} (hf0 : ∀ x, |f x| ≤ A₀) (hC₁ : ∀ x, ‖f' x‖ ≤ C₁) (hC₂ : ∀ x, ‖f'' x‖ ≤ C₂)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (hk1 : b - a ≤ 1) (z : Phase) (s : ℝ) {εE : ℝ}
    (hεE1 : εE ≤ 1) (hεE : ∀ τ ∈ Icc a b, ‖E τ z.pos - E s z.pos‖ ≤ εE)
    {θ : ℝ} (hθ : 0 < θ) {δ ε₂ : ℝ} (hδ : 0 < δ)
    (hε₂ : ∀ x ∈ closedBall z δ, ‖f'' x - f'' z‖ ≤ ε₂) :
    |(∫ ω, f (presFlow E (gp ω) a z b) ∂P - f z) / (b - a) -
        (f' z (phase z.vel (E s z.pos)) + ν * ∑ i, f'' z (velE i) (velE i))| ≤
      genBound M K ν ‖z.vel‖ C₁ C₂ θ δ ε₂ εE (b - a) := by
  set k := b - a with hkdef
  have hk : 0 < k := sub_pos.2 hab
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0 0)
  have hC₁0 : 0 ≤ C₁ := (norm_nonneg _).trans (hC₁ z)
  have hC₂0 : 0 ≤ C₂ := (ContinuousLinearMap.opNorm_nonneg _).trans (hC₂ z)
  have hε₂0 : 0 ≤ ε₂ := (ContinuousLinearMap.opNorm_nonneg _).trans (hε₂ z (mem_closedBall_self hδ.le))
  have hεE0 : 0 ≤ εE := (norm_nonneg _).trans (hεE a ⟨le_rfl, hab.le⟩)
  set V := phase z.vel (E s z.pos) with hVdef
  have hV : ‖V‖ ≤ ‖z.vel‖ + M := (norm_phase_le _ _).trans (by linarith [hM s z.pos])
  set c := M + K * (‖z.vel‖ + M) with hc
  have hc0 : 0 ≤ c := by positivity
  set Q := f'' z with hQ
  -- random variables
  set Ψ : Ω → Phase := fun ω => presFlow E (gp ω) a z b with hΨ
  set N : Ω → Space := fun ω => gp ω b - gp ω a with hN
  set I : Ω → ℝ := fun ω => ∫ τ in a..b, ‖gp ω τ - gp ω a‖ with hI
  set D : Ω → Phase := fun ω => Ψ ω - z - phase 0 (N ω) with hD
  have hΨm : Measurable Ψ := (continuous_presFlow_path hE a b z).measurable.comp hgp
  have hNm : Measurable N :=
    ((continuous_eval_const b).sub (continuous_eval_const a)).measurable.comp hgp
  have hN'm : Measurable fun ω => phase 0 (N ω) := velIn.continuous.measurable.comp hNm
  have hDm : Measurable D := (hΨm.sub measurable_const).sub hN'm
  obtain ⟨hIm, hI4l⟩ := hB.pathInt_four hν hgp hgpe ha hab.le
  have hI0 : ∀ ω, 0 ≤ I ω := fun ω => intervalIntegral.integral_nonneg hab.le fun _ _ => norm_nonneg _
  obtain ⟨hI4i, hI4⟩ := integrable_of_lintegral_le (P := P) (f := fun ω => I ω ^ 4)
    (hIm.pow_const 4).aestronglyMeasurable (fun ω => by positivity) (by positivity) hI4l
  have hNae : ∀ᵐ ω ∂P, N ω = nInc Bm ν a b ω := by
    filter_upwards [hgpe] with ω hω
    simp only [hN, nInc, hω]
  -- pathwise bounds
  have hDV : ∀ ω, ‖D ω - k • V‖ ≤ k * (k * c + εE) + (1 + K) * I ω := fun ω =>
    presFlow_incr_bound hE hM hK0 hK (gp ω).continuous hab.le hk1 z s hεE
  have hDb : ∀ ω, ‖D ω‖ ≤ k * genα M K ‖z.vel‖ + (1 + K) * I ω := by
    intro ω
    have h1 : ‖D ω‖ ≤ ‖k • V‖ + ‖D ω - k • V‖ := norm_le_insert' _ _
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hk] at h1
    have h2 : k * c ≤ c := by nlinarith
    have h3 := hDV ω
    have h4 : k * ‖V‖ ≤ k * (‖z.vel‖ + M) := mul_le_mul_of_nonneg_left hV hk.le
    have h5 : k * (k * c + εE) ≤ k * (c + 1) := mul_le_mul_of_nonneg_left (by linarith) hk.le
    simp only [genα, ← hc]
    nlinarith
  obtain ⟨⟨hDVi, hDVint⟩, ⟨hD2i, hD2int⟩, ⟨hD4i, hD4int⟩⟩ :=
    drift_moments (P := P) hIm hI0 hDm hν hk hk1 hθ hK0 (by unfold genα; positivity)
      (by positivity : 0 ≤ k * c + εE) hI4i hI4 V hDV hDb
  -- noise moments
  have hN2ae : (fun ω => ‖N ω‖ ^ 2) =ᵐ[P] fun ω => ‖nInc Bm ν a b ω‖ ^ 2 :=
    hNae.mono fun ω h => by simp only [h]
  have hN2i : Integrable (fun ω => ‖N ω‖ ^ 2) P :=
    (hB.integrable_norm_sq_nInc ν a b).congr hN2ae.symm
  have hN2 : ∫ ω, ‖N ω‖ ^ 2 ∂P = 6 * ν * k := by
    rw [integral_congr_ae hN2ae]
    exact hB.integral_norm_sq_nInc hν ha hab.le
  obtain ⟨hN4i, hN4⟩ := integrable_of_lintegral_le (P := P) (f := fun ω => ‖N ω‖ ^ 4)
    (hNm.norm.pow_const 4).aestronglyMeasurable (fun ω => by positivity) (by positivity)
    ((lintegral_congr_ae (hNae.mono fun ω h => by simp only [h])).trans_le
      (hB.nInc_four hν ha hab.le))
  have hNi : Integrable N P := by
    refine ((integrable_const 1).add hN2i).mono' hNm.aestronglyMeasurable
      (Eventually.of_forall fun ω => ?_)
    show ‖N ω‖ ≤ 1 + ‖N ω‖ ^ 2
    nlinarith [norm_nonneg (N ω), sq_nonneg (‖N ω‖ - 1)]
  have hlini : Integrable (fun ω => f' z (phase 0 (N ω))) P :=
    ((f' z).comp velIn).integrable_comp hNi
  have hlin : ∫ ω, f' z (phase 0 (N ω)) ∂P = 0 := by
    have hae : (fun ω => f' z (phase 0 (N ω))) =ᵐ[P]
        fun ω => ∑ i, nInc Bm ν a b ω i * f' z (velE i) :=
      hNae.mono fun ω h => by
        simp only [h, phase_zero_eq_sum, map_sum, map_smul, smul_eq_mul]
    rw [integral_congr_ae hae, integral_finset_sum _ fun i _ =>
      ((hB.memLp_nInc_coord ν a b i).integrable one_le_two).mul_const _]
    simp only [integral_mul_const, hB.integral_nInc_coord, zero_mul, Finset.sum_const_zero]
  have hquadi : Integrable (fun ω => Q (phase 0 (N ω)) (phase 0 (N ω))) P := by
    refine (hN2i.const_mul C₂).mono' ?_ (Eventually.of_forall fun ω => ?_)
    · exact ((Q.continuous₂.comp (velIn.continuous.prodMk velIn.continuous)).measurable.comp
        hNm).aestronglyMeasurable
    · refine (Q.le_opNorm₂ _ _).trans ?_
      have h1 := norm_phase_zero_le (N ω)
      have h2 := hC₂ z
      calc ‖Q‖ * ‖phase 0 (N ω)‖ * ‖phase 0 (N ω)‖ ≤ C₂ * ‖N ω‖ * ‖N ω‖ := by gcongr
        _ = C₂ * ‖N ω‖ ^ 2 := by ring
  have hquad : ∫ ω, Q (phase 0 (N ω)) (phase 0 (N ω)) ∂P = 2 * ν * k * ∑ i, Q (velE i) (velE i) := by
    have hae : (fun ω => Q (phase 0 (N ω)) (phase 0 (N ω))) =ᵐ[P]
        fun ω => Q (phase 0 (nInc Bm ν a b ω)) (phase 0 (nInc Bm ν a b ω)) :=
      hNae.mono fun ω h => by simp only [h]
    rw [integral_congr_ae hae]
    exact hB.integral_quad_nInc hν ha hab.le Q
  -- the Taylor decomposition
  have hΔ : ∀ ω, Ψ ω - z = D ω + phase 0 (N ω) := fun ω => by simp only [hD]; abel
  set R : Ω → ℝ := fun ω => f (z + (Ψ ω - z)) - f z - f' z (Ψ ω - z) -
    (1 / 2) * Q (Ψ ω - z) (Ψ ω - z) with hR
  set rest : Ω → ℝ := fun ω => f' z (D ω - k • V) +
    (1 / 2) * (Q (phase 0 (N ω)) (D ω) + Q (D ω) (phase 0 (N ω)) + Q (D ω) (D ω)) + R ω with hrest
  set lhs : Ω → ℝ := fun ω => f (Ψ ω) - f z - k * f' z V -
    (1 / 2) * Q (phase 0 (N ω)) (phase 0 (N ω)) with hlhs
  have hid : ∀ ω, lhs ω = f' z (phase 0 (N ω)) + rest ω := by
    intro ω
    simp only [hlhs, hrest, hR, add_sub_cancel]
    rw [hΔ ω]
    simp only [map_add, ContinuousLinearMap.add_apply, (f' z).map_sub, (f' z).map_smul,
      smul_eq_mul]
    ring
  set bd : Ω → ℝ := fun ω => C₁ * ‖D ω - k • V‖ +
    C₂ / 2 * (θ * ‖N ω‖ ^ 2 + ‖D ω‖ ^ 2 / θ + ‖D ω‖ ^ 2) +
    ε₂ * (2 * ‖D ω‖ ^ 2 + 2 * ‖N ω‖ ^ 2) + 2 * C₂ * (8 * ‖D ω‖ ^ 4 + 8 * ‖N ω‖ ^ 4) / δ ^ 2
    with hbd
  have hrestb : ∀ ω, |rest ω| ≤ bd ω := by
    intro ω
    have hN' := norm_phase_zero_le (N ω)
    have hQb : ∀ x y : Phase, |Q x y| ≤ C₂ * ‖x‖ * ‖y‖ := fun x y => by
      have := Q.le_opNorm₂ x y
      rw [Real.norm_eq_abs] at this
      refine this.trans ?_
      have := hC₂ z
      gcongr
    have h1 : |f' z (D ω - k • V)| ≤ C₁ * ‖D ω - k • V‖ := by
      have := (f' z).le_opNorm (D ω - k • V)
      rw [Real.norm_eq_abs] at this
      exact this.trans (by gcongr; exact hC₁ z)
    have h2 : |(1 / 2) * (Q (phase 0 (N ω)) (D ω) + Q (D ω) (phase 0 (N ω)) + Q (D ω) (D ω))| ≤
        C₂ / 2 * (θ * ‖N ω‖ ^ 2 + ‖D ω‖ ^ 2 / θ + ‖D ω‖ ^ 2) := by
      have a1 := hQb (phase 0 (N ω)) (D ω)
      have a2 := hQb (D ω) (phase 0 (N ω))
      have a3 := hQb (D ω) (D ω)
      have a4 : C₂ * ‖phase 0 (N ω)‖ * ‖D ω‖ ≤ C₂ * ‖N ω‖ * ‖D ω‖ := by gcongr
      have a5 : C₂ * ‖D ω‖ * ‖phase 0 (N ω)‖ ≤ C₂ * ‖D ω‖ * ‖N ω‖ := by gcongr
      have a6 := two_mul_le_sq_div (x := ‖N ω‖) (y := ‖D ω‖) hθ
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
      have a7 := abs_add_three (Q (phase 0 (N ω)) (D ω)) (Q (D ω) (phase 0 (N ω))) (Q (D ω) (D ω))
      have a8 : C₂ * (2 * ‖N ω‖ * ‖D ω‖) ≤ C₂ * (θ * ‖N ω‖ ^ 2 + ‖D ω‖ ^ 2 / θ) :=
        mul_le_mul_of_nonneg_left a6 hC₂0
      nlinarith
    have h3 : |R ω| ≤ ε₂ * (2 * ‖D ω‖ ^ 2 + 2 * ‖N ω‖ ^ 2) +
        2 * C₂ * (8 * ‖D ω‖ ^ 4 + 8 * ‖N ω‖ ^ 4) / δ ^ 2 := by
      have hT := taylor2_remainder_split hf hf' hC₂ z hδ hε₂ (Ψ ω - z)
      have hn : ‖Ψ ω - z‖ ≤ ‖D ω‖ + ‖N ω‖ := by
        rw [hΔ ω]; exact (norm_add_le _ _).trans (by linarith)
      have hn2 : ‖Ψ ω - z‖ ^ 2 ≤ 2 * ‖D ω‖ ^ 2 + 2 * ‖N ω‖ ^ 2 :=
        (pow_le_pow_left₀ (norm_nonneg _) hn 2).trans add_sq_le
      have hn4 : ‖Ψ ω - z‖ ^ 4 ≤ 8 * ‖D ω‖ ^ 4 + 8 * ‖N ω‖ ^ 4 :=
        (pow_le_pow_left₀ (norm_nonneg _) hn 4).trans add_pow_four_le
      refine hT.trans ?_
      have b1 : ε₂ * ‖Ψ ω - z‖ ^ 2 ≤ ε₂ * (2 * ‖D ω‖ ^ 2 + 2 * ‖N ω‖ ^ 2) := by gcongr
      have b2 : 2 * C₂ * ‖Ψ ω - z‖ ^ 4 / δ ^ 2 ≤ 2 * C₂ * (8 * ‖D ω‖ ^ 4 + 8 * ‖N ω‖ ^ 4) / δ ^ 2 := by
        gcongr
      linarith
    calc |rest ω| ≤ |f' z (D ω - k • V)| +
          |(1 / 2) * (Q (phase 0 (N ω)) (D ω) + Q (D ω) (phase 0 (N ω)) + Q (D ω) (D ω))| +
          |R ω| := abs_add_three _ _ _
      _ ≤ bd ω := by simp only [hbd]; linarith
  -- integrability
  have hfc : Continuous f := continuous_iff_continuousAt.2 fun x => (hf x).continuousAt
  have hfΨi : Integrable (fun ω => f (Ψ ω)) P :=
    Integrable.of_bound (hfc.measurable.comp hΨm).aestronglyMeasurable A₀
      (Eventually.of_forall fun ω => by rw [Real.norm_eq_abs]; exact hf0 _)
  have j1 : Integrable (fun ω => f (Ψ ω) - f z) P := hfΨi.sub (integrable_const _)
  have j2 : Integrable (fun ω => f (Ψ ω) - f z - k * f' z V) P := j1.sub (integrable_const _)
  have j3 : Integrable (fun ω => 1 / 2 * Q (phase 0 (N ω)) (phase 0 (N ω))) P :=
    hquadi.const_mul _
  have hlhsi : Integrable lhs P := j2.sub j3
  have hresti : Integrable rest P :=
    (hlhsi.sub hlini).congr (Eventually.of_forall fun ω => by
      simp only [Pi.sub_apply, hid ω]; ring)
  have i1 : Integrable (fun ω => C₁ * ‖D ω - k • V‖) P := hDVi.const_mul C₁
  have i2a : Integrable (fun ω => θ * ‖N ω‖ ^ 2) P := hN2i.const_mul θ
  have i2b : Integrable (fun ω => ‖D ω‖ ^ 2 / θ) P := hD2i.div_const θ
  have i2ab : Integrable (fun ω => θ * ‖N ω‖ ^ 2 + ‖D ω‖ ^ 2 / θ) P := i2a.add i2b
  have i2c : Integrable (fun ω => θ * ‖N ω‖ ^ 2 + ‖D ω‖ ^ 2 / θ + ‖D ω‖ ^ 2) P := i2ab.add hD2i
  have i2 : Integrable (fun ω => C₂ / 2 * (θ * ‖N ω‖ ^ 2 + ‖D ω‖ ^ 2 / θ + ‖D ω‖ ^ 2)) P :=
    i2c.const_mul _
  have i3a : Integrable (fun ω => 2 * ‖D ω‖ ^ 2) P := hD2i.const_mul 2
  have i3b : Integrable (fun ω => 2 * ‖N ω‖ ^ 2) P := hN2i.const_mul 2
  have i3ab : Integrable (fun ω => 2 * ‖D ω‖ ^ 2 + 2 * ‖N ω‖ ^ 2) P := i3a.add i3b
  have i3 : Integrable (fun ω => ε₂ * (2 * ‖D ω‖ ^ 2 + 2 * ‖N ω‖ ^ 2)) P := i3ab.const_mul _
  have i4a : Integrable (fun ω => 8 * ‖D ω‖ ^ 4) P := hD4i.const_mul 8
  have i4b : Integrable (fun ω => 8 * ‖N ω‖ ^ 4) P := hN4i.const_mul 8
  have i4ab : Integrable (fun ω => 8 * ‖D ω‖ ^ 4 + 8 * ‖N ω‖ ^ 4) P := i4a.add i4b
  have i4c : Integrable (fun ω => 2 * C₂ * (8 * ‖D ω‖ ^ 4 + 8 * ‖N ω‖ ^ 4)) P := i4ab.const_mul _
  have i4 : Integrable (fun ω => 2 * C₂ * (8 * ‖D ω‖ ^ 4 + 8 * ‖N ω‖ ^ 4) / δ ^ 2) P :=
    i4c.div_const _
  have i12 : Integrable (fun ω => C₁ * ‖D ω - k • V‖ +
      C₂ / 2 * (θ * ‖N ω‖ ^ 2 + ‖D ω‖ ^ 2 / θ + ‖D ω‖ ^ 2)) P := i1.add i2
  have i123 : Integrable (fun ω => C₁ * ‖D ω - k • V‖ +
      C₂ / 2 * (θ * ‖N ω‖ ^ 2 + ‖D ω‖ ^ 2 / θ + ‖D ω‖ ^ 2) +
      ε₂ * (2 * ‖D ω‖ ^ 2 + 2 * ‖N ω‖ ^ 2)) P := i12.add i3
  have hbdi : Integrable bd P := i123.add i4
  have hbdint : ∫ ω, bd ω ∂P = C₁ * (∫ ω, ‖D ω - k • V‖ ∂P) +
      C₂ / 2 * (θ * (∫ ω, ‖N ω‖ ^ 2 ∂P) + (∫ ω, ‖D ω‖ ^ 2 ∂P) / θ + ∫ ω, ‖D ω‖ ^ 2 ∂P) +
      ε₂ * (2 * (∫ ω, ‖D ω‖ ^ 2 ∂P) + 2 * ∫ ω, ‖N ω‖ ^ 2 ∂P) +
      2 * C₂ * (8 * (∫ ω, ‖D ω‖ ^ 4 ∂P) + 8 * ∫ ω, ‖N ω‖ ^ 4 ∂P) / δ ^ 2 := by
    simp only [hbd]
    rw [integral_add i123 i4, integral_add i12 i3, integral_add i1 i2]
    simp only [integral_const_mul, integral_div]
    rw [integral_add i4a i4b, integral_add i3a i3b, integral_add i2ab hD2i, integral_add i2a i2b]
    simp only [integral_const_mul, integral_div]
  have hbdle : ∫ ω, bd ω ∂P ≤ k * genBound M K ν ‖z.vel‖ C₁ C₂ θ δ ε₂ εE k := by
    rw [hbdint, hN2]
    have e1 : C₁ * (∫ ω, ‖D ω - k • V‖ ∂P) ≤
        C₁ * (k * (k * c + εE) + (1 + K) * (θ * k + 108 * ν ^ 2 * k ^ 3 / θ ^ 3)) := by gcongr
    have e2 : ∫ ω, ‖D ω‖ ^ 2 ∂P ≤ k ^ 2 * genβ M K ν ‖z.vel‖ := hD2int
    have e4 : ∫ ω, ‖D ω‖ ^ 4 ∂P ≤ k ^ 2 * genγ M K ν ‖z.vel‖ := hD4int
    have e2' : (∫ ω, ‖D ω‖ ^ 2 ∂P) / θ ≤ k ^ 2 * genβ M K ν ‖z.vel‖ / θ :=
      div_le_div_of_nonneg_right e2 hθ.le
    have f1 : C₂ / 2 * (θ * (6 * ν * k) + (∫ ω, ‖D ω‖ ^ 2 ∂P) / θ + ∫ ω, ‖D ω‖ ^ 2 ∂P) ≤
        C₂ / 2 * (θ * (6 * ν * k) + k ^ 2 * genβ M K ν ‖z.vel‖ / θ +
          k ^ 2 * genβ M K ν ‖z.vel‖) := by gcongr
    have f2 : ε₂ * (2 * (∫ ω, ‖D ω‖ ^ 2 ∂P) + 2 * (6 * ν * k)) ≤
        ε₂ * (2 * (k ^ 2 * genβ M K ν ‖z.vel‖) + 2 * (6 * ν * k)) := by gcongr
    have f3 : 2 * C₂ * (8 * (∫ ω, ‖D ω‖ ^ 4 ∂P) + 8 * ∫ ω, ‖N ω‖ ^ 4 ∂P) / δ ^ 2 ≤
        2 * C₂ * (8 * (k ^ 2 * genγ M K ν ‖z.vel‖) + 8 * (108 * ν ^ 2 * k ^ 2)) / δ ^ 2 := by
      gcongr
    have eq : C₁ * (k * (k * c + εE) + (1 + K) * (θ * k + 108 * ν ^ 2 * k ^ 3 / θ ^ 3)) +
        C₂ / 2 * (θ * (6 * ν * k) + k ^ 2 * genβ M K ν ‖z.vel‖ / θ + k ^ 2 * genβ M K ν ‖z.vel‖) +
        ε₂ * (2 * (k ^ 2 * genβ M K ν ‖z.vel‖) + 2 * (6 * ν * k)) +
        2 * C₂ * (8 * (k ^ 2 * genγ M K ν ‖z.vel‖) + 8 * (108 * ν ^ 2 * k ^ 2)) / δ ^ 2 =
        k * genBound M K ν ‖z.vel‖ C₁ C₂ θ δ ε₂ εE k := by
      simp only [genBound, ← hc]
      field_simp
      ring
    linarith
  -- assembly
  have hint_lhs : ∫ ω, lhs ω ∂P = (∫ ω, f (Ψ ω) ∂P) - f z -
      k * (f' z V + ν * ∑ i, Q (velE i) (velE i)) := by
    simp only [hlhs]
    rw [integral_sub j2 j3, integral_sub j1 (integrable_const _),
      integral_sub hfΨi (integrable_const _), integral_const, integral_const, integral_const_mul,
      hquad]
    simp only [measure_univ, ENNReal.toReal_one, smul_eq_mul, one_mul, probReal_univ]
    ring
  have hint_rest : ∫ ω, lhs ω ∂P = ∫ ω, rest ω ∂P := by
    rw [integral_congr_ae (Eventually.of_forall hid), integral_add hlini hresti, hlin, zero_add]
  have habs : |∫ ω, rest ω ∂P| ≤ ∫ ω, bd ω ∂P :=
    (abs_integral_le_integral_abs).trans (integral_mono hresti.abs hbdi hrestb)
  rw [hint_rest] at hint_lhs
  have key : (∫ ω, f (Ψ ω) ∂P - f z) / k - (f' z V + ν * ∑ i, Q (velE i) (velE i)) =
      (∫ ω, rest ω ∂P) / k := by
    rw [hint_lhs]; field_simp
  show |(∫ ω, f (Ψ ω) ∂P - f z) / k - (f' z V + ν * ∑ i, Q (velE i) (velE i))| ≤ _
  rw [key, abs_div, abs_of_pos hk, div_le_iff₀ hk]
  linarith

end Generator

end TerminalFieldCoulomb.Prescribed
