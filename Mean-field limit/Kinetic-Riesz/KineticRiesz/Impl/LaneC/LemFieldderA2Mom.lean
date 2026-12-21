module

public import KineticRiesz.Impl.LaneC.LemFieldderCentered

/-!
# lem:fieldder node 13 (A2), piece (c): vector and matrix forms of eq:singlemoment (l.2306-2336)

B's staged `cond_singlemoment` (LemStatsD1) is real-valued. The A2 step applies eq:singlemoment to
sums of vectors (`L_t`, the term-2 fluctuation `D_{ik}W_k − E_k[D_{ik}W_k]`) and of matrices
(`∂_{v_i}P_{ik}`). Coordinates reduce both to the real form:
- `vec_singlemoment`: `E‖Σ_{i∈A} h_i‖^p ≤ d^p·d·2^p Σ_{i∈A} E‖h_i‖^p` for `Pos d`-valued `h_i`;
- `clm_norm_le_sum`: `‖A‖ ≤ Σ_a ‖A e_a‖` for `A : Pos d →L[ℝ] Pos d`;
- `clm_singlemoment`: the same for `Pos d →L[ℝ] Pos d`-valued `X_i`, constant `d^p·(d^p·d·2^p)·d`.
- `lintegral_le_rpow_of_moment`: `E X ≤ (E X^p)^{1/p}` on a probability space (the `L¹` form used).
Consumers: the A2 bounds (term 1, term-2 fluctuation, mean).
-/

set_option autoImplicit false

public section
noncomputable section

namespace KineticRiesz.Impl.LaneC.LemFieldderAux

open MeasureTheory Set Filter
open scoped ENNReal

variable {d : ℕ}

section mom

variable {ι E : Type*} [Fintype ι] [DecidableEq ι] [MeasurableSpace E]
  (μ : ι → Measure E) [∀ i, IsProbabilityMeasure (μ i)]

/-- **Vector eq:singlemoment** (coordinates of `Pos d`). -/
theorem vec_singlemoment (A : Finset ι) (h : ι → (ι → E) → Pos d) {p : ℝ} (hp1 : 1 ≤ p)
    (hp2 : p ≤ 2) (hm : ∀ i ∈ A, AEStronglyMeasurable (h i) (Measure.pi μ))
    (hdep : ∀ i ∈ A, ∀ z z' : ι → E, z i = z' i → (∀ l ∉ A, z l = z' l) → h i z = h i z')
    (hcent : ∀ i ∈ A, ∀ᵐ z ∂Measure.pi μ,
      Integrable (fun x => h i (Function.update z i x)) (μ i) ∧
        ∫ x, h i (Function.update z i x) ∂μ i = 0) :
    ∫⁻ z, ‖∑ i ∈ A, h i z‖ₑ ^ p ∂Measure.pi μ ≤
      (d : ℝ≥0∞) ^ p * d * 2 ^ p * ∑ i ∈ A, ∫⁻ z, ‖h i z‖ₑ ^ p ∂Measure.pi μ := by
  have hp0 : 0 ≤ p := by linarith
  set P := Measure.pi μ
  have hd1 : ∀ c : Fin d, (1 : ℝ≥0∞) ≤ d := fun c => by
    exact_mod_cast (show 1 ≤ d from Nat.one_le_iff_ne_zero.2 (by rintro rfl; exact c.elim0))
  let pr : Fin d → (Pos d →L[ℝ] ℝ) := fun c => EuclideanSpace.proj c
  have hpt : ∀ z, ‖∑ i ∈ A, h i z‖ₑ ^ p ≤
      (d : ℝ≥0∞) ^ p * ∑ c : Fin d, ‖∑ i ∈ A, pr c (h i z)‖ₑ ^ p := by
    intro z
    rcases Nat.eq_zero_or_pos d with hd0 | hdpos
    · subst hd0
      have : (∑ i ∈ A, h i z) = 0 := Subsingleton.elim _ _
      rw [this, enorm_zero, ENNReal.zero_rpow_of_pos (by linarith)]; exact bot_le
    have hd1' : (1 : ℝ≥0∞) ≤ d := by exact_mod_cast hdpos
    calc ‖∑ i ∈ A, h i z‖ₑ ^ p ≤ (∑ c : Fin d, ‖(∑ i ∈ A, h i z) c‖ₑ) ^ p :=
          ENNReal.rpow_le_rpow (enorm_le_sum_coord _) hp0
      _ ≤ ((Finset.univ : Finset (Fin d)).card : ℝ≥0∞) ^ (p - 1) *
            ∑ c : Fin d, ‖(∑ i ∈ A, h i z) c‖ₑ ^ p :=
          ENNReal.rpow_sum_le_const_mul_sum_rpow _ _ hp1
      _ ≤ (d : ℝ≥0∞) ^ p * ∑ c : Fin d, ‖∑ i ∈ A, pr c (h i z)‖ₑ ^ p := by
          rw [Finset.card_univ, Fintype.card_fin]
          refine mul_le_mul' (ENNReal.rpow_le_rpow_of_exponent_le hd1' (by linarith))
            (le_of_eq ?_)
          refine Finset.sum_congr rfl fun c _ => ?_
          rw [← map_sum]; rfl
  have hcoord : ∀ c : Fin d, ∫⁻ z, ‖∑ i ∈ A, pr c (h i z)‖ₑ ^ p ∂P ≤
      2 ^ p * ∑ i ∈ A, ∫⁻ z, ‖h i z‖ₑ ^ p ∂P := by
    intro c
    have hsm := KineticRiesz.Impl.LaneB.LemStats.cond_singlemoment μ A
      (fun i z => pr c (h i z)) p hp1 hp2
      (fun i hi => (pr c).continuous.comp_aestronglyMeasurable (hm i hi))
      (fun i hi z z' h1 h2 => by simp only [hdep i hi z z' h1 h2])
      (fun i hi => (hcent i hi).mono fun z hz => ⟨(pr c).integrable_comp hz.1, by
        rw [(pr c).integral_comp_comm hz.1, hz.2, map_zero]⟩)
    refine hsm.trans (mul_le_mul' le_rfl (Finset.sum_le_sum fun i _ => lintegral_mono fun z => ?_))
    exact ENNReal.rpow_le_rpow (PiLp.enorm_apply_le _ _) hp0
  calc ∫⁻ z, ‖∑ i ∈ A, h i z‖ₑ ^ p ∂P
      ≤ ∫⁻ z, (d : ℝ≥0∞) ^ p * ∑ c : Fin d, ‖∑ i ∈ A, pr c (h i z)‖ₑ ^ p ∂P :=
        lintegral_mono hpt
    _ ≤ (d : ℝ≥0∞) ^ p * ∑ c : Fin d, ∫⁻ z, ‖∑ i ∈ A, pr c (h i z)‖ₑ ^ p ∂P := by
        rw [lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg hp0 (ENNReal.natCast_ne_top d))]
        refine le_of_eq (congrArg _ (lintegral_finsetSum' _ fun c _ => ?_))
        exact ((Finset.aestronglyMeasurable_fun_sum A fun i hi =>
          (pr c).continuous.comp_aestronglyMeasurable (hm i hi)).enorm.pow_const p)
    _ ≤ (d : ℝ≥0∞) ^ p * ∑ _c : Fin d, 2 ^ p * ∑ i ∈ A, ∫⁻ z, ‖h i z‖ₑ ^ p ∂P := by
        gcongr with c; exact hcoord c
    _ = (d : ℝ≥0∞) ^ p * d * 2 ^ p * ∑ i ∈ A, ∫⁻ z, ‖h i z‖ₑ ^ p ∂P := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

end mom

/-- The operator norm on `Pos d` is at most the sum of the column norms. -/
theorem clm_norm_le_sum (A : Pos d →L[ℝ] Pos d) :
    ‖A‖ ≤ ∑ a : Fin d, ‖A (EuclideanSpace.single a 1)‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (Finset.sum_nonneg fun _ _ => norm_nonneg _)
    fun x => ?_
  have hx := (EuclideanSpace.basisFun (Fin d) ℝ).sum_repr x
  conv_lhs => rw [← hx]
  rw [map_sum, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun a _ => ?_)
  rw [map_smul, norm_smul, EuclideanSpace.basisFun_apply, EuclideanSpace.basisFun_repr,
    mul_comm ‖A (EuclideanSpace.single a 1)‖ ‖x‖]
  exact mul_le_mul_of_nonneg_right (PiLp.norm_apply_le x a) (norm_nonneg _)

theorem clm_enorm_le_sum (A : Pos d →L[ℝ] Pos d) :
    ‖A‖ₑ ≤ ∑ a : Fin d, ‖A (EuclideanSpace.single a 1)‖ₑ := by
  calc ‖A‖ₑ = ENNReal.ofReal ‖A‖ := (ofReal_norm A).symm
    _ ≤ ENNReal.ofReal (∑ a : Fin d, ‖A (EuclideanSpace.single a 1)‖) :=
        ENNReal.ofReal_le_ofReal (clm_norm_le_sum A)
    _ = ∑ a : Fin d, ENNReal.ofReal ‖A (EuclideanSpace.single a 1)‖ :=
        ENNReal.ofReal_sum_of_nonneg fun _ _ => norm_nonneg _
    _ = ∑ a : Fin d, ‖A (EuclideanSpace.single a 1)‖ₑ :=
        Finset.sum_congr rfl fun a _ => ofReal_norm _

theorem enorm_apply_single_le (A : Pos d →L[ℝ] Pos d) (a : Fin d) :
    ‖A (EuclideanSpace.single a 1)‖ₑ ≤ ‖A‖ₑ := by
  refine (A.le_opENorm _).trans ?_
  have h1 : ‖EuclideanSpace.single a (1 : ℝ)‖ₑ = 1 := by
    rw [← ofReal_norm, EuclideanSpace.single, PiLp.norm_single]; simp
  rw [h1, mul_one]

section momclm

variable {ι E : Type*} [Fintype ι] [DecidableEq ι] [MeasurableSpace E]
  (μ : ι → Measure E) [∀ i, IsProbabilityMeasure (μ i)]

/-- **Matrix eq:singlemoment** (columns, then `vec_singlemoment`). -/
theorem clm_singlemoment (A : Finset ι) (X : ι → (ι → E) → (Pos d →L[ℝ] Pos d)) {p : ℝ}
    (hp1 : 1 ≤ p) (hp2 : p ≤ 2) (hm : ∀ i ∈ A, AEStronglyMeasurable (X i) (Measure.pi μ))
    (hdep : ∀ i ∈ A, ∀ z z' : ι → E, z i = z' i → (∀ l ∉ A, z l = z' l) → X i z = X i z')
    (hcent : ∀ i ∈ A, ∀ᵐ z ∂Measure.pi μ,
      Integrable (fun x => X i (Function.update z i x)) (μ i) ∧
        ∫ x, X i (Function.update z i x) ∂μ i = 0) :
    ∫⁻ z, ‖∑ i ∈ A, X i z‖ₑ ^ p ∂Measure.pi μ ≤
      (d : ℝ≥0∞) ^ p * ((d : ℝ≥0∞) ^ p * d * 2 ^ p) * d *
        ∑ i ∈ A, ∫⁻ z, ‖X i z‖ₑ ^ p ∂Measure.pi μ := by
  have hp0 : 0 ≤ p := by linarith
  have : CompleteSpace (Pos d →L[ℝ] Pos d) := FiniteDimensional.complete ℝ _
  set P := Measure.pi μ
  let ev : Fin d → ((Pos d →L[ℝ] Pos d) →L[ℝ] Pos d) := fun a =>
    ContinuousLinearMap.apply ℝ (Pos d) (EuclideanSpace.single a 1)
  have hpt : ∀ z, ‖∑ i ∈ A, X i z‖ₑ ^ p ≤
      (d : ℝ≥0∞) ^ p * ∑ a : Fin d, ‖∑ i ∈ A, ev a (X i z)‖ₑ ^ p := by
    intro z
    rcases Nat.eq_zero_or_pos d with hd0 | hdpos
    · subst hd0
      have h0 : ‖∑ i ∈ A, X i z‖ₑ = 0 := by
        rw [← ofReal_norm, show (∑ i ∈ A, X i z) = 0 from Subsingleton.elim _ _, norm_zero,
          ENNReal.ofReal_zero]
      rw [h0, ENNReal.zero_rpow_of_pos (by linarith)]; exact bot_le
    have hd1' : (1 : ℝ≥0∞) ≤ d := by exact_mod_cast hdpos
    calc ‖∑ i ∈ A, X i z‖ₑ ^ p
        ≤ (∑ a : Fin d, ‖(∑ i ∈ A, X i z) (EuclideanSpace.single a 1)‖ₑ) ^ p :=
          ENNReal.rpow_le_rpow (clm_enorm_le_sum _) hp0
      _ ≤ ((Finset.univ : Finset (Fin d)).card : ℝ≥0∞) ^ (p - 1) *
            ∑ a : Fin d, ‖(∑ i ∈ A, X i z) (EuclideanSpace.single a 1)‖ₑ ^ p :=
          ENNReal.rpow_sum_le_const_mul_sum_rpow _ _ hp1
      _ ≤ (d : ℝ≥0∞) ^ p * ∑ a : Fin d, ‖∑ i ∈ A, ev a (X i z)‖ₑ ^ p := by
          rw [Finset.card_univ, Fintype.card_fin]
          refine mul_le_mul' (ENNReal.rpow_le_rpow_of_exponent_le hd1' (by linarith))
            (le_of_eq ?_)
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [← map_sum]; rfl
  have hcol : ∀ a : Fin d, ∫⁻ z, ‖∑ i ∈ A, ev a (X i z)‖ₑ ^ p ∂P ≤
      (d : ℝ≥0∞) ^ p * d * 2 ^ p * ∑ i ∈ A, ∫⁻ z, ‖X i z‖ₑ ^ p ∂P := by
    intro a
    refine (vec_singlemoment μ A (fun i z => ev a (X i z)) hp1 hp2
      (fun i hi => (ev a).continuous.comp_aestronglyMeasurable (hm i hi))
      (fun i hi z z' h1 h2 => by simp only [hdep i hi z z' h1 h2])
      (fun i hi => (hcent i hi).mono fun z hz => ⟨(ev a).integrable_comp hz.1, by
        rw [(ev a).integral_comp_comm hz.1, hz.2, map_zero]⟩)).trans ?_
    refine mul_le_mul' le_rfl (Finset.sum_le_sum fun i _ => lintegral_mono fun z => ?_)
    exact ENNReal.rpow_le_rpow (enorm_apply_single_le _ a) hp0
  calc ∫⁻ z, ‖∑ i ∈ A, X i z‖ₑ ^ p ∂P
      ≤ ∫⁻ z, (d : ℝ≥0∞) ^ p * ∑ a : Fin d, ‖∑ i ∈ A, ev a (X i z)‖ₑ ^ p ∂P :=
        lintegral_mono hpt
    _ ≤ (d : ℝ≥0∞) ^ p * ∑ a : Fin d, ∫⁻ z, ‖∑ i ∈ A, ev a (X i z)‖ₑ ^ p ∂P := by
        rw [lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg hp0 (ENNReal.natCast_ne_top d))]
        refine le_of_eq (congrArg _ (lintegral_finsetSum' _ fun a _ => ?_))
        exact ((Finset.aestronglyMeasurable_fun_sum A fun i hi =>
          (ev a).continuous.comp_aestronglyMeasurable (hm i hi)).enorm.pow_const p)
    _ ≤ (d : ℝ≥0∞) ^ p * ∑ _a : Fin d,
          (d : ℝ≥0∞) ^ p * d * 2 ^ p * ∑ i ∈ A, ∫⁻ z, ‖X i z‖ₑ ^ p ∂P := by
        gcongr with a; exact hcol a
    _ = (d : ℝ≥0∞) ^ p * ((d : ℝ≥0∞) ^ p * d * 2 ^ p) * d *
          ∑ i ∈ A, ∫⁻ z, ‖X i z‖ₑ ^ p ∂P := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

end momclm

/-- `E X ≤ (E X^p)^{1/p}` on a probability space (`p ≥ 1`). -/
theorem lintegral_le_rpow_of_moment {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → ℝ≥0∞} (hX : AEMeasurable X P) {p : ℝ} (hp : 1 ≤ p) :
    ∫⁻ z, X z ∂P ≤ (∫⁻ z, X z ^ p ∂P) ^ (1 / p) := by
  have hp0 : 0 < p := by linarith
  have hJ := lintegral_rpow_le_mass_mul hX hp
  rw [measure_univ, ENNReal.one_rpow, one_mul] at hJ
  calc ∫⁻ z, X z ∂P = ((∫⁻ z, X z ∂P) ^ p) ^ (1 / p) := by
        rw [← ENNReal.rpow_mul, mul_one_div_cancel hp0.ne', ENNReal.rpow_one]
    _ ≤ (∫⁻ z, X z ^ p ∂P) ^ (1 / p) := ENNReal.rpow_le_rpow hJ (by positivity)

end KineticRiesz.Impl.LaneC.LemFieldderAux
