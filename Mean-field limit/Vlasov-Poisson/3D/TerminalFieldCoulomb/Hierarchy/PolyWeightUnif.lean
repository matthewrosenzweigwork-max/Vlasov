import Mathlib
import TerminalFieldCoulomb.Hierarchy.AuxNoiseMoments

/-!
# Uniform-in-time polynomial-weight bounds for box-supported expectations (used in `hier_smooth_regularity`)

Source (the corresponding source passage): the transported density and its phase derivatives are bounded and supported in
boxes of deterministic volume whose translations have moments of every order; "Fubini therefore
gives integrability of the densities … against every polynomial weight".

* `integral_pow_noiseMajorant_le_unif`: `E (c + noiseMajorant W t)^m ≤ C` uniformly for
  `t ∈ [0, T]` (Gaussian moments monotone in the variance for `|W_t|`, and monotonicity of
  `∫_0^t |W|` in `t`).
* `lintegral_polyWeight_expect_le_of_box`: Tonelli with a polynomial weight for an `Ω`-family
  bounded by `M`, supported in translated boxes of radius `ρ` and in `{1 + ‖z‖ ≤ r ω}`:
  `∫⁻ (1+‖z‖)^p |E g(z)| ≤ E[M r^p] · |B_ρ|`. Applied with `g ω = G₀ ∘ Ψ_ω` (and the derivative
  integrands `DG₀ ∘ Ψ_ω · DΨ_ω`, `D²…`, which are bounded with the same support) and
  `r = κ (1 + ρ + noiseMajorant W t)`, the two lemmas give bounds uniform in `t ∈ [0, T]`.
* helpers `add_pow_le_two_pow_mul`, `sum_pow_le_card_pow_mul`.
-/

namespace TerminalFieldCoulomb.Hierarchy

open Set Function Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal
open TerminalFieldCoulomb.Existence

theorem add_pow_le_two_pow_mul {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (m : ℕ) :
    (x + y) ^ m ≤ 2 ^ m * (x ^ m + y ^ m) := by
  have h : x + y ≤ 2 * max x y := by
    rcases le_total x y with h | h <;> simp [h] <;> linarith
  calc (x + y) ^ m ≤ (2 * max x y) ^ m := pow_le_pow_left₀ (add_nonneg hx hy) h m
    _ = 2 ^ m * max x y ^ m := mul_pow _ _ _
    _ ≤ 2 ^ m * (x ^ m + y ^ m) := by
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      rcases le_total x y with h | h
      · rw [max_eq_right h]; linarith [pow_nonneg hx m]
      · rw [max_eq_left h]; linarith [pow_nonneg hy m]

theorem sum_pow_le_card_pow_mul {ι : Type*} [Fintype ι] {f : ι → ℝ} (hf : ∀ k, 0 ≤ f k)
    {m : ℕ} (hm : m ≠ 0) : (∑ k, f k) ^ m ≤ (Fintype.card ι : ℝ) ^ m * ∑ k, f k ^ m := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm
  rcases isEmpty_or_nonempty ι with h | h
  · simp
  have hc : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  have h := pow_sum_div_card_le_sum_pow (s := Finset.univ) (f := f) (fun k _ => hf k) n
  rw [Finset.card_univ, div_le_iff₀ (by positivity)] at h
  calc (∑ k, f k) ^ (n + 1) ≤ (∑ k, f k ^ (n + 1)) * (Fintype.card ι : ℝ) ^ n := h
    _ ≤ (∑ k, f k ^ (n + 1)) * (Fintype.card ι : ℝ) ^ (n + 1) := by
      refine mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by exact_mod_cast Fintype.card_pos)
        (Nat.le_succ n)) (Finset.sum_nonneg fun k _ => pow_nonneg (hf k) _)
    _ = _ := mul_comm _ _

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {ι : Type*} [Fintype ι] {P : Measure Ω}
  {ℱ : Filtration ℝ mΩ} {W : ℝ≥0 → Ω → ι → ℝ}

/-- **Moments of the noise majorant, uniformly on `[0, T]`.** -/
theorem integral_pow_noiseMajorant_le_unif [IsProbabilityMeasure P]
    (hW : HRS.IsBrownianFiltration P ℱ W) {T : ℝ} {c : ℝ} (hc : 0 ≤ c) (m : ℕ) :
    ∃ C : ℝ, ∀ t ∈ Icc (0 : ℝ) T, ∫ ω, (c + noiseMajorant W t ω) ^ m ∂P ≤ C := by
  set γ : ℝ := ∫ x, |x| ^ m ∂gaussianReal 0 T.toNNReal
  refine ⟨2 ^ m * ((Fintype.card ι : ℝ) ^ m * ∑ _k : ι, γ +
    ∫ ω, (c + noiseMajorant W T ω) ^ m ∂P), fun t ht => ?_⟩
  rcases eq_or_ne m 0 with hm0 | hm0
  · subst hm0
    have hγ : 0 ≤ γ := integral_nonneg fun _ => by positivity
    simp only [pow_zero, integral_const, probReal_univ, smul_eq_mul, mul_one, one_mul,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    nlinarith [Nat.cast_nonneg (α := ℝ) (Fintype.card ι)]
  have hint_s : ∀ (s : ℝ) (k : ι), Integrable (fun ω => |W s.toNNReal ω k| ^ m) P := by
    intro s k
    rcases eq_or_ne m 0 with hm | hm
    · subst hm; simp
    · simpa [Real.norm_eq_abs] using
        (HRS.IsBrownianFiltration.memLp_coord hW s.toNNReal k (p := (m : ℝ≥0∞))
          (by simp)).integrable_norm_pow hm
  have hmom : ∀ k, ∫ ω, |W t.toNNReal ω k| ^ m ∂P ≤ γ := by
    intro k
    have h := (HRS.IsBrownianFiltration.hasLaw_coord hW t.toNNReal k).integral_comp
      (f := fun x : ℝ => |x| ^ m) (by fun_prop)
    simp only [comp_def] at h
    rw [h]
    exact integral_abs_pow_gaussianReal_le (Real.toNNReal_le_toNNReal ht.2) m
  have hT := integrable_pow_noiseMajorant hW T hc m
  have hpt : ∀ ω, (c + noiseMajorant W t ω) ^ m ≤
      2 ^ m * ((Fintype.card ι : ℝ) ^ m * ∑ k, |W t.toNNReal ω k| ^ m +
        (c + noiseMajorant W T ω) ^ m) := by
    intro ω
    have hle : c + noiseMajorant W t ω ≤ ∑ k, |W t.toNNReal ω k| + (c + noiseMajorant W T ω) := by
      have hI : ∀ k, ∫ s in Icc 0 t, |W s.toNNReal ω k| ≤ ∫ s in Icc 0 T, |W s.toNNReal ω k| := by
        intro k
        refine setIntegral_mono_set ?_ (Eventually.of_forall fun _ => abs_nonneg _)
          (Icc_subset_Icc le_rfl ht.2).eventuallyLE
        exact ((((continuous_apply k).comp (hW.cont ω)).comp
          continuous_real_toNNReal).abs).integrableOn_Icc
      have hT0 : ∀ k, 0 ≤ |W T.toNNReal ω k| := fun _ => abs_nonneg _
      simp only [noiseMajorant, Finset.sum_add_distrib]
      have := Finset.sum_le_sum fun k (_ : k ∈ Finset.univ) => hI k
      have := Finset.sum_nonneg fun k (_ : k ∈ Finset.univ) => hT0 k
      linarith
    have h0 : 0 ≤ ∑ k, |W t.toNNReal ω k| := Finset.sum_nonneg fun _ _ => abs_nonneg _
    have h1 : 0 ≤ c + noiseMajorant W T ω := add_nonneg hc (noiseMajorant_nonneg W T ω)
    calc (c + noiseMajorant W t ω) ^ m
        ≤ (∑ k, |W t.toNNReal ω k| + (c + noiseMajorant W T ω)) ^ m :=
          pow_le_pow_left₀ (add_nonneg hc (noiseMajorant_nonneg W t ω)) hle m
      _ ≤ 2 ^ m * ((∑ k, |W t.toNNReal ω k|) ^ m + (c + noiseMajorant W T ω) ^ m) :=
          add_pow_le_two_pow_mul h0 h1 m
      _ ≤ _ := by
          gcongr
          exact sum_pow_le_card_pow_mul (fun _ => abs_nonneg _) hm0
  have hRi : Integrable (fun ω => 2 ^ m * ((Fintype.card ι : ℝ) ^ m * ∑ k, |W t.toNNReal ω k| ^ m +
      (c + noiseMajorant W T ω) ^ m)) P :=
    (((integrable_finsetSum _ fun k _ => hint_s t k).const_mul _).add hT).const_mul _
  calc ∫ ω, (c + noiseMajorant W t ω) ^ m ∂P
      ≤ ∫ ω, 2 ^ m * ((Fintype.card ι : ℝ) ^ m * ∑ k, |W t.toNNReal ω k| ^ m +
        (c + noiseMajorant W T ω) ^ m) ∂P :=
        integral_mono (integrable_pow_noiseMajorant hW t hc m) hRi hpt
    _ = 2 ^ m * ((Fintype.card ι : ℝ) ^ m * ∑ k, ∫ ω, |W t.toNNReal ω k| ^ m ∂P +
        ∫ ω, (c + noiseMajorant W T ω) ^ m ∂P) := by
        rw [integral_const_mul, integral_add ((integrable_finsetSum _ fun k _ =>
          hint_s t k).const_mul _) hT, integral_const_mul,
          integral_finsetSum _ fun k _ => hint_s t k]
    _ ≤ _ := by
        gcongr with k
        exact hmom k


/-- **Box Tonelli with a polynomial weight.** For an `Ω`-family `g ω` of functions on `PS N`,
bounded by `M`, each supported in a translated box of radius `ρ` and in `{1 + ‖z‖ ≤ r ω}`,
`∫⁻ (1 + ‖z‖)^p |E_ω g ω z| dz ≤ M · |B_ρ| · E[r^p]`; the box enters only through its
deterministic volume. -/
theorem lintegral_polyWeight_expect_le_of_box {N : ℕ} {g : Ω → PS N → ℝ}
    (hg : Measurable fun q : Ω × PS N => g q.1 q.2) {M ρ : ℝ} (hgM : ∀ ω z, |g ω z| ≤ M)
    (hbox : ∀ ω, ∃ a c : Cfg N, ∀ z, g ω z ≠ 0 → ‖z.2 - a‖ ≤ ρ ∧ ‖z.1 - c‖ ≤ ρ)
    {r : Ω → ℝ} (hrad : ∀ ω z, g ω z ≠ 0 → 1 + ‖z‖ ≤ r ω) (p : ℕ) [SFinite P] :
    ∫⁻ z, ENNReal.ofReal ((1 + ‖z‖) ^ p * |∫ ω, g ω z ∂P|) ≤
      (∫⁻ ω, ENNReal.ofReal (M * r ω ^ p) ∂P) *
        (volume : Measure (PS N)) (Metric.closedBall 0 ρ) := by
  have hH : (volume : Measure (PS N)).IsAddHaarMeasure := by
    have h1 : (volume : Measure (Cfg N)).IsAddHaarMeasure :=
      Measure.pi.isAddHaarMeasure (μ := fun _ : Fin N => (volume : Measure Space))
    show ((volume : Measure (Cfg N)).prod (volume : Measure (Cfg N))).IsAddHaarMeasure
    exact Measure.prod.instIsAddHaarMeasure _ _
  have hF : Measurable fun q : PS N × Ω => ENNReal.ofReal ((1 + ‖q.1‖) ^ p) * ‖g q.2 q.1‖ₑ :=
    (ENNReal.measurable_ofReal.comp ((measurable_const.add measurable_fst.norm).pow_const p)).mul
      (hg.comp measurable_swap).enorm
  calc ∫⁻ z, ENNReal.ofReal ((1 + ‖z‖) ^ p * |∫ ω, g ω z ∂P|)
      ≤ ∫⁻ z, ∫⁻ ω, ENNReal.ofReal ((1 + ‖z‖) ^ p) * ‖g ω z‖ₑ ∂P := by
        refine lintegral_mono fun z => ?_
        rw [ENNReal.ofReal_mul (by positivity), lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
          ← Real.norm_eq_abs, ofReal_norm]
        gcongr; exact enorm_integral_le_lintegral_enorm _
    _ = ∫⁻ ω, ∫⁻ z, ENNReal.ofReal ((1 + ‖z‖) ^ p) * ‖g ω z‖ₑ ∂(volume : Measure (PS N)) ∂P :=
        lintegral_lintegral_swap hF.aemeasurable
    _ ≤ ∫⁻ ω, ENNReal.ofReal (M * r ω ^ p) *
          (volume : Measure (PS N)) (Metric.closedBall 0 ρ) ∂P := by
        refine lintegral_mono fun ω => ?_
        obtain ⟨a, c, hac⟩ := hbox ω
        calc ∫⁻ z, ENNReal.ofReal ((1 + ‖z‖) ^ p) * ‖g ω z‖ₑ ∂(volume : Measure (PS N))
            ≤ ∫⁻ z, (Metric.closedBall ((c, a) : PS N) ρ).indicator
                (fun _ => ENNReal.ofReal (M * r ω ^ p)) z ∂(volume : Measure (PS N)) := by
              refine lintegral_mono fun z => ?_
              by_cases hz : g ω z = 0
              · simp [hz]
              obtain ⟨h2, h1⟩ := hac z hz
              have hmem : z ∈ Metric.closedBall ((c, a) : PS N) ρ := by
                rw [Metric.mem_closedBall, Prod.dist_eq, dist_eq_norm, dist_eq_norm]
                exact max_le h1 h2
              rw [Set.indicator_of_mem hmem, ← ofReal_norm,
                ← ENNReal.ofReal_mul (by positivity), mul_comm M]
              refine ENNReal.ofReal_le_ofReal (mul_le_mul ?_ ?_ (norm_nonneg _) ?_)
              · exact pow_le_pow_left₀ (by positivity) (hrad ω z hz) p
              · rw [Real.norm_eq_abs]; exact hgM ω z
              · exact pow_nonneg (le_trans (by positivity) (hrad ω z hz)) p
          _ = ENNReal.ofReal (M * r ω ^ p) * (volume : Measure (PS N)) (Metric.closedBall 0 ρ) := by
              rw [lintegral_indicator_const Metric.isClosed_closedBall.measurableSet,
                Measure.addHaar_closedBall_center]
    _ = _ := lintegral_mul_const' _ _ measure_closedBall_lt_top.ne

end TerminalFieldCoulomb.Hierarchy
