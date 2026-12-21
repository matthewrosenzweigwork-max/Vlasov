module

public import KineticRiesz.Impl.LaneC.LemFieldderA1Int
public import KineticRiesz.Impl.LaneC.LemFieldderCentered
public import KineticRiesz.Impl.LaneB.ScoreBounds
public import KineticRiesz.Impl.LaneC.LemFieldderRepeat
public import KineticRiesz.Impl.LaneC.LemFieldderLpD

/-!
# lem:fieldder node 12, step A1 (l.2253-2272)

"For `n ∈ {i,k}`, integrate in `j` first, using the first hit bound, and then apply eq:repeat.
For `n = j`, use eq:weighted in `j` with `y = x_l`, then integrate in `k`. The respective contributions
to the left of eq:fieldder are at most `C (N-2)/(N-1)² r^d` and `C (N-2)/(N-1)² r^d (r+τ)^{-α} H²`."

Main result `fieldder_A1`: for the summands of `Σ_l (∂_{v_l} P_i) Δ_l` whose source `n` lies in
`{i, k, j}`, written with the four centered kernels `L_t(z_i,z_k)`, `L_t(z_i,z_j)`, `L_t(z_k,z_i)`,
`L_t(z_k,z_j)`, the expectation against any measurable hit factor `I` with the first-hit bound `A₁`
and the eq:weighted bound `A₂` in `z_j` is `≤ C·C_m (A₁ + A₂ H²)/N`, where `C_m` is the constant
of the derivative majorant (`fieldder_majorant`). The hit factor and `P` are left general, so the
same lemma serves all hit kinds and both ranges.
-/

set_option autoImplicit false

public section
noncomputable section

namespace KineticRiesz.Impl.LaneC.LemFieldderAux

open MeasureTheory Set Filter KineticRiesz KineticRiesz.LaneC.Sec2 KineticRiesz.Exponents
open scoped ENNReal NNReal

section gen

variable {E : Type*} [MeasurableSpace E] (μ : Measure E) [IsProbabilityMeasure μ] {N : ℕ}

theorem a1_summand_measurable {i j k : Fin N} {I : (Fin N → E) → ℝ≥0∞} {Si Sj : E → ℝ≥0∞}
    {G W : E → E → ℝ≥0∞} (hI : Measurable I) (hSi : Measurable Si) (hSj : Measurable Sj)
    (hG : Measurable (Function.uncurry G)) (hW : Measurable (Function.uncurry W)) :
    Measurable fun Z : Fin N → E => I Z * Si (Z i) * Sj (Z j) * G (Z i) (Z k) *
      (W (Z i) (Z k) + W (Z i) (Z j) + W (Z k) (Z j)) := by
  have hpi := measurable_pi_apply (X := fun _ : Fin N => E)
  refine (((hI.mul (hSi.comp (hpi i))).mul (hSj.comp (hpi j))).mul
    (hG.comp ((hpi i).prodMk (hpi k)))).mul ?_
  exact ((hW.comp ((hpi i).prodMk (hpi k))).add (hW.comp ((hpi i).prodMk (hpi j)))).add
    (hW.comp ((hpi k).prodMk (hpi j)))

/-- A1 summed over the middle label `k ∈ S` (l.2253-2272): the `n ∈ {i,k}` and `n = j` terms. -/
theorem a1_sum {i j : Fin N} (hij : i ≠ j) (S : Finset (Fin N)) (hS : ∀ k ∈ S, i ≠ k ∧ j ≠ k)
    {I : (Fin N → E) → ℝ≥0∞} {Si Sj : E → ℝ≥0∞} {G W : E → E → ℝ≥0∞}
    (hI : Measurable I) (hSi : Measurable Si) (hSj : Measurable Sj)
    (hG : Measurable (Function.uncurry G)) (hW : Measurable (Function.uncurry W))
    {A₁ A₂ R Q : ℝ≥0∞}
    (h1 : ∀ Z : Fin N → E, ∫⁻ x, I (Function.update Z j x) * Sj x ∂μ ≤ A₁)
    (h2 : ∀ (Z : Fin N → E) (y : E), ∫⁻ x, I (Function.update Z j x) * Sj x * W y x ∂μ ≤ A₂)
    (hR : ∀ a, ∫⁻ b, G a b * W a b ∂μ ≤ R) (hQ : ∀ a, ∫⁻ b, G a b ∂μ ≤ Q)
    (c : ℝ≥0∞) {F : (Fin N → E) → ℝ≥0∞}
    (hF : ∀ᵐ Z ∂(Measure.pi fun _ : Fin N => μ), F Z ≤ c * ∑ k ∈ S, G (Z i) (Z k) *
        (W (Z i) (Z k) + W (Z i) (Z j) + W (Z k) (Z j))) :
    ∫⁻ Z, I Z * Si (Z i) * Sj (Z j) * F Z ∂(Measure.pi fun _ : Fin N => μ) ≤
      c * S.card * ((A₁ * R + 2 * A₂ * Q) * ∫⁻ a, Si a ∂μ) := by
  have hm := fun k : Fin N => a1_summand_measurable (i := i) (j := j) (k := k) hI hSi hSj hG hW
  calc ∫⁻ Z, I Z * Si (Z i) * Sj (Z j) * F Z ∂(Measure.pi fun _ : Fin N => μ)
      ≤ ∫⁻ Z, c * ∑ k ∈ S, I Z * Si (Z i) * Sj (Z j) * G (Z i) (Z k) *
          (W (Z i) (Z k) + W (Z i) (Z j) + W (Z k) (Z j)) ∂(Measure.pi fun _ : Fin N => μ) := by
        refine lintegral_mono_ae (hF.mono fun Z hZ => ?_)
        calc I Z * Si (Z i) * Sj (Z j) * F Z
            ≤ I Z * Si (Z i) * Sj (Z j) * (c * ∑ k ∈ S, G (Z i) (Z k) *
              (W (Z i) (Z k) + W (Z i) (Z j) + W (Z k) (Z j))) := mul_le_mul' le_rfl hZ
          _ = _ := by
            simp only [Finset.mul_sum]
            exact Finset.sum_congr rfl fun k _ => by ring
    _ = c * ∑ k ∈ S, ∫⁻ Z, I Z * Si (Z i) * Sj (Z j) * G (Z i) (Z k) *
          (W (Z i) (Z k) + W (Z i) (Z j) + W (Z k) (Z j)) ∂(Measure.pi fun _ : Fin N => μ) := by
        rw [lintegral_const_mul _ (Finset.measurable_sum _ fun k _ => hm k),
          lintegral_finsetSum _ fun k _ => hm k]
    _ ≤ c * ∑ k ∈ S, (A₁ * R + 2 * A₂ * Q) * ∫⁻ a, Si a ∂μ := by
        refine mul_le_mul' le_rfl (Finset.sum_le_sum fun k hk => ?_)
        exact a1_core μ hij (hS k hk).1 (hS k hk).2 hI hSi hSj hG hW h1 h2 hR hQ
    _ = c * S.card * ((A₁ * R + 2 * A₂ * Q) * ∫⁻ a, Si a ∂μ) := by
        rw [Finset.sum_const, nsmul_eq_mul]; ring

end gen

variable {d : ℕ}

/-- Distinct labels have distinct positions, a.e. under a product of laws `≪ volume`. -/
theorem ae_fst_ne_pi (hd : 1 ≤ d) {N : ℕ} {μ : Measure (Phase d)} [IsProbabilityMeasure μ]
    (hμ : μ ≪ volume) {a b : Fin N} (hab : a ≠ b) :
    ∀ᵐ Z ∂(Measure.pi fun _ : Fin N => μ), (Z a).1 ≠ (Z b).1 := by
  set s : Set (Phase d × Phase d) := {q | q.1.1 = q.2.1} with hs
  have hsm : MeasurableSet s := measurableSet_eq_fun measurable_fst.fst measurable_snd.fst
  have hg : Measurable (s.indicator (1 : Phase d × Phase d → ℝ≥0∞)) :=
    measurable_one.indicator hsm
  rw [ae_iff]
  have e : {Z : Fin N → Phase d | ¬ (Z a).1 ≠ (Z b).1} =
      (fun Z : Fin N → Phase d => (Z a, Z b)) ⁻¹' s := by
    ext Z; simp [hs]
  rw [e, ← lintegral_indicator_one (hsm.preimage
    ((measurable_pi_apply a).prodMk (measurable_pi_apply b)))]
  have e2 : (fun Z : Fin N → Phase d => ((fun Z : Fin N → Phase d => (Z a, Z b)) ⁻¹' s).indicator
      1 Z) = fun Z => s.indicator (1 : Phase d × Phase d → ℝ≥0∞) (Z a, Z b) := by
    funext Z; simp only [indicator, mem_preimage, Pi.one_apply]
  rw [e2, lintegral_pi_pair μ hab hg, lintegral_indicator_one hsm, Measure.prod_apply hsm]
  refine (lintegral_eq_zero_iff (measurable_measure_prodMk_left hsm)).2 ?_
  refine Eventually.of_forall fun x => ?_
  have h0 : μ {y : Phase d | y.1 = x.1} = 0 := by
    have := ae_iff.1 (hμ.ae_le (ae_fst_ne hd x.1))
    simpa using this
  simp only [Pi.zero_apply]
  refine le_antisymm (le_of_eq_of_le ?_ h0.le) bot_le
  congr 1
  ext y; simp [hs, eq_comm]

/-- `|y|^{-(1+s)} ≤ 1 + |y|^{-α}` for `y ≠ 0`, `1 + s ≤ α`. -/
theorem rpow_neg_le_one_add {s α : ℝ} (hs : 0 ≤ s) (hαs : 1 + s ≤ α) {r : ℝ} (hr : 0 < r) :
    r ^ (-(1 + s)) ≤ 1 + r ^ (-α) := by
  have h0 : 0 ≤ r ^ (-α) := Real.rpow_nonneg hr.le _
  rcases le_total r 1 with h1 | h1
  · have := Real.rpow_le_rpow_of_exponent_ge hr h1 (show -α ≤ -(1 + s) by linarith)
    linarith
  · have := Real.rpow_le_one_of_one_le_of_nonpos h1 (show -(1 + s) ≤ 0 by linarith)
    linarith

/-- The centered kernel `L_t(z,z') = K(x-x') - F_t(x)` is `≤ C (1 + |x-x'|^{-α})` off the diagonal. -/
theorem Lt_enorm_le {K : Pos d → Pos d} {s CK : ℝ} (hKb : KernelBounds s CK K) (hs : 0 ≤ s) {α : ℝ}
    (hαs : 1 + s ≤ α) {F : Pos d} {B : ℝ} (hB0 : 0 ≤ B) (hF : ‖F‖ₑ ≤ ENNReal.ofReal B)
    {x y : Pos d} (hxy : x ≠ y) :
    ‖K (x - y) - F‖ₑ ≤ ENNReal.ofReal (2 * max CK 0 + B) * ENNReal.ofReal (1 + ‖x - y‖ ^ (-α)) := by
  have hy : x - y ≠ 0 := sub_ne_zero.2 hxy
  have hn : 0 < ‖x - y‖ := norm_pos_iff.2 hy
  have hK := enorm_K_le_one_add hKb hy
  have hm : 0 ≤ max CK 0 := le_max_right _ _
  have ha : 0 ≤ ‖x - y‖ ^ (-(1 + s)) := Real.rpow_nonneg hn.le _
  have hb : 0 ≤ ‖x - y‖ ^ (-α) := Real.rpow_nonneg hn.le _
  have hab := rpow_neg_le_one_add hs hαs hn
  calc ‖K (x - y) - F‖ₑ ≤ ‖K (x - y)‖ₑ + ‖F‖ₑ := enorm_sub_le
    _ ≤ ENNReal.ofReal (max CK 0) * ENNReal.ofReal (1 + ‖x - y‖ ^ (-(1 + s))) +
        ENNReal.ofReal B := add_le_add hK hF
    _ = ENNReal.ofReal (max CK 0 * (1 + ‖x - y‖ ^ (-(1 + s))) + B) := by
        rw [← ENNReal.ofReal_mul hm, ← ENNReal.ofReal_add (by positivity) hB0]
    _ ≤ ENNReal.ofReal ((2 * max CK 0 + B) * (1 + ‖x - y‖ ^ (-α))) := by
        refine ENNReal.ofReal_le_ofReal ?_
        have h1 : max CK 0 * (1 + ‖x - y‖ ^ (-(1 + s))) ≤ max CK 0 * (2 * (1 + ‖x - y‖ ^ (-α))) :=
          mul_le_mul_of_nonneg_left (by linarith) hm
        have h2 : B ≤ B * (1 + ‖x - y‖ ^ (-α)) := le_mul_of_one_le_right hB0 (by linarith)
        nlinarith
    _ = _ := ENNReal.ofReal_mul (by positivity)

/-- `x^l ≤ 1 + x²` for `x ≥ 0`, `l ≤ 2`. -/
theorem pow_le_one_add_sq {x : ℝ} (hx : 0 ≤ x) {l : ℕ} (hl : l ≤ 2) : x ^ l ≤ 1 + x ^ 2 := by
  interval_cases l
  · simp; positivity
  · simp only [pow_one]; nlinarith
  · linarith

/-- Score factor against the density (l.2142-2144, "replace `f_t` by `Cω²`"):
`(a+b)^{-l} g ≤ (C_w + C_g) sw` for `l ≤ 2`. -/
theorem score_weight_le {g a sw : Phase d → ℝ} {b Cg Cw : ℝ} (hb : 0 < b) (ha0 : ∀ z, 0 ≤ a z)
    (hpos : ∀ z, 0 < a z ↔ 0 < g z) (hgn : ∀ z, 0 ≤ g z)
    (h1 : ∀ z, g z * KineticRiesz.Impl.LaneB.Vacuum.sigmaOf a g z ^ 2 ≤ Cg * sw z)
    (hgw : ∀ z, g z ≤ Cw * sw z) {l : ℕ} (hl : l ≤ 2) (z : Phase d) :
    (a z + b)⁻¹ ^ l * g z ≤ (Cw + Cg) * sw z := by
  have hx0 : 0 ≤ (a z + b)⁻¹ := inv_nonneg.2 (by linarith [ha0 z])
  have hsq : g z * (a z + b)⁻¹ ^ 2 ≤ Cg * sw z := by
    by_cases hfz : 0 < g z
    · have haz : 0 < a z := (hpos z).2 hfz
      have h1' := h1 z
      simp only [KineticRiesz.Impl.LaneB.Vacuum.sigmaOf, hfz, ite_true] at h1'
      have h2 : (a z + b)⁻¹ ^ 2 ≤ (a z)⁻¹ ^ 2 :=
        pow_le_pow_left₀ hx0 (inv_anti₀ haz (by linarith)) 2
      exact (mul_le_mul_of_nonneg_left h2 hfz.le).trans h1'
    · have h0 : g z = 0 := le_antisymm (not_lt.1 hfz) (hgn z)
      have h1' := h1 z
      rw [h0, zero_mul] at h1' ⊢
      exact h1'
  calc (a z + b)⁻¹ ^ l * g z ≤ (1 + (a z + b)⁻¹ ^ 2) * g z :=
        mul_le_mul_of_nonneg_right (pow_le_one_add_sq hx0 hl) (hgn z)
    _ = g z + g z * (a z + b)⁻¹ ^ 2 := by ring
    _ ≤ Cw * sw z + Cg * sw z := add_le_add (hgw z) hsq
    _ = (Cw + Cg) * sw z := by ring

/-- `‖L_t‖` in real form: `‖K(x-y) - F‖ ≤ (2 C_K⁺ + B)(1 + |x-y|^{-α})` for `x ≠ y`. -/
theorem Lt_norm_le {K : Pos d → Pos d} {s CK : ℝ} (hKb : KernelBounds s CK K) (hs : 0 ≤ s) {α : ℝ}
    (hαs : 1 + s ≤ α) {F : Pos d} {B : ℝ} (hB0 : 0 ≤ B) (hF : ‖F‖ ≤ B) {x y : Pos d}
    (hxy : x ≠ y) :
    ‖K (x - y) - F‖ ≤ (2 * max CK 0 + B) * (1 + ‖x - y‖ ^ (-α)) := by
  have hF' : ‖F‖ₑ ≤ ENNReal.ofReal B := by
    rw [← ofReal_norm]; exact ENNReal.ofReal_le_ofReal hF
  have h := Lt_enorm_le hKb hs hαs hB0 hF' hxy
  have hm : 0 ≤ max CK 0 := le_max_right _ _
  rw [← ofReal_norm, ← ENNReal.ofReal_mul (by positivity)] at h
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 h

/-- One middle label `k`: `D₁(L₁ + L₂) + D₂(L₃ + L₄) ≤ 2 C_L g (w₁ + w₂ + w₃)`. -/
theorem a1_term_le {D1 D2 L1 L2 L3 L4 g w1 w2 w3 CL : ℝ} (hD1 : D1 ≤ g) (hD2 : D2 ≤ g)
    (hD10 : 0 ≤ D1) (hD20 : 0 ≤ D2) (hL1 : L1 ≤ CL * w1) (hL2 : L2 ≤ CL * w2)
    (hL3 : L3 ≤ CL * w1) (hL4 : L4 ≤ CL * w3) (hL10 : 0 ≤ L1) (hL20 : 0 ≤ L2) (hL30 : 0 ≤ L3)
    (hL40 : 0 ≤ L4) (hw2 : 0 ≤ w2) (hw3 : 0 ≤ w3) (hCL : 0 ≤ CL) :
    D1 * (L1 + L2) + D2 * (L3 + L4) ≤ 2 * CL * (g * (w1 + w2 + w3)) := by
  have hg : 0 ≤ g := hD10.trans hD1
  have a : D1 * (L1 + L2) ≤ g * (CL * w1 + CL * w2) :=
    mul_le_mul hD1 (add_le_add hL1 hL2) (by positivity) hg
  have b : D2 * (L3 + L4) ≤ g * (CL * w1 + CL * w3) :=
    mul_le_mul hD2 (add_le_add hL3 hL4) (by positivity) hg
  nlinarith [mul_nonneg hg (mul_nonneg hCL hw2), mul_nonneg hg (mul_nonneg hCL hw3)]

/-- Integrals against `densAt f t` with a score factor `S` are bounded through the weight `sw`. -/
theorem lintegral_densAt_le {f : ℝ → Phase d → ℝ} {t : ℝ} (hfm : Measurable (f t))
    {g S sw : Phase d → ℝ≥0∞} {Cs : ℝ}
    (hS : ∀ x, S x * ENNReal.ofReal (f t x) ≤ ENNReal.ofReal Cs * sw x) :
    ∫⁻ x, g x * S x ∂(densAt f t) ≤ ENNReal.ofReal Cs * ∫⁻ x, g x * sw x := by
  unfold densAt
  rw [lintegral_withDensity_eq_lintegral_mul_non_measurable _ hfm.ennreal_ofReal
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top),
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun x => ?_
  simp only [Pi.mul_apply]
  calc ENNReal.ofReal (f t x) * (g x * S x) = g x * (S x * ENNReal.ofReal (f t x)) := by ring
    _ ≤ g x * (ENNReal.ofReal Cs * sw x) := mul_le_mul' le_rfl (hS x)
    _ = ENNReal.ofReal Cs * (g x * sw x) := by ring

/-- `E S ≤ 1 + C₂` for `S = (a + b)^{-l}`, `l ≤ 2`. -/
theorem score_moment_le {a : Phase d → ℝ} {μ : Measure (Phase d)} [IsProbabilityMeasure μ]
    {b C₂ : ℝ} (hb : 0 < b) (ha0 : ∀ z, 0 ≤ a z) (hC₂ : 0 ≤ C₂)
    (h2 : ∫⁻ z, ENNReal.ofReal ((a z + b)⁻¹ ^ 2) ∂μ ≤ ENNReal.ofReal C₂) {l : ℕ} (hl : l ≤ 2) :
    ∫⁻ z, ENNReal.ofReal ((a z + b)⁻¹ ^ l) ∂μ ≤ ENNReal.ofReal (1 + C₂) := by
  calc ∫⁻ z, ENNReal.ofReal ((a z + b)⁻¹ ^ l) ∂μ
      ≤ ∫⁻ z, (1 + ENNReal.ofReal ((a z + b)⁻¹ ^ 2)) ∂μ := by
        refine lintegral_mono fun z => ?_
        have hx0 : 0 ≤ (a z + b)⁻¹ := inv_nonneg.2 (by linarith [ha0 z])
        rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_add zero_le_one (by positivity)]
        exact ENNReal.ofReal_le_ofReal (pow_le_one_add_sq hx0 hl)
    _ = 1 + ∫⁻ z, ENNReal.ofReal ((a z + b)⁻¹ ^ 2) ∂μ := by
        rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one]
    _ ≤ 1 + ENNReal.ofReal C₂ := add_le_add le_rfl h2
    _ = ENNReal.ofReal (1 + C₂) := by rw [ENNReal.ofReal_add zero_le_one hC₂, ENNReal.ofReal_one]

/-- `z ↦ 1 + |a - x|^{-α}` is measurable. -/
theorem measurable_W1 (α : ℝ) :
    Measurable fun q : Phase d × Phase d => ENNReal.ofReal (1 + ‖q.1.1 - q.2.1‖ ^ (-α)) :=
  (((continuous_fst.fst.sub continuous_snd.fst).norm.measurable.pow_const (-α)).const_add
    1).ennreal_ofReal

/-- `J'` is jointly continuous in its two points. -/
theorem Jprime_continuous {N δ H α M r₀ : ℝ} (hM : 0 < M) {T : ℝ≥0}
    {Zf : Icc (0 : ℝ) T → Icc (0 : ℝ) T → Phase d → Phase d}
    (hfc : Continuous fun q : ℝ × ℝ × Phase d => flowAt Zf q.1 q.2.1 q.2.2) (t : ℝ) :
    Continuous fun q : Phase d × Phase d => Jprime N δ H α M r₀ Zf t q.1 q.2 := by
  have h1 : Continuous fun p : (Phase d × Phase d) × ℝ => flowAt Zf p.2 t p.1.1 :=
    hfc.comp (continuous_snd.prodMk (continuous_const.prodMk continuous_fst.fst))
  have h2 : Continuous fun p : (Phase d × Phase d) × ℝ => flowAt Zf p.2 t p.1.2 :=
    hfc.comp (continuous_snd.prodMk (continuous_const.prodMk continuous_fst.snd))
  have hg : Continuous (Function.uncurry fun (q : Phase d × Phase d) (w : ℝ) =>
      gPrime N δ H α M r₀ (t - w) (flowAt Zf w t q.1) (flowAt Zf w t q.2)) :=
    continuous_gPrime_comp hM (continuous_const.sub continuous_snd) h1 h2
  unfold Jprime
  exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hg _ _

/-- eq:repeat side of A1: `∫ G(a,·) W(a,·) dμ ≤ C_m (C_rep + C_tot)`, `G = C_m J' + C_m H²`. -/
theorem a1_R {f : ℝ → Phase d → ℝ} {t : ℝ} (hfm : Measurable (f t)) {α : ℝ}
    {J : Phase d → ℝ} (hJm : Measurable J) (hJ0 : ∀ z, 0 ≤ J z) {Cm H2 Crep Ctot : ℝ}
    (hCm : 0 ≤ Cm) (hH2 : 0 ≤ H2) (hH21 : H2 ≤ 1) (hCrep : 0 ≤ Crep) (hCtot : 0 ≤ Ctot)
    (a : Phase d)
    (hrep : ∫⁻ z, ENNReal.ofReal (J z) * ENNReal.ofReal (1 + ‖a.1 - z.1‖ ^ (-α)) *
      ENNReal.ofReal (f t z) ≤ ENNReal.ofReal Crep)
    (htot : ∫⁻ z, ENNReal.ofReal (1 + ‖a.1 - z.1‖ ^ (-α)) * ENNReal.ofReal (f t z) ≤
      ENNReal.ofReal Ctot) :
    ∫⁻ z, ENNReal.ofReal (Cm * J z + Cm * H2) * ENNReal.ofReal (1 + ‖a.1 - z.1‖ ^ (-α))
      ∂(densAt f t) ≤ ENNReal.ofReal (Cm * (Crep + Ctot)) := by
  have hW : Measurable fun z : Phase d => ENNReal.ofReal (1 + ‖a.1 - z.1‖ ^ (-α)) :=
    (((continuous_const.sub continuous_fst).norm.measurable.pow_const (-α)).const_add
      1).ennreal_ofReal
  have hF := hfm.ennreal_ofReal
  unfold densAt
  rw [lintegral_withDensity_eq_lintegral_mul_non_measurable _ hF
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  calc ∫⁻ z, ((fun z => ENNReal.ofReal (f t z)) * fun z =>
        ENNReal.ofReal (Cm * J z + Cm * H2) * ENNReal.ofReal (1 + ‖a.1 - z.1‖ ^ (-α))) z
      = ∫⁻ z, ENNReal.ofReal Cm * (ENNReal.ofReal (J z) * ENNReal.ofReal (1 + ‖a.1 - z.1‖ ^ (-α)) *
          ENNReal.ofReal (f t z)) + ENNReal.ofReal (Cm * H2) *
          (ENNReal.ofReal (1 + ‖a.1 - z.1‖ ^ (-α)) * ENNReal.ofReal (f t z)) := by
        refine lintegral_congr fun z => ?_
        simp only [Pi.mul_apply]
        rw [ENNReal.ofReal_add (mul_nonneg hCm (hJ0 z)) (mul_nonneg hCm hH2),
          ENNReal.ofReal_mul hCm]
        ring
    _ = ENNReal.ofReal Cm * (∫⁻ z, ENNReal.ofReal (J z) * ENNReal.ofReal (1 + ‖a.1 - z.1‖ ^ (-α)) *
          ENNReal.ofReal (f t z)) + ENNReal.ofReal (Cm * H2) *
          (∫⁻ z, ENNReal.ofReal (1 + ‖a.1 - z.1‖ ^ (-α)) * ENNReal.ofReal (f t z)) := by
        have m1 : Measurable fun z => ENNReal.ofReal (J z) *
            ENNReal.ofReal (1 + ‖a.1 - z.1‖ ^ (-α)) * ENNReal.ofReal (f t z) :=
          (hJm.ennreal_ofReal.mul hW).mul hF
        have m2 : Measurable fun z => ENNReal.ofReal (1 + ‖a.1 - z.1‖ ^ (-α)) *
            ENNReal.ofReal (f t z) := hW.mul hF
        rw [lintegral_add_left (m1.const_mul _), lintegral_const_mul _ m1,
          lintegral_const_mul _ m2]
    _ ≤ ENNReal.ofReal Cm * ENNReal.ofReal Crep + ENNReal.ofReal (Cm * H2) * ENNReal.ofReal Ctot :=
        add_le_add (mul_le_mul' le_rfl hrep) (mul_le_mul' le_rfl htot)
    _ ≤ ENNReal.ofReal (Cm * (Crep + Ctot)) := by
        rw [← ENNReal.ofReal_mul hCm, ← ENNReal.ofReal_mul (mul_nonneg hCm hH2),
          ← ENNReal.ofReal_add (mul_nonneg hCm hCrep) (by positivity)]
        refine ENNReal.ofReal_le_ofReal ?_
        nlinarith [mul_nonneg hCm hCtot]

/-- `E_k G ≤ C_m (C_q + 1) H²` (l.2211-2212: `sup_{z_i} E_k J'_{ik} ≤ C H²`). -/
theorem a1_Q {f : ℝ → Phase d → ℝ} {t : ℝ} (hfm : Measurable (f t)) {J : Phase d → ℝ}
    (hJm : Measurable J) (hJ0 : ∀ z, 0 ≤ J z) {Cm H2 Cq : ℝ} (hCm : 0 ≤ Cm) (hH2 : 0 ≤ H2)
    (hCq : 0 ≤ Cq)
    (hlp : ∫⁻ z, ENNReal.ofReal (J z) * ENNReal.ofReal (f t z) ≤ ENNReal.ofReal (Cq * H2))
    (hmass : ∫⁻ z, ENNReal.ofReal (f t z) = 1) :
    ∫⁻ z, ENNReal.ofReal (Cm * J z + Cm * H2) ∂(densAt f t) ≤
      ENNReal.ofReal (Cm * (Cq * H2) + Cm * H2) := by
  have hF := hfm.ennreal_ofReal
  unfold densAt
  rw [lintegral_withDensity_eq_lintegral_mul_non_measurable _ hF
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  calc ∫⁻ z, ((fun z => ENNReal.ofReal (f t z)) * fun z => ENNReal.ofReal (Cm * J z + Cm * H2)) z
      = ∫⁻ z, ENNReal.ofReal Cm * (ENNReal.ofReal (J z) * ENNReal.ofReal (f t z)) +
          ENNReal.ofReal (Cm * H2) * ENNReal.ofReal (f t z) := by
        refine lintegral_congr fun z => ?_
        simp only [Pi.mul_apply]
        rw [ENNReal.ofReal_add (mul_nonneg hCm (hJ0 z)) (mul_nonneg hCm hH2),
          ENNReal.ofReal_mul hCm]
        ring
    _ = ENNReal.ofReal Cm * (∫⁻ z, ENNReal.ofReal (J z) * ENNReal.ofReal (f t z)) +
          ENNReal.ofReal (Cm * H2) * (∫⁻ z, ENNReal.ofReal (f t z)) := by
        have m1 : Measurable fun z => ENNReal.ofReal (J z) * ENNReal.ofReal (f t z) :=
          hJm.ennreal_ofReal.mul hF
        have m2 : Measurable fun z => ENNReal.ofReal (f t z) := hF
        rw [lintegral_add_left (m1.const_mul _), lintegral_const_mul _ m1,
          lintegral_const_mul _ m2]
    _ ≤ ENNReal.ofReal Cm * ENNReal.ofReal (Cq * H2) + ENNReal.ofReal (Cm * H2) * 1 :=
        add_le_add (mul_le_mul' le_rfl hlp) (le_of_eq (by rw [hmass]))
    _ ≤ ENNReal.ofReal (Cm * (Cq * H2) + Cm * H2) := by
        have hq : 0 ≤ Cq * H2 := mul_nonneg hCq hH2
        rw [mul_one, ← ENNReal.ofReal_mul hCm,
          ← ENNReal.ofReal_add (mul_nonneg hCm hq) (mul_nonneg hCm hH2)]

/-- Final arithmetic of A1: `(N-1)^{-2} (N-2) ≤ 2/N` and collecting constants. -/
theorem a1_arith {N : ℕ} (hN : 2 ≤ N) {card : ℕ} (hcard : (card : ℝ) ≤ N - 2)
    {CL Cs Cm A₁ A₂ R1 Q1 H2 C₂ : ℝ} (hCL : 0 ≤ CL) (hCs : 0 ≤ Cs) (hCm : 0 ≤ Cm)
    (hA₁ : 0 ≤ A₁) (hA₂ : 0 ≤ A₂) (hR1 : 0 ≤ R1) (hQ1 : 0 ≤ Q1) (hH2 : 0 ≤ H2) (hC₂ : 0 ≤ C₂) :
    ((N : ℝ) - 1)⁻¹ ^ 2 * (2 * CL) * card *
        ((Cs * A₁ * (Cm * R1) + 2 * (Cs * A₂) * (Cm * Q1 * H2)) * (1 + C₂)) ≤
      4 * CL * Cs * (R1 + 2 * Q1) * (1 + C₂) * Cm * (A₁ + A₂ * H2) / N := by
  have hN1 : (1 : ℝ) ≤ (N : ℝ) - 1 := by
    have : (2 : ℝ) ≤ N := by exact_mod_cast hN
    linarith
  have hN0 : (0 : ℝ) < N := by linarith
  have hc0 : 0 < ((N : ℝ) - 1)⁻¹ := inv_pos.2 (by linarith)
  have hcard0 : (0 : ℝ) ≤ card := Nat.cast_nonneg _
  have key : ((N : ℝ) - 1)⁻¹ ^ 2 * card ≤ 2 / N := by
    rw [inv_pow, ← div_eq_inv_mul, div_le_div_iff₀ (by positivity) hN0]
    nlinarith
  set P := (Cs * A₁ * (Cm * R1) + 2 * (Cs * A₂) * (Cm * Q1 * H2)) * (1 + C₂) with hP
  have hP0 : 0 ≤ P := by positivity
  have hPle : P ≤ Cs * Cm * (R1 + 2 * Q1) * (A₁ + A₂ * H2) * (1 + C₂) := by
    rw [hP]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    nlinarith [mul_nonneg (mul_nonneg hCs hCm) (mul_nonneg hR1 (mul_nonneg hA₂ hH2)),
      mul_nonneg (mul_nonneg hCs hCm) (mul_nonneg hQ1 (mul_nonneg hA₁ hH2)),
      mul_nonneg (mul_nonneg hCs hCm) (mul_nonneg hQ1 hA₁)]
  calc ((N : ℝ) - 1)⁻¹ ^ 2 * (2 * CL) * card * P = (((N : ℝ) - 1)⁻¹ ^ 2 * card) * (2 * CL * P) := by
        ring
    _ ≤ 2 / N * (2 * CL * (Cs * Cm * (R1 + 2 * Q1) * (A₁ + A₂ * H2) * (1 + C₂))) :=
        mul_le_mul key (mul_le_mul_of_nonneg_left hPle (by positivity)) (by positivity)
          (by positivity)
    _ = 4 * CL * Cs * (R1 + 2 * Q1) * (1 + C₂) * Cm * (A₁ + A₂ * H2) / N := by
        field_simp; ring

/-- `ofReal (c Σ x) ≤ ofReal c · Σ ofReal y` for `0 ≤ x ≤ y` on `S`. -/
theorem ofReal_mul_sum_le {N : ℕ} (S : Finset (Fin N)) {c : ℝ} (hc : 0 ≤ c) {x y : Fin N → ℝ}
    (hx : ∀ k ∈ S, 0 ≤ x k) (hxy : ∀ k ∈ S, x k ≤ y k) :
    ENNReal.ofReal (c * ∑ k ∈ S, x k) ≤ ENNReal.ofReal c * ∑ k ∈ S, ENNReal.ofReal (y k) := by
  have hy : ∀ k ∈ S, 0 ≤ y k := fun k hk => (hx k hk).trans (hxy k hk)
  rw [ENNReal.ofReal_mul hc, ← ENNReal.ofReal_sum_of_nonneg hy]
  exact mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal (Finset.sum_le_sum hxy))

/-- Pointwise A1 domination off the diagonal (all positions distinct). -/
theorem a1_pointwise {N : ℕ} {i j : Fin N} (hij : i ≠ j) (S : Finset (Fin N))
    (hS : ∀ k ∈ S, k ≠ i ∧ k ≠ j) {K : Pos d → Pos d} {s CK : ℝ} (hKb : KernelBounds s CK K)
    (hs : 0 ≤ s) {α : ℝ} (hαs : 1 + s ≤ α) {Fv : Pos d → Pos d} {B : ℝ} (hB0 : 0 ≤ B)
    (hFb : ∀ x, ‖Fv x‖ ≤ B) {P : Phase d → Phase d → Pos d} {J : Phase d → Phase d → ℝ}
    {Cm H2 : ℝ} (hCm : 0 ≤ Cm) (hH2 : 0 ≤ H2) (hJ0 : ∀ a z, 0 ≤ J a z)
    (hD1 : ∀ a z : Phase d, ‖fderiv ℝ (fun v => P (a.1, v) z) a.2‖ ≤ Cm * J a z + Cm * H2)
    (hD2 : ∀ a z : Phase d, ‖fderiv ℝ (fun v => P a (z.1, v)) z.2‖ ≤ Cm * J a z)
    {c : ℝ} (hc : 0 ≤ c) (Z : Config d N) (hZ : ∀ a b : Fin N, a ≠ b → (Z a).1 ≠ (Z b).1) :
    ENNReal.ofReal (c * ∑ k ∈ S,
      (‖fderiv ℝ (fun v => P ((Z i).1, v) (Z k)) (Z i).2‖ *
          (‖K ((Z i).1 - (Z k).1) - Fv (Z i).1‖ + ‖K ((Z i).1 - (Z j).1) - Fv (Z i).1‖) +
        ‖fderiv ℝ (fun v => P (Z i) ((Z k).1, v)) (Z k).2‖ *
          (‖K ((Z k).1 - (Z i).1) - Fv (Z k).1‖ + ‖K ((Z k).1 - (Z j).1) - Fv (Z k).1‖))) ≤
      ENNReal.ofReal (c * (2 * (2 * max CK 0 + B))) * ∑ k ∈ S,
        ENNReal.ofReal (Cm * J (Z i) (Z k) + Cm * H2) *
          (ENNReal.ofReal (1 + ‖(Z i).1 - (Z k).1‖ ^ (-α)) +
            ENNReal.ofReal (1 + ‖(Z i).1 - (Z j).1‖ ^ (-α)) +
            ENNReal.ofReal (1 + ‖(Z k).1 - (Z j).1‖ ^ (-α))) := by
  set CL := 2 * max CK 0 + B with hCLdef
  have hCL : 0 ≤ CL := by positivity
  have hw : ∀ a b : Fin N, 0 ≤ 1 + ‖(Z a).1 - (Z b).1‖ ^ (-α) := fun a b => by positivity
  refine (ofReal_mul_sum_le S hc (y := fun k => 2 * CL * ((Cm * J (Z i) (Z k) + Cm * H2) *
      ((1 + ‖(Z i).1 - (Z k).1‖ ^ (-α)) + (1 + ‖(Z i).1 - (Z j).1‖ ^ (-α)) +
        (1 + ‖(Z k).1 - (Z j).1‖ ^ (-α))))) (fun k _ => by positivity) fun k hk => ?_).trans ?_
  · obtain ⟨hki, hkj⟩ := hS k hk
    have hL := fun (a b : Fin N) (hab : a ≠ b) =>
      Lt_norm_le hKb hs hαs (F := Fv (Z a).1) hB0 (hFb _) (hZ a b hab)
    have h3 := hL k i hki
    rw [norm_sub_rev (Z k).1 (Z i).1] at h3
    exact a1_term_le (hD1 (Z i) (Z k)) ((hD2 (Z i) (Z k)).trans (le_add_of_nonneg_right
      (mul_nonneg hCm hH2))) (norm_nonneg _) (norm_nonneg _) (hL i k (Ne.symm hki))
      (hL i j hij) h3 (hL k j hkj) (norm_nonneg _) (norm_nonneg _) (norm_nonneg _)
      (norm_nonneg _) (hw i j) (hw k j) hCL
  · apply le_of_eq
    rw [ENNReal.ofReal_mul hc, mul_assoc]
    congr 1
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hg : 0 ≤ Cm * J (Z i) (Z k) + Cm * H2 := add_nonneg (mul_nonneg hCm (hJ0 _ _))
      (mul_nonneg hCm hH2)
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul hg,
      ENNReal.ofReal_add (add_nonneg (hw i k) (hw i j)) (hw k j),
      ENNReal.ofReal_add (hw i k) (hw i j)]

/-- `#{k ≠ i, j} ≤ N - 2`. -/
theorem card_filter_ne_two {N : ℕ} (hN : 2 ≤ N) {i j : Fin N} (hij : i ≠ j) :
    ((Finset.univ.filter (fun k : Fin N => k ≠ i ∧ k ≠ j)).card : ℝ) ≤ N - 2 := by
  have h : (Finset.univ.filter (fun k : Fin N => k ≠ i ∧ k ≠ j)).card ≤ N - 2 := by
    calc (Finset.univ.filter (fun k : Fin N => k ≠ i ∧ k ≠ j)).card
        ≤ ((Finset.univ.erase i).erase j).card := Finset.card_le_card fun k hk => by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
          exact Finset.mem_erase.2 ⟨hk.2, Finset.mem_erase.2 ⟨hk.1, Finset.mem_univ _⟩⟩
      _ = N - 2 := by
          rw [Finset.card_erase_of_mem (Finset.mem_erase.2 ⟨Ne.symm hij, Finset.mem_univ _⟩),
            Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
          omega
  have h' := (Nat.cast_le (α := ℝ)).2 h
  rw [Nat.cast_sub hN] at h'
  simpa using h'

/-- ENNReal bookkeeping for the A1 bound. -/
theorem a1_ennreal_eq {c x1 r x2 q e : ℝ} (hc : 0 ≤ c) (hx1 : 0 ≤ x1) (hr : 0 ≤ r)
    (hx2 : 0 ≤ x2) (hq : 0 ≤ q) (card : ℕ) :
    ENNReal.ofReal c * (card : ℝ≥0∞) *
        ((ENNReal.ofReal x1 * ENNReal.ofReal r + 2 * ENNReal.ofReal x2 * ENNReal.ofReal q) *
          ENNReal.ofReal e) =
      ENNReal.ofReal (c * card * ((x1 * r + 2 * x2 * q) * e)) := by
  have hcard : (0 : ℝ) ≤ card := Nat.cast_nonneg _
  rw [ENNReal.ofReal_mul (mul_nonneg hc hcard), ENNReal.ofReal_mul hc, ENNReal.ofReal_natCast,
    ENNReal.ofReal_mul (show 0 ≤ x1 * r + 2 * x2 * q by positivity),
    ENNReal.ofReal_add (mul_nonneg hx1 hr) (by positivity), ENNReal.ofReal_mul hx1,
    ENNReal.ofReal_mul (show (0 : ℝ) ≤ 2 * x2 by positivity),
    ENNReal.ofReal_mul (show (0 : ℝ) ≤ 2 by norm_num), ENNReal.ofReal_ofNat]

section main

open KineticRiesz.Impl.LaneC.ShiftsAux

/-- **lem:fieldder step A1** (l.2253-2272). For the summands of `Σ_l (∂_{v_l} P_i) Δ_l` with source
`n ∈ {i, k, j}` (the four centered kernels `L_t(z_i,z_k)`, `L_t(z_i,z_j)`, `L_t(z_k,z_i)`,
`L_t(z_k,z_j)`), for any measurable hit factor `I` with the first-hit bound `A₁` and the eq:weighted
bound `A₂` in `z_j` (shear-weight form, as supplied by the hit lemmas), any score powers `l_i, l_j ≤ 2`,
and any `P` with the derivative majorant of `fieldder_majorant` (constant `C_m`):
`E[I S_i S_j (N-1)^{-2} Σ_k (...)] ≤ C C_m (A₁ + A₂ H²)/N`. The constant `C` does not depend on
`δ, N, H, M, t, b, i, j, I, P, C_m`. -/
theorem fieldder_A1 (hd35 : 3 ≤ d ∧ d ≤ 5) {K : Pos d → Pos d} (hK2 : ContDiffOn ℝ 2 K {0}ᶜ)
    {s CK : ℝ} (hs : 0 ≤ s) (hKb : KernelBounds s CK K) (hr : EqRange d s)
    {w f₀ : Phase d → ℝ} (hw : IsAdmissibleWeight w) (hf₀ : IsLengthAdmissible w f₀)
    {a₀ : Phase d → ℝ} {Ca : ℝ} (ha₀ : KineticRiesz.Impl.LaneB.Vacuum.IsLengthWitness w f₀ a₀ Ca)
    {T : ℝ≥0} (hT : ENNReal.ofReal T < vlasovTStar K w f₀)
    {f : ℝ → Phase d → ℝ} {Φ : ℝ → Phase d → Phase d} (hsol : IsWeightedCharSol K w f₀ T f Φ)
    {Zf : Icc (0 : ℝ) T → Icc (0 : ℝ) T → Phase d → Phase d}
    (hZ : IsVlasovTwoTimeFlowOn K T (fun t : Icc (0 : ℝ) T => f t) Zf) {e κ K₀ r₀ : ℝ}
    (he : e < 1 / 2) (hα1 : 1 < alpha d e) (hκ : 0 < κ) (hr₀2 : r₀ ≤ 1 / 2)
    (hαs : 1 + s ≤ alpha d e) (hαd : alpha d e + 1 < d) :
    ∃ τ₀ : ℝ, 0 < τ₀ ∧ ∃ C : ℝ, 0 ≤ C ∧ ∀ (δ H M : ℝ) (N : ℕ),
      ShiftRegime d e κ K₀ r₀ δ N H M → H ≤ τ₀ → (N : ℝ) ^ (-1 + δ) * H ^ (-alpha d e) ≤ 1 →
      ∀ t ∈ Icc (0 : ℝ) T, ∀ b ∈ Ioc (0 : ℝ) 1, ∀ i j : Fin N, i ≠ j →
      ∀ li lj : ℕ, li ≤ 2 → lj ≤ 2 →
      ∀ I : Config d N → ℝ≥0∞, Measurable I → ∀ A₁ A₂ : ℝ, 0 ≤ A₁ → 0 ≤ A₂ →
      (∀ Z : Config d N, ∫⁻ x, I (Function.update Z j x) * ENNReal.ofReal (shearWeight w t x) ≤
        ENNReal.ofReal A₁) →
      (∀ (Z : Config d N) (y : Pos d), ∫⁻ x, I (Function.update Z j x) *
        ENNReal.ofReal (1 + ‖x.1 - y‖ ^ (-alpha d e)) * ENNReal.ofReal (shearWeight w t x) ≤
        ENNReal.ofReal A₂) →
      ∀ (P : Phase d → Phase d → Pos d) (Cm : ℝ), 0 ≤ Cm →
      (∀ a z : Phase d, ‖fderiv ℝ (fun v => P (a.1, v) z) a.2‖ ≤
        Cm * Jprime N δ H (alpha d e) M r₀ Zf t a z + Cm * H ^ 2) →
      (∀ a z : Phase d, ‖fderiv ℝ (fun v => P a (z.1, v)) z.2‖ ≤
        Cm * Jprime N δ H (alpha d e) M r₀ Zf t a z) →
      ∫⁻ Z, I Z * ENNReal.ofReal ((aAt a₀ Zf t (Z i) + b)⁻¹ ^ li) *
          ENNReal.ofReal ((aAt a₀ Zf t (Z j) + b)⁻¹ ^ lj) *
          ENNReal.ofReal ((((N : ℝ) - 1)⁻¹) ^ 2 *
            ∑ k ∈ Finset.univ.filter (fun k => k ≠ i ∧ k ≠ j),
              (‖fderiv ℝ (fun v => P ((Z i).1, v) (Z k)) (Z i).2‖ *
                  (‖K ((Z i).1 - (Z k).1) - vlasovForce K (f t) (Z i).1‖ +
                    ‖K ((Z i).1 - (Z j).1) - vlasovForce K (f t) (Z i).1‖) +
                ‖fderiv ℝ (fun v => P (Z i) ((Z k).1, v)) (Z k).2‖ *
                  (‖K ((Z k).1 - (Z i).1) - vlasovForce K (f t) (Z k).1‖ +
                    ‖K ((Z k).1 - (Z j).1) - vlasovForce K (f t) (Z k).1‖)))
          ∂(densAtN f t N) ≤
        ENNReal.ofReal (C * Cm * (A₁ + A₂ * H ^ 2) / N) := by
  classical
  have hd : 2 ≤ d := by omega
  obtain ⟨τ₀, hτ₀, Crep, hCrep0, hrep⟩ :=
    fieldder_repeat hd35 hK2 hs hKb hr hw hsol hZ he hα1 hκ hr₀2 (K₀ := K₀)
  obtain ⟨Clp, hClp0, hlp⟩ := fieldlp_Jprime hd35 hK2 hs hKb hr hw hsol hZ (e := e) (K₀ := K₀)
    (r₀ := r₀) (p := 1) hκ (by linarith) le_rfl (by rw [mul_one]; exact hαd)
  obtain ⟨Ctot, hCtot0, htot⟩ := repeat_weight_total hd hK2 hs hKb hr hw hsol hZ
    (α := alpha d e) (by linarith) (by linarith)
  obtain ⟨B, hB0, hB⟩ := enorm_force_le hd hK2 hs hKb hr hw hsol hZ
  obtain ⟨Cf, hCf0, hCf⟩ := lintegral_f_le_of_shear hw hsol
  obtain ⟨Cw, hCw⟩ := hsol.weighted
  obtain ⟨Cg, Lg, hG⟩ := KineticRiesz.Impl.LaneB.Vacuum.glaeser hd hK2 hs hKb hr hw hf₀ ha₀ hT hsol hZ
  obtain ⟨C₂, hC₂⟩ := KineticRiesz.Impl.LaneB.Vacuum.scorebounds_moment hd hK2 hs hKb hr hw hf₀
    ha₀ hT hsol hZ 2 (by norm_num)
  obtain ⟨-, hfc, -, -⟩ := flowAt_regular hd hK2 hs hKb hr hw hsol hZ
  set CL := 2 * max CK 0 + B with hCLdef
  set Cs := max Cw 0 + max Cg 0 with hCsdef
  set C₂' := max C₂ 0 with hC₂'def
  set R1 := Crep + Ctot with hR1def
  set Q1 := Cf * Clp + 1 with hQ1def
  have hCL : 0 ≤ CL := by positivity
  have hCs : 0 ≤ Cs := by positivity
  have hC₂' : 0 ≤ C₂' := le_max_right _ _
  have hR1 : 0 ≤ R1 := by positivity
  have hQ1 : 0 ≤ Q1 := by positivity
  refine ⟨τ₀, hτ₀, 4 * CL * Cs * (R1 + 2 * Q1) * (1 + C₂'), by positivity, ?_⟩
  intro δ H M N hR hHτ hNH t ht b hb i j hij li lj hli hlj I hI A₁ A₂ hA₁ hA₂ h1 h2 P Cm hCm
    hD1 hD2
  -- regime facts
  have hNr : (2 : ℝ) ≤ N := hR.1
  have hN2 : 2 ≤ N := by exact_mod_cast hNr
  have hN0 : (0 : ℝ) < N := by linarith
  have hM : 0 < M := lt_of_lt_of_le (Real.rpow_pos_of_pos hN0 _) hR.2.2.2.2.2.1
  have hH : 0 < H := hM.trans_le hR.2.2.2.2.2.2.1
  have hH1 : H ≤ 1 := hR.2.2.2.2.2.2.2.1.trans
    (Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by linarith))
  have hH2 : 0 ≤ H ^ 2 := sq_nonneg H
  have hH21 : H ^ 2 ≤ 1 := by nlinarith
  -- the law of one label
  haveI := isProbabilityMeasure_densAt hf₀ hsol ht
  have hfm : Measurable (f t) := (hsol.regular t ht).1.continuous.measurable
  set a := aAt a₀ Zf t with hadef
  have ha0 : ∀ z, 0 ≤ a z := fun z => by rw [hadef]; unfold aAt; exact (ha₀.2.1 _).1
  have hac : Continuous a := (hG t ht).1.continuous
  have hsw0 : ∀ z, 0 ≤ shearWeight w t z := fun z => (hw.1 _).le
  -- score factors against the density
  have hSc : ∀ l : ℕ, l ≤ 2 → ∀ x, ENNReal.ofReal ((a x + b)⁻¹ ^ l) * ENNReal.ofReal (f t x) ≤
      ENNReal.ofReal Cs * ENNReal.ofReal (shearWeight w t x) := by
    intro l hl x
    have hx0 : 0 ≤ (a x + b)⁻¹ ^ l := pow_nonneg (inv_nonneg.2 (by linarith [ha0 x, hb.1])) _
    rw [← ENNReal.ofReal_mul hx0, ← ENNReal.ofReal_mul hCs]
    refine ENNReal.ofReal_le_ofReal ?_
    refine score_weight_le hb.1 ha0 (hG t ht).2.1.2.2.1 (hsol.nonneg t ht)
      (fun z => ((hG t ht).2.2.2.2.1 z).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (hsw0 z)))
      (fun z => ((hCw t ht).1 z).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (hsw0 z)))
      hl x
  -- fiber bounds in `z_j`
  have h1' : ∀ Z : Config d N, ∫⁻ x, I (Function.update Z j x) *
      ENNReal.ofReal ((a x + b)⁻¹ ^ lj) ∂(densAt f t) ≤ ENNReal.ofReal (Cs * A₁) := fun Z => by
    rw [ENNReal.ofReal_mul hCs]
    exact (lintegral_densAt_le hfm (g := fun x => I (Function.update Z j x))
      (sw := fun x => ENNReal.ofReal (shearWeight w t x)) (hSc lj hlj)).trans
      (mul_le_mul' le_rfl (h1 Z))
  have h2' : ∀ (Z : Config d N) (y : Phase d), ∫⁻ x, I (Function.update Z j x) *
      ENNReal.ofReal ((a x + b)⁻¹ ^ lj) *
      ENNReal.ofReal (1 + ‖y.1 - x.1‖ ^ (-alpha d e)) ∂(densAt f t) ≤
      ENNReal.ofReal (Cs * A₂) := fun Z y => by
    rw [ENNReal.ofReal_mul hCs]
    have e1 : ∀ x : Phase d, I (Function.update Z j x) * ENNReal.ofReal ((a x + b)⁻¹ ^ lj) *
        ENNReal.ofReal (1 + ‖y.1 - x.1‖ ^ (-alpha d e)) =
        (I (Function.update Z j x) * ENNReal.ofReal (1 + ‖x.1 - y.1‖ ^ (-alpha d e))) *
          ENNReal.ofReal ((a x + b)⁻¹ ^ lj) := fun x => by
      rw [norm_sub_rev y.1 x.1]; ring
    simp_rw [e1]
    exact (lintegral_densAt_le hfm (g := fun x => I (Function.update Z j x) *
      ENNReal.ofReal (1 + ‖x.1 - y.1‖ ^ (-alpha d e)))
      (sw := fun x => ENNReal.ofReal (shearWeight w t x)) (hSc lj hlj)).trans
      (mul_le_mul' le_rfl (h2 Z y.1))
  -- `J'` facts
  have hJc := Jprime_continuous (N := (N : ℝ)) (δ := δ) (H := H) (α := alpha d e) (r₀ := r₀) hM hfc t
  have hJm : ∀ a' : Phase d, Measurable fun z => Jprime N δ H (alpha d e) M r₀ Zf t a' z :=
    fun a' => (hJc.comp (continuous_const.prodMk continuous_id)).measurable
  have hJ0 : ∀ a' z, 0 ≤ Jprime N δ H (alpha d e) M r₀ Zf t a' z := fun a' z =>
    Jprime_nonneg hN0 hH hM ht.1 a' z
  -- eq:repeat and `E_k G`
  have hR' : ∀ a' : Phase d, ∫⁻ z, ENNReal.ofReal (Cm * Jprime N δ H (alpha d e) M r₀ Zf t a' z +
      Cm * H ^ 2) * ENNReal.ofReal (1 + ‖a'.1 - z.1‖ ^ (-alpha d e)) ∂(densAt f t) ≤
      ENNReal.ofReal (Cm * R1) := fun a' =>
    a1_R hfm (hJm a') (hJ0 a') hCm hH2 hH21 hCrep0 hCtot0 a'
      (hrep δ N H M hR hHτ t ht a') (htot t ht a'.1)
  have hQ' : ∀ a' : Phase d, ∫⁻ z, ENNReal.ofReal (Cm * Jprime N δ H (alpha d e) M r₀ Zf t a' z +
      Cm * H ^ 2) ∂(densAt f t) ≤ ENNReal.ofReal (Cm * Q1 * H ^ 2) := fun a' => by
    have hl := hlp δ N H M hR hNH t ht a'
    simp only [ENNReal.rpow_one] at hl
    have hl2 := hCf t ht (fun z => ENNReal.ofReal (Jprime N δ H (alpha d e) M r₀ Zf t a' z))
      (Clp * H ^ 2) 1 (by positivity) one_pos (by simpa only [ENNReal.rpow_one] using hl)
    simp only [ENNReal.rpow_one, div_one, Real.rpow_one] at hl2
    have := a1_Q hfm (hJm a') (hJ0 a') hCm hH2 (Cq := Cf * Clp) (mul_nonneg hCf0 hClp0)
      (by rw [mul_assoc]; exact hl2)
      (KineticRiesz.Impl.LaneB.Vacuum.ScoreBounds.lintegral_mass hf₀ hsol ht)
    refine this.trans (ENNReal.ofReal_le_ofReal (le_of_eq ?_))
    rw [hQ1def]; ring
  -- `E S_i`
  have hSi : ∫⁻ z, ENNReal.ofReal ((a z + b)⁻¹ ^ li) ∂(densAt f t) ≤ ENNReal.ofReal (1 + C₂') := by
    refine score_moment_le hb.1 ha0 hC₂' ?_ hli
    have h := hC₂ b hb t ht
    have hmx : max ((2 : ℝ) - 5 / 2) 0 = 0 := by norm_num
    rw [hmx, neg_zero, Real.rpow_zero, mul_one] at h
    refine le_trans (le_of_eq ?_) (h.trans (ENNReal.ofReal_le_ofReal (le_max_left _ _)))
    refine lintegral_congr fun z => ?_
    simp only [KineticRiesz.Impl.LaneB.Vacuum.regSigma, Real.rpow_two, hadef]
  -- a.e. distinct positions
  have hμv : densAt f t ≪ volume := withDensity_absolutelyContinuous _ _
  have hae : ∀ᵐ Z ∂(Measure.pi fun _ : Fin N => densAt f t),
      ∀ a b : Fin N, a ≠ b → (Z a).1 ≠ (Z b).1 := by
    refine ae_all_iff.2 fun a' => ae_all_iff.2 fun b' => ?_
    by_cases hab : a' = b'
    · exact Eventually.of_forall fun _ h => absurd hab h
    · exact (ae_fst_ne_pi (by omega) hμv hab).mono fun Z hZ _ => hZ
  have hFb : ∀ x, ‖vlasovForce K (f t) x‖ ≤ B := fun x =>
    (ENNReal.ofReal_le_ofReal_iff hB0).1 (by rw [ofReal_norm]; exact hB t ht x)
  have hc0 : 0 ≤ (((N : ℝ) - 1)⁻¹) ^ 2 := sq_nonneg _
  set S := Finset.univ.filter (fun k : Fin N => k ≠ i ∧ k ≠ j) with hSdef
  have hS : ∀ k ∈ S, k ≠ i ∧ k ≠ j := fun k hk => by
    simpa only [hSdef, Finset.mem_filter, Finset.mem_univ, true_and] using hk
  have key := a1_sum (densAt f t) hij S (fun k hk => ⟨Ne.symm (hS k hk).1, Ne.symm (hS k hk).2⟩)
    (I := I) (Si := fun x => ENNReal.ofReal ((a x + b)⁻¹ ^ li))
    (Sj := fun x => ENNReal.ofReal ((a x + b)⁻¹ ^ lj))
    (G := fun a' z => ENNReal.ofReal (Cm * Jprime N δ H (alpha d e) M r₀ Zf t a' z + Cm * H ^ 2))
    (W := fun a' z => ENNReal.ofReal (1 + ‖a'.1 - z.1‖ ^ (-alpha d e))) hI
    ((((hac.measurable.add_const b).inv).pow_const li).ennreal_ofReal)
    ((((hac.measurable.add_const b).inv).pow_const lj).ennreal_ofReal)
    (show Measurable (Function.uncurry fun a' z => ENNReal.ofReal
      (Cm * Jprime N δ H (alpha d e) M r₀ Zf t a' z + Cm * H ^ 2)) from
      ((hJc.measurable.const_mul Cm).add_const (Cm * H ^ 2)).ennreal_ofReal)
    (measurable_W1 (alpha d e)) h1' h2' hR' hQ'
    (ENNReal.ofReal ((((N : ℝ) - 1)⁻¹) ^ 2 * (2 * CL)))
    (hae.mono fun Z hZ => a1_pointwise hij S hS hKb hs hαs hB0 hFb hCm hH2 hJ0 hD1 hD2 hc0 Z hZ)
  refine (show _ ≤ _ from key).trans ?_
  refine (mul_le_mul' le_rfl (mul_le_mul' le_rfl hSi)).trans ?_
  rw [a1_ennreal_eq (by positivity) (mul_nonneg hCs hA₁) (mul_nonneg hCm hR1)
    (mul_nonneg hCs hA₂) (by positivity) S.card]
  exact ENNReal.ofReal_le_ofReal (a1_arith hN2 (card_filter_ne_two hN2 hij) hCL hCs hCm hA₁ hA₂
    hR1 hQ1 hH2 hC₂')

end main

end KineticRiesz.Impl.LaneC.LemFieldderAux
