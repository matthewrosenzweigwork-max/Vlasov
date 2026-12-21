module

public import KineticRiesz.Impl.LaneC.LemFieldderA2T1
public import KineticRiesz.Impl.LaneC.LemFieldderA1Int

/-!
# lem:fieldder node 13 (A2), piece (e): term 2 of the coloured sum (l.2317-2342, mean l.2357-2375)

For disjoint colours `I₁, J = I₂` put `D = ∂_{v_k}P_{i·}` (at the fixed `z_i`),
`Y_k = D(z_k) Σ_{n∈J} L(z_k, z_n)` and `m = Σ_{n∈J} g(z_n)` with `g(y) = ∫ D(x) L(x,y) dμ(x)`,
so that `m = E_k[Y_k | z_J]`. Then (everywhere) `Σ_{k∈I₁} Y_k = Σ_{k∈I₁}(Y_k − m) + |I₁| m`.
- Fluctuation (l.2317-2342): eq:singlemoment conditionally on `z_J` at `p₀` (`vec_singlemoment`),
  `E|Y_k − m|^{p₀} ≤ 2^{p₀} E|Y_k|^{p₀}` (Jensen for `m`), and `E|Y_k|^{p₀} ≤ β λ^{p₀/p}` by
  integrating `z_k` last and eq:singlemoment at `p` for `Σ_J L(x, z_n)` (input `λ`).
- Mean (l.2370-2375): `g` is centred (`E_n L(x, z_n) = 0`), so eq:singlemoment at `p₂` gives
  `E|m| ≤ (cVec·|J|·γ)^{1/p₂}`, where `γ ≥ ∫ |g|^{p₂}` is the Young bound of node A3 (input).
Consumer: the A2 assembly.
-/

set_option autoImplicit false

public section
noncomputable section

namespace KineticRiesz.Impl.LaneC.LemFieldderAux

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal

variable {d : ℕ}

theorem measurable_clm_apply {α : Type*} [MeasurableSpace α] {A : α → (Pos d →L[ℝ] Pos d)}
    {v : α → Pos d} (hA : Measurable A) (hv : Measurable v) : Measurable fun a => A a (v a) :=
  (continuous_fst.clm_apply continuous_snd).measurable.comp (hA.prodMk hv)

section measL

variable {E : Type*} [MeasurableSpace E] {N : ℕ}

theorem measurable_L2 {α : Type*} [MeasurableSpace α] {L : E → E → Pos d}
    (hLm : Measurable (Function.uncurry L)) {a b : α → E} (ha : Measurable a)
    (hb : Measurable b) : Measurable fun q => L (a q) (b q) := by
  have h := hLm.comp (ha.prodMk hb)
  exact h

theorem measurable_sumL {α : Type*} [MeasurableSpace α] {L : E → E → Pos d}
    (hLm : Measurable (Function.uncurry L)) (J : Finset (Fin N)) {a : α → E}
    {b : Fin N → α → E} (ha : Measurable a) (hb : ∀ n, Measurable (b n)) :
    Measurable fun q => ‖∑ n ∈ J, L (a q) (b n q)‖ₑ := by
  have h : ∀ n ∈ J, Measurable fun q => L (a q) (b n q) := fun n _ => measurable_L2 hLm ha (hb n)
  exact (Finset.measurable_sum J h).enorm

end measL

section t2

variable {E : Type*} [MeasurableSpace E] (μ : Measure E) [IsProbabilityMeasure μ] {N : ℕ}

/-- Joint integrability of `D(x) L(x,y)` under `μ ⊗ μ`. -/
theorem integrable_DL {p₀ : ℝ} (hp01 : 1 ≤ p₀) {D : E → (Pos d →L[ℝ] Pos d)}
    (hDm : Measurable D) {β : ℝ≥0∞} (hβ : β ≠ ⊤) (hDp : ∫⁻ x, ‖D x‖ₑ ^ p₀ ∂μ ≤ β)
    {L : E → E → Pos d} (hLm : Measurable (Function.uncurry L)) {ℓ₁ : ℝ≥0∞} (hℓ₁ : ℓ₁ ≠ ⊤)
    (hL1 : ∀ x, ∫⁻ y, ‖L x y‖ₑ ∂μ ≤ ℓ₁) :
    Integrable (fun q : E × E => D q.1 (L q.1 q.2)) (μ.prod μ) := by
  have hm : Measurable fun q : E × E => D q.1 (L q.1 q.2) :=
    measurable_clm_apply (hDm.comp measurable_fst) hLm
  refine ⟨hm.aestronglyMeasurable, ?_⟩
  have hD1 : ∫⁻ x, ‖D x‖ₑ ∂μ ≤ β ^ (1 / p₀) :=
    (lintegral_le_rpow_of_moment hDm.enorm.aemeasurable hp01).trans
      (ENNReal.rpow_le_rpow hDp (by have : 0 < p₀ := by linarith
                                    positivity))
  show ∫⁻ q, ‖D q.1 (L q.1 q.2)‖ₑ ∂(μ.prod μ) < ⊤
  calc ∫⁻ q, ‖D q.1 (L q.1 q.2)‖ₑ ∂(μ.prod μ)
      ≤ ∫⁻ q, ‖D q.1‖ₑ * ‖L q.1 q.2‖ₑ ∂(μ.prod μ) :=
        lintegral_mono fun q => ContinuousLinearMap.le_opENorm _ _
    _ = ∫⁻ x, ∫⁻ y, ‖D x‖ₑ * ‖L x y‖ₑ ∂μ ∂μ :=
        lintegral_prod _ ((hDm.comp measurable_fst).enorm.mul hLm.enorm).aemeasurable
    _ = ∫⁻ x, ‖D x‖ₑ * ∫⁻ y, ‖L x y‖ₑ ∂μ ∂μ := by
        refine lintegral_congr fun x => ?_
        exact lintegral_const_mul _ (measurable_L2 hLm measurable_const measurable_id).enorm
    _ ≤ ∫⁻ x, ‖D x‖ₑ * ℓ₁ ∂μ := lintegral_mono fun x => mul_le_mul' le_rfl (hL1 x)
    _ = (∫⁻ x, ‖D x‖ₑ ∂μ) * ℓ₁ := lintegral_mul_const _ hDm.enorm
    _ ≤ β ^ (1 / p₀) * ℓ₁ := mul_le_mul' hD1 le_rfl
    _ < ⊤ := ENNReal.mul_lt_top
        (ENNReal.rpow_lt_top_of_nonneg (by positivity) hβ) hℓ₁.lt_top

/-- The mean kernel `g(y) = ∫ D(x) L(x,y) dμ(x)` is integrable and centred. -/
theorem meanKernel_centered {D : E → (Pos d →L[ℝ] Pos d)} {L : E → E → Pos d}
    (hint : Integrable (fun q : E × E => D q.1 (L q.1 q.2)) (μ.prod μ))
    (hLc : ∀ x, Integrable (L x) μ ∧ ∫ y, L x y ∂μ = 0) :
    Integrable (fun y => ∫ x, D x (L x y) ∂μ) μ ∧ ∫ y, (∫ x, D x (L x y) ∂μ) ∂μ = 0 := by
  refine ⟨hint.integral_prod_right, ?_⟩
  have hs := integral_integral_swap (f := fun x y => D x (L x y)) hint
  rw [← hs]
  have h0 : ∀ x, ∫ y, D x (L x y) ∂μ = 0 := fun x => by
    rw [(D x).integral_comp_comm (hLc x).1, (hLc x).2, map_zero]
  simp only [h0, integral_zero]

/-- Mean part: `E‖Σ_{n∈J} g(z_n)‖ ≤ (cVec·|J|·γ)^{1/p₂}`. -/
theorem a2_mean {p₂ : ℝ} (hp21 : 1 ≤ p₂) (hp22 : p₂ ≤ 2) (J : Finset (Fin N)) {g : E → Pos d}
    (hgc : Integrable g μ ∧ ∫ y, g y ∂μ = 0) {γ : ℝ≥0∞}
    (hgp : ∫⁻ y, ‖g y‖ₑ ^ p₂ ∂μ ≤ γ) :
    ∫⁻ z, ‖∑ n ∈ J, g (z n)‖ₑ ∂(Measure.pi fun _ : Fin N => μ) ≤
      (cVec d p₂ * J.card * γ) ^ (1 / p₂) := by
  set P := Measure.pi fun _ : Fin N => μ
  have hgn : ∀ n, AEStronglyMeasurable (fun z : Fin N → E => g (z n)) P := fun n =>
    hgc.1.aestronglyMeasurable.comp_measurePreserving (measurePreserving_eval _ n)
  have hsm : AEStronglyMeasurable (fun z : Fin N → E => ∑ n ∈ J, g (z n)) P :=
    Finset.aestronglyMeasurable_fun_sum J fun n _ => hgn n
  refine (lintegral_le_rpow_of_moment hsm.enorm hp21).trans
    (ENNReal.rpow_le_rpow ?_ (by have : 0 < p₂ := by linarith
                                 positivity))
  refine (vec_singlemoment (fun _ : Fin N => μ) J (fun n z => g (z n)) hp21 hp22
    (fun n _ => hgn n) (fun n _ z z' h1 _ => by simp only [h1])
    (fun n _ => ae_of_all _ fun z => by simp only [Function.update_self]; exact hgc)).trans ?_
  rw [show cVec d p₂ * J.card * γ = cVec d p₂ * ∑ _n ∈ J, γ by
    rw [Finset.sum_const, nsmul_eq_mul]; ring]
  refine mul_le_mul' le_rfl (Finset.sum_le_sum fun n _ => ?_)
  have hmp := measurePreserving_eval (fun _ : Fin N => μ) n
  have hG : AEMeasurable (fun y => ‖g y‖ₑ ^ p₂) (Measure.map (fun z : Fin N → E => z n) P) := by
    rw [hmp.map_eq]; exact hgc.1.aestronglyMeasurable.enorm.pow_const p₂
  rw [← lintegral_map' hG hmp.measurable.aemeasurable, hmp.map_eq]
  exact hgp

/-- Jensen: `E X^{p₀} ≤ (E X^p)^{p₀/p}` on a probability space, `1 ≤ p₀ ≤ p`. -/
theorem lintegral_rpow_le_of_moment {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → ℝ≥0∞} (hX : AEMeasurable X P) {p₀ p : ℝ} (hp01 : 1 ≤ p₀)
    (hp0p : p₀ ≤ p) {lam : ℝ≥0∞} (h : ∫⁻ z, X z ^ p ∂P ≤ lam) :
    ∫⁻ z, X z ^ p₀ ∂P ≤ lam ^ (p₀ / p) := by
  have hp00 : 0 < p₀ := by linarith
  have hq : 1 ≤ p / p₀ := by rw [le_div_iff₀ hp00]; linarith
  refine (lintegral_le_rpow_of_moment (hX.pow_const p₀) hq).trans ?_
  have e : (fun z => (X z ^ p₀) ^ (p / p₀)) = fun z => X z ^ p := by
    funext z; rw [← ENNReal.rpow_mul, mul_div_cancel₀ _ hp00.ne']
  rw [e, one_div_div]
  exact ENNReal.rpow_le_rpow h (div_nonneg (by linarith) (by linarith))

/-- The fiber of `‖Y_k‖^{p₀}` in `z_k`. -/
theorem a2_Y_fiber {p₀ : ℝ} (hp00 : 0 ≤ p₀) {J : Finset (Fin N)} {k : Fin N} (hk : k ∉ J)
    (D : E → (Pos d →L[ℝ] Pos d)) (L : E → E → Pos d) (z : Fin N → E) (x : E) :
    ‖D (Function.update z k x k) (∑ n ∈ J, L (Function.update z k x k)
      (Function.update z k x n))‖ₑ ^ p₀ ≤ ‖D x‖ₑ ^ p₀ * ‖∑ n ∈ J, L x (z n)‖ₑ ^ p₀ := by
  have e : ∑ n ∈ J, L (Function.update z k x k) (Function.update z k x n) =
      ∑ n ∈ J, L x (z n) := Finset.sum_congr rfl fun n hn => by
    rw [Function.update_self, Function.update_of_ne (ne_of_mem_of_not_mem hn hk)]
  rw [e, Function.update_self, ← ENNReal.mul_rpow_of_nonneg _ _ hp00]
  exact ENNReal.rpow_le_rpow (ContinuousLinearMap.le_opENorm _ _) hp00

/-- `∫_x ∫_z ‖D x‖^{p₀} ‖Σ_J L(x, z_n)‖^{p₀} ≤ β λ^{p₀/p}`. -/
theorem a2_Y_swap {p₀ p : ℝ} (hp01 : 1 ≤ p₀) (hp0p : p₀ ≤ p) {J : Finset (Fin N)}
    {D : E → (Pos d →L[ℝ] Pos d)} (hDm : Measurable D) {β : ℝ≥0∞}
    (hDp : ∫⁻ x, ‖D x‖ₑ ^ p₀ ∂μ ≤ β) {L : E → E → Pos d} (hLm : Measurable (Function.uncurry L))
    {lam : ℝ≥0∞}
    (hLp : ∀ x, ∫⁻ z, ‖∑ n ∈ J, L x (z n)‖ₑ ^ p ∂(Measure.pi fun _ : Fin N => μ) ≤ lam) :
    ∫⁻ z, ∫⁻ x, ‖D x‖ₑ ^ p₀ * ‖∑ n ∈ J, L x (z n)‖ₑ ^ p₀ ∂μ
      ∂(Measure.pi fun _ : Fin N => μ) ≤ β * lam ^ (p₀ / p) := by
  set P := Measure.pi fun _ : Fin N => μ
  have hWx : ∀ x, Measurable fun z : Fin N → E => ‖∑ n ∈ J, L x (z n)‖ₑ := fun x =>
    measurable_sumL hLm J (b := fun n (z : Fin N → E) => z n) measurable_const
      fun n => measurable_pi_apply n
  have hjen : ∀ x, ∫⁻ z, ‖∑ n ∈ J, L x (z n)‖ₑ ^ p₀ ∂P ≤ lam ^ (p₀ / p) := fun x =>
    lintegral_rpow_le_of_moment (hWx x).aemeasurable hp01 hp0p (hLp x)
  have hmeas : AEMeasurable (Function.uncurry fun (z : Fin N → E) (x : E) =>
      ‖D x‖ₑ ^ p₀ * ‖∑ n ∈ J, L x (z n)‖ₑ ^ p₀) (P.prod μ) := by
    have h1 : Measurable fun q : (Fin N → E) × E => ‖D q.2‖ₑ ^ p₀ :=
      (hDm.comp measurable_snd).enorm.pow_const p₀
    have h2 : Measurable fun q : (Fin N → E) × E => ‖∑ n ∈ J, L q.2 (q.1 n)‖ₑ ^ p₀ :=
      (measurable_sumL hLm J (a := fun q : (Fin N → E) × E => q.2)
        (b := fun n (q : (Fin N → E) × E) => q.1 n) measurable_snd
        fun n => (measurable_pi_apply n).comp measurable_fst).pow_const p₀
    exact (h1.mul h2).aemeasurable
  rw [lintegral_lintegral_swap hmeas]
  calc ∫⁻ x, ∫⁻ z, ‖D x‖ₑ ^ p₀ * ‖∑ n ∈ J, L x (z n)‖ₑ ^ p₀ ∂P ∂μ
      = ∫⁻ x, ‖D x‖ₑ ^ p₀ * ∫⁻ z, ‖∑ n ∈ J, L x (z n)‖ₑ ^ p₀ ∂P ∂μ :=
        lintegral_congr fun x =>
          lintegral_const_mul _ ((hWx x).pow_const p₀)
    _ ≤ ∫⁻ x, ‖D x‖ₑ ^ p₀ * lam ^ (p₀ / p) ∂μ :=
        lintegral_mono fun x => mul_le_mul' le_rfl (hjen x)
    _ = (∫⁻ x, ‖D x‖ₑ ^ p₀ ∂μ) * lam ^ (p₀ / p) :=
        lintegral_mul_const _ (hDm.enorm.pow_const p₀)
    _ ≤ β * lam ^ (p₀ / p) := mul_le_mul' hDp le_rfl

/-- `E‖Y_k‖^{p₀} ≤ β λ^{p₀/p}` with `Y_k = D(z_k) Σ_{n∈J} L(z_k, z_n)`, `k ∉ J`. -/
theorem a2_Y_moment {p₀ p : ℝ} (hp01 : 1 ≤ p₀) (hp0p : p₀ ≤ p) {J : Finset (Fin N)} {k : Fin N}
    (hk : k ∉ J) {D : E → (Pos d →L[ℝ] Pos d)} (hDm : Measurable D) {β : ℝ≥0∞}
    (hDp : ∫⁻ x, ‖D x‖ₑ ^ p₀ ∂μ ≤ β) {L : E → E → Pos d} (hLm : Measurable (Function.uncurry L))
    {lam : ℝ≥0∞}
    (hLp : ∀ x, ∫⁻ z, ‖∑ n ∈ J, L x (z n)‖ₑ ^ p ∂(Measure.pi fun _ : Fin N => μ) ≤ lam) :
    ∫⁻ z, ‖D (z k) (∑ n ∈ J, L (z k) (z n))‖ₑ ^ p₀ ∂(Measure.pi fun _ : Fin N => μ) ≤
      β * lam ^ (p₀ / p) := by
  have hYm : Measurable fun z : Fin N → E => ‖D (z k) (∑ n ∈ J, L (z k) (z n))‖ₑ ^ p₀ := by
    have hv : Measurable fun z : Fin N → E => ∑ n ∈ J, L (z k) (z n) :=
      Finset.measurable_sum J fun n _ =>
        measurable_L2 hLm (measurable_pi_apply k) (measurable_pi_apply n)
    have hA : Measurable fun z : Fin N → E => D (z k) := hDm.comp (measurable_pi_apply k)
    exact (measurable_clm_apply hA hv).enorm.pow_const p₀
  have hfib : ∀ z : Fin N → E, ∫⁻ x, ‖D (Function.update z k x k) (∑ n ∈ J,
      L (Function.update z k x k) (Function.update z k x n))‖ₑ ^ p₀ ∂μ ≤
      ∫⁻ x, ‖D x‖ₑ ^ p₀ * ‖∑ n ∈ J, L x (z n)‖ₑ ^ p₀ ∂μ := fun z =>
    lintegral_mono fun x => a2_Y_fiber (by linarith) hk D L z x
  exact (lintegral_pi_le_of_update (fun _ : Fin N => μ) k hYm hfib).trans
    (a2_Y_swap μ hp01 hp0p hDm hDp hLm hLp)

end t2

end KineticRiesz.Impl.LaneC.LemFieldderAux
