module

public import KineticRiesz.Impl.LaneC.LemFieldderA2T2

/-!
# lem:fieldder node 13 (A2), piece (e), assembly: term 2 = fluctuation + mean (l.2317-2342, 2370-2375)

`a2_term2`: for disjoint colours `I₁, J`,
`E‖Σ_{k∈I₁} Σ_{n∈J} D(z_k) L(z_k, z_n)‖ ≤ (cVec·|I₁|·2^{p₀}βλ^{p₀/p})^{1/p₀} + |I₁|(cVec·|J|·γ)^{1/p₂}`.
Route as in the source: `Y_k − m` is centred in `z_k` given `z_J` (`m = Σ_J g(z_n) = E_k[Y_k|z_J]`
for a.e. `z_J`), eq:singlemoment at `p₀` (`vec_singlemoment`), `E|m|^{p₀} ≤ E|Y_k|^{p₀}` (Jensen),
`a2_Y_moment`; the mean `|I₁| m` by `a2_mean`.
-/

set_option autoImplicit false

public section
noncomputable section

namespace KineticRiesz.Impl.LaneC.LemFieldderAux

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal

variable {d : ℕ}

section t2b

variable {E : Type*} [MeasurableSpace E] (μ : Measure E) [IsProbabilityMeasure μ] {N : ℕ}

/-- A.e. configuration: every source gives an integrable `x ↦ D(x) L(x, z_n)`. -/
theorem a2_good {D : E → (Pos d →L[ℝ] Pos d)} {L : E → E → Pos d}
    (hint : Integrable (fun q : E × E => D q.1 (L q.1 q.2)) (μ.prod μ)) :
    ∀ᵐ z ∂(Measure.pi fun _ : Fin N => μ), ∀ n, Integrable (fun x => D x (L x (z n))) μ := by
  have h := hint.prod_left_ae
  exact ae_all_iff.2 fun n => KineticRiesz.Impl.LaneB.LemStats.ae_coord μ n h

/-- On a good configuration, `E_x[D(x) Σ_J L(x, z_n)] = Σ_J g(z_n)`. -/
theorem a2_cond_mean {D : E → (Pos d →L[ℝ] Pos d)} {L : E → E → Pos d} (J : Finset (Fin N))
    {z : Fin N → E} (hz : ∀ n, Integrable (fun x => D x (L x (z n))) μ) :
    Integrable (fun x => D x (∑ n ∈ J, L x (z n))) μ ∧
      ∫ x, D x (∑ n ∈ J, L x (z n)) ∂μ = ∑ n ∈ J, ∫ x, D x (L x (z n)) ∂μ := by
  have e : (fun x => D x (∑ n ∈ J, L x (z n))) = fun x => ∑ n ∈ J, D x (L x (z n)) := by
    funext x; exact map_sum _ _ _
  rw [e]
  exact ⟨integrable_finset_sum J fun n _ => hz n, integral_finset_sum J fun n _ => hz n⟩

/-- The `p₀`-moment of one centred summand: `E‖Y_k − m‖^{p₀} ≤ 2^{p₀} β λ^{p₀/p}`. -/
theorem a2_fluct_moment {p₀ p : ℝ} (hp01 : 1 ≤ p₀) (hp0p : p₀ ≤ p) {J : Finset (Fin N)}
    {k : Fin N} (hk : k ∉ J) {D : E → (Pos d →L[ℝ] Pos d)} (hDm : Measurable D) {β : ℝ≥0∞}
    (hDp : ∫⁻ x, ‖D x‖ₑ ^ p₀ ∂μ ≤ β) {L : E → E → Pos d} (hLm : Measurable (Function.uncurry L))
    {lam : ℝ≥0∞}
    (hLp : ∀ x, ∫⁻ z, ‖∑ n ∈ J, L x (z n)‖ₑ ^ p ∂(Measure.pi fun _ : Fin N => μ) ≤ lam)
    (hint : Integrable (fun q : E × E => D q.1 (L q.1 q.2)) (μ.prod μ)) :
    ∫⁻ z, ‖D (z k) (∑ n ∈ J, L (z k) (z n)) - ∑ n ∈ J, ∫ x, D x (L x (z n)) ∂μ‖ₑ ^ p₀
      ∂(Measure.pi fun _ : Fin N => μ) ≤ 2 ^ p₀ * (β * lam ^ (p₀ / p)) := by
  set P := Measure.pi fun _ : Fin N => μ
  have hp00 : 0 < p₀ := by linarith
  set g : E → Pos d := fun y => ∫ x, D x (L x y) ∂μ with hg
  set Y : (Fin N → E) → Pos d := fun z => D (z k) (∑ n ∈ J, L (z k) (z n)) with hY
  set m : (Fin N → E) → Pos d := fun z => ∑ n ∈ J, g (z n) with hm
  have hYm : Measurable Y := by
    have hv : Measurable fun z : Fin N → E => ∑ n ∈ J, L (z k) (z n) :=
      Finset.measurable_sum J fun n _ =>
        measurable_L2 hLm (measurable_pi_apply k) (measurable_pi_apply n)
    have hA : Measurable fun z : Fin N → E => D (z k) := hDm.comp (measurable_pi_apply k)
    exact measurable_clm_apply hA hv
  have hgi : Integrable g μ := hint.integral_prod_right
  have hmm : AEStronglyMeasurable m P :=
    Finset.aestronglyMeasurable_fun_sum J fun n _ =>
      hgi.aestronglyMeasurable.comp_measurePreserving (measurePreserving_eval _ n)
  have hY0 : ∫⁻ z, ‖Y z‖ₑ ^ p₀ ∂P ≤ β * lam ^ (p₀ / p) :=
    a2_Y_moment μ hp01 hp0p hk hDm hDp hLm hLp
  -- `m` is the conditional mean of `Y` in `z_k`
  have hupdY : ∀ (z : Fin N → E) (x : E),
      Y (Function.update z k x) = D x (∑ n ∈ J, L x (z n)) := by
    intro z x
    simp only [hY, Function.update_self]
    congr 1
    exact Finset.sum_congr rfl fun n hn => by
      rw [Function.update_of_ne (ne_of_mem_of_not_mem hn hk)]
  have hmY : ∀ᵐ z ∂P, ‖m z‖ₑ ^ p₀ ≤ ∫⁻ x, ‖Y (Function.update z k x)‖ₑ ^ p₀ ∂μ := by
    filter_upwards [a2_good μ hint] with z hz
    have hcm := a2_cond_mean μ J hz
    have e : m z = ∫ x, Y (Function.update z k x) ∂μ := by
      simp only [hupdY, hcm.2, hm, hg]
    have hYu : Measurable fun x => ‖Y (Function.update z k x)‖ₑ :=
      (hYm.comp (measurable_update z)).enorm
    calc ‖m z‖ₑ ^ p₀ ≤ (∫⁻ x, ‖Y (Function.update z k x)‖ₑ ∂μ) ^ p₀ := by
          rw [e]; exact ENNReal.rpow_le_rpow (enorm_integral_le_lintegral_enorm _) hp00.le
      _ ≤ ∫⁻ x, ‖Y (Function.update z k x)‖ₑ ^ p₀ ∂μ := by
          have h := lintegral_rpow_le_mass_mul hYu.aemeasurable hp01 (μ := μ)
          rwa [measure_univ, ENNReal.one_rpow, one_mul] at h
  have hm0 : ∫⁻ z, ‖m z‖ₑ ^ p₀ ∂P ≤ β * lam ^ (p₀ / p) := by
    refine (lintegral_mono_ae hmY).trans ?_
    rw [← lintegral_pi_update (fun _ : Fin N => μ) k (hYm.enorm.pow_const p₀)]
    exact hY0
  have hpt : ∀ z, ‖Y z - m z‖ₑ ^ p₀ ≤ 2 ^ (p₀ - 1) * (‖Y z‖ₑ ^ p₀ + ‖m z‖ₑ ^ p₀) := fun z =>
    (ENNReal.rpow_le_rpow (enorm_sub_le) hp00.le).trans
      (ENNReal.rpow_add_le_mul_rpow_add_rpow _ _ hp01)
  calc ∫⁻ z, ‖Y z - m z‖ₑ ^ p₀ ∂P
      ≤ ∫⁻ z, 2 ^ (p₀ - 1) * (‖Y z‖ₑ ^ p₀ + ‖m z‖ₑ ^ p₀) ∂P := lintegral_mono hpt
    _ = 2 ^ (p₀ - 1) * ((∫⁻ z, ‖Y z‖ₑ ^ p₀ ∂P) + ∫⁻ z, ‖m z‖ₑ ^ p₀ ∂P) := by
        rw [lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg (by linarith)
          ENNReal.ofNat_ne_top), lintegral_add_left (hYm.enorm.pow_const p₀)]
    _ ≤ 2 ^ (p₀ - 1) * (β * lam ^ (p₀ / p) + β * lam ^ (p₀ / p)) := by gcongr
    _ = 2 ^ p₀ * (β * lam ^ (p₀ / p)) := by
        rw [← two_mul, ← mul_assoc]
        congr 1
        conv_rhs => rw [show p₀ = (p₀ - 1) + 1 by ring]
        rw [ENNReal.rpow_add _ _ two_ne_zero ENNReal.ofNat_ne_top, ENNReal.rpow_one]

/-- **A2 term 2** (l.2317-2342 and l.2370-2375). -/
theorem a2_term2 {p₀ p p₂ : ℝ} (hp01 : 1 ≤ p₀) (hp02 : p₀ ≤ 2) (hp0p : p₀ ≤ p)
    (hp21 : 1 ≤ p₂) (hp22 : p₂ ≤ 2) {I₁ J : Finset (Fin N)} (hI : Disjoint I₁ J)
    {D : E → (Pos d →L[ℝ] Pos d)} (hDm : Measurable D) {β : ℝ≥0∞} (hβ : β ≠ ⊤)
    (hDp : ∫⁻ x, ‖D x‖ₑ ^ p₀ ∂μ ≤ β) {L : E → E → Pos d} (hLm : Measurable (Function.uncurry L))
    {ℓ₁ : ℝ≥0∞} (hℓ₁ : ℓ₁ ≠ ⊤) (hL1 : ∀ x, ∫⁻ y, ‖L x y‖ₑ ∂μ ≤ ℓ₁)
    (hLc : ∀ x, ∫ y, L x y ∂μ = 0) {lam : ℝ≥0∞}
    (hLp : ∀ x, ∫⁻ z, ‖∑ n ∈ J, L x (z n)‖ₑ ^ p ∂(Measure.pi fun _ : Fin N => μ) ≤ lam)
    {γ : ℝ≥0∞} (hgp : ∫⁻ y, ‖∫ x, D x (L x y) ∂μ‖ₑ ^ p₂ ∂μ ≤ γ) :
    ∫⁻ z, ‖∑ k ∈ I₁, ∑ n ∈ J, D (z k) (L (z k) (z n))‖ₑ ∂(Measure.pi fun _ : Fin N => μ) ≤
      (cVec d p₀ * I₁.card * (2 ^ p₀ * (β * lam ^ (p₀ / p)))) ^ (1 / p₀) +
        I₁.card * (cVec d p₂ * J.card * γ) ^ (1 / p₂) := by
  set P := Measure.pi fun _ : Fin N => μ
  have hp00 : 0 < p₀ := by linarith
  have hint := integrable_DL μ hp01 hDm hβ hDp hLm hℓ₁ hL1
  have hLi : ∀ x, Integrable (L x) μ := fun x =>
    ⟨(measurable_L2 hLm measurable_const measurable_id).aestronglyMeasurable,
      (hL1 x).trans_lt hℓ₁.lt_top⟩
  have hgc := meanKernel_centered μ hint fun x => ⟨hLi x, hLc x⟩
  set g : E → Pos d := fun y => ∫ x, D x (L x y) ∂μ with hg
  set Y : Fin N → (Fin N → E) → Pos d := fun k z => D (z k) (∑ n ∈ J, L (z k) (z n)) with hY
  set m : (Fin N → E) → Pos d := fun z => ∑ n ∈ J, g (z n) with hm
  have hYm : ∀ k, Measurable (Y k) := fun k => by
    have hv : Measurable fun z : Fin N → E => ∑ n ∈ J, L (z k) (z n) :=
      Finset.measurable_sum J fun n _ =>
        measurable_L2 hLm (measurable_pi_apply k) (measurable_pi_apply n)
    have hA : Measurable fun z : Fin N → E => D (z k) := hDm.comp (measurable_pi_apply k)
    exact measurable_clm_apply hA hv
  have hmm : AEStronglyMeasurable m P :=
    Finset.aestronglyMeasurable_fun_sum J fun n _ =>
      hgc.1.aestronglyMeasurable.comp_measurePreserving (measurePreserving_eval _ n)
  -- pointwise split
  have hsplit : ∀ z, ‖∑ k ∈ I₁, ∑ n ∈ J, D (z k) (L (z k) (z n))‖ₑ ≤
      ‖∑ k ∈ I₁, (Y k z - m z)‖ₑ + I₁.card * ‖m z‖ₑ := by
    intro z
    have e : ∑ k ∈ I₁, ∑ n ∈ J, D (z k) (L (z k) (z n)) =
        ∑ k ∈ I₁, (Y k z - m z) + (I₁.card : ℝ) • m z := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℝ, sub_add_cancel]
      exact Finset.sum_congr rfl fun k _ => (map_sum _ _ _).symm
    rw [e]
    refine (enorm_add_le _ _).trans (add_le_add le_rfl (le_of_eq ?_))
    rw [enorm_smul, ← ofReal_norm, Real.norm_natCast, ENNReal.ofReal_natCast]
  -- fluctuation
  have hcent : ∀ k ∈ I₁, ∀ᵐ z ∂P,
      Integrable (fun x => Y k (Function.update z k x) - m (Function.update z k x)) μ ∧
        ∫ x, (Y k (Function.update z k x) - m (Function.update z k x)) ∂μ = 0 := by
    intro k hk
    have hkJ : k ∉ J := Finset.disjoint_left.1 hI hk
    filter_upwards [a2_good μ hint] with z hz
    have hcm := a2_cond_mean μ J hz
    have hmu : ∀ x, m (Function.update z k x) = m z := fun x => by
      simp only [hm]
      exact Finset.sum_congr rfl fun n hn => by
        rw [Function.update_of_ne (ne_of_mem_of_not_mem hn hkJ)]
    have hYu : ∀ x, Y k (Function.update z k x) = D x (∑ n ∈ J, L x (z n)) := fun x => by
      simp only [hY, Function.update_self]
      congr 1
      exact Finset.sum_congr rfl fun n hn => by
        rw [Function.update_of_ne (ne_of_mem_of_not_mem hn hkJ)]
    simp only [hmu, hYu]
    refine ⟨hcm.1.sub (integrable_const _), ?_⟩
    rw [integral_sub hcm.1 (integrable_const _), hcm.2, integral_const, probReal_univ, one_smul,
      sub_eq_zero]
  have hdep : ∀ k ∈ I₁, ∀ z z' : Fin N → E, z k = z' k → (∀ l ∉ I₁, z l = z' l) →
      Y k z - m z = Y k z' - m z' := by
    intro k hk z z' h1 h2
    have hJ : ∀ n ∈ J, z n = z' n := fun n hn => h2 n (Finset.disjoint_right.1 hI hn)
    have e1 : Y k z = Y k z' := by
      simp only [hY, h1]
      congr 1
      exact Finset.sum_congr rfl fun n hn => by rw [hJ n hn]
    have e2 : m z = m z' := Finset.sum_congr rfl fun n hn => by rw [hJ n hn]
    rw [e1, e2]
  have hfl : ∫⁻ z, ‖∑ k ∈ I₁, (Y k z - m z)‖ₑ ∂P ≤
      (cVec d p₀ * I₁.card * (2 ^ p₀ * (β * lam ^ (p₀ / p)))) ^ (1 / p₀) := by
    have hsm : AEStronglyMeasurable (fun z => ∑ k ∈ I₁, (Y k z - m z)) P :=
      Finset.aestronglyMeasurable_fun_sum I₁ fun k _ => (hYm k).aestronglyMeasurable.sub hmm
    refine (lintegral_le_rpow_of_moment hsm.enorm hp01).trans
      (ENNReal.rpow_le_rpow ?_ (by positivity))
    refine (vec_singlemoment (fun _ : Fin N => μ) I₁ (fun k z => Y k z - m z) hp01 hp02
      (fun k _ => (hYm k).aestronglyMeasurable.sub hmm) hdep hcent).trans ?_
    rw [show cVec d p₀ * I₁.card * (2 ^ p₀ * (β * lam ^ (p₀ / p))) =
        cVec d p₀ * ∑ _k ∈ I₁, 2 ^ p₀ * (β * lam ^ (p₀ / p)) by
      rw [Finset.sum_const, nsmul_eq_mul]; ring]
    refine mul_le_mul' (le_of_eq rfl) (Finset.sum_le_sum fun k hk => ?_)
    exact a2_fluct_moment μ hp01 hp0p (Finset.disjoint_left.1 hI hk) hDm hDp hLm hLp hint
  have hmean : ∫⁻ z, ‖m z‖ₑ ∂P ≤ (cVec d p₂ * J.card * γ) ^ (1 / p₂) :=
    a2_mean μ hp21 hp22 J hgc hgp
  calc ∫⁻ z, ‖∑ k ∈ I₁, ∑ n ∈ J, D (z k) (L (z k) (z n))‖ₑ ∂P
      ≤ ∫⁻ z, ‖∑ k ∈ I₁, (Y k z - m z)‖ₑ + I₁.card * ‖m z‖ₑ ∂P := lintegral_mono hsplit
    _ = ∫⁻ z, ‖∑ k ∈ I₁, (Y k z - m z)‖ₑ ∂P + I₁.card * ∫⁻ z, ‖m z‖ₑ ∂P := by
        rw [lintegral_add_right' _ (hmm.enorm.const_mul _), lintegral_const_mul' _ _
          (ENNReal.natCast_ne_top _)]
    _ ≤ _ := add_le_add hfl (mul_le_mul' le_rfl hmean)

end t2b

end KineticRiesz.Impl.LaneC.LemFieldderAux
