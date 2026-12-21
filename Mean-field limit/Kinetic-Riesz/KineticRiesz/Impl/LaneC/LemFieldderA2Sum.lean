module

public import KineticRiesz.Impl.LaneC.LemFieldderA2T2b
public import KineticRiesz.Impl.LaneC.LemFieldderA2Color

/-!
# lem:fieldder node 13 (A2), assembly over the colourings (l.2285-2342)

`a2_color_bound`: the off-diagonal sum `Σ_{k≠n∈S} T_{kn}` is `4·2^{-N}` times the average of the
coloured cross sums (`color_decouple`), so an `L¹` bound `B` for every colouring gives `4B`.
`a2_fixed`: at a fixed point `a = z_i`, for `S` the other sources,
`E‖Σ_{k≠n∈S} [D₁(z_k) L(a, z_n) + D₂(z_k) L(z_k, z_n)]‖ ≤ 4·(term 1 + term 2)` with every class size
bounded by `N` (term 1: `a2_term1`; term 2: `a2_term2`).
-/

set_option autoImplicit false

public section
noncomputable section

namespace KineticRiesz.Impl.LaneC.LemFieldderAux

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal

variable {d : ℕ}

theorem card_colourings (N : ℕ) : (Fintype.card (Fin N → Bool) : ℝ≥0∞) = 2 ^ N := by
  rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]; push_cast; rfl

/-- Colour averaging in `L¹`. -/
theorem a2_color_bound {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {N : ℕ} {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] (S : Finset (Fin N)) (T : Fin N → Fin N → Ω → V)
    (hT : ∀ c : Fin N → Bool, AEMeasurable (fun z => ‖∑ k ∈ S.filter (fun k => c k = true),
      ∑ n ∈ S.filter (fun n => c n = false), T k n z‖ₑ) P) {Bd : ℝ≥0∞}
    (hB : ∀ c : Fin N → Bool, ∫⁻ z, ‖∑ k ∈ S.filter (fun k => c k = true),
      ∑ n ∈ S.filter (fun n => c n = false), T k n z‖ₑ ∂P ≤ Bd) :
    ∫⁻ z, ‖∑ k ∈ S, ∑ n ∈ S.filter (· ≠ k), T k n z‖ₑ ∂P ≤ 4 * Bd := by
  have hpt : ∀ z, ‖∑ k ∈ S, ∑ n ∈ S.filter (· ≠ k), T k n z‖ₑ ≤
      ENNReal.ofReal (4 / 2 ^ N) * ∑ c : Fin N → Bool, ‖∑ k ∈ S.filter (fun k => c k = true),
        ∑ n ∈ S.filter (fun n => c n = false), T k n z‖ₑ := by
    intro z
    rw [color_decouple S (fun k n => T k n z), enorm_smul, ← ofReal_norm,
      Real.norm_of_nonneg (by positivity)]
    exact mul_le_mul' le_rfl (enorm_sum_le _ _)
  calc ∫⁻ z, ‖∑ k ∈ S, ∑ n ∈ S.filter (· ≠ k), T k n z‖ₑ ∂P
      ≤ ∫⁻ z, ENNReal.ofReal (4 / 2 ^ N) * ∑ c : Fin N → Bool, ‖∑ k ∈ S.filter
          (fun k => c k = true), ∑ n ∈ S.filter (fun n => c n = false), T k n z‖ₑ ∂P :=
        lintegral_mono hpt
    _ = ENNReal.ofReal (4 / 2 ^ N) * ∑ c : Fin N → Bool, ∫⁻ z, ‖∑ k ∈ S.filter
          (fun k => c k = true), ∑ n ∈ S.filter (fun n => c n = false), T k n z‖ₑ ∂P := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_finsetSum' _ fun c _ => hT c]
    _ ≤ ENNReal.ofReal (4 / 2 ^ N) * ∑ _c : Fin N → Bool, Bd :=
        mul_le_mul' le_rfl (Finset.sum_le_sum fun c _ => hB c)
    _ = 4 * Bd := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, card_colourings, ← mul_assoc,
          ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_pow zero_le_two,
          ENNReal.ofReal_ofNat, ENNReal.ofReal_ofNat, ENNReal.div_mul_cancel
            (pow_ne_zero _ two_ne_zero) (ENNReal.pow_ne_top ENNReal.ofNat_ne_top)]

section fixed

variable {E : Type*} [MeasurableSpace E] (μ : Measure E) [IsProbabilityMeasure μ] {N : ℕ}

/-- The A2 bound at a fixed `a = z_i`, as an explicit function of the inputs. -/
@[expose] def a2Bound (d : ℕ) (N : ℕ) (p₀ p p₂ : ℝ) (β cL γ : ℝ≥0∞) : ℝ≥0∞ :=
  4 * ((cClm d p₀ * N * β) ^ (1 / p₀) * (cL * N) ^ (1 / p) +
    ((cVec d p₀ * N * (2 ^ p₀ * (β * (cL * N) ^ (p₀ / p)))) ^ (1 / p₀) +
      N * (cVec d p₂ * N * γ) ^ (1 / p₂)))

/-- **A2 at a fixed point** (l.2285-2342 and the mean part l.2370-2375). -/
theorem a2_fixed {p₀ p p₂ : ℝ} (hp01 : 1 ≤ p₀) (hp02 : p₀ ≤ 2) (hp0p : p₀ ≤ p)
    (hp21 : 1 ≤ p₂) (hp22 : p₂ ≤ 2) (S : Finset (Fin N)) (a : E)
    {D₁ D₂ : E → (Pos d →L[ℝ] Pos d)} (hD₁m : Measurable D₁) (hD₂m : Measurable D₂)
    (hD₁c : Integrable D₁ μ ∧ ∫ x, D₁ x ∂μ = 0) {β : ℝ≥0∞} (hβ : β ≠ ⊤)
    (hD₁p : ∫⁻ x, ‖D₁ x‖ₑ ^ p₀ ∂μ ≤ β) (hD₂p : ∫⁻ x, ‖D₂ x‖ₑ ^ p₀ ∂μ ≤ β)
    {L : E → E → Pos d} (hLm : Measurable (Function.uncurry L)) {ℓ₁ : ℝ≥0∞} (hℓ₁ : ℓ₁ ≠ ⊤)
    (hL1 : ∀ x, ∫⁻ y, ‖L x y‖ₑ ∂μ ≤ ℓ₁) (hLc : ∀ x, ∫ y, L x y ∂μ = 0) {cL : ℝ≥0∞}
    (hLp : ∀ x (A : Finset (Fin N)),
      ∫⁻ z, ‖∑ n ∈ A, L x (z n)‖ₑ ^ p ∂(Measure.pi fun _ : Fin N => μ) ≤ cL * A.card)
    {γ : ℝ≥0∞} (hgp : ∫⁻ y, ‖∫ x, D₂ x (L x y) ∂μ‖ₑ ^ p₂ ∂μ ≤ γ) :
    ∫⁻ z, ‖∑ k ∈ S, ∑ n ∈ S.filter (· ≠ k),
        (D₁ (z k) (L a (z n)) + D₂ (z k) (L (z k) (z n)))‖ₑ ∂(Measure.pi fun _ : Fin N => μ) ≤
      a2Bound d N p₀ p p₂ β cL γ := by
  unfold a2Bound
  set P := Measure.pi fun _ : Fin N => μ
  have hp00 : 0 < p₀ := by linarith
  have hp0 : 0 < p := by linarith
  have hp20 : 0 < p₂ := by linarith
  have hcard : ∀ A : Finset (Fin N), (A.card : ℝ≥0∞) ≤ N := fun A => by
    exact_mod_cast (A.card_le_univ).trans_eq (Fintype.card_fin N)
  have hLpN : ∀ x (A : Finset (Fin N)),
      ∫⁻ z, ‖∑ n ∈ A, L x (z n)‖ₑ ^ p ∂P ≤ cL * N := fun x A =>
    (hLp x A).trans (mul_le_mul' le_rfl (hcard A))
  have hLa : Measurable fun y => L a y := measurable_L2 hLm measurable_const measurable_id
  refine a2_color_bound S _ (fun c => ?_) (fun c => ?_)
  · have : Measurable fun z : Fin N → E => ∑ k ∈ S.filter (fun k => c k = true),
        ∑ n ∈ S.filter (fun n => c n = false),
          (D₁ (z k) (L a (z n)) + D₂ (z k) (L (z k) (z n))) := by
      refine Finset.measurable_sum _ fun k _ => Finset.measurable_sum _ fun n _ => ?_
      exact (measurable_clm_apply (hD₁m.comp (measurable_pi_apply k))
        (hLa.comp (measurable_pi_apply n))).add
        (measurable_clm_apply (hD₂m.comp (measurable_pi_apply k))
          (measurable_L2 hLm (measurable_pi_apply k) (measurable_pi_apply n)))
    exact this.enorm.aemeasurable
  set I₁ := S.filter (fun k => c k = true)
  set I₂ := S.filter (fun n => c n = false)
  have hI : Disjoint I₁ I₂ := by
    rw [Finset.disjoint_left]
    intro k hk1 hk2
    have h1 := (Finset.mem_filter.1 hk1).2
    have h2 := (Finset.mem_filter.1 hk2).2
    rw [h1] at h2; exact Bool.noConfusion h2
  have hsplit : ∀ z : Fin N → E, ‖∑ k ∈ I₁, ∑ n ∈ I₂,
      (D₁ (z k) (L a (z n)) + D₂ (z k) (L (z k) (z n)))‖ₑ ≤
      ‖∑ k ∈ I₁, ∑ n ∈ I₂, D₁ (z k) (L a (z n))‖ₑ +
        ‖∑ k ∈ I₁, ∑ n ∈ I₂, D₂ (z k) (L (z k) (z n))‖ₑ := fun z => by
    simp only [Finset.sum_add_distrib]; exact enorm_add_le _ _
  have hT1m : Measurable fun z : Fin N → E => ‖∑ k ∈ I₁, ∑ n ∈ I₂, D₁ (z k) (L a (z n))‖ₑ :=
    (Finset.measurable_sum _ fun k _ => Finset.measurable_sum _ fun n _ =>
      measurable_clm_apply (hD₁m.comp (measurable_pi_apply k))
        (hLa.comp (measurable_pi_apply n))).enorm
  have h1 := a2_term1 μ hp01 hp02 (by linarith) hI hD₁m hD₁c hD₁p hLa (hLpN a I₂)
  have h2 := a2_term2 μ hp01 hp02 hp0p hp21 hp22 hI hD₂m hβ hD₂p hLm hℓ₁ hL1 hLc
    (fun x => hLpN x I₂) hgp
  calc ∫⁻ z, ‖∑ k ∈ I₁, ∑ n ∈ I₂, (D₁ (z k) (L a (z n)) + D₂ (z k) (L (z k) (z n)))‖ₑ ∂P
      ≤ ∫⁻ z, (‖∑ k ∈ I₁, ∑ n ∈ I₂, D₁ (z k) (L a (z n))‖ₑ +
          ‖∑ k ∈ I₁, ∑ n ∈ I₂, D₂ (z k) (L (z k) (z n))‖ₑ) ∂P := lintegral_mono hsplit
    _ = ∫⁻ z, ‖∑ k ∈ I₁, ∑ n ∈ I₂, D₁ (z k) (L a (z n))‖ₑ ∂P +
          ∫⁻ z, ‖∑ k ∈ I₁, ∑ n ∈ I₂, D₂ (z k) (L (z k) (z n))‖ₑ ∂P := lintegral_add_left hT1m _
    _ ≤ (cClm d p₀ * I₁.card * β) ^ (1 / p₀) * (cL * N) ^ (1 / p) +
          ((cVec d p₀ * I₁.card * (2 ^ p₀ * (β * (cL * N) ^ (p₀ / p)))) ^ (1 / p₀) +
            I₁.card * (cVec d p₂ * I₂.card * γ) ^ (1 / p₂)) := add_le_add h1 h2
    _ ≤ (cClm d p₀ * N * β) ^ (1 / p₀) * (cL * N) ^ (1 / p) +
          ((cVec d p₀ * N * (2 ^ p₀ * (β * (cL * N) ^ (p₀ / p)))) ^ (1 / p₀) +
            N * (cVec d p₂ * N * γ) ^ (1 / p₂)) := by
        refine add_le_add (mul_le_mul' (ENNReal.rpow_le_rpow
          (mul_le_mul' (mul_le_mul' le_rfl (hcard _)) le_rfl) (by positivity)) le_rfl)
          (add_le_add (ENNReal.rpow_le_rpow
            (mul_le_mul' (mul_le_mul' le_rfl (hcard _)) le_rfl) (by positivity))
            (mul_le_mul' (hcard _) (ENNReal.rpow_le_rpow
              (mul_le_mul' (mul_le_mul' le_rfl (hcard _)) le_rfl) (by positivity))))

end fixed

end KineticRiesz.Impl.LaneC.LemFieldderAux
