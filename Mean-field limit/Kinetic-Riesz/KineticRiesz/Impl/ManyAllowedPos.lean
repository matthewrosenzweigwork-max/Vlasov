module

public import KineticRiesz.Impl.ManyAllowed
public import KineticRiesz.Frozen.LaneG.IsAllowedCenters
public import Mathlib.Probability.ConditionalProbability
import all KineticRiesz.Impl.Deletion

/-!
# sec:many, `s > 0` (lane B): the allowed set given separation (l.6170-6188)

`allowed_pos_cond_tendsto_one` (interface `Workers/B/shared/many_allowed_pos.lean.txt` v1, option (B),
accepted by G): for `n` i.i.d. (center, boost) pairs with law `c ⊗ p` (bounded `c`, supports in the
`ρC`/`ρP` balls), `1/d < D` and group size `m ≥ 1`, the separation event at `8 B`, `B = (m n)^{-D}`,
has positive probability for large `n`, and conditionally on it the frozen allowed set has
probability tending to one ("The additional conditional probability tends to one", l.6184).

Route: `C₀ = delC₀ M d`. With `L = n` points, `Deletion.pos_sep_bad_le` bounds
`P(Sep ∩ {eq:count fails at L})` by `(2/L²) P(Sep)` once `L q ≤ 1/2`, `q = M (8B)^d |B₁|`
(the source's union bound with the deletion factor). eq:count at `N = m n ≥ L` is weaker than at `L`,
the support clause holds a.s., and the `s = 0` clause is vacuous.
-/

set_option autoImplicit false

public section
noncomputable section

namespace KineticRiesz.Impl.ManyBalls

open MeasureTheory Filter Topology ProbabilityTheory KineticRiesz KineticRiesz.Impl.Deletion
open scoped ENNReal

/-- `(k+1) q(8 (m(k+1))^{-D}) ≤ 1/2` eventually (`m ≥ 1`, `1/d < D`). -/
theorem eventually_sepQ_sepB_le {d m : ℕ} (hd : 1 ≤ d) (hm : 1 ≤ m) {M : ℝ} (hM0 : 0 ≤ M)
    {D : ℝ} (hD : 1 / (d : ℝ) < D) :
    ∀ᶠ k : ℕ in atTop,
      ((k + 1 : ℕ) : ℝ) * sepQ M d (LaneG.sepB D (m * (k + 1))) ≤ 1 / 2 := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  have hDpos : 0 < D := lt_trans (by positivity) hD
  filter_upwards [eventually_sepQ_le hd M hD (one_half_pos)] with k hk
  refine le_trans ?_ hk
  have hL : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
  have hB : LaneG.sepB D (m * (k + 1)) ≤ ((k + 1 : ℕ) : ℝ) ^ (-D) := by
    unfold LaneG.sepB
    refine Real.rpow_le_rpow_of_nonpos hL ?_ (by linarith)
    have : ((k + 1 : ℕ) : ℝ) ≤ ((m * (k + 1) : ℕ) : ℝ) := by
      exact_mod_cast Nat.le_mul_of_pos_left (k + 1) hm
    exact this
  have hB0 : 0 ≤ LaneG.sepB D (m * (k + 1)) := Real.rpow_nonneg (Nat.cast_nonneg _) _
  unfold sepQ
  have hV := posBallVol_nonneg d
  gcongr

/-- On the support event and off the bad (eq:count at `L = k+1`) event, a separated configuration
is allowed (for `s > 0`, `N = m (k+1)`). -/
theorem allowed_of_sep_good {d m k : ℕ} (hm : 1 ≤ m) {s D ρC ρP C₀ R₀ r ρ₄ c₄ : ℝ} (hs : 0 < s)
    (hC₀ : 0 ≤ C₀) {ϖ : Fin (k + 1) → Pos d × Pos d}
    (hsep : ϖ ∈ sepSet Prod.fst (8 * LaneG.sepB D (m * (k + 1))) (Fin (k + 1)))
    (hsupp : ∀ i, ‖(ϖ i).1‖ ≤ ρC ∧ ‖(ϖ i).2‖ ≤ ρP)
    (hgood : ¬ ∃ i R, 0 ≤ R ∧ C₀ * (((k + 1 : ℕ) : ℝ) * R ^ d + Real.log (k + 1 : ℕ)) <
        ((Finset.univ.filter (fun l => l ≠ i ∧ ‖(ϖ l).1 - (ϖ i).1‖ ≤ R)).card : ℝ)) :
    LaneG.IsAllowedCenters d s D ρC ρP C₀ R₀ r ρ₄ c₄ m (k + 1) (fun i => (ϖ i).1)
      (fun i => (ϖ i).2) := by
  refine ⟨hsupp, fun i l hil => hsep i l hil, fun _ i R hR => ?_, fun h0 => absurd h0 hs.ne'⟩
  have hB0 : 0 ≤ LaneG.sepB D (m * (k + 1)) := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hR0 : 0 ≤ R := hB0.trans hR.1
  have hle := not_lt.1 fun h => hgood ⟨i, R, hR0, h⟩
  refine hle.trans ?_
  have hLN : ((k + 1 : ℕ) : ℝ) ≤ ((m * (k + 1) : ℕ) : ℝ) := by
    exact_mod_cast Nat.le_mul_of_pos_left (k + 1) hm
  have hL : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
  have hRd : 0 ≤ R ^ d := pow_nonneg hR0 d
  have hlog : Real.log ((k + 1 : ℕ) : ℝ) ≤ Real.log ((m * (k + 1) : ℕ) : ℝ) :=
    Real.log_le_log hL hLN
  gcongr

open ProbabilityTheory in
/-- (B) Faithful version (l.6170-6188), `1/d < D`. -/
theorem allowed_pos_cond_tendsto_one {d : ℕ} (hd : 1 ≤ d) (c p : Pos d → ℝ) (hc : LaneH.IsProbDens c)
    (hp : LaneH.IsProbDens p) {M : ℝ} (hM : ∀ x, c x ≤ M) {ρC ρP : ℝ}
    (hcs : ∀ x, ρC < ‖x‖ → c x = 0) (hps : ∀ x, ρP < ‖x‖ → p x = 0)
    {s D : ℝ} (hs : 0 < s) (hD : 1 / (d : ℝ) < D) {m : ℕ} (hm : 1 ≤ m) :
    ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ (R₀ r ρ₄ c₄ : ℝ),
      (∀ᶠ n : ℕ in atTop, 0 < Measure.pi (fun _ : Fin n => (LaneG.densLaw c).prod (LaneG.densLaw p))
          {ϖ | ∀ i l, i ≠ l → 8 * LaneG.sepB D (m * n) < ‖(ϖ i).1 - (ϖ l).1‖}) ∧
      Tendsto (fun n : ℕ =>
        (Measure.pi (fun _ : Fin n => (LaneG.densLaw c).prod (LaneG.densLaw p)))[|
            {ϖ | ∀ i l, i ≠ l → 8 * LaneG.sepB D (m * n) < ‖(ϖ i).1 - (ϖ l).1‖}]
          {ϖ | LaneG.IsAllowedCenters d s D ρC ρP C₀ R₀ r ρ₄ c₄ m n (fun i => (ϖ i).1) (fun i => (ϖ i).2)})
        atTop (𝓝 1) := by
  have := isProbabilityMeasure_densLaw hc
  have := isProbabilityMeasure_densLaw hp
  have hM0 : 0 ≤ M := (hc.1 0).trans (hM 0)
  set μ := (LaneG.densLaw c).prod (LaneG.densLaw p) with hμ
  have hC₀4 : (4 : ℝ) ≤ delC₀ M d := le_max_left _ _
  refine ⟨delC₀ M d, by linarith, fun R₀ r ρ₄ c₄ => ?_⟩
  -- the eventual smallness `L q ≤ 1/2`, read at `n = k + 1`
  have hev : ∀ᶠ k : ℕ in atTop, ((k + 1 : ℕ) : ℝ≥0∞) *
      ENNReal.ofReal (sepQ M d (LaneG.sepB D (m * (k + 1)))) ≤ 2⁻¹ := by
    filter_upwards [eventually_sepQ_sepB_le hd hm hM0 hD] with k hk
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _), ← ofReal_half]
    exact ENNReal.ofReal_le_ofReal hk
  have hq : ∀ (B : ℝ), 0 ≤ B → ∀ x : Pos d × Pos d,
      μ {y | ‖y.1 - x.1‖ ≤ 8 * B} ≤ ENNReal.ofReal (sepQ M d B) := by
    intro B hB x
    refine (densLaw_prod_near_le c p hp hM (8 * B) x).trans ?_
    rw [volume_closedBall_pos_eq hd x.1 (by positivity), ← ENNReal.ofReal_mul hM0, sepQ]
  -- positivity of the separation event
  have hpos : ∀ k : ℕ, ((k + 1 : ℕ) : ℝ≥0∞) *
      ENNReal.ofReal (sepQ M d (LaneG.sepB D (m * (k + 1)))) ≤ 2⁻¹ →
      Measure.pi (fun _ : Fin (k + 1) => μ)
        (sepSet Prod.fst (8 * LaneG.sepB D (m * (k + 1))) (Fin (k + 1))) ≠ 0 := by
    intro k hk
    exact sep_ne_zero _ measurable_fst _ _
      (hq _ (Real.rpow_nonneg (Nat.cast_nonneg _) _))
      (hk.trans_lt (by norm_num : (2⁻¹ : ℝ≥0∞) < 1))
  -- the conditional lower bound `1 - 2/L²`
  have hlow : ∀ k : ℕ, ((k + 1 : ℕ) : ℝ≥0∞) *
      ENNReal.ofReal (sepQ M d (LaneG.sepB D (m * (k + 1)))) ≤ 2⁻¹ →
      1 - ENNReal.ofReal (2 / ((k + 1 : ℕ) : ℝ) ^ 2) ≤
        (Measure.pi (fun _ : Fin (k + 1) => μ))[|
            sepSet Prod.fst (8 * LaneG.sepB D (m * (k + 1))) (Fin (k + 1))]
          {ϖ | LaneG.IsAllowedCenters d s D ρC ρP (delC₀ M d) R₀ r ρ₄ c₄ m (k + 1)
            (fun i => (ϖ i).1) (fun i => (ϖ i).2)} := by
    intro k hk
    set π := Measure.pi (fun _ : Fin (k + 1) => μ)
    set S := sepSet (Prod.fst : Pos d × Pos d → Pos d) (8 * LaneG.sepB D (m * (k + 1))) (Fin (k + 1))
    set A := {ϖ : Fin (k + 1) → Pos d × Pos d | LaneG.IsAllowedCenters d s D ρC ρP (delC₀ M d) R₀
      r ρ₄ c₄ m (k + 1) (fun i => (ϖ i).1) (fun i => (ϖ i).2)}
    set Bad := {ϖ : Fin (k + 1) → Pos d × Pos d | ∃ i R, 0 ≤ R ∧ delC₀ M d *
      (((k + 1 : ℕ) : ℝ) * R ^ d + Real.log (k + 1 : ℕ)) <
        ((Finset.univ.filter (fun l => l ≠ i ∧ ‖(ϖ l).1 - (ϖ i).1‖ ≤ R)).card : ℝ)}
    have hSm : MeasurableSet S := measurableSet_sepSet measurable_fst _ _
    have hB0 : 0 ≤ LaneG.sepB D (m * (k + 1)) := Real.rpow_nonneg (Nat.cast_nonneg _) _
    have hbad : π (S ∩ Bad) ≤ ENNReal.ofReal (2 / ((k + 1 : ℕ) : ℝ) ^ 2) * π S :=
      pos_sep_bad_le hd c p hc hp hM0 hM hC₀4 (le_max_right _ _) (by positivity) k hk
    have hsupp := pi_ae_supp (k + 1) hcs hps
    have hcover : π S ≤ π (S ∩ A) + π (S ∩ Bad) := by
      calc π S ≤ π ((S ∩ A) ∪ (S ∩ Bad)) := by
            refine measure_mono_ae ?_
            filter_upwards [hsupp] with ϖ hϖ hS
            by_cases hb : ϖ ∈ Bad
            · exact Or.inr ⟨hS, hb⟩
            · exact Or.inl ⟨hS, allowed_of_sep_good hm hs (by linarith) hS hϖ hb⟩
        _ ≤ π (S ∩ A) + π (S ∩ Bad) := measure_union_le _ _
    have hS0 : π S ≠ 0 := hpos k hk
    have hSt : π S ≠ ⊤ := measure_ne_top _ _
    set a := ENNReal.ofReal (2 / ((k + 1 : ℕ) : ℝ) ^ 2)
    have h1 : (1 - a) * π S ≤ π (S ∩ A) := by
      rw [ENNReal.sub_mul (fun _ _ => hSt), one_mul, tsub_le_iff_right]
      exact hcover.trans (by gcongr)
    rw [cond_apply hSm]
    calc 1 - a = (π S)⁻¹ * ((1 - a) * π S) := by
          rw [mul_comm, mul_assoc, ENNReal.mul_inv_cancel hS0 hSt, mul_one]
      _ ≤ (π S)⁻¹ * π (S ∩ A) := by gcongr
  refine ⟨?_, ?_⟩
  · refine eventually_of_succ ?_
    filter_upwards [hev] with k hk
    exact pos_iff_ne_zero.2 (hpos k hk)
  · have h0 : Tendsto (fun k : ℕ => ENNReal.ofReal (2 / ((k + 1 : ℕ) : ℝ) ^ 2)) atTop (𝓝 0) := by
      rw [← ENNReal.ofReal_zero]
      refine ENNReal.tendsto_ofReal ?_
      have hL : Tendsto (fun k : ℕ => ((k + 1 : ℕ) : ℝ) ^ 2) atTop atTop :=
        (tendsto_pow_atTop two_ne_zero).comp
          (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
      exact hL.const_div_atTop 2
    have hlim : Tendsto (fun k : ℕ => 1 - ENNReal.ofReal (2 / ((k + 1 : ℕ) : ℝ) ^ 2)) atTop (𝓝 1) := by
      simpa using ENNReal.Tendsto.sub tendsto_const_nhds h0 (Or.inl ENNReal.one_ne_top)
    rw [← tendsto_add_atTop_iff_nat 1]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlim tendsto_const_nhds ?_ ?_
    · filter_upwards [hev] with k hk
      exact hlow k hk
    · filter_upwards [hev] with k hk
      have : IsFiniteMeasure ((Measure.pi (fun _ : Fin (k + 1) => μ))[|
          sepSet Prod.fst (8 * LaneG.sepB D (m * (k + 1))) (Fin (k + 1))]) := inferInstance
      have hP := cond_isProbabilityMeasure_of_finite (hpos k hk) (measure_ne_top _ _)
      exact prob_le_one

end KineticRiesz.Impl.ManyBalls
