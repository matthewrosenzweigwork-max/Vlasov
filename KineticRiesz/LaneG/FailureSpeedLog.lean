module

public import KineticRiesz.LaneG.FailureSpeed
public import KineticRiesz.LaneG.GroupOrbit

/-!
# th:failure, sub-chain (v), node Fv4c: the displacement bound of eq:time for `s = 0`

Source l.115-120 (for `s = 0`, with `I = N⁻¹ Σ_i |x_i|²`, the negative part of the interaction
energy is bounded by `C(1 + I)`, so `|I'| ≤ C(1 + I + |H_N|)`) and l.6420-6426 (in the logarithmic
case the moment estimate bounds `sup_{|t-1| ≤ h} N⁻¹ Σ_i |v_i(t)|²`).

With `M = Σ_i |x_i|²`, `K = Σ_i |v_i|²/2`, `G` the conserved energy and coupling `c = λ/N`:
`log r ≤ r²/2` gives `K ≤ G + λ M`, and `|M'| ≤ M + 2K ≤ (1 + 2λ) M + 2 G⁺`. Gronwall on `[-T, T]`
gives `M(t) ≤ (M(0) + 2G⁺/(1+2λ)) e^{(1+2λ)T}`, hence for `[a,b] ⊆ [-T,T]`
`Σ_j |x_j(b) - x_j(a)| ≤ (b - a) √(2 N (G⁺ + λ (M(0) + 2G⁺/(1+2λ)) e^{(1+2λ)T}))`. UNCONDITIONAL.
-/

set_option autoImplicit false

public section
noncomputable section

namespace KineticRiesz.Impl.LaneG.Failure

open Set Filter Topology MeasureTheory KineticRiesz.LaneG

variable {d N : ℕ}

/-- `log r ≤ |x|² + |y|²` for `r = |x - y|`. -/
theorem log_norm_sub_le (x y : Pos d) : Real.log ‖x - y‖ ≤ ‖x‖ ^ 2 + ‖y‖ ^ 2 := by
  have h1 : ‖x - y‖ ≤ ‖x‖ + ‖y‖ := norm_sub_le _ _
  have h2 : ‖x - y‖ ^ 2 ≤ 2 * ‖x‖ ^ 2 + 2 * ‖y‖ ^ 2 := by
    have := pow_le_pow_left₀ (norm_nonneg _) h1 2
    nlinarith [sq_nonneg (‖x‖ - ‖y‖)]
  rcases eq_or_lt_of_le (norm_nonneg (x - y)) with h0 | hpos
  · rw [← h0, Real.log_zero]; positivity
  · have h3 : Real.log ‖x - y‖ ≤ ‖x - y‖ - 1 := Real.log_le_sub_one_of_pos hpos
    nlinarith [sq_nonneg (‖x - y‖ - 1)]

/-- For `s = 0`, `c ≥ 0`: the kinetic part is at most `G + c N M`, `M = Σ_i |x_i|²`. -/
theorem kinetic_le_log (c : ℝ) (hc : 0 ≤ c) (Z : Config d N) :
    ∑ i, ‖(Z i).2‖ ^ 2 / 2 ≤ groupEnergy 0 c Z + c * N * ∑ i, ‖(Z i).1‖ ^ 2 := by
  have hpot : ∀ i j, -KineticRiesz.rieszPotential 0 ((Z i).1 - (Z j).1) ≤
      ‖(Z i).1‖ ^ 2 + ‖(Z j).1‖ ^ 2 := fun i j => by
    simp only [KineticRiesz.rieszPotential, ite_true, neg_neg]
    exact log_norm_sub_le _ _
  have hsum : -∑ i, ∑ j ∈ Finset.univ.filter (· ≠ i),
      KineticRiesz.rieszPotential 0 ((Z i).1 - (Z j).1) ≤ 2 * N * ∑ i, ‖(Z i).1‖ ^ 2 := by
    rw [← Finset.sum_neg_distrib]
    calc ∑ i, -∑ j ∈ Finset.univ.filter (· ≠ i), KineticRiesz.rieszPotential 0 ((Z i).1 - (Z j).1)
        = ∑ i, ∑ j ∈ Finset.univ.filter (· ≠ i), -KineticRiesz.rieszPotential 0 ((Z i).1 - (Z j).1) := by
          simp only [Finset.sum_neg_distrib]
      _ ≤ ∑ i, ∑ j ∈ Finset.univ.filter (· ≠ i), (‖(Z i).1‖ ^ 2 + ‖(Z j).1‖ ^ 2) :=
          Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hpot i j
      _ ≤ ∑ i, ∑ j, (‖(Z i).1‖ ^ 2 + ‖(Z j).1‖ ^ 2) :=
          Finset.sum_le_sum fun i _ => Finset.sum_le_sum_of_subset_of_nonneg
            (Finset.filter_subset _ _) fun j _ _ => by positivity
      _ = 2 * N * ∑ i, ‖(Z i).1‖ ^ 2 := by
          simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            nsmul_eq_mul, ← Finset.mul_sum]
          ring
  unfold groupEnergy
  have := mul_le_mul_of_nonneg_left hsum (by positivity : (0 : ℝ) ≤ c / 2)
  nlinarith

/-- The second moment `M(t) = Σ_i |x_i(t)|²` has derivative `Σ_i 2 ⟪x_i, v_i⟫`. -/
theorem hasDerivAt_moment {F : Config d N → Config d N} (hF : ∀ Z i, (F Z i).1 = (Z i).2)
    {w : ℝ → Config d N} (hw : ∀ t, HasDerivAt w (F (w t)) t) (t : ℝ) :
    HasDerivAt (fun u => ∑ i, ‖(w u i).1‖ ^ 2)
      (∑ i, 2 * inner ℝ (w t i).1 (w t i).2) t := by
  refine HasDerivAt.fun_sum fun i _ => ?_
  have hder : HasDerivAt (fun u => (w u i).1) (w t i).2 t := by
    have h := ((ContinuousLinearMap.fst ℝ (Pos d) (Pos d)).comp
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N => Phase d) i)).hasFDerivAt.comp_hasDerivAt
      t (hw t)
    convert h using 1
    · rfl
    · exact (hF (w t) i).symm
  exact hder.norm_sq

/-- Moment bound for `s = 0` on `[-T, T]` (Gronwall). -/
theorem moment_le_log {lam T : ℝ} (hlam : 0 < lam) (hT : 0 ≤ T) {w : ℝ → Config d N}
    (hw : ∀ t, NoCollision (w t) ∧ HasDerivAt w (odeField 0 lam (w t)) t) :
    ∀ t ∈ Icc (-T) T, ∑ i, ‖(w t i).1‖ ^ 2 ≤
      (∑ i, ‖(w 0 i).1‖ ^ 2 + 2 * max (groupEnergy 0 (lam / N) (w 0)) 0 / (1 + 2 * lam)) *
        Real.exp ((1 + 2 * lam) * T) := by
  have hF : ∀ (Z : Config d N) i, (odeField 0 lam Z i).1 = (Z i).2 := fun _ _ => rfl
  set G := max (groupEnergy 0 (lam / N) (w 0)) 0 with hG
  have hG0 : 0 ≤ G := le_max_right _ _
  have hc : 0 ≤ lam / N := by positivity
  have hcN : lam / N * N ≤ lam := by
    rcases Nat.eq_zero_or_pos N with h | h
    · simp [h]; exact hlam.le
    · rw [div_mul_cancel₀ _ (by exact_mod_cast h.ne')]
  have hK : ∀ t, ∑ i, ‖(w t i).2‖ ^ 2 / 2 ≤ G + lam * ∑ i, ‖(w t i).1‖ ^ 2 := by
    intro t
    have h1 := kinetic_le_log (lam / N) hc (w t)
    rw [groupEnergy_flow hw t] at h1
    have hM : 0 ≤ ∑ i, ‖(w t i).1‖ ^ 2 := by positivity
    have h2 : lam / N * N * ∑ i, ‖(w t i).1‖ ^ 2 ≤ lam * ∑ i, ‖(w t i).1‖ ^ 2 :=
      mul_le_mul_of_nonneg_right hcN hM
    have h3 : groupEnergy 0 (lam / N) (w 0) ≤ G := le_max_left _ _
    linarith
  have hbd : ∀ t ∈ Icc (-T) T, ‖∑ i, 2 * inner ℝ (w t i).1 (w t i).2‖ ≤
      2 * G + (1 + 2 * lam) * ‖∑ i, ‖(w t i).1‖ ^ 2‖ := by
    intro t _
    have hM : 0 ≤ ∑ i, ‖(w t i).1‖ ^ 2 := by positivity
    rw [Real.norm_of_nonneg hM, Real.norm_eq_abs]
    have h1 : |∑ i, 2 * inner ℝ (w t i).1 (w t i).2| ≤
        ∑ i, (‖(w t i).1‖ ^ 2 + ‖(w t i).2‖ ^ 2) := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
      rw [abs_mul, abs_two]
      have := abs_real_inner_le_norm (w t i).1 (w t i).2
      nlinarith [sq_nonneg (‖(w t i).1‖ - ‖(w t i).2‖)]
    have h2 := hK t
    rw [Finset.sum_add_distrib] at h1
    rw [← Finset.sum_div] at h2
    nlinarith
  have hβ : (0 : ℝ) < 1 + 2 * lam := by linarith
  have := norm_le_of_linear_growth (u := fun t => ∑ i, ‖(w t i).1‖ ^ 2) (neg_nonpos.2 hT) hT le_rfl
    le_rfl (by positivity : (0 : ℝ) ≤ 2 * G) hβ
    (fun t _ => (hasDerivAt_moment hF (fun t => (hw t).2) t).hasDerivWithinAt) hbd
  intro t ht
  have h := this t ht
  have hM0 : 0 ≤ ∑ i, ‖(w 0 i).1‖ ^ 2 := by positivity
  have hMt : 0 ≤ ∑ i, ‖(w t i).1‖ ^ 2 := by positivity
  rw [Real.norm_of_nonneg hMt, Real.norm_of_nonneg hM0] at h
  exact h

/-- **Fv4c**: eq:time displacement bound for `s = 0` on `[a,b] ⊆ [-T,T]`. -/
theorem sum_disp_le_log {lam T : ℝ} (hlam : 0 < lam) {w : ℝ → Config d N}
    (hw : ∀ t, NoCollision (w t) ∧ HasDerivAt w (odeField 0 lam (w t)) t) {a b : ℝ} (hab : a ≤ b)
    (hTa : -T ≤ a) (hbT : b ≤ T) :
    ∑ j, ‖(w b j).1 - (w a j).1‖ ≤
      (b - a) * Real.sqrt (2 * N * (max (groupEnergy 0 (lam / N) (w 0)) 0 + lam *
        ((∑ i, ‖(w 0 i).1‖ ^ 2 + 2 * max (groupEnergy 0 (lam / N) (w 0)) 0 / (1 + 2 * lam)) *
          Real.exp ((1 + 2 * lam) * T)))) := by
  have hT : 0 ≤ T := by linarith
  set G := max (groupEnergy 0 (lam / N) (w 0)) 0 with hG
  set Mb := (∑ i, ‖(w 0 i).1‖ ^ 2 + 2 * G / (1 + 2 * lam)) * Real.exp ((1 + 2 * lam) * T) with hMb
  have hF : ∀ (Z : Config d N) i, (odeField 0 lam Z i).1 = (Z i).2 := fun _ _ => rfl
  have hcont : Continuous w := continuous_iff_continuousAt.2 fun t => (hw t).2.continuousAt
  have hvc : ∀ j, Continuous fun t => ‖(w t j).2‖ := fun j =>
    ((continuous_apply j |>.comp hcont).snd).norm
  have hmom := moment_le_log hlam hT hw
  have hc : 0 ≤ lam / N := by positivity
  have hcN : lam / N * N ≤ lam := by
    rcases Nat.eq_zero_or_pos N with h | h
    · simp [h]; exact hlam.le
    · rw [div_mul_cancel₀ _ (by exact_mod_cast h.ne')]
  have hbound : ∀ t ∈ Icc a b, ∑ j, ‖(w t j).2‖ ≤ Real.sqrt (2 * N * (G + lam * Mb)) := by
    intro t ht
    refine (sum_norm_le_sqrt _).trans (Real.sqrt_le_sqrt ?_)
    have h1 := kinetic_le_log (lam / N) hc (w t)
    rw [groupEnergy_flow hw t] at h1
    have hM : 0 ≤ ∑ i, ‖(w t i).1‖ ^ 2 := by positivity
    have h2 : lam / N * N * ∑ i, ‖(w t i).1‖ ^ 2 ≤ lam * Mb :=
      (mul_le_mul_of_nonneg_right hcN hM).trans
        (mul_le_mul_of_nonneg_left (hmom t ⟨by linarith [ht.1], by linarith [ht.2]⟩) hlam.le)
    have h3 : groupEnergy 0 (lam / N) (w 0) ≤ G := le_max_left _ _
    rw [← Finset.sum_div] at h1
    have hN : (0 : ℝ) ≤ N := Nat.cast_nonneg N
    have : ∑ i, ‖(w t i).2‖ ^ 2 ≤ 2 * (G + lam * Mb) := by linarith
    nlinarith
  calc ∑ j, ‖(w b j).1 - (w a j).1‖ ≤ ∑ j, ∫ t in a..b, ‖(w t j).2‖ :=
        Finset.sum_le_sum fun j _ => norm_disp_le_integral hF (fun t => (hw t).2) hab j
    _ = ∫ t in a..b, ∑ j, ‖(w t j).2‖ :=
        (intervalIntegral.integral_finsetSum fun j _ => (hvc j).intervalIntegrable a b).symm
    _ ≤ ∫ _ in a..b, Real.sqrt (2 * N * (G + lam * Mb)) :=
        intervalIntegral.integral_mono_on hab
          ((continuous_finsetSum _ fun j _ => hvc j).intervalIntegrable a b)
          intervalIntegrable_const fun t ht => hbound t ht
    _ = (b - a) * Real.sqrt (2 * N * (G + lam * Mb)) := by
        rw [intervalIntegral.integral_const, smul_eq_mul]

end KineticRiesz.Impl.LaneG.Failure
