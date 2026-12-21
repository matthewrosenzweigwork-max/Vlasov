module

public import KineticRiesz.Impl.LaneC.PropGradientTreeVol

/-!
# S6 (sec:geometry#forest), the triangular change of variables (l.2104-2125)

Abstract form of the source's change of variables on the integrated points `z_n = (x_n, v_n)`,
`n < m`, listed in order of descent. Edge `n` joins the child `n` to its parent, which is either a
fixed root (constant `px n`, `pv n`) or an earlier child `n' < n`. Its constraint is `|D n z| ≤ rad n`,
where `D n z = (x_n - px n) - τ_n (v_n - pv n) + P n z` and the perturbation `P n` has Lipschitz
constant `ε max(H, τ_n)` in the rescaled variables `(x/H, v)`.

The selected outputs (source l.2104-2112) are
- `τ_n ≤ H`: `(D/H, v_n)` (position increment);
- `τ_n > H`, `τ_n ≥ rad_n`: `((x_n - px)/H, D/τ_n)` (child's velocity);
- `H < τ_n < rad_n`: `((x_n - px)/H, v_n)` (constraint omitted).
The unused increments are restricted using `|P| ≤ C₂ τ` and the velocity balls (l.2130-2136).
-/

set_option autoImplicit false

public section
noncomputable section

namespace KineticRiesz.Impl.LaneC.PropGradientAux

open MeasureTheory Set Metric Module KineticRiesz
open scoped ENNReal NNReal

variable {d m : ℕ}

/-- The selected outputs of the source's change of variables. -/
def forestOut (H : ℝ) (τ rad : Fin m → ℝ) (D px : Fin m → (Fin m → Phase d) → Pos d)
    (z : Fin m → Phase d) : Fin m → Phase d := fun n =>
  if τ n ≤ H then (H⁻¹ • D n z, (z n).2)
  else if rad n ≤ τ n then (H⁻¹ • ((z n).1 - px n z), (τ n)⁻¹ • D n z)
  else (H⁻¹ • ((z n).1 - px n z), (z n).2)

/-- The rescaling `(x, v) ↦ (x / H, v)`. -/
@[expose] def unscale (H : ℝ) (z : Fin m → Phase d) : Fin m → Phase d := fun i => (H⁻¹ • (z i).1, (z i).2)

theorem norm_unscale_sub_apply {H : ℝ} (hH : 0 < H) (z z' : Fin m → Phase d) (n : Fin m) :
    ‖unscale H z n - unscale H z' n‖ = max (H⁻¹ * ‖(z n).1 - (z' n).1‖) ‖(z n).2 - (z' n).2‖ := by
  simp only [unscale, Prod.mk_sub_mk, Prod.norm_mk, ← smul_sub, norm_smul, norm_inv,
    Real.norm_eq_abs, abs_of_pos hH]

/-- One step of the triangular estimate: the rescaled increment of child `n` is controlled by the
outputs, the parent's increment `apar` and the perturbation. -/
theorem forest_step {H ε : ℝ} (hH : 0 < H) (hε : 0 ≤ ε) {τ rad : Fin m → ℝ}
    {D px pv : Fin m → (Fin m → Phase d) → Pos d} (n : Fin m) (hτ : 0 ≤ τ n)
    (hlip : ∀ z z' : Fin m → Phase d,
      ‖(D n z - (((z n).1 - px n z) - τ n • ((z n).2 - pv n z))) -
        (D n z' - (((z' n).1 - px n z') - τ n • ((z' n).2 - pv n z')))‖ ≤
        ε * max H (τ n) * ‖unscale H z - unscale H z'‖)
    (z z' : Fin m → Phase d) {apar : ℝ} (hapar : 0 ≤ apar)
    (hpx : ‖px n z - px n z'‖ ≤ H * apar) (hpv : ‖pv n z - pv n z'‖ ≤ apar) :
    ‖unscale H z n - unscale H z' n‖ ≤
      2 * ‖forestOut H τ rad D px z - forestOut H τ rad D px z'‖ + 2 * apar +
        ε * ‖unscale H z - unscale H z'‖ := by
  set O := ‖forestOut H τ rad D px z - forestOut H τ rad D px z'‖ with hO
  set Δ := ‖unscale H z - unscale H z'‖ with hΔ
  have hO0 : 0 ≤ O := norm_nonneg _
  have hΔ0 : 0 ≤ Δ := norm_nonneg _
  have hOn : ‖forestOut H τ rad D px z n - forestOut H τ rad D px z' n‖ ≤ O :=
    norm_le_pi_norm (forestOut H τ rad D px z - forestOut H τ rad D px z') n
  have hO1 : ‖(forestOut H τ rad D px z n).1 - (forestOut H τ rad D px z' n).1‖ ≤ O :=
    (norm_fst_le (forestOut H τ rad D px z n - forestOut H τ rad D px z' n)).trans hOn
  have hO2 : ‖(forestOut H τ rad D px z n).2 - (forestOut H τ rad D px z' n).2‖ ≤ O :=
    (norm_snd_le (forestOut H τ rad D px z n - forestOut H τ rad D px z' n)).trans hOn
  rw [norm_unscale_sub_apply hH]
  set dx := (z n).1 - (z' n).1 with hdx
  set dv := (z n).2 - (z' n).2 with hdv
  set dD := D n z - D n z' with hdD
  set dpx := px n z - px n z' with hdpx
  set dpv := pv n z - pv n z' with hdpv
  set dP := (D n z - (((z n).1 - px n z) - τ n • ((z n).2 - pv n z))) -
        (D n z' - (((z' n).1 - px n z') - τ n • ((z' n).2 - pv n z'))) with hdP
  have hP := hlip z z'
  rw [← hdP] at hP
  have hHi : H⁻¹ * H = 1 := inv_mul_cancel₀ hH.ne'
  have hHi0 : 0 ≤ H⁻¹ := inv_nonneg.2 hH.le
  have epos : 0 ≤ ‖dpx‖ := norm_nonneg _
  -- the increment of the position: `dx = dD + dpx + τ (dv - dpv) - dP`
  have edx : dx = dD + dpx + τ n • (dv - dpv) - dP := by
    simp only [hdx, hdD, hdpx, hdv, hdpv, hdP, smul_sub]; abel
  -- the increment of the velocity (used when `τ > H`): `τ dv = (dx - dpx) + τ dpv - dD + dP`
  have edv : τ n • dv = (dx - dpx) + τ n • dpv - dD + dP := by
    simp only [hdx, hdD, hdpx, hdv, hdpv, hdP, smul_sub]; abel
  unfold forestOut at hO1 hO2
  by_cases hA : τ n ≤ H
  · simp only [hA, ↓reduceIte] at hO1 hO2
    rw [← smul_sub, norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos hH] at hO1
    rw [← hdD] at hO1
    have hmax : max H (τ n) = H := max_eq_left hA
    rw [hmax] at hP
    have hD : ‖dD‖ ≤ H * O := by
      have := mul_le_mul_of_nonneg_left hO1 hH.le
      rwa [← mul_assoc, mul_inv_cancel₀ hH.ne', one_mul] at this
    have hx : ‖dx‖ ≤ H * O + H * apar + H * (O + apar) + ε * H * Δ := by
      rw [edx]
      have h1 : ‖τ n • (dv - dpv)‖ ≤ H * (O + apar) := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hτ]
        exact mul_le_mul hA ((norm_sub_le _ _).trans (add_le_add hO2 hpv)) (norm_nonneg _) hH.le
      calc ‖dD + dpx + τ n • (dv - dpv) - dP‖ ≤ ‖dD‖ + ‖dpx‖ + ‖τ n • (dv - dpv)‖ + ‖dP‖ := by
            refine (norm_sub_le _ _).trans ?_
            gcongr
            exact (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
        _ ≤ _ := by linarith
    refine max_le ?_ (by rw [← hdv] at hO2; linarith [mul_nonneg hε hΔ0])
    have := mul_le_mul_of_nonneg_left hx hHi0
    have e : H⁻¹ * (H * O + H * apar + H * (O + apar) + ε * H * Δ) =
        2 * O + 2 * apar + ε * Δ := by
      field_simp; ring
    linarith
  · have hτH : H < τ n := lt_of_not_ge hA
    have hτ0 : 0 < τ n := hH.trans hτH
    simp only [hA, ↓reduceIte] at hO1 hO2
    have hO1' : H⁻¹ * ‖dx - dpx‖ ≤ O := by
      have e : H⁻¹ • ((z n).1 - px n z) - H⁻¹ • ((z' n).1 - px n z') = H⁻¹ • (dx - dpx) := by
        simp only [hdx, hdpx, ← smul_sub]; congr 1; abel
      split_ifs at hO1 <;>
      · rw [e, norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos hH] at hO1; exact hO1
    have hxdx : ‖dx - dpx‖ ≤ H * O := by
      have := mul_le_mul_of_nonneg_left hO1' hH.le
      rwa [← mul_assoc, mul_inv_cancel₀ hH.ne', one_mul] at this
    have hx : H⁻¹ * ‖dx‖ ≤ O + apar := by
      have h1 : ‖dx‖ ≤ H * O + H * apar := by
        have := norm_sub_le (dx - dpx) (-dpx)
        rw [sub_neg_eq_add, sub_add_cancel, norm_neg] at this
        linarith
      have := mul_le_mul_of_nonneg_left h1 hHi0
      have e : H⁻¹ * (H * O + H * apar) = O + apar := by field_simp
      linarith
    refine max_le (by linarith [mul_nonneg hε hΔ0]) ?_
    by_cases hB : rad n ≤ τ n
    · simp only [hB, ↓reduceIte] at hO2
      rw [← smul_sub, norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos hτ0, ← hdD] at hO2
      have hmax : max H (τ n) = τ n := max_eq_right hτH.le
      rw [hmax] at hP
      have hv : τ n * ‖dv‖ ≤ H * O + τ n * apar + τ n * O + ε * τ n * Δ := by
        have h0 : ‖τ n • dv‖ = τ n * ‖dv‖ := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos hτ0]
        have hD : ‖dD‖ ≤ τ n * O := by
          have := mul_le_mul_of_nonneg_left hO2 hτ0.le
          rwa [← mul_assoc, mul_inv_cancel₀ hτ0.ne', one_mul] at this
        have hpv' : ‖τ n • dpv‖ ≤ τ n * apar := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos hτ0]
          exact mul_le_mul_of_nonneg_left hpv hτ0.le
        rw [← h0, edv]
        calc ‖dx - dpx + τ n • dpv - dD + dP‖ ≤ ‖dx - dpx‖ + ‖τ n • dpv‖ + ‖dD‖ + ‖dP‖ := by
              refine (norm_add_le _ _).trans ?_
              gcongr
              exact (norm_sub_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
          _ ≤ _ := by linarith
      have hHτ : H * O ≤ τ n * O := mul_le_mul_of_nonneg_right hτH.le hO0
      have h2 : τ n * ‖dv‖ ≤ τ n * (2 * O + apar + ε * Δ) := by nlinarith
      have h3 := le_of_mul_le_mul_left h2 hτ0
      nlinarith [mul_nonneg hε hΔ0]
    · simp only [hB, ↓reduceIte] at hO2
      rw [← hdv] at hO2
      linarith [mul_nonneg hε hΔ0]

/-- The triangular change of variables is antilipschitz in the rescaled variables, with constant
`2^(m+2)`, provided `ε 2^(m+1) ≤ 1`. -/
theorem forest_antilip {H ε : ℝ} (hH : 0 < H) (hε : 0 ≤ ε) (hεm : ε * 2 ^ (m + 1) ≤ 1)
    {τ rad : Fin m → ℝ} {D px pv : Fin m → (Fin m → Phase d) → Pos d} (hτ : ∀ n, 0 ≤ τ n)
    (hpar : ∀ n, (∃ a b : Pos d, ∀ z, px n z = a ∧ pv n z = b) ∨
      ∃ n' < n, ∀ z, px n z = (z n').1 ∧ pv n z = (z n').2)
    (hlip : ∀ n, ∀ z z' : Fin m → Phase d,
      ‖(D n z - (((z n).1 - px n z) - τ n • ((z n).2 - pv n z))) -
        (D n z' - (((z' n).1 - px n z') - τ n • ((z' n).2 - pv n z')))‖ ≤
        ε * max H (τ n) * ‖unscale H z - unscale H z'‖)
    (z z' : Fin m → Phase d) :
    ‖unscale H z - unscale H z'‖ ≤
      2 ^ (m + 2) * ‖forestOut H τ rad D px z - forestOut H τ rad D px z'‖ := by
  set O := ‖forestOut H τ rad D px z - forestOut H τ rad D px z'‖ with hO
  set Δ := ‖unscale H z - unscale H z'‖ with hΔ
  have hO0 : 0 ≤ O := norm_nonneg _
  have hΔ0 : 0 ≤ Δ := norm_nonneg _
  set b := 2 * O + ε * Δ with hb
  have hb0 : 0 ≤ b := by positivity
  have ha : ∀ k : ℕ, ∀ n : Fin m, n.val = k →
      ‖unscale H z n - unscale H z' n‖ ≤ (2 ^ (k + 1) - 1) * b := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      intro n hn
      rcases hpar n with ⟨a, c, hac⟩ | ⟨n', hn', hn'e⟩
      · have h := forest_step (rad := rad) hH hε n (hτ n) (hlip n) z z' le_rfl
          (by rw [(hac z).1, (hac z').1, sub_self, norm_zero, mul_zero])
          (by rw [(hac z).2, (hac z').2, sub_self, norm_zero])
        have : (1 : ℝ) ≤ 2 ^ (k + 1) - 1 := by
          have : (2 : ℝ) ≤ 2 ^ (k + 1) := by
            calc (2 : ℝ) = 2 ^ 1 := by norm_num
              _ ≤ 2 ^ (k + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
          linarith
        nlinarith
      · have hk' : n'.val < k := hn ▸ hn'
        have hih := ih n'.val hk' n' rfl
        have hapar0 : 0 ≤ (2 ^ (n'.val + 1) - 1) * b := by
          have : (1 : ℝ) ≤ 2 ^ (n'.val + 1) := one_le_pow₀ (by norm_num)
          nlinarith
        have hn1 := norm_unscale_sub_apply hH z z' n'
        have hpx : ‖px n z - px n z'‖ ≤ H * ((2 ^ (n'.val + 1) - 1) * b) := by
          rw [(hn'e z).1, (hn'e z').1]
          have h1 : H⁻¹ * ‖(z n').1 - (z' n').1‖ ≤ (2 ^ (n'.val + 1) - 1) * b :=
            (le_max_left _ _).trans (hn1 ▸ hih)
          have := mul_le_mul_of_nonneg_left h1 hH.le
          rwa [← mul_assoc, mul_inv_cancel₀ hH.ne', one_mul] at this
        have hpv : ‖pv n z - pv n z'‖ ≤ (2 ^ (n'.val + 1) - 1) * b := by
          rw [(hn'e z).2, (hn'e z').2]
          exact (le_max_right _ _).trans (hn1 ▸ hih)
        have h := forest_step (rad := rad) hH hε n (hτ n) (hlip n) z z' hapar0 hpx hpv
        have hpow : (2 : ℝ) ^ (n'.val + 1) ≤ 2 ^ k := pow_le_pow_right₀ (by norm_num) (by omega)
        have e : (2 : ℝ) ^ (k + 1) = 2 * 2 ^ k := by ring
        rw [e]
        nlinarith
  have hall : ∀ n : Fin m, ‖unscale H z n - unscale H z' n‖ ≤ 2 ^ m * b := by
    intro n
    refine (ha n.val n rfl).trans ?_
    have : (2 : ℝ) ^ (n.val + 1) ≤ 2 ^ m := pow_le_pow_right₀ (by norm_num) (by omega)
    nlinarith
  have hΔle : Δ ≤ 2 ^ m * b := (pi_norm_le_iff_of_nonneg (by positivity)).2 hall
  have e1 : (2 : ℝ) ^ (m + 1) = 2 * 2 ^ m := by ring
  have e2 : (2 : ℝ) ^ (m + 2) = 4 * 2 ^ m := by ring
  rw [e1] at hεm
  rw [e2]
  have h2m : 0 < (2 : ℝ) ^ m := by positivity
  nlinarith [mul_nonneg hε hΔ0]

/-- Real inequality behind the volume count of one edge (l.2130-2136): in all three cases the
product `H ρ₁ ρ₂` of the rescaling and the two output radii is at most `(3 + C₂) rad`. -/
theorem box_factor {H τ rad C₂ : ℝ} (hH : 0 < H) (hτ : 0 ≤ τ) (hrad : 0 < rad) (hC₂ : 0 ≤ C₂) :
    0 ≤ H * (if τ ≤ H then rad / H else (rad + (C₂ + 2) * τ) / H) *
        (if τ ≤ H then 1 else if rad ≤ τ then rad / τ else 1) ∧
    H * (if τ ≤ H then rad / H else (rad + (C₂ + 2) * τ) / H) *
        (if τ ≤ H then 1 else if rad ≤ τ then rad / τ else 1) ≤ (3 + C₂) * rad := by
  by_cases hA : τ ≤ H
  · simp only [hA, ↓reduceIte, mul_one]
    rw [mul_div_cancel₀ _ hH.ne']
    exact ⟨hrad.le, by nlinarith⟩
  · have hτ0 : 0 < τ := lt_of_lt_of_le hH (le_of_lt (lt_of_not_ge hA))
    simp only [hA, ↓reduceIte]
    rw [mul_div_cancel₀ _ hH.ne']
    by_cases hB : rad ≤ τ
    · simp only [hB, ↓reduceIte]
      refine ⟨by positivity, ?_⟩
      rw [mul_div_assoc', div_le_iff₀ hτ0]
      nlinarith
    · simp only [hB, ↓reduceIte, mul_one]
      have : τ < rad := lt_of_not_ge hB
      exact ⟨by positivity, by nlinarith⟩

/-- **The volume count of the forest change of variables** (l.2104-2136), uniform in everything
except `d` and `m`: the set where all constraints hold and the integrated velocities lie in unit
balls around `vc` has volume at most `∏_n A (3 + C₂)^d rad_n^d`. -/
theorem forest_vol (d m : ℕ) : ∃ A : ℝ, 0 < A ∧ ∀ {H ε C₂ : ℝ} {τ rad : Fin m → ℝ}
    {D px pv : Fin m → (Fin m → Phase d) → Pos d} (vc vcp : Fin m → Pos d),
    0 < H → 0 ≤ ε → ε * 2 ^ (m + 1) ≤ 1 → 0 ≤ C₂ → (∀ n, 0 ≤ τ n) → (∀ n, 0 < rad n) →
    (∀ n, (∃ a b : Pos d, ∀ z, px n z = a ∧ pv n z = b) ∨
      ∃ n' < n, ∀ z, px n z = (z n').1 ∧ pv n z = (z n').2) →
    (∀ n, ∀ z z' : Fin m → Phase d,
      ‖(D n z - (((z n).1 - px n z) - τ n • ((z n).2 - pv n z))) -
        (D n z' - (((z' n).1 - px n z') - τ n • ((z' n).2 - pv n z')))‖ ≤
        ε * max H (τ n) * ‖unscale H z - unscale H z'‖) →
    (∀ n, H < τ n → ∀ z : Fin m → Phase d,
      ‖D n z - (((z n).1 - px n z) - τ n • ((z n).2 - pv n z))‖ ≤ C₂ * τ n) →
    (∀ n (z : Fin m → Phase d), (∀ i, ‖(z i).2 - vc i‖ ≤ 1) → ‖pv n z - vcp n‖ ≤ 1) →
    volume {z : Fin m → Phase d | (∀ n, ‖D n z‖ ≤ rad n) ∧ ∀ i, ‖(z i).2 - vc i‖ ≤ 1} ≤
      ∏ n, ENNReal.ofReal (A * (3 + C₂) ^ d * rad n ^ d) := by
  have hHaar1 : (volume : Measure (Phase d)).IsAddHaarMeasure := by
    rw [Measure.volume_eq_prod]; infer_instance
  have hHaar : (volume : Measure (Fin m → Phase d)).IsAddHaarMeasure := by
    rw [volume_pi]; exact Measure.pi.isAddHaarMeasure _
  obtain ⟨A₀, hA₀⟩ := vol_preimage_antilip (volume : Measure (Fin m → Phase d))
  set K : ℝ≥0 := 2 ^ (m + 2) with hK
  set Bc : ℝ := (volume (closedBall (0 : Pos d) 1)).toReal with hBc
  have hBcE : volume (closedBall (0 : Pos d) 1) = ENNReal.ofReal Bc :=
    (ENNReal.ofReal_toReal measure_closedBall_lt_top.ne).symm
  have hBc0 : 0 ≤ Bc := ENNReal.toReal_nonneg
  set A : ℝ := ((A₀ * K : ℝ≥0) : ℝ) ^ (d + d) * Bc ^ 2 + 1 with hAdef
  refine ⟨A, by positivity, ?_⟩
  intro H ε C₂ τ rad D px pv vc vcp hH hε hεm hC₂ hτ hrad hpar hlip habs hvcp
  -- rescaled map and its antilipschitz property
  set resc : (Fin m → Phase d) → (Fin m → Phase d) := fun z i => (H • (z i).1, (z i).2) with hresc
  have hunres : ∀ z, unscale H (resc z) = z := by
    intro z; funext i
    simp only [unscale, hresc, smul_smul, inv_mul_cancel₀ hH.ne', one_smul]
  have hresun : ∀ z, resc (unscale H z) = z := by
    intro z; funext i
    simp only [unscale, hresc, smul_smul, mul_inv_cancel₀ hH.ne', one_smul]
  set Ψ := fun z => forestOut H τ rad D px (resc z) with hΨ
  have hΨa : AntilipschitzWith K Ψ := by
    refine AntilipschitzWith.of_le_mul_dist fun z z' => ?_
    rw [dist_eq_norm, dist_eq_norm, hK]
    have := forest_antilip (rad := rad) hH hε hεm hτ hpar hlip (resc z) (resc z')
    rw [hunres, hunres] at this
    simpa using this
  -- the box of outputs
  set c1 : Fin m → Pos d := fun n => if τ n ≤ H then 0 else H⁻¹ • (τ n • (vc n - vcp n)) with hc1
  set ρ1 : Fin m → ℝ := fun n => if τ n ≤ H then rad n / H else (rad n + (C₂ + 2) * τ n) / H
    with hρ1
  set c2 : Fin m → Pos d := fun n => if τ n ≤ H then vc n else if rad n ≤ τ n then 0 else vc n
    with hc2
  set ρ2 : Fin m → ℝ := fun n => if τ n ≤ H then 1 else if rad n ≤ τ n then rad n / τ n else 1
    with hρ2
  have hρ10 : ∀ n, 0 ≤ ρ1 n := by
    intro n; simp only [hρ1]; split_ifs <;> have := hrad n <;> have := hτ n <;> positivity
  have hρ20 : ∀ n, 0 ≤ ρ2 n := by
    intro n; simp only [hρ2]; split_ifs <;> have := hrad n <;> have := hτ n <;> positivity
  set Box : Set (Fin m → Phase d) :=
    univ.pi fun n => closedBall (c1 n) (ρ1 n) ×ˢ closedBall (c2 n) (ρ2 n) with hBox
  have hsub : {z : Fin m → Phase d | (∀ n, ‖D n z‖ ≤ rad n) ∧ ∀ i, ‖(z i).2 - vc i‖ ≤ 1} ⊆
      (unscale H) ⁻¹' (Ψ ⁻¹' Box) := by
    rintro z ⟨hD, hv⟩
    simp only [mem_preimage, hΨ, hresun, hBox, mem_pi, mem_univ, true_implies, mem_prod,
      mem_closedBall, dist_eq_norm]
    intro n
    have hHi : 0 < H⁻¹ := inv_pos.2 hH
    have hpvn := hvcp n z hv
    -- the restriction of the unused increment (used when `τ n > H`)
    have hinc : H < τ n → ‖((z n).1 - px n z) - τ n • (vc n - vcp n)‖ ≤ rad n + (C₂ + 2) * τ n := by
      intro hτH
      have hP := habs n hτH z
      have e : ((z n).1 - px n z) - τ n • (vc n - vcp n) =
          D n z - (D n z - (((z n).1 - px n z) - τ n • ((z n).2 - pv n z))) +
            τ n • (((z n).2 - vc n) - (pv n z - vcp n)) := by
        simp only [smul_sub]; abel
      rw [e]
      have h3 : ‖τ n • (((z n).2 - vc n) - (pv n z - vcp n))‖ ≤ τ n * 2 := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hτ n)]
        refine mul_le_mul_of_nonneg_left ?_ (hτ n)
        refine (norm_sub_le _ _).trans ?_
        linarith [hv n]
      calc ‖D n z - (D n z - (((z n).1 - px n z) - τ n • ((z n).2 - pv n z))) +
            τ n • (((z n).2 - vc n) - (pv n z - vcp n))‖
          ≤ ‖D n z‖ + ‖D n z - (((z n).1 - px n z) - τ n • ((z n).2 - pv n z))‖ +
            ‖τ n • (((z n).2 - vc n) - (pv n z - vcp n))‖ :=
            (norm_add_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)
        _ ≤ _ := by linarith [hD n]
    have hfirst : H < τ n → ‖H⁻¹ • ((z n).1 - px n z) - H⁻¹ • (τ n • (vc n - vcp n))‖ ≤
        (rad n + (C₂ + 2) * τ n) / H := by
      intro hτH
      rw [← smul_sub, norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos hH, inv_mul_eq_div]
      exact div_le_div_of_nonneg_right (hinc hτH) hH.le
    by_cases hA : τ n ≤ H
    · simp only [forestOut, hc1, hρ1, hc2, hρ2, hA, ↓reduceIte, sub_zero]
      refine ⟨?_, hv n⟩
      rw [norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos hH, inv_mul_eq_div]
      exact div_le_div_of_nonneg_right (hD n) hH.le
    · have hτH : H < τ n := lt_of_not_ge hA
      have hτ0 : 0 < τ n := hH.trans hτH
      by_cases hB : rad n ≤ τ n
      · simp only [forestOut, hc1, hρ1, hc2, hρ2, hA, hB, ↓reduceIte, sub_zero]
        refine ⟨hfirst hτH, ?_⟩
        rw [norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos hτ0, inv_mul_eq_div]
        exact div_le_div_of_nonneg_right (hD n) hτ0.le
      · simp only [forestOut, hc1, hρ1, hc2, hρ2, hA, hB, ↓reduceIte]
        exact ⟨hfirst hτH, hv n⟩
  -- volume of the box
  have hball : ∀ (c : Pos d) {r : ℝ}, 0 ≤ r →
      volume (closedBall c r) = ENNReal.ofReal (r ^ d) * ENNReal.ofReal Bc := by
    intro c r hr
    have := Measure.addHaar_closedBall_mul (volume : Measure (Pos d)) c hr zero_le_one
    rw [mul_one, finrank_euclideanSpace_fin] at this
    rw [this, hBcE]
  have hvolBox : volume Box = ∏ n, ENNReal.ofReal (ρ1 n ^ d) * ENNReal.ofReal Bc *
      (ENNReal.ofReal (ρ2 n ^ d) * ENNReal.ofReal Bc) := by
    rw [hBox, volume_pi, Measure.pi_pi]
    simp only [Measure.volume_eq_prod, Measure.prod_prod]
    refine Finset.prod_congr rfl fun n _ => ?_
    rw [hball _ (hρ10 n), hball _ (hρ20 n)]
  have hfin : finrank ℝ (Fin m → Phase d) = m * (d + d) := by
    rw [Module.finrank_pi_fintype]
    simp only [Module.finrank_prod, finrank_euclideanSpace_fin, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, smul_eq_mul]
  have hstep := measure_mono (μ := volume) hsub
  have hun : (unscale H : (Fin m → Phase d) → (Fin m → Phase d)) =
      fun z i => (H⁻¹ • (z i).1, (z i).2) := rfl
  rw [hun, vol_preimage_unscale hH, Fintype.card_fin] at hstep
  have hΨvol := hA₀ hΨa Box
  rw [hfin, hvolBox] at hΨvol
  refine hstep.trans ?_
  calc ENNReal.ofReal (H ^ d) ^ m * volume (Ψ ⁻¹' Box)
      ≤ ENNReal.ofReal (H ^ d) ^ m * (((A₀ * K : ℝ≥0) : ℝ≥0∞) ^ (m * (d + d)) *
          ∏ n, ENNReal.ofReal (ρ1 n ^ d) * ENNReal.ofReal Bc *
            (ENNReal.ofReal (ρ2 n ^ d) * ENNReal.ofReal Bc)) := by gcongr
    _ = ∏ n, (ENNReal.ofReal (H ^ d) * ((A₀ * K : ℝ≥0) : ℝ≥0∞) ^ (d + d) *
          (ENNReal.ofReal (ρ1 n ^ d) * ENNReal.ofReal Bc *
            (ENNReal.ofReal (ρ2 n ^ d) * ENNReal.ofReal Bc))) := by
      rw [show (((A₀ * K : ℝ≥0) : ℝ≥0∞) ^ (m * (d + d))) =
          (((A₀ * K : ℝ≥0) : ℝ≥0∞) ^ (d + d)) ^ m by rw [← pow_mul, Nat.mul_comm (d + d) m]]
      simp only [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      ring
    _ ≤ _ := by
      refine Finset.prod_le_prod' fun n _ => ?_
      obtain ⟨h0, h1⟩ := box_factor (H := H) (τ := τ n) (rad := rad n) (C₂ := C₂) hH (hτ n)
        (hrad n) hC₂
      have hKe : ((A₀ * K : ℝ≥0) : ℝ≥0∞) ^ (d + d) =
          ENNReal.ofReal (((A₀ * K : ℝ≥0) : ℝ) ^ (d + d)) := by
        rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_pow (NNReal.coe_nonneg _)]
      have hρ1n := hρ10 n
      have hρ2n := hρ20 n
      have hHd : 0 ≤ H ^ d := by positivity
      rw [hKe, ← ENNReal.ofReal_mul hHd, ← ENNReal.ofReal_mul (pow_nonneg hρ1n _),
        ← ENNReal.ofReal_mul (pow_nonneg hρ2n _), ← ENNReal.ofReal_mul (by positivity),
        ← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      have hprod : H ^ d * ρ1 n ^ d * ρ2 n ^ d ≤ (3 + C₂) ^ d * rad n ^ d := by
        rw [← mul_pow, ← mul_pow, ← mul_pow]
        exact pow_le_pow_left₀ h0 h1 d
      have hX : 0 ≤ ((A₀ * K : ℝ≥0) : ℝ) ^ (d + d) := by positivity
      have hrd : 0 ≤ (3 + C₂) ^ d * rad n ^ d := by have := hrad n; positivity
      calc H ^ d * ((A₀ * K : ℝ≥0) : ℝ) ^ (d + d) * (ρ1 n ^ d * Bc * (ρ2 n ^ d * Bc))
          = ((A₀ * K : ℝ≥0) : ℝ) ^ (d + d) * Bc ^ 2 * (H ^ d * ρ1 n ^ d * ρ2 n ^ d) := by ring
        _ ≤ ((A₀ * K : ℝ≥0) : ℝ) ^ (d + d) * Bc ^ 2 * ((3 + C₂) ^ d * rad n ^ d) :=
          mul_le_mul_of_nonneg_left hprod (by positivity)
        _ ≤ A * ((3 + C₂) ^ d * rad n ^ d) := by
          refine mul_le_mul_of_nonneg_right ?_ hrd
          rw [hAdef]; linarith
        _ = A * (3 + C₂) ^ d * rad n ^ d := by ring

end KineticRiesz.Impl.LaneC.PropGradientAux
