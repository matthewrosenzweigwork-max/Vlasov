module

public import KineticRiesz.Impl.LaneI.X7gHLSHedbergTwoTerm

set_option autoImplicit false

/-!
# X7g IC.6.2b (steps 2-4): pointwise Hedberg bound in `ℝ≥0∞`

For `4 ≤ d`, `1 < r`, `d < 3 r'` (`r' = r/(r-1)`), `θ = (d-3) r / d` (so `0 < θ < 1`), measurable
`G : Pos d → ℝ≥0∞` and `x`:

  `∫ |x-y|^{-3} G(y) dy ≤ C · (Mg x)^(1-θ) · ‖G‖_r^θ`,

with `Mg = RU1b.maxFn volume G` and one constant `C > 0` depending on `d, r` only.
Edge cases: `Mg x = 0` or `‖G‖_r = 0` force `G = 0` a.e., so both sides vanish; `Mg x = ⊤` or
`‖G‖_r = ⊤` make the right side `⊤`. The finite case uses `hedberg_twoterm` with `ρ = (n/a)^(r/d)`,
`a = Mg x`, `n = ‖G‖_r`.
-/

@[expose] public section

namespace KineticRiesz.Impl.LaneI.X7gHLS

open MeasureTheory Set Metric
open scoped ENNReal

/-- Real identity: `a (n/a)^θ = a^(1-θ) n^θ`. -/
lemma hedberg_pow_core {a n θ : ℝ} (ha : 0 < a) (hn : 0 < n) :
    a * (n / a) ^ θ = a ^ (1 - θ) * n ^ θ := by
  rw [Real.div_rpow hn.le ha.le, Real.rpow_sub ha, Real.rpow_one]
  ring

/-- Real identity: `(n/a)^(θ-1) n = (n/a)^θ a`. -/
lemma hedberg_pow_core' {a n θ : ℝ} (ha : 0 < a) (hn : 0 < n) :
    (n / a) ^ (θ - 1) * n = (n / a) ^ θ * a := by
  have hna : 0 < n / a := div_pos hn ha
  rw [Real.rpow_sub hna, Real.rpow_one]
  field_simp

/-- Real Hedberg sum at the balanced radius `ρ = (n/a)^(r/d)`. -/
lemma hedberg_real_sum {d r a n c1 c2 : ℝ} (hd : 3 < d) (hr : 0 < r) (ha : 0 < a) (hn : 0 < n) :
    c1 * ((n / a) ^ (r / d)) ^ (d - 3) * a + c2 * ((n / a) ^ (r / d)) ^ (-(3 - d + d / r)) * n
      = (c1 + c2) * a ^ (1 - (d - 3) * r / d) * n ^ ((d - 3) * r / d) := by
  have hd0 : 0 < d := by linarith
  have hna : 0 ≤ n / a := (div_pos hn ha).le
  have e1 : ((n / a) ^ (r / d)) ^ (d - 3) = (n / a) ^ ((d - 3) * r / d) := by
    rw [← Real.rpow_mul hna]; congr 1; ring
  have e2 : ((n / a) ^ (r / d)) ^ (-(3 - d + d / r)) = (n / a) ^ ((d - 3) * r / d - 1) := by
    rw [← Real.rpow_mul hna]; congr 1; field_simp; ring
  rw [e1, e2]
  have k1 := hedberg_pow_core (θ := (d - 3) * r / d) ha hn
  have k2 := hedberg_pow_core' (θ := (d - 3) * r / d) ha hn
  linear_combination (c1 + c2) * k1 + c2 * k2

/-- A zero maximal average on every ball forces `G = 0` a.e. -/
lemma maxFn_ae_eq_zero {d : ℕ} {G : KineticRiesz.Pos d → ℝ≥0∞} (hG : Measurable G)
    {x : KineticRiesz.Pos d} (h : KineticRiesz.Impl.LaneI.RU1b.maxFn volume G x = 0) :
    ∀ᵐ y ∂(volume : Measure (KineticRiesz.Pos d)), G y = 0 := by
  have hball : ∀ s : ℝ, 0 < s → ∀ᵐ y ∂(volume : Measure (KineticRiesz.Pos d)),
      y ∈ closedBall x s → G y = 0 := by
    intro s hs
    have h2 : (volume (closedBall x s))⁻¹ * ∫⁻ y in closedBall x s, G y
        ≤ KineticRiesz.Impl.LaneI.RU1b.maxFn volume G x :=
      le_iSup₂ (f := fun t (_ : t ∈ Ioi (0 : ℝ)) =>
        (volume (closedBall x t))⁻¹ * ∫⁻ y in closedBall x t, G y) s hs
    rw [h, nonpos_iff_eq_zero] at h2
    have hpos : (volume (closedBall x s))⁻¹ ≠ 0 := by
      rw [ENNReal.inv_ne_zero]
      exact measure_closedBall_lt_top.ne
    have hint : ∫⁻ y in closedBall x s, G y = 0 := (mul_eq_zero.1 h2).resolve_left hpos
    have hae := (lintegral_eq_zero_iff' hG.aemeasurable).1 hint
    have hae' : ∀ᵐ y ∂(volume.restrict (closedBall x s)), G y = 0 := hae
    exact (ae_restrict_iff' measurableSet_closedBall).1 hae'
  have hall := ae_all_iff.2 (fun n : ℕ => hball ((n : ℝ) + 1) (by positivity))
  refine hall.mono fun y hy => ?_
  obtain ⟨n, hn⟩ := exists_nat_gt (dist y x)
  exact hy n (mem_closedBall.2 (by linarith))

/-- `∫ G^r = 0` (with `r > 0`) forces `G = 0` a.e. -/
lemma ae_eq_zero_of_lintegral_rpow_eq_zero {d : ℕ} {G : KineticRiesz.Pos d → ℝ≥0∞}
    (hG : Measurable G) {r : ℝ} (hr : 0 < r) (h : ∫⁻ y, G y ^ r = 0) :
    ∀ᵐ y ∂(volume : Measure (KineticRiesz.Pos d)), G y = 0 := by
  have h1 := (lintegral_eq_zero_iff' (hG.pow_const r).aemeasurable).1 h
  refine h1.mono fun y hy => ?_
  rcases ENNReal.rpow_eq_zero_iff.1 hy with h2 | h2
  · exact h2.1
  · linarith [h2.2]

/-- If `G = 0` a.e., the Hedberg integral vanishes. -/
lemma lintegral_kernel_mul_eq_zero_of_ae {d : ℕ} (x : KineticRiesz.Pos d)
    {G : KineticRiesz.Pos d → ℝ≥0∞} (h : ∀ᵐ y ∂(volume : Measure (KineticRiesz.Pos d)), G y = 0) :
    ∫⁻ y, ENNReal.ofReal (‖x - y‖ ^ (-3 : ℝ)) * G y = 0 := by
  have h2 : (fun y => ENNReal.ofReal (‖x - y‖ ^ (-3 : ℝ)) * G y) =ᵐ[volume] (fun _ => (0 : ℝ≥0∞)) :=
    h.mono fun y hy => by simp [hy]
  rw [lintegral_congr_ae h2]
  exact lintegral_zero

/-- Finite case of the Hedberg sum, in `ℝ≥0∞` form, at `ρ = (n/a)^(r/d)`. -/
lemma hedberg_finite_step {d r vb c1 K a n : ℝ} (hd : 3 < d) (hr : 0 < r) (hvb : 0 ≤ vb)
    (hc1 : 0 ≤ c1) (hK : 0 ≤ K) (ha : 0 < a) (hn : 0 < n) :
    ENNReal.ofReal vb * ENNReal.ofReal (c1 * ((n / a) ^ (r / d)) ^ (d - 3)) * ENNReal.ofReal a
      + ENNReal.ofReal (K * ((n / a) ^ (r / d)) ^ (-(3 - d + d / r))) * ENNReal.ofReal n
      = ENNReal.ofReal ((vb * c1 + K) * a ^ (1 - (d - 3) * r / d) * n ^ ((d - 3) * r / d)) := by
  have hρ : 0 ≤ (n / a) ^ (r / d) := Real.rpow_nonneg (div_pos hn ha).le _
  have hX : 0 ≤ c1 * ((n / a) ^ (r / d)) ^ (d - 3) := mul_nonneg hc1 (Real.rpow_nonneg hρ _)
  have hY : 0 ≤ K * ((n / a) ^ (r / d)) ^ (-(3 - d + d / r)) :=
    mul_nonneg hK (Real.rpow_nonneg hρ _)
  have hVX : 0 ≤ vb * (c1 * ((n / a) ^ (r / d)) ^ (d - 3)) * a :=
    mul_nonneg (mul_nonneg hvb hX) ha.le
  have hYn : 0 ≤ K * ((n / a) ^ (r / d)) ^ (-(3 - d + d / r)) * n := mul_nonneg hY hn.le
  rw [← ENNReal.ofReal_mul hvb, ← ENNReal.ofReal_mul (mul_nonneg hvb hX),
    ← ENNReal.ofReal_mul hY, ← ENNReal.ofReal_add hVX hYn]
  congr 1
  linear_combination hedberg_real_sum (c1 := vb * c1) (c2 := K) hd hr ha hn

/-- `ℝ≥0∞` form of the right-hand side: `ofReal (C a^p n^q) = ofReal C · a^p · n^q`. -/
lemma ennreal_hedberg_rhs {C a n p q : ℝ} (hC : 0 ≤ C) (ha : 0 ≤ a) (hn : 0 ≤ n) (hp : 0 ≤ p)
    (hq : 0 ≤ q) :
    ENNReal.ofReal (C * a ^ p * n ^ q)
      = ENNReal.ofReal C * (ENNReal.ofReal a) ^ p * (ENNReal.ofReal n) ^ q := by
  rw [ENNReal.ofReal_mul (mul_nonneg hC (Real.rpow_nonneg ha _)), ENNReal.ofReal_mul hC,
    ENNReal.ofReal_rpow_of_nonneg ha hp, ENNReal.ofReal_rpow_of_nonneg hn hq]

/-- Finite edge of the Hedberg bound, with the maximal value `M` and the norm `N` as variables. -/
lemma hedberg_fin_bound {d : ℕ} (hd : 4 ≤ d) {r : ℝ} (hr : 1 < r)
    (hdr : (d : ℝ) < 3 * (r / (r - 1))) (x : KineticRiesz.Pos d) {G : KineticRiesz.Pos d → ℝ≥0∞}
    (hG : Measurable G) {M N : ℝ≥0∞} (hM : KineticRiesz.Impl.LaneI.RU1b.maxFn volume G x = M)
    (hN : (∫⁻ y, G y ^ r) ^ (1 / r) = N) (hM0 : M ≠ 0) (hMt : M ≠ ⊤) (hN0 : N ≠ 0) (hNt : N ≠ ⊤) :
    ∫⁻ y, ENNReal.ofReal (‖x - y‖ ^ (-3 : ℝ)) * G y
      ≤ ENNReal.ofReal (volume.real (ball (0 : KineticRiesz.Pos d) 1) * ((d : ℝ) / ((d : ℝ) - 3))
          + (volume.real (ball (0 : KineticRiesz.Pos d) 1) * (d : ℝ)
            / (3 * (r / (r - 1)) - (d : ℝ))) ^ (1 / (r / (r - 1))))
        * M ^ (1 - ((d : ℝ) - 3) * r / (d : ℝ)) * N ^ (((d : ℝ) - 3) * r / (d : ℝ)) := by
  have hd3 : (3 : ℝ) < d := by exact_mod_cast (show 3 < d by omega)
  have hd0 : (0 : ℝ) < d := by linarith
  have hr0 : 0 < r := by linarith
  have hr1 : 0 < r - 1 := by linarith
  have hdr' : (d : ℝ) * (r - 1) < 3 * r := by
    have h := mul_lt_mul_of_pos_right hdr hr1
    rwa [mul_assoc, div_mul_cancel₀ r hr1.ne'] at h
  have hθ0 : 0 < ((d : ℝ) - 3) * r / (d : ℝ) := div_pos (mul_pos (by linarith) hr0) hd0
  have hθ1 : ((d : ℝ) - 3) * r / (d : ℝ) < 1 := by
    rw [div_lt_one hd0]
    have e : ((d : ℝ) - 3) * r = (d : ℝ) * (r - 1) - 3 * r + (d : ℝ) := by ring
    linarith
  have h1θ : 0 < 1 - ((d : ℝ) - 3) * r / (d : ℝ) := by linarith
  have hvbpos : 0 < volume.real (ball (0 : KineticRiesz.Pos d) 1) := by
    rw [measureReal_def]
    exact ENNReal.toReal_pos (measure_ball_pos volume _ one_pos).ne' measure_ball_lt_top.ne
  have hvbE : volume (ball (0 : KineticRiesz.Pos d) 1)
      = ENNReal.ofReal (volume.real (ball (0 : KineticRiesz.Pos d) 1)) := by
    rw [measureReal_def, ENNReal.ofReal_toReal measure_ball_lt_top.ne]
  have hKpos : 0 < (volume.real (ball (0 : KineticRiesz.Pos d) 1) * (d : ℝ)
      / (3 * (r / (r - 1)) - (d : ℝ))) ^ (1 / (r / (r - 1))) :=
    Real.rpow_pos_of_pos (div_pos (mul_pos hvbpos hd0) (by linarith)) _
  have hc1 : 0 < (d : ℝ) / ((d : ℝ) - 3) := div_pos hd0 (by linarith)
  have hC : 0 ≤ volume.real (ball (0 : KineticRiesz.Pos d) 1) * ((d : ℝ) / ((d : ℝ) - 3))
      + (volume.real (ball (0 : KineticRiesz.Pos d) 1) * (d : ℝ)
        / (3 * (r / (r - 1)) - (d : ℝ))) ^ (1 / (r / (r - 1))) :=
    add_nonneg (mul_nonneg hvbpos.le hc1.le) hKpos.le
  have ha : 0 < M.toReal := ENNReal.toReal_pos hM0 hMt
  have hn : 0 < N.toReal := ENNReal.toReal_pos hN0 hNt
  have hρ : 0 < (N.toReal / M.toReal) ^ (r / (d : ℝ)) := Real.rpow_pos_of_pos (div_pos hn ha) _
  have hT := hedberg_twoterm hd hr hdr x hG hρ
  rw [hvbE, hM, hN] at hT
  refine hT.trans (le_of_eq ?_)
  have hfin := hedberg_finite_step (d := (d : ℝ)) (r := r)
    (vb := volume.real (ball (0 : KineticRiesz.Pos d) 1)) (c1 := (d : ℝ) / ((d : ℝ) - 3))
    (K := (volume.real (ball (0 : KineticRiesz.Pos d) 1) * (d : ℝ)
        / (3 * (r / (r - 1)) - (d : ℝ))) ^ (1 / (r / (r - 1))))
    (a := M.toReal) (n := N.toReal) hd3 hr0 hvbpos.le hc1.le hKpos.le ha hn
  rw [ENNReal.ofReal_toReal hMt, ENNReal.ofReal_toReal hNt] at hfin
  rw [hfin, ennreal_hedberg_rhs hC ha.le hn.le h1θ.le hθ0.le, ENNReal.ofReal_toReal hMt,
    ENNReal.ofReal_toReal hNt]

/-- IC.6.2b: pointwise Hedberg bound, one constant `C > 0` depending on `d, r` only. -/
theorem hedberg_pointwise {d : ℕ} (hd : 4 ≤ d) {r : ℝ} (hr : 1 < r)
    (hdr : (d : ℝ) < 3 * (r / (r - 1))) :
    ∃ C : ℝ, 0 < C ∧ ∀ (x : KineticRiesz.Pos d) {G : KineticRiesz.Pos d → ℝ≥0∞}, Measurable G →
      ∫⁻ y, ENNReal.ofReal (‖x - y‖ ^ (-3 : ℝ)) * G y
        ≤ ENNReal.ofReal C
          * (KineticRiesz.Impl.LaneI.RU1b.maxFn volume G x) ^ (1 - ((d : ℝ) - 3) * r / (d : ℝ))
          * ((∫⁻ y, G y ^ r) ^ (1 / r)) ^ (((d : ℝ) - 3) * r / (d : ℝ)) := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have hd3 : (3 : ℝ) < d := by exact_mod_cast (show 3 < d by omega)
  have hr0 : 0 < r := by linarith
  have hr1 : 0 < r - 1 := by linarith
  have hdr' : (d : ℝ) * (r - 1) < 3 * r := by
    have h := mul_lt_mul_of_pos_right hdr hr1
    rwa [mul_assoc, div_mul_cancel₀ r hr1.ne'] at h
  have hθ0 : 0 < ((d : ℝ) - 3) * r / (d : ℝ) := div_pos (mul_pos (by linarith) hr0) hd0
  have hθ1 : ((d : ℝ) - 3) * r / (d : ℝ) < 1 := by
    rw [div_lt_one hd0]
    have e : ((d : ℝ) - 3) * r = (d : ℝ) * (r - 1) - 3 * r + (d : ℝ) := by ring
    linarith
  have h1θ : 0 < 1 - ((d : ℝ) - 3) * r / (d : ℝ) := by linarith
  have hr'1 : 0 < 1 / r := one_div_pos.2 hr0
  have hvbpos : 0 < volume.real (ball (0 : KineticRiesz.Pos d) 1) := by
    rw [measureReal_def]
    exact ENNReal.toReal_pos (measure_ball_pos volume _ one_pos).ne' measure_ball_lt_top.ne
  have hKpos : 0 < (volume.real (ball (0 : KineticRiesz.Pos d) 1) * (d : ℝ)
      / (3 * (r / (r - 1)) - (d : ℝ))) ^ (1 / (r / (r - 1))) :=
    Real.rpow_pos_of_pos (div_pos (mul_pos hvbpos hd0) (by linarith)) _
  have hc1 : 0 < (d : ℝ) / ((d : ℝ) - 3) := div_pos hd0 (by linarith)
  have hCpos : 0 < volume.real (ball (0 : KineticRiesz.Pos d) 1) * ((d : ℝ) / ((d : ℝ) - 3))
      + (volume.real (ball (0 : KineticRiesz.Pos d) 1) * (d : ℝ)
        / (3 * (r / (r - 1)) - (d : ℝ))) ^ (1 / (r / (r - 1))) :=
    add_pos (mul_pos hvbpos hc1) hKpos
  have hpow_ne : ∀ (z : ℝ≥0∞) (p : ℝ), 0 < p → z ≠ 0 → z ^ p ≠ 0 := by
    intro z p hp hz h
    rcases ENNReal.rpow_eq_zero_iff.1 h with h' | h'
    · exact hz h'.1
    · linarith [h'.2]
  refine ⟨volume.real (ball (0 : KineticRiesz.Pos d) 1) * ((d : ℝ) / ((d : ℝ) - 3))
      + (volume.real (ball (0 : KineticRiesz.Pos d) 1) * (d : ℝ)
        / (3 * (r / (r - 1)) - (d : ℝ))) ^ (1 / (r / (r - 1))), hCpos, fun x G hG => ?_⟩
  by_cases hM0 : KineticRiesz.Impl.LaneI.RU1b.maxFn volume G x = 0
  · rw [lintegral_kernel_mul_eq_zero_of_ae x (maxFn_ae_eq_zero hG hM0)]
    exact zero_le
  by_cases hI0 : (∫⁻ y, G y ^ r) ^ (1 / r) = 0
  · have hI : ∫⁻ y, G y ^ r = 0 := by
      rcases ENNReal.rpow_eq_zero_iff.1 hI0 with h | h
      · exact h.1
      · exact absurd h.2 (not_lt.2 hr'1.le)
    rw [lintegral_kernel_mul_eq_zero_of_ae x (ae_eq_zero_of_lintegral_rpow_eq_zero hG hr0 hI)]
    exact zero_le
  by_cases hMt : KineticRiesz.Impl.LaneI.RU1b.maxFn volume G x = ⊤
  · rw [hMt, ENNReal.top_rpow_of_pos h1θ, ENNReal.mul_top (ENNReal.ofReal_pos.2 hCpos).ne',
      ENNReal.top_mul (hpow_ne _ _ hθ0 hI0)]
    exact le_top
  by_cases hNt : (∫⁻ y, G y ^ r) ^ (1 / r) = ⊤
  · rw [hNt, ENNReal.top_rpow_of_pos hθ0,
      ENNReal.mul_top (mul_ne_zero (ENNReal.ofReal_pos.2 hCpos).ne' (hpow_ne _ _ h1θ hM0))]
    exact le_top
  exact hedberg_fin_bound hd hr hdr x hG rfl rfl hM0 hMt hI0 hNt

end KineticRiesz.Impl.LaneI.X7gHLS
