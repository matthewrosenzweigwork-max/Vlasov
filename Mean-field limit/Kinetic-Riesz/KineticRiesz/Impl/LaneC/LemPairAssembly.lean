module

public import KineticRiesz.Impl.LaneC.LemPairL2
public import KineticRiesz.Impl.LaneC.LemPairPath
public import KineticRiesz.Impl.LaneA.ForceC1
public import KineticRiesz.Impl.LaneB.ScoreBounds
public import KineticRiesz.Impl.LaneB.Vacuum

/-!
# lem:pair: assembly of eq:B2, eq:rows and the supremum bound at one time (l.1350-1405)
-/

set_option autoImplicit false

public section

open Set Filter Topology MeasureTheory Metric
open scoped NNReal ENNReal ContDiff

namespace KineticRiesz.Impl.LaneC.LemPairAux

open KineticRiesz KineticRiesz.Exponents KineticRiesz.LaneC.Sec2 KineticRiesz.Impl.LaneC.PairFlow

variable {d : ℕ}

theorem occBnd_le (hd : 2 ≤ d) {r h Cw Me M1 : ℝ} (A : ℝ≥0) (hr : 0 ≤ r) (hh : 0 ≤ h)
    (hCw : 0 ≤ Cw) (hMe : 0 ≤ Me) (hM1 : 0 ≤ M1) :
    occBnd d r h Cw Me M1 A ≤ ENNReal.ofReal (12 * Cw * ((A : ℝ) * 4) ^ (d + d) * 2 ^ d *
      (volume (ball (0 : Pos d) 1)).toReal *
      (Me * (∫⁻ W in ball (0 : Pos d) 1, ENNReal.ofReal (‖W‖ ^ (-1 : ℝ))).toReal + M1) *
      r ^ (d + 1) * h) := by
  have hne := occBnd_ne_top hd r h Cw Me M1 A
  have hI := lintegral_ball_rpow_lt_top (d := d) (by omega) (b' := 1)
    (by exact_mod_cast (show 1 < d by omega))
  rw [← ENNReal.ofReal_toReal hne]
  refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
  unfold occBnd
  rw [Measure.addHaar_closedBall _ _ (by positivity), finrank_euclideanSpace_fin]
  simp only [ENNReal.toReal_mul, ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hI.ne)
    ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal', ENNReal.toReal_pow, ENNReal.coe_toReal,
    NNReal.coe_mul, NNReal.coe_ofNat]
  rw [max_eq_left (by positivity), max_eq_left hh, max_eq_left hCw, max_eq_left (by positivity),
    max_eq_left hMe, max_eq_left hM1]
  ring

/-- `r^{-(1+s)} r^{(d+1)/2} ≤ r^{x_*}` for `s ≤ α - 1`, `0 < r ≤ 1`. -/
theorem rpow_rows_le {e s r : ℝ} (hs : s ≤ alpha d e - 1) (hr : 0 < r) (hr1 : r ≤ 1) :
    r ^ (-(1 + s)) * Real.sqrt (r ^ (d + 1)) ≤ r ^ xStar e := by
  have hsq : Real.sqrt (r ^ (d + 1)) = r ^ (((d : ℝ) + 1) / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hr.le]; push_cast; ring_nf
  rw [hsq, ← Real.rpow_add hr]
  refine Real.rpow_le_rpow_of_exponent_ge hr hr1 ?_
  unfold xStar; unfold alpha at hs; linarith

/-- `r · r^{-(1+s)} ≤ r^{1-α}` for `s ≤ α - 1`, `0 < r ≤ 1`. -/
theorem rpow_sup_le {e s r : ℝ} (hs : s ≤ alpha d e - 1) (hr : 0 < r) (hr1 : r ≤ 1) :
    r * r ^ (-(1 + s)) ≤ r ^ (1 - alpha d e) := by
  rw [show r * r ^ (-(1 + s)) = r ^ (1 + -(1 + s)) by rw [Real.rpow_add hr, Real.rpow_one]]
  exact Real.rpow_le_rpow_of_exponent_ge hr hr1 (by linarith)

theorem kernelBounds_nonneg (hd : 2 ≤ d) {s CK : ℝ} {K : Pos d → Pos d}
    (hK : KernelBounds s CK K) : 0 ≤ CK := by
  have hK0 := hK 0 (Nat.zero_le _)
  let e : Pos d := EuclideanSpace.single ⟨0, by omega⟩ 1
  have he : ‖e‖ = 1 := by simp [e]
  exact (norm_nonneg _).trans (by simpa using hK0.2 e he.ge)

theorem pairG_unif_le (hd : 2 ≤ d) {K : Pos d → Pos d} {χ : Pos d → ℝ} {ψ : ℝ → ℝ}
    {s CK CS' r b lam : ℝ} {g a : Phase d → ℝ} (hs0 : 0 ≤ s) (hK : KernelBounds s CK K)
    (hχ : IsRadialCutoff χ) (hr : 0 < r) (hr12 : r ≤ 1 / 2) (hb : 0 < b) (hCS0 : 0 ≤ CS')
    (ha0 : ∀ z, 0 ≤ a z) (hS : ∀ z, ‖ψ (a z / b) • velScore g z‖ ≤ CS' * (a z + b)⁻¹)
    (c : Bool) (z₁ z₂ : Phase d) :
    |pairG K χ ψ r b lam c g a z₁ z₂| ≤ CK * 2 ^ (1 + s) * r ^ (-(1 + s)) * (CS' * b⁻¹) := by
  have hCK := kernelBounds_nonneg hd hK
  refine (pairG_abs_le hχ ψ r b lam c g a z₁ z₂).trans ?_
  have hKr := Kr_norm_le hd hs0 hK hχ hr hr12 (z₁.1 - z₂.1)
  have hI1 : (closedBall (0 : Pos d) (2 * r)).indicator (1 : Pos d → ℝ) (z₁.1 - z₂.1) ≤ 1 := by
    by_cases hm : z₁.1 - z₂.1 ∈ closedBall (0 : Pos d) (2 * r)
    · simp [indicator_of_mem hm]
    · simp [indicator_of_notMem hm]
  have hc : 0 ≤ CK * 2 ^ (1 + s) * r ^ (-(1 + s)) := by positivity
  have hKr' : ‖Kr K χ r (z₁.1 - z₂.1)‖ ≤ CK * 2 ^ (1 + s) * r ^ (-(1 + s)) :=
    hKr.trans (mul_le_of_le_one_right hc hI1)
  have hσ : (a z₁ + b)⁻¹ ≤ b⁻¹ := inv_anti₀ hb (by linarith [ha0 z₁])
  exact mul_le_mul hKr' ((hS z₁).trans (mul_le_mul_of_nonneg_left hσ hCS0))
    (norm_nonneg _) hc

theorem pair_drift_bound {K : Pos d → Pos d} {χ : Pos d → ℝ} {f : ℝ → Phase d → ℝ} {N : ℕ}
    {R u₀ t h b lam E : ℝ} {CF : ℝ≥0} {P : Phase d × Phase d → ℝ → Phase d × Phase d}
    (hP : IsPairPath K χ f N R u₀ t P)
    (hFB : ∀ u ∈ Icc u₀ t, ∀ x, ‖vlasovForce K (f u) x‖ ≤ CF)
    (hE : ∀ y, ‖((N : ℝ) - 1)⁻¹ • KR K χ R y‖ ≤ E) (hh1 : h ≤ 1) (hth : t - u₀ ≤ h)
    (hEh : E * h ≤ lam) (hlb : lam ≤ b) (hb1 : b ≤ 1) :
    ∀ u ∈ Icc u₀ t, ∀ zz : Phase d × Phase d,
      ‖((P zz u).1.2 - (P zz u).2.2) - (zz.1.2 - zz.2.2)‖ ≤ 2 * ((CF : ℝ) + 1) := by
  intro u hu zz
  have hE0 : 0 ≤ E := (norm_nonneg _).trans (hE 0)
  have hPF : ∀ s' ∈ Icc u₀ t, ∀ X, ‖pairForce K χ f N R s' X‖ ≤ CF + E := by
    intro s' hs' X
    refine norm_prod_le_iff.2 ⟨?_, ?_⟩
    · exact (norm_add_le _ _).trans (add_le_add (hFB s' hs' _) (hE _))
    · exact (norm_add_le _ _).trans (add_le_add (hFB s' hs' _) (hE _))
  refine (pairPath_drift hP hPF zz hu).trans ?_
  have htu : t - u ≤ h := by linarith [hu.1]
  have htu0 : 0 ≤ t - u := by linarith [hu.2]
  have h1 : (CF : ℝ) * (t - u) ≤ CF := by
    have := mul_le_mul_of_nonneg_left (htu.trans hh1) (NNReal.coe_nonneg CF); linarith
  have h2 : E * (t - u) ≤ 1 := (mul_le_mul_of_nonneg_left htu hE0).trans
    (hEh.trans (hlb.trans hb1))
  have e : 2 * ((CF : ℝ) + E) * (t - u) = 2 * ((CF : ℝ) * (t - u) + E * (t - u)) := by ring
  rw [e]; linarith

theorem weight_sigma_le {g a sw : Phase d → ℝ} {b Cg Cw : ℝ} (hb : 0 < b) (ha0 : ∀ z, 0 ≤ a z)
    (hpos : ∀ z, 0 < a z ↔ 0 < g z) (hgn : ∀ z, 0 ≤ g z)
    (h1 : ∀ z, g z * KineticRiesz.Impl.LaneB.Vacuum.sigmaOf a g z ^ 2 ≤ Cg * sw z)
    (hsw : ∀ z, 0 ≤ sw z) (hCg : Cg ≤ Cw) (hCw0 : 0 ≤ Cw) (z : Phase d) :
    ENNReal.ofReal (g z) * ENNReal.ofReal ((a z + b)⁻¹) ^ (2 : ℝ) ≤
      ENNReal.ofReal (Cw * sw z) := by
  have hσ0 : 0 ≤ (a z + b)⁻¹ := inv_nonneg.2 (by linarith [ha0 z])
  rw [ENNReal.ofReal_rpow_of_nonneg hσ0 (by norm_num), ← ENNReal.ofReal_mul (hgn z)]
  refine ENNReal.ofReal_le_ofReal ?_
  by_cases hfz : 0 < g z
  · have haz : 0 < a z := (hpos z).2 hfz
    have h1' := h1 z
    simp only [KineticRiesz.Impl.LaneB.Vacuum.sigmaOf, hfz, if_true] at h1'
    have h2 : (a z + b)⁻¹ ^ (2 : ℝ) ≤ (a z)⁻¹ ^ 2 := by
      rw [Real.rpow_two]
      exact pow_le_pow_left₀ hσ0 (inv_anti₀ haz (by linarith)) 2
    calc g z * (a z + b)⁻¹ ^ (2 : ℝ) ≤ g z * (a z)⁻¹ ^ 2 := mul_le_mul_of_nonneg_left h2 hfz.le
      _ ≤ Cg * sw z := h1'
      _ ≤ Cw * sw z := mul_le_mul_of_nonneg_right hCg (hsw z)
  · have : g z = 0 := le_antisymm (not_lt.1 hfz) (hgn z)
    rw [this, zero_mul]; exact mul_nonneg hCw0 (hsw z)

theorem small_eight {L LR : ℝ≥0} {N : ℕ} {h u₀ t : ℝ} (hN : 2 ≤ N) (hut : u₀ ≤ t)
    (hth : t - u₀ ≤ h) (hsmall : ((L : ℝ) + 2 * (((N : ℝ) - 1)⁻¹ * LR)) * h ^ 2 ≤ 1 / 32) :
    ((L : ℝ) + 2 * (((N : ℝ) - 1)⁻¹ * LR)) * (t - u₀) ^ 2 ≤ 1 / 8 := by
  have hN1 : (1 : ℝ) ≤ (N : ℝ) - 1 := by
    have : (2 : ℝ) ≤ N := by exact_mod_cast hN
    linarith
  have hΛ : 0 ≤ (L : ℝ) + 2 * (((N : ℝ) - 1)⁻¹ * LR) := by
    have : 0 ≤ ((N : ℝ) - 1)⁻¹ := inv_nonneg.2 (by linarith)
    positivity
  have : (t - u₀) ^ 2 ≤ h ^ 2 := pow_le_pow_left₀ (by linarith) hth 2
  nlinarith [mul_le_mul_of_nonneg_left this hΛ]

theorem arith_two {A B C r q : ℝ} (hA : 0 ≤ A) (hC : 0 ≤ C) (hr : 0 ≤ r) (hq : 0 ≤ q) :
    B * r * q + B * r * q ≤ (A + 2 * B + C) * r * q := by
  have e : (A + 2 * B + C) * r * q = (B * r * q + B * r * q) + (A * (r * q) + C * (r * q)) := by
    ring
  rw [e]
  have h1 : 0 ≤ A * (r * q) := mul_nonneg hA (mul_nonneg hr hq)
  have h2 : 0 ≤ C * (r * q) := mul_nonneg hC (mul_nonneg hr hq)
  linarith

theorem arith_rows {A B C S r q : ℝ} (hB : 0 ≤ B) (hC : 0 ≤ C) (hS : 0 ≤ S) (hr : 0 ≤ r)
    (hq : 0 ≤ q) : S * (A * r * q) + 2 * S * (A * r * q) ≤ (3 * A + B + C) * S * r * q := by
  have e : (3 * A + B + C) * S * r * q =
      (S * (A * r * q) + 2 * S * (A * r * q)) + (B * (S * (r * q)) + C * (S * (r * q))) := by ring
  rw [e]
  have h0 : 0 ≤ S * (r * q) := mul_nonneg hS (mul_nonneg hr hq)
  have h1 : 0 ≤ B * (S * (r * q)) := mul_nonneg hB h0
  have h2 : 0 ≤ C * (S * (r * q)) := mul_nonneg hC h0
  linarith

theorem arith_sup {A B Y x : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (hx : 0 ≤ x) :
    12 * Y * x ≤ (A + B + 12 * Y) * x := by
  have e : (A + B + 12 * Y) * x = 12 * Y * x + (A * x + B * x) := by ring
  rw [e]
  have h1 : 0 ≤ A * x := mul_nonneg hA hx
  have h2 : 0 ≤ B * x := mul_nonneg hB hx
  linarith

/-- Conversion of the abstract `L²` bounds of `pair_L2_generic` into the frozen shapes of eq:B2
and eq:rows. -/
theorem pair_finish {μ : Measure (Phase d)} {FB FA : Phase d × Phase d → ℝ} {σ : Phase d → ℝ}
    {Bnd : ℝ≥0∞} {Mr Mc K₀ C₂' Y r h s e : ℝ} (hsα : s ≤ alpha d e - 1) (hr : 0 < r)
    (hr1 : r ≤ 1) (hh : 0 < h) (hMr : Mr = Mc * r ^ (-(1 + s))) (hMc0 : 0 ≤ Mc) (hK₀0 : 0 ≤ K₀)
    (hC₂0 : 0 ≤ C₂') (hY : 0 ≤ Y) (hσ : ∀ z, 0 ≤ σ z) (hσ1 : ∀ z, 1 ≤ 2 * σ z)
    (hOB : Bnd ≤ ENNReal.ofReal (K₀ * r ^ (d + 1) * h))
    (hB1 : ∀ z, eLpNorm (fun z' => FB (z, z')) 2 μ ≤
      ENNReal.ofReal Mr * ENNReal.ofReal (σ z) * Bnd ^ (1 / 2 : ℝ))
    (hB2 : ∀ z, eLpNorm (fun z' => FB (z', z)) 2 μ ≤ ENNReal.ofReal Mr * Bnd ^ (1 / 2 : ℝ))
    (hB3 : eLpNorm FB 2 (μ.prod μ) ≤ ENNReal.ofReal Mr * (ENNReal.ofReal C₂' * Bnd) ^ (1 / 2 : ℝ))
    (hA3 : eLpNorm (fun zz => h * FA zz) 2 (μ.prod μ) ≤
      ENNReal.ofReal Mr * (ENNReal.ofReal C₂' * Bnd) ^ (1 / 2 : ℝ)) :
    eLpNorm FB 2 (μ.prod μ) + ENNReal.ofReal h * eLpNorm FA 2 (μ.prod μ) ≤
      ENNReal.ofReal ((3 * (Mc * Real.sqrt K₀) + 2 * (Mc * Real.sqrt (C₂' * K₀)) + Y) *
        r ^ xStar e * Real.sqrt h) ∧
    ∀ z, eLpNorm (fun z' => FB (z, z')) 2 μ + eLpNorm (fun z' => FB (z', z)) 2 μ ≤
      ENNReal.ofReal ((3 * (Mc * Real.sqrt K₀) + 2 * (Mc * Real.sqrt (C₂' * K₀)) + Y) * σ z *
        r ^ xStar e * Real.sqrt h) := by
  have hMr0 : 0 ≤ Mr := by rw [hMr]; exact mul_nonneg hMc0 (Real.rpow_nonneg hr.le _)
  have hQ : Bnd ^ (1 / 2 : ℝ) ≤ ENNReal.ofReal (Real.sqrt (K₀ * r ^ (d + 1) * h)) := by
    calc Bnd ^ (1 / 2 : ℝ) ≤ ENNReal.ofReal (K₀ * r ^ (d + 1) * h) ^ (1 / 2 : ℝ) :=
          ENNReal.rpow_le_rpow hOB (by norm_num)
      _ = _ := by
          rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num), Real.sqrt_eq_rpow]
  have hQ2 : (ENNReal.ofReal C₂' * Bnd) ^ (1 / 2 : ℝ) ≤
      ENNReal.ofReal (Real.sqrt (C₂' * K₀ * r ^ (d + 1) * h)) := by
    calc (ENNReal.ofReal C₂' * Bnd) ^ (1 / 2 : ℝ)
        ≤ (ENNReal.ofReal C₂' * ENNReal.ofReal (K₀ * r ^ (d + 1) * h)) ^ (1 / 2 : ℝ) :=
          ENNReal.rpow_le_rpow (mul_le_mul' le_rfl hOB) (by norm_num)
      _ = _ := by
          rw [← ENNReal.ofReal_mul hC₂0, ENNReal.ofReal_rpow_of_nonneg (by positivity)
            (by norm_num), Real.sqrt_eq_rpow]
          ring_nf
  have hkey : ∀ X : ℝ, 0 ≤ X → Mr * Real.sqrt (X * r ^ (d + 1) * h) ≤
      Mc * Real.sqrt X * r ^ xStar e * Real.sqrt h := by
    intro X hX
    have hrr := rpow_rows_le hsα hr hr1
    rw [Real.sqrt_mul (by positivity), Real.sqrt_mul hX]
    calc Mr * (Real.sqrt X * Real.sqrt (r ^ (d + 1)) * Real.sqrt h)
        = (Mc * Real.sqrt X * Real.sqrt h) * (r ^ (-(1 + s)) * Real.sqrt (r ^ (d + 1))) := by
          rw [hMr]; ring
      _ ≤ (Mc * Real.sqrt X * Real.sqrt h) * r ^ xStar e :=
          mul_le_mul_of_nonneg_left hrr
            (mul_nonneg (mul_nonneg hMc0 (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _))
      _ = _ := by ring
  have hMcK : 0 ≤ Mc * Real.sqrt K₀ := mul_nonneg hMc0 (Real.sqrt_nonneg _)
  have hMcK2 : 0 ≤ Mc * Real.sqrt (C₂' * K₀) := mul_nonneg hMc0 (Real.sqrt_nonneg _)
  have hrx : 0 ≤ r ^ xStar e := Real.rpow_nonneg hr.le _
  have hsh : 0 ≤ Real.sqrt h := Real.sqrt_nonneg _
  have hW0 : 0 ≤ Mc * Real.sqrt K₀ * r ^ xStar e * Real.sqrt h :=
    mul_nonneg (mul_nonneg hMcK hrx) hsh
  have hW20 : 0 ≤ Mc * Real.sqrt (C₂' * K₀) * r ^ xStar e * Real.sqrt h :=
    mul_nonneg (mul_nonneg hMcK2 hrx) hsh
  have hB3' : eLpNorm FB 2 (μ.prod μ) ≤
      ENNReal.ofReal (Mc * Real.sqrt (C₂' * K₀) * r ^ xStar e * Real.sqrt h) := by
    refine hB3.trans ((mul_le_mul' le_rfl hQ2).trans ?_)
    rw [← ENNReal.ofReal_mul hMr0]
    exact ENNReal.ofReal_le_ofReal (hkey _ (mul_nonneg hC₂0 hK₀0))
  have hA3' : ENNReal.ofReal h * eLpNorm FA 2 (μ.prod μ) ≤
      ENNReal.ofReal (Mc * Real.sqrt (C₂' * K₀) * r ^ xStar e * Real.sqrt h) := by
    have hsm := eLpNorm_const_smul h FA 2 (μ.prod μ)
    rw [Real.enorm_eq_ofReal hh.le] at hsm
    rw [← hsm]
    refine le_trans (le_of_eq rfl) (hA3.trans ((mul_le_mul' le_rfl hQ2).trans ?_))
    rw [← ENNReal.ofReal_mul hMr0]
    exact ENNReal.ofReal_le_ofReal (hkey _ (mul_nonneg hC₂0 hK₀0))
  refine ⟨?_, fun z => ?_⟩
  · refine (add_le_add hB3' hA3').trans ?_
    rw [← ENNReal.ofReal_add hW20 hW20]
    exact ENNReal.ofReal_le_ofReal (arith_two (by linarith) hY hrx hsh)
  · have h1 : eLpNorm (fun z' => FB (z, z')) 2 μ ≤
        ENNReal.ofReal (σ z * (Mc * Real.sqrt K₀ * r ^ xStar e * Real.sqrt h)) := by
      refine (hB1 z).trans ((mul_le_mul' le_rfl hQ).trans ?_)
      rw [← ENNReal.ofReal_mul hMr0, ← ENNReal.ofReal_mul (mul_nonneg hMr0 (hσ z))]
      refine ENNReal.ofReal_le_ofReal ?_
      calc Mr * σ z * Real.sqrt (K₀ * r ^ (d + 1) * h)
          = σ z * (Mr * Real.sqrt (K₀ * r ^ (d + 1) * h)) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (hkey K₀ hK₀0) (hσ z)
    have h2 : eLpNorm (fun z' => FB (z', z)) 2 μ ≤
        ENNReal.ofReal (2 * σ z * (Mc * Real.sqrt K₀ * r ^ xStar e * Real.sqrt h)) := by
      refine (hB2 z).trans ((mul_le_mul' le_rfl hQ).trans ?_)
      rw [← ENNReal.ofReal_mul hMr0]
      exact ENNReal.ofReal_le_ofReal ((hkey K₀ hK₀0).trans (le_mul_of_one_le_left hW0 (hσ1 z)))
    refine (add_le_add h1 h2).trans ?_
    rw [← ENNReal.ofReal_add (mul_nonneg (hσ z) hW0)
      (mul_nonneg (mul_nonneg zero_le_two (hσ z)) hW0)]
    exact ENNReal.ofReal_le_ofReal (arith_rows (by linarith) (by linarith) (hσ z) hrx hsh)

/-- The supremum bound with the velocity cutoff, in the frozen shape `C r^{1-α} / λ`. -/
theorem pair_sup_final (hd : 2 ≤ d) {K : Pos d → Pos d} {χ : Pos d → ℝ} {ψ : ℝ → ℝ}
    {f : ℝ → Phase d → ℝ} {a : ℝ → Phase d → ℝ} {N : ℕ} {s CK CS' R u₀ t h r b lam Kc e : ℝ}
    {L LR : ℝ≥0} {P : Phase d × Phase d → ℝ → Phase d × Phase d} (hs0 : 0 ≤ s)
    (hK : KernelBounds s CK K) (hχ : IsRadialCutoff χ) (hP : IsPairPath K χ f N R u₀ t P)
    (hF : ∀ u ∈ Icc u₀ t, LipschitzWith L (vlasovForce K (f u)))
    (hKR : LipschitzWith LR (KR K χ R)) (hN : 2 ≤ N)
    (hsmall : ((L : ℝ) + 2 * (((N : ℝ) - 1)⁻¹ * LR)) * (t - u₀) ^ 2 ≤ 1 / 8)
    (hh : 0 < h) (hut : u₀ ≤ t) (hth : t - u₀ ≤ h) (hr : 0 < r) (hr12 : r ≤ 1 / 2) (hb : 0 < b)
    (hlam : 0 < lam) (hKc : 0 ≤ Kc) (hCS0 : 0 ≤ CS') (ha01 : ∀ u ∈ Icc u₀ t, ∀ z, 0 ≤ a u z)
    (hS : ∀ u ∈ Icc u₀ t, ∀ z, ‖ψ (a u z / b) • velScore (f u) z‖ ≤ CS' * (a u z + b)⁻¹)
    (hcomp : ∀ zz, ∀ u ∈ Icc u₀ t, |a u (P zz u).1 - a t zz.1| ≤ Kc * b)
    (hsα : s ≤ alpha d e - 1) (zz : Phase d × Phase d) :
    |pairB K χ ψ f a r b lam h u₀ t true P zz| ≤
      12 * (CK * 2 ^ (1 + s) * CS' * (1 + Kc) ^ 2) * r ^ (1 - alpha d e) / lam := by
  have hCK := kernelBounds_nonneg hd hK
  set M₀ : ℝ := CK * 2 ^ (1 + s) * r ^ (-(1 + s)) * CS' with hM₀
  have hM₀0 : 0 ≤ M₀ := by positivity
  have hGb : ∀ zz, ∀ u ∈ Icc u₀ t,
      |pairG K χ ψ r b lam true (f u) (a u) (P zz u).1 (P zz u).2| ≤
        M₀ * (a u (P zz u).1 + b)⁻¹ *
          (closedBall (0 : Pos d) (2 * r)).indicator 1 ((P zz u).1.1 - (P zz u).2.1) := by
    intro zz u hu
    refine (pairG_abs_le hχ ψ r b lam true (f u) (a u) _ _).trans ?_
    have hKr := Kr_norm_le hd hs0 hK hχ hr hr12 ((P zz u).1.1 - (P zz u).2.1)
    have hI0 : 0 ≤ (closedBall (0 : Pos d) (2 * r)).indicator (1 : Pos d → ℝ)
        ((P zz u).1.1 - (P zz u).2.1) := indicator_nonneg (fun _ _ => zero_le_one) _
    calc _ ≤ (CK * 2 ^ (1 + s) * r ^ (-(1 + s)) * (closedBall (0 : Pos d) (2 * r)).indicator 1
            ((P zz u).1.1 - (P zz u).2.1)) * (CS' * (a u (P zz u).1 + b)⁻¹) :=
          mul_le_mul hKr (hS u hu _) (norm_nonneg _) (by positivity)
      _ = _ := by rw [hM₀]; ring
  refine (pairB_sup_le hχ hP hF hKR hN hsmall hh hut hth hr hb hlam hM₀0 hKc ha01 hGb hcomp
    zz).trans ?_
  refine div_le_div_of_nonneg_right ?_ hlam.le
  have hrs := rpow_sup_le hsα hr (by linarith)
  calc 12 * r * M₀ * (1 + Kc) ^ 2
      = 12 * (CK * 2 ^ (1 + s) * CS' * (1 + Kc) ^ 2) * (r * r ^ (-(1 + s))) := by
        rw [hM₀]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hrs (by positivity)

/-- eq:B2, eq:rows and the supremum bound at one time `t`, for any admissible window. -/
theorem pair_core_bounds (hd : 2 ≤ d) {K : Pos d → Pos d} {s : ℝ} (hs0 : 0 ≤ s)
    (hKreg : ContDiffOn ℝ 2 K {0}ᶜ) {CK : ℝ} (hK : KernelBounds s CK K) (hrange : EqRange d s)
    {w f₀ : Phase d → ℝ} (hw : IsAdmissibleWeight w) (hf₀ : IsLengthAdmissible w f₀)
    {a₀ : Phase d → ℝ} {Ca : ℝ} (ha₀ : KineticRiesz.Impl.LaneB.Vacuum.IsLengthWitness w f₀ a₀ Ca)
    {T : ℝ≥0} (hT : ENNReal.ofReal T < vlasovTStar K w f₀) {χ : Pos d → ℝ}
    (hχ : IsRadialCutoff χ) {ψ : ℝ → ℝ} (hψ : IsScoreCutoff ψ) {f : ℝ → Phase d → ℝ}
    {Φ : ℝ → Phase d → Phase d} (hf : IsWeightedCharSol K w f₀ T f Φ)
    {Z : Icc (0 : ℝ) T → Icc (0 : ℝ) T → Phase d → Phase d}
    (hZ : IsVlasovTwoTimeFlowOn K T (fun t : Icc (0 : ℝ) T => f t) Z) :
    ∃ CF : ℝ≥0, ∃ C₀ : ℝ, (∀ u ∈ Icc (0 : ℝ) T, LipschitzWith CF (vlasovForce K (f u)) ∧
      ∀ x, ‖vlasovForce K (f u) x‖ ≤ CF) ∧
    ∀ {e : ℝ} {N : ℕ} {R r h b lam E u₀ t : ℝ} {LR : ℝ≥0} {cutoff : Bool}
      {P : Phase d × Phase d → ℝ → Phase d × Phase d},
    s ≤ alpha d e - 1 → 2 ≤ N → 0 < r → r ≤ 1 / 2 → 0 < h → h ≤ 1 → 0 ≤ u₀ → u₀ ≤ t →
    t - u₀ ≤ h → t ≤ T → 0 < lam → lam ≤ b → b ≤ 1 → LipschitzWith LR (KR K χ R) →
    ((CF : ℝ) + 2 * (((N : ℝ) - 1)⁻¹ * LR)) * h ^ 2 ≤ 1 / 32 →
    (∀ y, ‖((N : ℝ) - 1)⁻¹ • KR K χ R y‖ ≤ E) → E * h ≤ lam →
    IsPairPath K χ f N R u₀ t P →
    eLpNorm (pairB K χ ψ f (aAt a₀ Z) r b lam h u₀ t cutoff P) 2
        ((densAt f t).prod (densAt f t)) +
      ENNReal.ofReal h * eLpNorm (pairA K χ ψ f (aAt a₀ Z) r b lam h u₀ t cutoff P) 2
        ((densAt f t).prod (densAt f t)) ≤ ENNReal.ofReal (C₀ * r ^ xStar e * Real.sqrt h) ∧
    (∀ z, eLpNorm (fun z' => pairB K χ ψ f (aAt a₀ Z) r b lam h u₀ t cutoff P (z, z')) 2
        (densAt f t) +
      eLpNorm (fun z' => pairB K χ ψ f (aAt a₀ Z) r b lam h u₀ t cutoff P (z', z)) 2
        (densAt f t) ≤
      ENNReal.ofReal (C₀ * (aAt a₀ Z t z + b)⁻¹ * r ^ xStar e * Real.sqrt h)) ∧
    (∀ zz, |pairB K χ ψ f (aAt a₀ Z) r b lam h u₀ t true P zz| ≤
      C₀ * r ^ (1 - alpha d e) / lam) := by
  classical
  obtain ⟨CF, hCF⟩ := KineticRiesz.Impl.LaneA.ForceC1.forceC1 hd hKreg hs0 hK hrange hw hf
  have hFL : ∀ u ∈ Icc (0 : ℝ) T, LipschitzWith CF (vlasovForce K (f u)) := fun u hu =>
    lipschitzWith_of_nnnorm_fderiv_le ((hCF u hu).1.differentiable one_ne_zero) fun x => by
      rw [← NNReal.coe_le_coe, coe_nnnorm]; exact ((hCF u hu).2.1 x).2
  have hFB : ∀ u ∈ Icc (0 : ℝ) T, ∀ x, ‖vlasovForce K (f u) x‖ ≤ CF := fun u hu x =>
    ((hCF u hu).2.1 x).1
  obtain ⟨Cg, La', hG⟩ :=
    KineticRiesz.Impl.LaneB.Vacuum.glaeser hd hKreg hs0 hK hrange hw hf₀ ha₀ hT hf hZ
  obtain ⟨CS, hSB⟩ :=
    KineticRiesz.Impl.LaneB.Vacuum.scorebounds hd hKreg hs0 hK hrange hw hf₀ ha₀ hT hf hZ hψ
  obtain ⟨C₂, hC₂⟩ := KineticRiesz.Impl.LaneB.Vacuum.scorebounds_moment hd hKreg hs0 hK hrange
    hw hf₀ ha₀ hT hf hZ 2 (by norm_num)
  obtain ⟨Cenv, Menv, hCenv, hMenv, hEnv⟩ := KineticRiesz.Impl.LaneB.Vacuum.envelope_L1_Linfty hw
  obtain ⟨Cw0, hW⟩ := hf.weighted
  obtain ⟨A, hA⟩ := pair_L2_generic hd
  obtain ⟨La, hLa⟩ := ha₀.1
  have hCK := kernelBounds_nonneg hd hK
  set Pbar : ℝ := 2 * ((CF : ℝ) + 1) with hPbar
  obtain ⟨m, hmM, hmI, hmB, hmInt, hmEnv⟩ := hEnv Pbar (by positivity)
  set mm : ℝ := max 1 (CF : ℝ) with hmm
  set Kc : ℝ := La * Real.exp (mm * T) * Real.exp (mm * T) with hKc
  have hKc0 : 0 ≤ Kc := by positivity
  set CS' : ℝ := max CS 0 with hCS'
  have hCS0 : 0 ≤ CS' := le_max_right _ _
  set Cw : ℝ := max (max Cw0 Cg) 0 with hCw
  have hCw0 : 0 ≤ Cw := le_max_right _ _
  set C₂' : ℝ := max C₂ 0 with hC₂'
  have hC₂0 : 0 ≤ C₂' := le_max_right _ _
  set M1 : ℝ := Cenv * (1 + Pbar) ^ d with hM1
  have hM10 : 0 ≤ M1 := by positivity
  obtain ⟨K₀, hK₀⟩ : ∃ K₀ : ℝ, K₀ = 12 * Cw * ((A : ℝ) * 4) ^ (d + d) * 2 ^ d *
      (volume (ball (0 : Pos d) 1)).toReal *
      (Menv * (∫⁻ W in ball (0 : Pos d) 1, ENNReal.ofReal (‖W‖ ^ (-1 : ℝ))).toReal + M1) :=
    ⟨_, rfl⟩
  have hK₀0 : 0 ≤ K₀ := by rw [hK₀]; positivity
  set Mc : ℝ := CK * 2 ^ (1 + s) * CS' * (1 + Kc) with hMc
  have h2s : (0 : ℝ) ≤ 2 ^ (1 + s) := Real.rpow_nonneg (by norm_num) _
  have hMc0 : 0 ≤ Mc :=
    mul_nonneg (mul_nonneg (mul_nonneg hCK h2s) hCS0) (by linarith)
  refine ⟨CF, 3 * (Mc * Real.sqrt K₀) + 2 * (Mc * Real.sqrt (C₂' * K₀)) +
    12 * (CK * 2 ^ (1 + s) * CS' * (1 + Kc) ^ 2), fun u hu => ⟨hFL u hu, hFB u hu⟩, ?_⟩
  intro e N R r h b lam E u₀ t LR cutoff P hsα hN hr hr12 hh hh1 hu₀ hut hth htT hlam hlb hb1
    hKR hsmall hE hEh hP
  have ht : t ∈ Icc (0 : ℝ) T := ⟨hu₀.trans hut, htT⟩
  have hsub : ∀ u ∈ Icc u₀ t, u ∈ Icc (0 : ℝ) T := fun u hu =>
    ⟨hu₀.trans hu.1, hu.2.trans htT⟩
  have hb : 0 < b := hlam.trans_le hlb
  have hbI : b ∈ Ioc (0 : ℝ) 1 := ⟨hb, hb1⟩
  have hF' : ∀ u ∈ Icc u₀ t, LipschitzWith CF (vlasovForce K (f u)) := fun u hu =>
    hFL u (hsub u hu)
  have haA : ∀ u z, aAt a₀ Z u z ∈ Icc (0 : ℝ) 1 := fun u z => by unfold aAt; exact ha₀.2.1 _
  have hE0 : 0 ≤ E := (norm_nonneg _).trans (hE 0)
  have hsm8 := small_eight hN hut hth hsmall
  -- comparability of `σ` along the path (l.1385-1390)
  have hcomp : ∀ zz, ∀ u ∈ Icc u₀ t, |aAt a₀ Z u (P zz u).1 - aAt a₀ Z t zz.1| ≤ Kc * b := by
    intro zz u hu
    refine (aAt_pairPath_le hZ hFL hLa hP hu₀ ht hE hE0 zz u hu).1.trans ?_
    have htu : t - u ≤ h := by linarith [hu.1]
    have htu0 : 0 ≤ t - u := by linarith [hu.2]
    have htuT : t - u ≤ T := by linarith [hu.1]
    have hexp : Real.exp (mm * (t - u)) ≤ Real.exp (mm * T) :=
      Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left htuT (by positivity))
    have hEtu : E * (t - u) ≤ b := (mul_le_mul_of_nonneg_left htu hE0).trans (hEh.trans hlb)
    calc (La : ℝ) * Real.exp (max 1 (CF : ℝ) * T) *
          (E * (t - u) * Real.exp (max 1 (CF : ℝ) * (t - u)))
        ≤ La * Real.exp (mm * T) * (b * Real.exp (mm * T)) := by
          gcongr
      _ = Kc * b := by rw [hKc]; ring
  -- score bound at times `u` (scorebounds, clause 2)
  have hS : ∀ u ∈ Icc u₀ t, ∀ z,
      ‖ψ (aAt a₀ Z u z / b) • velScore (f u) z‖ ≤ CS' * (aAt a₀ Z u z + b)⁻¹ := by
    intro u hu z
    have h1 := (hSB b hbI u (hsub u hu)).2.1 z
    simp only [KineticRiesz.Impl.LaneB.Vacuum.regScore,
      KineticRiesz.Impl.LaneB.Vacuum.regSigma] at h1
    exact h1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
      (inv_nonneg.2 (by linarith [(haA u z).1])))
  have hGpt := fun zz u (hu : u ∈ Icc u₀ t) => pairG_path_le (cutoff := cutoff) (lam := lam)
    hd hs0 hK hχ hr hr12 hb hCS0 hKc0 (fun u _ z => (haA u z).1) hS hcomp ⟨hut, le_rfl⟩ zz hu
  -- measurability
  have hGbd : ∀ u ∈ Icc u₀ t, ∀ (c : Bool) z₁ z₂,
      |pairG K χ ψ r b lam c (f u) (aAt a₀ Z u) z₁ z₂| ≤
        CK * 2 ^ (1 + s) * r ^ (-(1 + s)) * (CS' * b⁻¹) := fun u hu c z₁ z₂ =>
    pairG_unif_le hd hs0 hK hχ hr hr12 hb hCS0 (fun z => (haA u z).1) (hS u hu) c z₁ z₂
  have haC : ∀ u ∈ Icc u₀ t, Continuous (aAt a₀ Z u) := fun u hu =>
    (hG u (hsub u hu)).1.continuous
  have hRS : ∀ u ∈ Icc u₀ t, Continuous fun z => ψ (aAt a₀ Z u z / b) • velScore (f u) z := by
    intro u hu
    obtain ⟨Lb, hLb⟩ := (hSB b hbI u (hsub u hu)).1
    exact hLb.continuous
  have hmeas := fun (c : Bool) => pairB_pairA_measurable (cutoff := c) hχ hKreg.continuousOn hr
    hP hF' hKR hN hh hut hth haC hRS (fun u hu => hGbd u hu c)
  -- weights
  have hwc : Continuous w := hw.2.1.continuous
  have hwtm : Measurable (shearWeight w t) := by
    unfold shearWeight; exact (hwc.comp (by fun_prop)).measurable
  have hgm : Measurable (f t) := (hf.regular t ht).1.continuous.measurable
  have hdrift : ∀ u ∈ Icc u₀ t, ∀ zz : Phase d × Phase d,
      ‖((P zz u).1.2 - (P zz u).2.2) - (zz.1.2 - zz.2.2)‖ ≤ Pbar :=
    pair_drift_bound hP (fun u hu => hFB u (hsub u hu)) hE hh1 hth hEh hlb hb1
  have hgw : ∀ z, ENNReal.ofReal (f t z) ≤ ENNReal.ofReal (Cw * shearWeight w t z) := by
    intro z
    refine ENNReal.ofReal_le_ofReal (((hW t ht).1 z).trans ?_)
    exact mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_left _ _)) (hw.1 _).le
  have hgS : ∀ z, ENNReal.ofReal (f t z) * ENNReal.ofReal ((aAt a₀ Z t z + b)⁻¹) ^ (2 : ℝ) ≤
      ENNReal.ofReal (Cw * shearWeight w t z) :=
    weight_sigma_le hb (fun z => (haA t z).1) (hG t ht).2.1.2.2.1 (hf.nonneg t ht)
      (hG t ht).2.2.2.2.1 (fun z => (hw.1 _).le) ((le_max_right _ _).trans (le_max_left _ _)) hCw0
  have hS2 : ∫⁻ z, ENNReal.ofReal ((aAt a₀ Z t z + b)⁻¹) ^ (2 : ℝ)
      ∂(volume.withDensity fun z => ENNReal.ofReal (f t z)) ≤ ENNReal.ofReal C₂' := by
    have h1 := hC₂ b hbI t ht
    have hmx : max ((2 : ℝ) - 5 / 2) 0 = 0 := by norm_num
    rw [hmx, neg_zero, Real.rpow_zero, mul_one] at h1
    refine le_trans (le_of_eq ?_) (h1.trans (ENNReal.ofReal_le_ofReal (le_max_left _ _)))
    refine lintegral_congr fun z => ?_
    simp only [KineticRiesz.Impl.LaneB.Vacuum.regSigma]
    rw [ENNReal.ofReal_rpow_of_nonneg (inv_nonneg.2 (by linarith [(haA t z).1])) (by norm_num)]
  -- the `L²` bounds
  set Mr : ℝ := CK * 2 ^ (1 + s) * r ^ (-(1 + s)) * CS' * (1 + Kc) with hMr
  have hMr0 : 0 ≤ Mr := mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hCK h2s)
    (Real.rpow_nonneg hr.le _)) hCS0) (by linarith)
  have hL2 := hA hχ hP hF' hKR hN hh hut hth hsmall hr
    (G := fun u zz => ‖pairG K χ ψ r b lam cutoff (f u) (aAt a₀ Z u) (P zz u).1 (P zz u).2‖ₑ)
    (M := Mr) (S := fun z => (aAt a₀ Z t z + b)⁻¹) (fun zz u hu => hGpt zz u hu)
    hwtm hgm hmM hmI hmB hmInt (Pd := Pbar) (fun x v v' hv => hmEnv t x v v' hv) hdrift hCw0
    hgw hgS hS2
  have hLB := hL2 _ (hmeas cutoff).1 fun zz =>
    (pairB_pairA_enorm_le (K := K) (χ := χ) ψ f (aAt a₀ Z) r b lam h u₀ t cutoff P zz hh hut
      hth).1
  have hLA := hL2 (fun zz => h * pairA K χ ψ f (aAt a₀ Z) r b lam h u₀ t cutoff P zz)
    ((hmeas cutoff).2.const_mul h) fun zz => by
      rw [enorm_mul, Real.enorm_eq_ofReal hh.le]
      exact (pairB_pairA_enorm_le (K := K) (χ := χ) ψ f (aAt a₀ Z) r b lam h u₀ t cutoff P zz hh
        hut hth).2
  have hOB : occBnd d r h Cw Menv M1 A ≤ ENNReal.ofReal (K₀ * r ^ (d + 1) * h) := by
    rw [hK₀]; exact occBnd_le hd A hr.le hh.le hCw0 hMenv hM10
  have hCst : 0 ≤ CK * 2 ^ (1 + s) * CS' * (1 + Kc) ^ 2 := by
    have : 0 ≤ (1 + Kc) ^ 2 := sq_nonneg _
    have h2 : (0 : ℝ) ≤ 2 ^ (1 + s) := Real.rpow_nonneg (by norm_num) _
    exact mul_nonneg (mul_nonneg (mul_nonneg hCK h2) hCS0) this
  have hσ0 : ∀ z, 0 ≤ (aAt a₀ Z t z + b)⁻¹ := fun z => inv_nonneg.2 (by linarith [(haA t z).1])
  have hσ1 : ∀ z, 1 ≤ 2 * (aAt a₀ Z t z + b)⁻¹ := by
    intro z
    have : aAt a₀ Z t z + b ≤ 2 := by linarith [(haA t z).2]
    have hpos : 0 < aAt a₀ Z t z + b := by linarith [(haA t z).1]
    rw [← div_eq_mul_inv, le_div_iff₀ hpos]; linarith
  obtain ⟨hB2c, hRc⟩ := pair_finish (Y := 12 * (CK * 2 ^ (1 + s) * CS' * (1 + Kc) ^ 2))
    (σ := fun z => (aAt a₀ Z t z + b)⁻¹) hsα hr (by linarith) hh (by rw [hMr, hMc]; ring) hMc0
    hK₀0 hC₂0 (by linarith) hσ0 hσ1 hOB hLB.1 hLB.2.1 hLB.2.2 hLA.2.2
  have hμ : densAt f t = volume.withDensity fun z => ENNReal.ofReal (f t z) := rfl
  have hMcK : 0 ≤ Mc * Real.sqrt K₀ := mul_nonneg hMc0 (Real.sqrt_nonneg _)
  have hMcK2 : 0 ≤ Mc * Real.sqrt (C₂' * K₀) := mul_nonneg hMc0 (Real.sqrt_nonneg _)
  refine ⟨by rw [hμ]; exact hB2c, fun z => by rw [hμ]; exact hRc z, fun zz => ?_⟩
  -- supremum bound with the velocity cutoff
  refine (pair_sup_final hd hs0 hK hχ hP hF' hKR hN hsm8 hh hut hth hr hr12 hb hlam hKc0 hCS0
    (fun u _ z => (haA u z).1) hS hcomp hsα zz).trans ?_
  exact div_le_div_of_nonneg_right (arith_sup (by linarith) (by linarith)
    (Real.rpow_nonneg hr.le _)) hlam.le

end KineticRiesz.Impl.LaneC.LemPairAux
