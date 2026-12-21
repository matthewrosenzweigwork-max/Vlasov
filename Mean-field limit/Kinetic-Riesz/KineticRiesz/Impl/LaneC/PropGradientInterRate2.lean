module

public import KineticRiesz.Impl.LaneC.PropGradientInterCount2

/-!
**v2 (vacuity fix, coordinator ruling 2026-12-15):** `M` is quantified after `N₀`, inside `∀ N ≥ N₀, ∀ H M, ShiftRegime … M → …`,
so no constant depends on `M` and the hypothesis is satisfiable for large `N` (the frozen `M = N^{-m₀}` varies with `N`).
Derived from the v1 file of the same name without the `2` suffix by `Workers/B/tools/mk_v2.py`.

# prop:gradient, node G5 (part g): the closed rate of the intersecting-pair sum

Author B. Plan statement of G5 (PROP_GRADIENT_PLAN §2/§5, source l.2536-2550):
`∑_{p ∩ q ≠ ∅} |E T_p T_q| ≤ C D₀² (1/N + 1/(N² r^{d-1} h)) + (bad-event term)`, with `D₀ = 𝒜 = Acal d e N r`
for `T_ξ` (third range) and `D₀ = 𝒜 h² A_b / r` for `Q^{col}` (`A_b` the sup bound of the displayed field).
Pure algebra on top of `tPair_intersecting_le` / `qPair_intersecting_le` (InterCount): `|Pr| ≤ N²`,
`(N-1)⁻¹ ≤ 2/N`, `t - u₀ ≤ h`, and `r^{d-1-s} ≤ r^{ρ}` (`1 + s ≤ α`, `r ≤ 1`).
-/

set_option autoImplicit false

public section
noncomputable section

namespace KineticRiesz.Impl.LaneC.PropGradientAux

open MeasureTheory Set Filter Topology KineticRiesz KineticRiesz.LaneC.Sec2 KineticRiesz.Exponents
open KineticRiesz.Impl.LaneC.LemFieldderAux KineticRiesz.Impl.LaneC.ShiftsAux
open scoped ENNReal NNReal


theorem g5_rate_eq {N h K₁ K₂ C₁ C₂ D R r B Pb rd : ℝ} (hN : N ≠ 0) (hh : h ≠ 0) (hr : r ≠ 0) (hrd0 : rd ≠ 0)
    (hrd : rd * r = R) :
    4 * (4 * N * (K₁ ^ 2 * (D / (N * R * h)) ^ 2 * h ^ 2 * (2 * (C₁ * R ^ 2 + B * Pb))) +
        2 * (K₂ ^ 2 * (D / (N * R * h)) ^ 2 * (2 * (h * (C₂ * R * (2 * Real.pi * r)) + h ^ 2 * (B * Pb))))) =
      32 * K₁ ^ 2 * C₁ * (D ^ 2 / N) + 32 * K₁ ^ 2 * (D ^ 2 * (B * Pb / (N * R ^ 2))) +
        32 * Real.pi * K₂ ^ 2 * C₂ * (D ^ 2 / (N ^ 2 * rd * h)) + 16 * K₂ ^ 2 * (D ^ 2 * (B * Pb / (N * R ^ 2)) / N) := by
  subst hrd
  field_simp
  ring

theorem g5_rate_fin {K₁ K₂ C₁ C₂ A Bt Ct N : ℝ} (hN : 1 ≤ N) (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂) (hA : 0 ≤ A)
    (hBt : 0 ≤ Bt) (hCt : 0 ≤ Ct) :
    32 * K₁ ^ 2 * C₁ * A + 32 * K₁ ^ 2 * Ct + 32 * Real.pi * K₂ ^ 2 * C₂ * Bt + 16 * K₂ ^ 2 * (Ct / N) ≤
      (32 * K₁ ^ 2 * C₁ + 32 * Real.pi * K₂ ^ 2 * C₂ + 32 * K₁ ^ 2 + 16 * K₂ ^ 2) * (A + Bt + Ct) := by
  have hCtN : Ct / N ≤ Ct := div_le_self hCt hN
  have hK₁ := sq_nonneg K₁
  have hK₂ := sq_nonneg K₂
  have h1 : 0 ≤ K₁ ^ 2 * C₁ := mul_nonneg hK₁ hC₁
  have h2 : 0 ≤ Real.pi * K₂ ^ 2 * C₂ := by positivity
  have e1 := mul_nonneg h1 (add_nonneg hBt hCt)
  have e2 := mul_nonneg h2 (add_nonneg hA hCt)
  have e3 := mul_nonneg hK₁ (add_nonneg hA hBt)
  have e4 := mul_nonneg hK₂ (add_nonneg hA hBt)
  have e5 := mul_le_mul_of_nonneg_left hCtN hK₂
  linarith

theorem g5_rate_real {N P q h τ K₁ K₂ C₁ C₂ D R r B Pb : ℝ} {d : ℕ} (hd : d ≠ 0) (hN : 1 ≤ N)
    (hP : P ≤ N ^ 2) (hq : 0 ≤ q) (hqN : q * N ≤ 2) (hh : 0 < h) (hτ0 : 0 ≤ τ) (hτ : τ ≤ h)
    (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂) (hr : 0 < r) (hR : R = r ^ d) (hB : 0 ≤ B) (hPb : 0 ≤ Pb) :
    P * (4 * N * ((q * (K₁ * D / (N * R * h))) ^ 2 * τ ^ 2 * (2 * (C₁ * R ^ 2 + B * Pb))) +
        2 * ((q * (K₂ * D / (N * R * h))) ^ 2 * (2 * (τ * (C₂ * R * (2 * Real.pi * r)) + τ ^ 2 * (B * Pb))))) ≤
      (32 * K₁ ^ 2 * C₁ + 32 * Real.pi * K₂ ^ 2 * C₂ + 32 * K₁ ^ 2 + 16 * K₂ ^ 2) * D ^ 2 *
          (1 / N + 1 / (N ^ 2 * r ^ (d - 1) * h)) +
        (32 * K₁ ^ 2 * C₁ + 32 * Real.pi * K₂ ^ 2 * C₂ + 32 * K₁ ^ 2 + 16 * K₂ ^ 2) * D ^ 2 *
          (B * Pb / (N * R ^ 2)) := by
  have hN0 : 0 < N := by linarith
  have hR0 : 0 < R := hR ▸ pow_pos hr d
  have hrd : r ^ (d - 1) * r = R := hR ▸ pow_sub_one_mul hd r
  have hrd0 : 0 < r ^ (d - 1) := pow_pos hr _
  have hu : P * q ^ 2 ≤ 4 := by
    calc P * q ^ 2 ≤ N ^ 2 * q ^ 2 := mul_le_mul_of_nonneg_right hP (sq_nonneg q)
      _ = (q * N) ^ 2 := by ring
      _ ≤ 2 ^ 2 := pow_le_pow_left₀ (mul_nonneg hq hN0.le) hqN 2
      _ = 4 := by norm_num
  have hX : P * (4 * N * ((q * (K₁ * D / (N * R * h))) ^ 2 * τ ^ 2 * (2 * (C₁ * R ^ 2 + B * Pb))) +
        2 * ((q * (K₂ * D / (N * R * h))) ^ 2 * (2 * (τ * (C₂ * R * (2 * Real.pi * r)) + τ ^ 2 * (B * Pb))))) =
      (P * q ^ 2) * (4 * N * (K₁ ^ 2 * (D / (N * R * h)) ^ 2 * τ ^ 2 * (2 * (C₁ * R ^ 2 + B * Pb))) +
        2 * (K₂ ^ 2 * (D / (N * R * h)) ^ 2 * (2 * (τ * (C₂ * R * (2 * Real.pi * r)) + τ ^ 2 * (B * Pb))))) := by
    ring
  have hbr : 4 * N * (K₁ ^ 2 * (D / (N * R * h)) ^ 2 * τ ^ 2 * (2 * (C₁ * R ^ 2 + B * Pb))) +
        2 * (K₂ ^ 2 * (D / (N * R * h)) ^ 2 * (2 * (τ * (C₂ * R * (2 * Real.pi * r)) + τ ^ 2 * (B * Pb)))) ≤
      4 * N * (K₁ ^ 2 * (D / (N * R * h)) ^ 2 * h ^ 2 * (2 * (C₁ * R ^ 2 + B * Pb))) +
        2 * (K₂ ^ 2 * (D / (N * R * h)) ^ 2 * (2 * (h * (C₂ * R * (2 * Real.pi * r)) + h ^ 2 * (B * Pb)))) := by
    have hτ2 : τ ^ 2 ≤ h ^ 2 := pow_le_pow_left₀ hτ0 hτ 2
    have hpi : 0 ≤ Real.pi := Real.pi_pos.le
    gcongr
  have hfin : (32 * K₁ ^ 2 * C₁ + 32 * Real.pi * K₂ ^ 2 * C₂ + 32 * K₁ ^ 2 + 16 * K₂ ^ 2) * D ^ 2 *
          (1 / N + 1 / (N ^ 2 * r ^ (d - 1) * h)) +
        (32 * K₁ ^ 2 * C₁ + 32 * Real.pi * K₂ ^ 2 * C₂ + 32 * K₁ ^ 2 + 16 * K₂ ^ 2) * D ^ 2 *
          (B * Pb / (N * R ^ 2)) =
      (32 * K₁ ^ 2 * C₁ + 32 * Real.pi * K₂ ^ 2 * C₂ + 32 * K₁ ^ 2 + 16 * K₂ ^ 2) *
        (D ^ 2 / N + D ^ 2 / (N ^ 2 * r ^ (d - 1) * h) + D ^ 2 * (B * Pb / (N * R ^ 2))) := by
    ring
  have hY0 : 0 ≤ 4 * N * (K₁ ^ 2 * (D / (N * R * h)) ^ 2 * h ^ 2 * (2 * (C₁ * R ^ 2 + B * Pb))) +
        2 * (K₂ ^ 2 * (D / (N * R * h)) ^ 2 * (2 * (h * (C₂ * R * (2 * Real.pi * r)) + h ^ 2 * (B * Pb)))) := by
    have hpi : 0 ≤ Real.pi := Real.pi_pos.le
    positivity
  rw [hX, hfin]
  calc (P * q ^ 2) * _ ≤ 4 * _ := mul_le_mul hu hbr (by positivity) (by norm_num)
    _ = _ := g5_rate_eq hN0.ne' hh.ne' hr.ne' hrd0.ne' hrd
    _ ≤ _ := g5_rate_fin hN hC₁ hC₂ (by positivity) (by positivity) (by positivity)

variable {d : ℕ}

/-- `N r^d r^{-(1+s)} ≤ 𝒜 = N r^{ρ}` for `0 < r ≤ 1`, `1 + s ≤ α`. -/
theorem rate_D_le_Acal {s e : ℝ} (hαs : 1 + s ≤ alpha d e) {N r : ℝ} (hN : 0 ≤ N) (hr : 0 < r) (hr1 : r ≤ 1) :
    N * r ^ d * r ^ (-(1 + s)) ≤ Acal d e N r := by
  unfold Acal rho
  rw [mul_assoc, ← Real.rpow_natCast, ← Real.rpow_add hr]
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge hr hr1 (by linarith)) hN

section Regular

variable (hd : 2 ≤ d) {K : Pos d → Pos d} {χ : Pos d → ℝ} {s CK : ℝ}
    (hs : 0 ≤ s) (hK2 : ContDiffOn ℝ 2 K {0}ᶜ) (hKb : KernelBounds s CK K) (hr : EqRange d s)
    (hχ : IsRadialCutoff χ) {w f₀ : Phase d → ℝ} (hw : IsAdmissibleWeight w) {T : ℝ≥0}
    {f : ℝ → Phase d → ℝ} {Φ : ℝ → Phase d → Phase d}
    (hf₀ : IsLengthAdmissible w f₀) (hsol : IsWeightedCharSol K w f₀ T f Φ)
    {Zf : Icc (0 : ℝ) T → Icc (0 : ℝ) T → Phase d → Phase d}
    (hZ : IsVlasovTwoTimeFlowOn K T (fun t : Icc (0 : ℝ) T => f t) Zf)
    {r₀ M : ℝ} (hr₀ : 0 < r₀) (hM : 0 < M)

include hd hs hK2 hKb hr hχ hw hf₀ hsol hZ hr₀ in
/-- **G5 for `T_ξ`, closed rate (l.2536-2550).** On the window `t - u₀ ≤ h`:
`∑_p ∑_{q ∩ p ≠ ∅} |E T_p T_q| ≤ C 𝒜² (1/N + 1/(N² r^{d-1} h)) + C 𝒜² b⁻² P(bad)/(N r^{2d})`. -/
theorem tPair_intersecting_rate (hd35 : 3 ≤ d ∧ d ≤ 5) (hr₀d : ∃ n₀ : ℕ, r₀ = (2 : ℝ) ^ (-(n₀ : ℝ)))
    {e κ K₀ : ℝ} (hκ : 0 < κ) (hαs : 1 + s ≤ alpha d e) {a₀ : Phase d → ℝ} {C₀ : ℝ}
    (ha₀ : KineticRiesz.Impl.LaneB.Vacuum.IsLengthWitness w f₀ a₀ C₀)
    (hT : ENNReal.ofReal T < vlasovTStar K w f₀) {ψ : ℝ → ℝ} (hψ : IsScoreCutoff ψ)
    (δ : ℝ) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∀ H M : ℝ, ShiftRegime d e κ K₀ r₀ δ N H M →
      ∀ t ∈ Icc (0 : ℝ) T, ∀ b : ℝ, 0 < b → ∀ keep src : Finset (Fin N), src ⊆ keep →
      ∀ Pr : Finset (Fin N × Fin N), (∀ p ∈ Pr, p.1 ≠ p.2 ∧ p.1 ∈ keep ∧ p.2 ∈ keep) →
      ∀ r : ℝ, 0 < r → r ≤ 1 / 2 → ∀ h : ℝ, 0 < h → ∀ ξ : ℝ → ℝ, (∀ u, |ξ u| ≤ 1) →
      ∀ u₀ : ℝ, max (t - H) 0 ≤ u₀ → u₀ ≤ t → t - u₀ ≤ h →
      ∑ p ∈ Pr, ∑ q ∈ Pr.filter (fun q => ¬ Disjoint (pairSet p) (pairSet q)),
          |∫ Y, tPair K χ ψ r₀ M δ H (alpha d e) r b h u₀ t f a₀ Zf src ξ Y p.1 p.2 *
            tPair K χ ψ r₀ M δ H (alpha d e) r b h u₀ t f a₀ Zf src ξ Y q.1 q.2 ∂densAtN f t N| ≤
        C * Acal d e N r ^ 2 * (1 / N + 1 / (N ^ 2 * r ^ (d - 1) * h)) +
          C * Acal d e N r ^ 2 * (b⁻¹ ^ 2 * (densAtN f t N {Y | ¬ GoodEvent 1 e r₀ δ H M Zf t keep Y}).toReal /
            (N * (r ^ d) ^ 2)) := by
  obtain ⟨Cσ₁, hCσ₁, Cσ₂, hCσ₂, C₁, hC₁, C₂, hC₂, N₀, hmain⟩ := tPair_intersecting_le hd hs hK2 hKb hr hχ hw hf₀
    hsol hZ hr₀ hd35 hr₀d hκ hαs ha₀ hT hψ δ hδ0 hδ1
  set K₁ := Cσ₁ * (CK * 2 ^ (1 + s)) with hK₁
  set K₂ := Cσ₂ * (CK * 2 ^ (1 + s)) with hK₂
  have hpi : 0 ≤ Real.pi := Real.pi_pos.le
  refine ⟨32 * K₁ ^ 2 * C₁ + 32 * Real.pi * K₂ ^ 2 * C₂ + 32 * K₁ ^ 2 + 16 * K₂ ^ 2, by positivity, N₀,
    fun N hN H M hR t ht b hb keep src hsrc Pr hPr r hrp hr1 h hh ξ hξ u₀ hu₀ hu₀t hτh => ?_⟩
  have hb0 := hmain N hN H M hR t ht b hb keep src hsrc Pr hPr r hrp hr1 h hh ξ hξ u₀ hu₀ hu₀t
  have hN2 : (2 : ℝ) ≤ N := by exact_mod_cast hR.1
  have hN0 : (0 : ℝ) < N := by linarith
  have hN1 : (0 : ℝ) < N - 1 := by linarith
  have hRpos : 0 < r ^ d := pow_pos hrp d
  have hτ0 : 0 ≤ t - u₀ := by linarith
  set μb := densAtN f t N {Y | ¬ GoodEvent 1 e r₀ δ H M Zf t keep Y} with hμb
  have hμb_ne : μb ≠ ⊤ := by
    have : IsProbabilityMeasure (densAtN f t N) := by
      have := isProbabilityMeasure_densAt hf₀ hsol ht
      unfold densAtN; infer_instance
    exact measure_ne_top _ _
  have hc : ∀ Cσ : ℝ, ((N : ℝ) - 1)⁻¹ * h⁻¹ * (Cσ * (CK * 2 ^ (1 + s) * r ^ (-(1 + s)))) =
      ((N : ℝ) - 1)⁻¹ * (Cσ * (CK * 2 ^ (1 + s)) * (N * r ^ d * r ^ (-(1 + s))) / (N * r ^ d * h)) := by
    intro Cσ
    field_simp
  have hr2d : r ^ (2 * d) = (r ^ d) ^ 2 := pow_mul' r 2 d
  have hE1 : (ENNReal.ofReal ((((N : ℝ) - 1)⁻¹ * h⁻¹ * (Cσ₁ * (CK * 2 ^ (1 + s) * r ^ (-(1 + s))))) ^ 2) *
              ENNReal.ofReal (t - u₀) ^ 2 *
              (2 * (ENNReal.ofReal (C₁ * r ^ (2 * d)) + ENNReal.ofReal (b⁻¹ ^ 2) * μb))).toReal =
      (((N : ℝ) - 1)⁻¹ * (K₁ * (N * r ^ d * r ^ (-(1 + s))) / (N * r ^ d * h))) ^ 2 * (t - u₀) ^ 2 *
        (2 * (C₁ * (r ^ d) ^ 2 + b⁻¹ ^ 2 * μb.toReal)) := by
    rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_mul,
      ENNReal.toReal_add ENNReal.ofReal_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hμb_ne),
      ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal (sq_nonneg _), ENNReal.toReal_ofReal hτ0,
      ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_ofReal (sq_nonneg _), hc, hr2d]
    simp only [hK₁, ENNReal.toReal_ofNat]
  have hE2 : (ENNReal.ofReal ((((N : ℝ) - 1)⁻¹ * h⁻¹ * (Cσ₂ * (CK * 2 ^ (1 + s) * r ^ (-(1 + s))))) ^ 2) *
              (2 * (ENNReal.ofReal (t - u₀) * ENNReal.ofReal (C₂ * r ^ d * (2 * Real.pi * r)) +
                ENNReal.ofReal (t - u₀) ^ 2 * (ENNReal.ofReal (b⁻¹ ^ 2) * μb)))).toReal =
      (((N : ℝ) - 1)⁻¹ * (K₂ * (N * r ^ d * r ^ (-(1 + s))) / (N * r ^ d * h))) ^ 2 *
        (2 * ((t - u₀) * (C₂ * r ^ d * (2 * Real.pi * r)) + (t - u₀) ^ 2 * (b⁻¹ ^ 2 * μb.toReal))) := by
    rw [ENNReal.toReal_mul, ENNReal.toReal_mul,
      ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)
        (ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)
          (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hμb_ne)),
      ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_pow,
      ENNReal.toReal_ofReal (sq_nonneg _), ENNReal.toReal_ofReal hτ0,
      ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_ofReal (sq_nonneg _), hc]
    simp only [hK₂, ENNReal.toReal_ofNat]
  have hcard : (Pr.card : ℝ) ≤ (N : ℝ) ^ 2 := by
    have := Finset.card_le_univ Pr
    simp only [Fintype.card_prod, Fintype.card_fin] at this
    rw [sq]; exact_mod_cast this
  have hqN : ((N : ℝ) - 1)⁻¹ * N ≤ 2 := by
    rw [inv_mul_le_iff₀ hN1]; linarith
  have hDA : N * r ^ d * r ^ (-(1 + s)) ≤ Acal d e N r :=
    rate_D_le_Acal hαs hN0.le hrp (by linarith)
  have hD0 : 0 ≤ N * r ^ d * r ^ (-(1 + s)) := by positivity
  refine hb0.trans ?_
  rw [hE1, hE2]
  refine (g5_rate_real (Nat.pos_iff_ne_zero.1 (by omega)) (by linarith) hcard (inv_nonneg.2 hN1.le) hqN hh
    hτ0 hτh hC₁ hC₂ hrp rfl (sq_nonneg _) ENNReal.toReal_nonneg).trans ?_
  have hX1 : 0 ≤ 1 / (N : ℝ) + 1 / (N ^ 2 * r ^ (d - 1) * h) := by positivity
  have hX2 : 0 ≤ b⁻¹ ^ 2 * μb.toReal / (N * (r ^ d) ^ 2) := by positivity
  have hC0 : 0 ≤ 32 * K₁ ^ 2 * C₁ + 32 * Real.pi * K₂ ^ 2 * C₂ + 32 * K₁ ^ 2 + 16 * K₂ ^ 2 := by positivity
  have hsq := pow_le_pow_left₀ hD0 hDA 2
  gcongr

include hd hs hK2 hKb hr hχ hw hf₀ hsol hZ hr₀ in
/-- **G5 for `Q^{col}`, closed rate (l.2536-2550).** With `D₀ = 𝒜 h² A_b / r` (`A_b` the sup bound of the
displayed field, discharged later by `Afield_norm_le`), on the window `t - u₀ ≤ min τ₀ h`:
`∑_p ∑_{q ∩ p ≠ ∅} |E Q_p Q_q| ≤ C D₀² (1/N + 1/(N² r^{d-1} h)) + C D₀² b⁻² P(bad)/(N r^{2d})`. -/
theorem qPair_intersecting_rate (hd35 : 3 ≤ d ∧ d ≤ 5) (hr₀d : ∃ n₀ : ℕ, r₀ = (2 : ℝ) ^ (-(n₀ : ℝ)))
    {e κ K₀ : ℝ} (hκ : 0 < κ) (hαs : 1 + s ≤ alpha d e) {a₀ : Phase d → ℝ} {C₀ : ℝ}
    (ha₀ : KineticRiesz.Impl.LaneB.Vacuum.IsLengthWitness w f₀ a₀ C₀)
    (hT : ENNReal.ofReal T < vlasovTStar K w f₀) {ψ : ℝ → ℝ} (hψ : IsScoreCutoff ψ)
    (δ : ℝ) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    ∃ τ₀ : ℝ, 0 < τ₀ ∧ ∃ C : ℝ, 0 ≤ C ∧
      ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∀ H M : ℝ, ShiftRegime d e κ K₀ r₀ δ N H M →
      ∀ t ∈ Icc (0 : ℝ) T, ∀ b : ℝ, 0 < b → ∀ keep : Finset (Fin N),
      ∀ Pr : Finset (Fin N × Fin N), (∀ p ∈ Pr, p.1 ≠ p.2 ∧ p.1 ∈ keep ∧ p.2 ∈ keep) →
      ∀ ζ : ℝ, ζ ∈ Icc (0 : ℝ) 1 → ∀ r : ℝ, 0 < r → r ≤ 1 / 2 → ∀ h : ℝ, 0 < h →
      ∀ ξ : ℝ → ℝ, (∀ u, |ξ u| ≤ 1) → ∀ P : ℝ → Phase d → Pos d →L[ℝ] Pos d, (∀ u z, ‖P u z‖ ≤ 1) →
      ∀ (I₂ : Finset (Fin N)) (Achoice scoreAt orient : Bool) (Ab : ℝ),
      (∀ (Z : Config d N) (m n : Fin N), ‖Afield K χ r₀ M δ H (alpha d e) f Zf I₂ Z m n t Achoice‖ ≤ Ab) →
      ∀ u₀ : ℝ, max (t - τ₀) 0 ≤ u₀ → u₀ ≤ t → t - u₀ ≤ h →
      ∑ p ∈ Pr, ∑ q ∈ Pr.filter (fun q => ¬ Disjoint (pairSet p) (pairSet q)),
          |∫ Y, qPair K χ ψ r₀ M δ H (alpha d e) r b h u₀ t ζ f a₀ Zf keep ξ P Achoice scoreAt orient I₂ Y p.1 p.2 *
            qPair K χ ψ r₀ M δ H (alpha d e) r b h u₀ t ζ f a₀ Zf keep ξ P Achoice scoreAt orient I₂ Y q.1 q.2 ∂densAtN f t N| ≤
        C * (Acal d e N r * h ^ 2 * Ab / r) ^ 2 * (1 / N + 1 / (N ^ 2 * r ^ (d - 1) * h)) +
          C * (Acal d e N r * h ^ 2 * Ab / r) ^ 2 *
            (b⁻¹ ^ 2 * (densAtN f t N {Y | ¬ GoodEvent 1 e r₀ δ H M Zf t keep Y}).toReal / (N * (r ^ d) ^ 2)) := by
  obtain ⟨τ₀, hτ₀, Cσ₁, hCσ₁, A₁, hA₁, Cσ₂, hCσ₂, A₂, hA₂, C₁, hC₁, C₂, hC₂, N₀, hmain⟩ :=
    qPair_intersecting_le hd hs hK2 hKb hr hχ hw hf₀ hsol hZ hr₀ hd35 hr₀d hκ hαs ha₀ hT hψ δ hδ0 hδ1
  set K₁ := Cσ₁ * A₁ with hK₁
  set K₂ := Cσ₂ * A₂ with hK₂
  have hpi : 0 ≤ Real.pi := Real.pi_pos.le
  refine ⟨τ₀, hτ₀, 32 * K₁ ^ 2 * C₁ + 32 * Real.pi * K₂ ^ 2 * C₂ + 32 * K₁ ^ 2 + 16 * K₂ ^ 2, by positivity, N₀,
    fun N hN H M hR t ht b hb keep Pr hPr ζ hζ r hrp hr1 h hh ξ hξ P hP I₂ Achoice scoreAt orient Ab hAb u₀ hu₀
      hu₀t hτh => ?_⟩
  have hb0 := hmain N hN H M hR t ht b hb keep Pr hPr ζ hζ r hrp hr1 h hh.le ξ hξ P hP I₂ Achoice scoreAt orient Ab
    hAb u₀ hu₀ hu₀t
  have hN2 : (2 : ℝ) ≤ N := by exact_mod_cast hR.1
  have hN0 : (0 : ℝ) < N := by linarith
  have hN1 : (0 : ℝ) < N - 1 := by linarith
  have hRpos : 0 < r ^ d := pow_pos hrp d
  have hτ0 : 0 ≤ t - u₀ := by linarith
  have hNpos : 0 < N := by exact_mod_cast hN0
  have hAb0 : 0 ≤ Ab := (norm_nonneg _).trans (hAb (fun _ => 0) ⟨0, hNpos⟩ ⟨0, hNpos⟩)
  set μb := densAtN f t N {Y | ¬ GoodEvent 1 e r₀ δ H M Zf t keep Y} with hμb
  have hμb_ne : μb ≠ ⊤ := by
    have : IsProbabilityMeasure (densAtN f t N) := by
      have := isProbabilityMeasure_densAt hf₀ hsol ht
      unfold densAtN; infer_instance
    exact measure_ne_top _ _
  have hc : ∀ Cσ A : ℝ, h / ((N : ℝ) - 1) * (Cσ * (A * r ^ (-(1 + s + 1)))) * Ab =
      ((N : ℝ) - 1)⁻¹ * (Cσ * A * (N * r ^ d * r ^ (-(1 + s + 1)) * h ^ 2 * Ab) / (N * r ^ d * h)) := by
    intro Cσ A
    field_simp
  have hr2d : r ^ (2 * d) = (r ^ d) ^ 2 := pow_mul' r 2 d
  have hE1 : (ENNReal.ofReal ((h / ((N : ℝ) - 1) * (Cσ₁ * (A₁ * r ^ (-(1 + s + 1)))) * Ab) ^ 2) *
              ENNReal.ofReal (t - u₀) ^ 2 *
              (2 * (ENNReal.ofReal (C₁ * r ^ (2 * d)) + ENNReal.ofReal (b⁻¹ ^ 2) * μb))).toReal =
      (((N : ℝ) - 1)⁻¹ * (K₁ * (N * r ^ d * r ^ (-(1 + s + 1)) * h ^ 2 * Ab) / (N * r ^ d * h))) ^ 2 *
        (t - u₀) ^ 2 * (2 * (C₁ * (r ^ d) ^ 2 + b⁻¹ ^ 2 * μb.toReal)) := by
    rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_mul,
      ENNReal.toReal_add ENNReal.ofReal_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hμb_ne),
      ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal (sq_nonneg _), ENNReal.toReal_ofReal hτ0,
      ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_ofReal (sq_nonneg _), hc, hr2d]
    simp only [hK₁, ENNReal.toReal_ofNat]
  have hE2 : (ENNReal.ofReal ((h / ((N : ℝ) - 1) * (Cσ₂ * (A₂ * r ^ (-(1 + s + 1)))) * Ab) ^ 2) *
              (2 * (ENNReal.ofReal (t - u₀) * ENNReal.ofReal (C₂ * r ^ d * (2 * Real.pi * r)) +
                ENNReal.ofReal (t - u₀) ^ 2 * (ENNReal.ofReal (b⁻¹ ^ 2) * μb)))).toReal =
      (((N : ℝ) - 1)⁻¹ * (K₂ * (N * r ^ d * r ^ (-(1 + s + 1)) * h ^ 2 * Ab) / (N * r ^ d * h))) ^ 2 *
        (2 * ((t - u₀) * (C₂ * r ^ d * (2 * Real.pi * r)) + (t - u₀) ^ 2 * (b⁻¹ ^ 2 * μb.toReal))) := by
    rw [ENNReal.toReal_mul, ENNReal.toReal_mul,
      ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)
        (ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)
          (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hμb_ne)),
      ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_pow,
      ENNReal.toReal_ofReal (sq_nonneg _), ENNReal.toReal_ofReal hτ0,
      ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_ofReal (sq_nonneg _), hc]
    simp only [hK₂, ENNReal.toReal_ofNat]
  have hcard : (Pr.card : ℝ) ≤ (N : ℝ) ^ 2 := by
    have := Finset.card_le_univ Pr
    simp only [Fintype.card_prod, Fintype.card_fin] at this
    rw [sq]; exact_mod_cast this
  have hqN : ((N : ℝ) - 1)⁻¹ * N ≤ 2 := by
    rw [inv_mul_le_iff₀ hN1]; linarith
  have hrpow : r ^ (-(1 + s + 1)) = r ^ (-(1 + s)) / r := by
    rw [show -(1 + s + 1) = -(1 + s) + -1 by ring, Real.rpow_add hrp, Real.rpow_neg_one, div_eq_mul_inv]
  have hDA : N * r ^ d * r ^ (-(1 + s + 1)) * h ^ 2 * Ab ≤ Acal d e N r * h ^ 2 * Ab / r := by
    rw [hrpow, show N * r ^ d * (r ^ (-(1 + s)) / r) * h ^ 2 * Ab =
      N * r ^ d * r ^ (-(1 + s)) * h ^ 2 * Ab / r by ring]
    have := rate_D_le_Acal hαs hN0.le hrp (by linarith : r ≤ 1)
    gcongr
  have hD0 : 0 ≤ N * r ^ d * r ^ (-(1 + s + 1)) * h ^ 2 * Ab := by positivity
  refine hb0.trans ?_
  rw [hE1, hE2]
  refine (g5_rate_real (Nat.pos_iff_ne_zero.1 (by omega)) (by linarith) hcard (inv_nonneg.2 hN1.le) hqN hh
    hτ0 hτh hC₁ hC₂ hrp rfl (sq_nonneg _) ENNReal.toReal_nonneg).trans ?_
  have hX1 : 0 ≤ 1 / (N : ℝ) + 1 / (N ^ 2 * r ^ (d - 1) * h) := by positivity
  have hX2 : 0 ≤ b⁻¹ ^ 2 * μb.toReal / (N * (r ^ d) ^ 2) := by positivity
  have hC0 : 0 ≤ 32 * K₁ ^ 2 * C₁ + 32 * Real.pi * K₂ ^ 2 * C₂ + 32 * K₁ ^ 2 + 16 * K₂ ^ 2 := by positivity
  have hsq := pow_le_pow_left₀ hD0 hDA 2
  gcongr

end Regular

end KineticRiesz.Impl.LaneC.PropGradientAux
