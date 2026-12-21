module

public import KineticRiesz.Impl.LaneC.PropGradientTAsmSq
public import KineticRiesz.Impl.LaneC.PropGradientTAsmParams
public import KineticRiesz.Impl.LaneC.ShiftsGood
public import KineticRiesz.Impl.LaneC.PropGradientAlpha

/-!
# prop:gradient G13, T conjunct, part T3 (author E, reviewer C)

Source l.2497-2498, l.2519-2647 (eq:Tbound, third range `r < N^{-c₁}`, `H = h`). The T conjunct of `prop_gradient`
for a fixed row `d ∈ {3,4,5}` of eq:table, in the frozen quantifier head from `κ` on, with the constants in monotone
form (`∀ C ≥ C₀, ∀ γ ∈ (0, γ₀]`) so that the provider merges it with the Q conjunct.

`prop_gradient_T_of` takes G6-T (B's `tPair_removal_rate_zd`, text `Workers/B/notes/B6_FINAL_TEXT.txt`
sha 35e9fe38…) as the named premise `hG6`, whose body is that statement's conclusion verbatim, quantified over the
section binders that vary here (`r₀`, `e`, `κ`, `K₀`, `δ`). Route: `tasm_regime` ⇒ `tasm_sq_le` with `R` = G6-T at
`H = h`, `u₀ = max (t-h) 0`, `Pr = tasmPairs keep`; `shift_good` with `D = p + 2c₂ρ`; `tasm_pol_le`; `tasm_absorb`;
`eLpNorm_two_le_of_integral_sq`; `tasm_rate`.
-/

set_option autoImplicit false

@[expose] public section
noncomputable section

namespace KineticRiesz.Impl.LaneC.PropGradientAux

open MeasureTheory Set Filter Topology KineticRiesz KineticRiesz.LaneC.Sec2 KineticRiesz.Exponents
open KineticRiesz.Impl.LaneC.ShiftsAux KineticRiesz.Impl.LaneB.Vacuum KineticRiesz.Impl.LaneM.Grad
open KineticRiesz.Impl.LaneC.LemFieldderAux
open scoped ENNReal NNReal

variable {d : ℕ}

/-- **G13-T, T3 (bad coefficient).** The coefficient of `P(bad)` in `E[T_ξ(Zdel)²]` (G5-T, G7 and G6-T bad terms, third
range `H = h`, `K₀ = 1`, `M = N^{-m₀}`) is polynomial: `≤ Kp N^{q₀ (2d+8)}`. -/
theorem tasm_pol_le {d : ℕ} {e s N r h b c₂ m₀ C₁ C₃ KB Bd : ℝ} (hN : 2 ≤ N) (hr0 : 0 < r) (hr1 : r ≤ 1)
    (hrl : N ^ (-c₂) ≤ r) (hc₂ : 0 ≤ c₂) (hh : 0 < h) (hh1 : h ≤ 1) (hb0 : 0 < b)
    (hbl : N ^ (-(c₂ * beta e)) ≤ b) (hβ : 0 ≤ beta e) (hρ : 0 ≤ rho d e) (hα : 0 ≤ alpha d e)
    (hm1 : m₀ ≤ 1) (hs : 0 ≤ s) (hC₁ : 0 ≤ C₁) (hC₃ : 0 ≤ C₃) (hKB : 0 ≤ KB)
    (hBd : |Bd| ≤ KB * b⁻¹ * r ^ (-(1 + s))) :
    C₁ * Acal d e N r ^ 2 * (b⁻¹ ^ 2 / (N * (r ^ d) ^ 2)) + N ^ 4 * Bd ^ 2 +
        C₃ * Acal d e N r ^ 2 * ((h * h / (N * r)) *
          ((1 + (max 1 0 / Real.log 2 * Real.log N + 2) * (N ^ (-m₀)) ^ (-alpha d e)) * b⁻¹ ^ 2) / (r ^ d) ^ 2) ≤
      (C₁ + KB ^ 2 + C₃ * (3 + 1 / Real.log 2)) *
        N ^ ((1 + c₂ + c₂ * beta e + alpha d e + c₂ * (1 + s)) * (2 * d + 8)) := by
  have hN0 : 0 < N := by linarith
  have hN1 : 1 ≤ N := by linarith
  set q₀ := 1 + c₂ + c₂ * beta e + alpha d e + c₂ * (1 + s) with hq₀
  have hcb : 0 ≤ c₂ * beta e := mul_nonneg hc₂ hβ
  have hcs : 0 ≤ c₂ * (1 + s) := mul_nonneg hc₂ (by linarith)
  have hq₀1 : 1 ≤ q₀ := by linarith
  set Q := N ^ q₀ with hQ
  have hQ1 : 1 ≤ Q := Real.one_le_rpow hN1 (by linarith)
  have hQ0 : 0 ≤ Q := by linarith
  have up : ∀ x, x ≤ q₀ → N ^ x ≤ Q := fun x hx => Real.rpow_le_rpow_of_exponent_le hN1 hx
  have hNQ : N ≤ Q := by simpa using up 1 hq₀1
  have hRQ : r⁻¹ ≤ Q := by
    have h1 : r⁻¹ ≤ (N ^ (-c₂))⁻¹ := inv_anti₀ (Real.rpow_pos_of_pos hN0 _) hrl
    rw [Real.rpow_neg hN0.le, inv_inv] at h1
    exact h1.trans (up _ (by linarith))
  have hBQ : b⁻¹ ≤ Q := by
    have h1 : b⁻¹ ≤ (N ^ (-(c₂ * beta e)))⁻¹ := inv_anti₀ (Real.rpow_pos_of_pos hN0 _) hbl
    rw [Real.rpow_neg hN0.le, inv_inv] at h1
    exact h1.trans (up _ (by linarith))
  have hSQ : r ^ (-(1 + s)) ≤ Q := by
    rw [Real.rpow_neg hr0.le, ← Real.inv_rpow hr0.le]
    have h1 : r⁻¹ ≤ N ^ c₂ := by
      have h1 : r⁻¹ ≤ (N ^ (-c₂))⁻¹ := inv_anti₀ (Real.rpow_pos_of_pos hN0 _) hrl
      rwa [Real.rpow_neg hN0.le, inv_inv] at h1
    calc r⁻¹ ^ (1 + s) ≤ (N ^ c₂) ^ (1 + s) := Real.rpow_le_rpow (inv_nonneg.2 hr0.le) h1 (by linarith)
      _ = N ^ (c₂ * (1 + s)) := (Real.rpow_mul hN0.le _ _).symm
      _ ≤ Q := up _ (by linarith)
  have hMQ : (N ^ (-m₀)) ^ (-alpha d e) ≤ Q := by
    rw [← Real.rpow_mul hN0.le]
    exact up _ (by nlinarith)
  have hA0 : 0 ≤ Acal d e N r := mul_nonneg hN0.le (Real.rpow_nonneg hr0.le _)
  have hAQ : Acal d e N r ≤ Q := by
    have : r ^ rho d e ≤ 1 := Real.rpow_le_one hr0.le hr1 hρ
    calc Acal d e N r = N * r ^ rho d e := rfl
      _ ≤ N * 1 := mul_le_mul_of_nonneg_left this hN0.le
      _ ≤ Q := by rw [mul_one]; exact hNQ
  have hlog0 : 0 ≤ Real.log N := Real.log_nonneg hN1
  have hlogQ : Real.log N ≤ Q := by
    have := Real.log_le_sub_one_of_pos hN0; linarith
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have ha : 0 ≤ 1 / Real.log 2 := by positivity
  have hM0 : 0 ≤ (N ^ (-m₀)) ^ (-alpha d e) := Real.rpow_nonneg (Real.rpow_nonneg hN0.le _) _
  have hWn : 1 + (max 1 0 / Real.log 2 * Real.log N + 2) * (N ^ (-m₀)) ^ (-alpha d e) ≤
      (3 + 1 / Real.log 2) * Q ^ 2 := by
    rw [show (max 1 0 : ℝ) = 1 by norm_num]
    have h1 : (1 / Real.log 2 * Real.log N + 2) * (N ^ (-m₀)) ^ (-alpha d e) ≤ (1 / Real.log 2 * Q + 2) * Q := by
      gcongr
    have h2 : (1 : ℝ) ≤ Q ^ 2 := one_le_pow₀ hQ1
    nlinarith
  have hW0 : 0 ≤ 1 + (max 1 0 / Real.log 2 * Real.log N + 2) * (N ^ (-m₀)) ^ (-alpha d e) := by
    have : (0 : ℝ) ≤ max 1 0 / Real.log 2 * Real.log N + 2 := by positivity
    positivity
  have hNi : N⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hN1
  have hRd : (r ^ d)⁻¹ ≤ Q ^ d := by rw [← inv_pow]; exact pow_le_pow_left₀ (inv_nonneg.2 hr0.le) hRQ d
  have hRd0 : 0 ≤ (r ^ d)⁻¹ := inv_nonneg.2 (pow_nonneg hr0.le d)
  have hhh : h * h / (N * r) ≤ Q := by
    have hh2 : h * h ≤ 1 := by nlinarith
    calc h * h / (N * r) = (h * h) * N⁻¹ * r⁻¹ := by field_simp
      _ ≤ 1 * 1 * Q := by gcongr
      _ = Q := by ring
  have hhh0 : 0 ≤ h * h / (N * r) := by positivity
  have t1 : C₁ * Acal d e N r ^ 2 * (b⁻¹ ^ 2 / (N * (r ^ d) ^ 2)) ≤ C₁ * Q ^ (2 * d + 4) := by
    have e1 : C₁ * Acal d e N r ^ 2 * (b⁻¹ ^ 2 / (N * (r ^ d) ^ 2)) =
        C₁ * (Acal d e N r ^ 2 * b⁻¹ ^ 2 * N⁻¹ * ((r ^ d)⁻¹) ^ 2) := by field_simp
    rw [e1]
    refine mul_le_mul_of_nonneg_left ?_ hC₁
    calc Acal d e N r ^ 2 * b⁻¹ ^ 2 * N⁻¹ * ((r ^ d)⁻¹) ^ 2 ≤ Q ^ 2 * Q ^ 2 * 1 * (Q ^ d) ^ 2 := by gcongr
      _ = Q ^ (2 * d + 4) := by ring
  have t2 : N ^ 4 * Bd ^ 2 ≤ KB ^ 2 * Q ^ (2 * d + 8) := by
    have hB : |Bd| ≤ KB * Q * Q :=
      hBd.trans (mul_le_mul (mul_le_mul_of_nonneg_left hBQ hKB) hSQ (Real.rpow_nonneg hr0.le _)
        (mul_nonneg hKB hQ0))
    have hB2 : Bd ^ 2 ≤ (KB * Q * Q) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hB 2
    calc N ^ 4 * Bd ^ 2 ≤ Q ^ 4 * (KB * Q * Q) ^ 2 := by gcongr
      _ = KB ^ 2 * Q ^ 8 := by ring
      _ ≤ KB ^ 2 * Q ^ (2 * d + 8) := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hQ1 (by omega)) (sq_nonneg _)
  have t3 : C₃ * Acal d e N r ^ 2 * ((h * h / (N * r)) *
          ((1 + (max 1 0 / Real.log 2 * Real.log N + 2) * (N ^ (-m₀)) ^ (-alpha d e)) * b⁻¹ ^ 2) / (r ^ d) ^ 2) ≤
      C₃ * (3 + 1 / Real.log 2) * Q ^ (2 * d + 7) := by
    have e1 : C₃ * Acal d e N r ^ 2 * ((h * h / (N * r)) *
          ((1 + (max 1 0 / Real.log 2 * Real.log N + 2) * (N ^ (-m₀)) ^ (-alpha d e)) * b⁻¹ ^ 2) / (r ^ d) ^ 2) =
        C₃ * (Acal d e N r ^ 2 * (h * h / (N * r)) *
          (1 + (max 1 0 / Real.log 2 * Real.log N + 2) * (N ^ (-m₀)) ^ (-alpha d e)) * b⁻¹ ^ 2 *
          ((r ^ d)⁻¹) ^ 2) := by
      rw [inv_pow]; ring
    rw [e1, mul_assoc C₃]
    refine mul_le_mul_of_nonneg_left ?_ hC₃
    calc _ ≤ Q ^ 2 * Q * ((3 + 1 / Real.log 2) * Q ^ 2) * Q ^ 2 * (Q ^ d) ^ 2 := by gcongr
      _ = (3 + 1 / Real.log 2) * Q ^ (2 * d + 7) := by ring
  have hpow : Q ^ (2 * d + 8) = N ^ (q₀ * (2 * d + 8)) := by
    rw [hQ, ← Real.rpow_natCast, ← Real.rpow_mul hN0.le]; push_cast; ring_nf
  rw [← hpow]
  have p4 : Q ^ (2 * d + 4) ≤ Q ^ (2 * d + 8) := pow_le_pow_right₀ hQ1 (by omega)
  have p7 : Q ^ (2 * d + 7) ≤ Q ^ (2 * d + 8) := pow_le_pow_right₀ hQ1 (by omega)
  have k3 : 0 ≤ C₃ * (3 + 1 / Real.log 2) := by positivity
  calc _ ≤ C₁ * Q ^ (2 * d + 4) + KB ^ 2 * Q ^ (2 * d + 8) + C₃ * (3 + 1 / Real.log 2) * Q ^ (2 * d + 7) := by
        gcongr
    _ ≤ C₁ * Q ^ (2 * d + 8) + KB ^ 2 * Q ^ (2 * d + 8) + C₃ * (3 + 1 / Real.log 2) * Q ^ (2 * d + 8) := by
        gcongr
    _ = _ := by ring


open Classical in
/-- **G13-T, T3.** The T conjunct of `prop_gradient` (row level, G6-T as the premise `hG6`). -/
theorem prop_gradient_T_of (hd : 2 ≤ d) (hd35 : 3 ≤ d ∧ d ≤ 5) (K : Pos d → Pos d) (s : ℝ) (hs0 : 0 ≤ s)
    (hKreg : ContDiffOn ℝ 2 K {0}ᶜ) (CK : ℝ) (hK : KernelBounds s CK K) (hrange : EqRange d s)
    (w f₀ : Phase d → ℝ) (hw : IsAdmissibleWeight w) (hf₀ : IsLengthAdmissible w f₀)
    (a₀ : Phase d → ℝ) (Ca : ℝ)
    (ha₀ : (∃ L : ℝ≥0, LipschitzWith L a₀) ∧ (∀ z, a₀ z ∈ Icc (0 : ℝ) 1) ∧
      (∀ z, 0 < a₀ z ↔ 0 < f₀ z) ∧ (∀ z, 0 < f₀ z → f₀ z ≤ Ca * w z * a₀ z ^ 2) ∧
      (∀ᵐ z, 0 < f₀ z →
        a₀ z * ‖fderiv ℝ f₀ z‖ + a₀ z ^ 2 * ‖fderiv ℝ (fderiv ℝ f₀) z‖ ≤ Ca * f₀ z) ∧
      IntegrableOn (fun z => f₀ z * a₀ z ^ (-(5 / 2 : ℝ))) {z | 0 < f₀ z})
    (T : ℝ≥0) (hT : ENNReal.ofReal T < vlasovTStar K w f₀)
    (χ : Pos d → ℝ) (hχ : IsRadialCutoff χ) (ψ : ℝ → ℝ) (hψ : IsScoreCutoff ψ)
    (f : ℝ → Phase d → ℝ) (Φ : ℝ → Phase d → Phase d) (hf : IsWeightedCharSol K w f₀ T f Φ)
    (Zf : Icc (0 : ℝ) T → Icc (0 : ℝ) T → Phase d → Phase d)
    (hZ : IsVlasovTwoTimeFlowOn K T (fun t : Icc (0 : ℝ) T => f t) Zf)
    (hG6 : ∀ r₀ : ℝ, 0 < r₀ → (∃ n₀ : ℕ, r₀ = (2 : ℝ) ^ (-(n₀ : ℝ))) → ∀ e κ K₀ : ℝ, 0 < κ → 1 + s ≤ alpha d e →
      ∀ δ : ℝ, 0 < δ → δ < 1 →
    ∃ C : ℝ, 0 ≤ C ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∀ H M : ℝ, ShiftRegime d e κ K₀ r₀ δ N H M →
      ∀ t ∈ Icc (0 : ℝ) T, ∀ b : ℝ, 0 < b → ∀ keep src : Finset (Fin N), (src \ keep).card ≤ 6 →
      ∀ del : Finset (Fin N), (∀ k ∈ keep, k ∉ del) → ∀ Zfix : Config d N,
      ∀ Pr : Finset (Fin N × Fin N), (∀ p ∈ Pr, p.1 ≠ p.2 ∧ p.1 ∈ keep ∧ p.2 ∈ keep) →
      ∀ r : ℝ, 0 < r → r ≤ 1 / 2 → ∀ h : ℝ, 0 < h → ∀ ξ : ℝ → ℝ, Measurable ξ → (∀ u, |ξ u| ≤ 1) →
      ∀ u₀ : ℝ, max (t - H) 0 ≤ u₀ → u₀ ≤ t → t - u₀ ≤ h →
      ∑ p ∈ Pr, ∑ q ∈ Pr.filter (fun q => Disjoint (pairSet p) (pairSet q)),
          (|∫ Y, (tPair K χ ψ r₀ M δ H (alpha d e) r b h u₀ t f a₀ Zf src ξ (zdMap del Zfix Y) p.1 p.2 -
              tPair K χ ψ r₀ M δ H (alpha d e) r b h u₀ t f a₀ Zf (src \ pairSet q) ξ (zdMap del Zfix Y) p.1 p.2) *
              tPair K χ ψ r₀ M δ H (alpha d e) r b h u₀ t f a₀ Zf src ξ (zdMap del Zfix Y) q.1 q.2 ∂densAtN f t N| +
            |∫ Y, tPair K χ ψ r₀ M δ H (alpha d e) r b h u₀ t f a₀ Zf (src \ pairSet q) ξ (zdMap del Zfix Y) p.1 p.2 *
              (tPair K χ ψ r₀ M δ H (alpha d e) r b h u₀ t f a₀ Zf src ξ (zdMap del Zfix Y) q.1 q.2 -
                tPair K χ ψ r₀ M δ H (alpha d e) r b h u₀ t f a₀ Zf (src \ pairSet p) ξ (zdMap del Zfix Y) q.1 q.2)
              ∂densAtN f t N|) ≤
        C * Acal d e N r ^ 2 * (h * H / (N * r)) +
          C * Acal d e N r ^ 2 * ((h * H / (N * r)) *
            ((1 + (max K₀ 0 / Real.log 2 * Real.log N + 2) * M ^ (-alpha d e)) *
              (b⁻¹ ^ 2 * (densAtN f t N {Y | ¬ GoodEvent 1 e r₀ δ H M Zf t keep Y}).toReal)) / (r ^ d) ^ 2))
    {e₂ xs ε e a c₀ c₁ c₂ : ℝ} (hx : 5 ≤ d → 0 < xs ∧ xs < 1 / 4 ∧ s ≤ ((d : ℝ) - 1) / 2 - xs)
    (hrow : IsTableRow d e₂ xs ε e a c₀ c₁ c₂) :
    ∃ κ₁ > 0, ∀ κ ∈ Ioo (0 : ℝ) κ₁,
    ∃ δ₁ > 0, ∀ δ ∈ Ioo (0 : ℝ) δ₁,
    ∃ h0bar > 0, ∀ h₀ ∈ Ioc (0 : ℝ) h0bar,
    ∃ rbar > 0, ∀ n₀ : ℕ, (2 : ℝ) ^ (-(n₀ : ℝ)) ≤ rbar →
    ∃ N₀ : ℕ, ∃ C₀ : ℝ, 0 ≤ C₀ ∧ ∃ γ₀ > (0 : ℝ), ∀ C : ℝ, C₀ ≤ C → ∀ γ ∈ Ioc (0 : ℝ) γ₀,
    ∀ N : ℕ, N₀ ≤ N → 2 ≤ N → ∀ n : ℕ, n₀ ≤ n →
      (N : ℝ) ^ (-c₂) ≤ (2 : ℝ) ^ (-(n : ℝ)) → (2 : ℝ) ^ (-(n : ℝ)) < (N : ℝ) ^ (-c₀) →
      ∀ q m₀ : ℝ,
        IsParamsRow d xs c₀ c₁ (-Real.log ((2 : ℝ) ^ (-(n : ℝ))) / Real.log N) q m₀ →
      ∀ t ∈ Icc (0 : ℝ) T,
      ∀ del : Finset (Fin N), del.card ≤ 2 →
      ∀ ξ : ℝ → ℝ, Measurable ξ → (∀ u, |ξ u| ≤ 1) →
        let r : ℝ := (2 : ℝ) ^ (-(n : ℝ))
        let r₀ : ℝ := (2 : ℝ) ^ (-(n₀ : ℝ))
        let h : ℝ := h₀ * r ^ a
        let b : ℝ := bb d e κ N r
        let H : ℝ := if (N : ℝ) ^ (-c₁) ≤ r then (N : ℝ) ^ (-q) else h
        let M : ℝ := (N : ℝ) ^ (-m₀)
        let α : ℝ := alpha d e
        let u₀ : ℝ := max (t - h) 0
        let keep : Finset (Fin N) := Finset.univ \ del
        let Λ : ℝ := 1 / (N * r ^ (((d : ℝ) - 1) / 2) * Real.sqrt h) + 1 / Real.sqrt N +
          Real.sqrt (h * H / (N * r))
        (r < (N : ℝ) ^ (-c₁) → ∀ retain : Bool, ∀ Zfix : Config d N,
            eLpNorm (fun Z => Tfine K χ ψ r₀ M δ H α r b h u₀ t f a₀ Zf keep
                (if retain then Finset.univ else keep) ξ (fun k => if k ∈ del then Zfix k else Z k)) 2
                (densAtN f t N) ≤
              ENNReal.ofReal (C * Acal d e N r * (Λ + h ^ 2 + b ^ (3 / 2 : ℝ))) ∧
            C * Acal d e N r * (Λ + h ^ 2 + b ^ (3 / 2 : ℝ)) ≤ C * (N : ℝ) ^ (-γ)) := by
  have hαs : 1 + s ≤ alpha d e := one_add_s_le_alpha d hd35 s hrange hrow (fun h5 => (hx h5).2.2)
  obtain ⟨-, he0, he1, hα1, -, -, hρ1, -, -, -, hc₁0, hc₁₂, hc₂α, κR, δR, mlo, g, -, -, -, -, -, -, hthird⟩ :=
    row_facts hd35 hrange hx hrow
  obtain ⟨κS, hκS, δ₁, hδ₁, hδ₁1, hreg⟩ := tasm_regime hd35 hrange hx hrow
  obtain ⟨γ₀, hγ₀, hrate⟩ := tasm_rate hd35 hrow
  have hc₂0 : 0 < c₂ := lt_of_lt_of_le hc₁0 hc₁₂
  have hxs : 0 < xStar e := by simp only [xStar]; linarith
  have hκb : 0 < (1 - c₂ * (alpha d e - 1)) / c₂ := div_pos (by linarith) hc₂0
  refine ⟨min (xStar e) ((1 - c₂ * (alpha d e - 1)) / c₂), lt_min hxs hκb, fun κ hκ => ?_⟩
  have hκx : κ ≤ xStar e := hκ.2.le.trans (min_le_left _ _)
  have hκc : c₂ * (alpha d e - 1 + κ) ≤ 1 := by
    have h1 : κ < (1 - c₂ * (alpha d e - 1)) / c₂ := hκ.2.trans_le (min_le_right _ _)
    rw [lt_div_iff₀ hc₂0] at h1
    nlinarith
  refine ⟨δ₁, hδ₁, fun δ hδ => ?_⟩
  have hδ1 : δ < 1 := hδ.2.trans_le hδ₁1
  refine ⟨1, one_pos, fun h₀ hh₀ => ?_⟩
  refine ⟨1 / 2, by norm_num, fun n₀ hn₀ => ?_⟩
  have hr₀ : (0 : ℝ) < (2 : ℝ) ^ (-(n₀ : ℝ)) := by positivity
  have hr₀d : ∃ n₀' : ℕ, (2 : ℝ) ^ (-(n₀ : ℝ)) = (2 : ℝ) ^ (-(n₀' : ℝ)) := ⟨n₀, rfl⟩
  obtain ⟨C₂, hC₂, Cs, hCs, hsq⟩ := tasm_sq_le hd hd35 hs0 hKreg hK hrange hχ hw hf₀ ha₀ hT hf hZ hψ hαs hr₀ hr₀d
  obtain ⟨C₁, hC₁, N₁, hsq'⟩ := hsq κS 1 hκS δ hδ.1 hδ1
  obtain ⟨C₃, hC₃, N₂, hG⟩ := hG6 _ hr₀ hr₀d e κS 1 hκS hαs δ hδ.1 hδ1
  obtain ⟨N₃, hN₃⟩ := hrate κ hκ.1 hκx h₀ hh₀.1 hh₀.2
  obtain ⟨N₄, hN₄⟩ := hreg δ hδ.1 hδ.2 h₀ hh₀.1 hh₀.2 _ hr₀
  obtain ⟨Cb, hCb0, hCb⟩ := tPair_abs_le hd hs0 hKreg hK hrange hχ hw hf₀ hf hZ ha₀ hT hψ
  set q₀ : ℝ := 1 + c₂ + c₂ * beta e + alpha d e + c₂ * (1 + s) with hq₀
  set p : ℝ := q₀ * (2 * d + 8) with hp
  obtain ⟨Cg, N₅, hgood⟩ := shift_good hd35 K s hs0 hKreg CK hK hrange w f₀ hw hf₀ T hT f Φ hf Zf hZ _ hr₀ hr₀d
    e κS 1 hκS hαs δ hδ.1 hδ1 (p + 2 * c₂ * rho d e)
  set KB : ℝ := |Cs * CK| * 2 ^ (1 + s) with hKB
  have hKB0 : 0 ≤ KB := by positivity
  set Kp : ℝ := C₁ + KB ^ 2 + C₃ * (3 + 1 / Real.log 2) with hKp
  have hKp0 : 0 ≤ Kp := by
    have : 0 < Real.log 2 := Real.log_pos (by norm_num)
    positivity
  set Kt : ℝ := C₁ + C₃ + 4 * C₂ ^ 2 + Kp * max Cg 0 with hKt
  refine ⟨max (max (max N₁ N₂) (max N₃ N₄)) N₅, Real.sqrt Kt, Real.sqrt_nonneg _, γ₀, hγ₀,
    fun C hC γ hγ N hN hN2 n hn hrl hrc₀ q m₀ hpr t ht del hdel ξ hξm hξ => ?_⟩
  have hle₁ : N₁ ≤ N := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_left _ _) |>.trans hN)
  have hle₂ : N₂ ≤ N := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_left _ _) |>.trans hN)
  have hle₃ : N₃ ≤ N := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_left _ _) |>.trans hN)
  have hN₄' : N₄ ≤ N := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_left _ _) |>.trans hN)
  have hle₅ : N₅ ≤ N := (le_max_right _ _).trans hN
  intro r r₀ h b H M α u₀ keep Λ hrc retain Zfix
  have hHh : H = h := ite_eq_right_iff.2 fun h' => absurd h' (not_le.2 hrc)
  have hN2' : (2 : ℝ) ≤ N := by exact_mod_cast hN2
  have hN1 : (1 : ℝ) ≤ N := by linarith
  have hN0 : (0 : ℝ) < N := by linarith
  have hr0 : 0 < r := by positivity
  have hrr₀ : r ≤ r₀ := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by exact_mod_cast neg_le_neg (Nat.cast_le.2 hn))
  have hr12 : r ≤ 1 / 2 := hrr₀.trans hn₀
  have hr1 : r ≤ 1 := by linarith
  have hh0 : 0 < h := mul_pos hh₀.1 (Real.rpow_pos_of_pos hr0 _)
  have hh1 : h ≤ 1 := (mul_le_mul hh₀.2 (Real.rpow_le_one hr0.le hr1 (by
    obtain ⟨-, -, -, -, -, -, -, -, ha0, -⟩ := row_facts hd35 hrange hx hrow; exact ha0.le))
    (Real.rpow_nonneg hr0.le _) zero_le_one).trans_eq (one_mul 1)
  have hR : ShiftRegime d e κS 1 r₀ δ N h M := hN₄ N hN₄' r hrl hrc q m₀ hpr
  obtain ⟨hc1, -⟩ := logdiv_third (by linarith : (1 : ℝ) < N) hrl hrc
  obtain ⟨-, hm1, -, -, -⟩ := hthird _ q m₀ hpr hc1
  have hβ : 0 ≤ beta e := by simp only [beta]; linarith
  obtain ⟨hbl, hb1⟩ := bb_bounds (κ := κ) hN1 hr0 hr1 hrl hc₂0.le hβ (by linarith [hκ.1]) hκc
  have hb0 : 0 < b := (Real.rpow_pos_of_pos hN0 _).trans_le hbl
  have hu₀0 : 0 ≤ u₀ := le_max_right _ _
  have hu₀t : u₀ ≤ t := max_le (by linarith) ht.1
  have htu₀ : t - u₀ ≤ h := by have := le_max_left (t - h) 0; linarith
  set src : Finset (Fin N) := if retain then Finset.univ else keep with hsrc_def
  have hkd : ∀ k ∈ keep, k ∉ del := fun k hk => (Finset.mem_sdiff.1 hk).2
  have hsrc : src ⊆ keep ∪ del := by
    intro k _
    by_cases hk : k ∈ del
    · exact Finset.mem_union_right _ hk
    · exact Finset.mem_union_left _ (Finset.mem_sdiff.2 ⟨Finset.mem_univ _, hk⟩)
  have hsk : (src \ keep).card ≤ 6 := by
    have : src \ keep ⊆ del := by
      intro k hk
      obtain ⟨-, hk2⟩ := Finset.mem_sdiff.1 hk
      by_contra hd'
      exact hk2 (Finset.mem_sdiff.2 ⟨Finset.mem_univ _, hd'⟩)
    exact (Finset.card_le_card this).trans (by omega)
  have hPr : ∀ p ∈ tasmPairs keep, p.1 ≠ p.2 ∧ p.1 ∈ keep ∧ p.2 ∈ keep := fun p hp => by
    obtain ⟨⟨h1, h2⟩, h3⟩ := mem_tasmPairs.1 hp
    exact ⟨Ne.symm h3, h1, h2⟩
  have hRsum := hG N hle₂ h M hR t ht b hb0 keep src hsk del hkd Zfix (tasmPairs keep) hPr r hr0 hr12 h hh0 ξ hξm
    hξ u₀ le_rfl hu₀t htu₀
  have hint := hsq' h M N hle₁ hR t ht keep src del hkd hsrc hsk hdel Zfix r ⟨hr0, hr12⟩ b ⟨hb0, hb1⟩ ξ hξm hξ _
    hRsum
  -- the bad-event probability
  set P : ℝ := (densAtN f t N {Y | ¬ GoodEvent 1 e r₀ δ h M Zf t keep Y}).toReal with hP
  have hP0 : 0 ≤ P := ENNReal.toReal_nonneg
  have hPb : P ≤ max Cg 0 * (N : ℝ) ^ (-(p + 2 * c₂ * rho d e)) := by
    refine ENNReal.toReal_le_of_le_ofReal (by positivity) ((hgood N hle₅ h M hR t ht keep).trans ?_)
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hN0.le _))
  -- the polynomial coefficient
  set Bd : ℝ := ((N : ℝ) - 1)⁻¹ * (h⁻¹ * ((t - u₀) * (Cs * b⁻¹ * (CK * 2 ^ (1 + s) * r ^ (-(1 + s)))))) with hBd
  have hBdle : |Bd| ≤ KB * b⁻¹ * r ^ (-(1 + s)) := by
    have hf1 : 0 ≤ ((N : ℝ) - 1)⁻¹ * (h⁻¹ * (t - u₀)) :=
      mul_nonneg (inv_nonneg.2 (by linarith)) (mul_nonneg (inv_nonneg.2 hh0.le) (by linarith))
    have hf1' : ((N : ℝ) - 1)⁻¹ * (h⁻¹ * (t - u₀)) ≤ 1 := by
      have a1 : ((N : ℝ) - 1)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
      have a2 : h⁻¹ * (t - u₀) ≤ 1 := by
        rw [inv_mul_le_iff₀ hh0]; linarith
      exact (mul_le_mul a1 a2 (mul_nonneg (inv_nonneg.2 hh0.le) (by linarith)) zero_le_one).trans_eq (one_mul 1)
    have hf3 : 0 ≤ 2 ^ (1 + s) * b⁻¹ * r ^ (-(1 + s)) := by positivity
    rw [show Bd = (((N : ℝ) - 1)⁻¹ * (h⁻¹ * (t - u₀))) * (Cs * CK) * (2 ^ (1 + s) * b⁻¹ * r ^ (-(1 + s))) by
      rw [hBd]; ring, abs_mul, abs_mul, abs_of_nonneg hf1, abs_of_nonneg hf3]
    calc ((N : ℝ) - 1)⁻¹ * (h⁻¹ * (t - u₀)) * |Cs * CK| * (2 ^ (1 + s) * b⁻¹ * r ^ (-(1 + s)))
        ≤ 1 * |Cs * CK| * (2 ^ (1 + s) * b⁻¹ * r ^ (-(1 + s))) := by gcongr
      _ = KB * b⁻¹ * r ^ (-(1 + s)) := by rw [hKB]; ring
  have hpol := tasm_pol_le (d := d) (e := e) (m₀ := m₀) (C₁ := C₁) (C₃ := C₃) hN2' hr0 hr1 hrl hc₂0.le hh0 hh1 hb0
    hbl hβ (by linarith) (by linarith) hm1 hs0 hC₁ hC₃ hKB0 hBdle
  set Pol : ℝ := C₁ * Acal d e N r ^ 2 * (b⁻¹ ^ 2 / (N * (r ^ d) ^ 2)) + (N : ℝ) ^ 4 * Bd ^ 2 +
        C₃ * Acal d e N r ^ 2 * ((h * h / (N * r)) *
          ((1 + (max 1 0 / Real.log 2 * Real.log N + 2) * ((N : ℝ) ^ (-m₀)) ^ (-alpha d e)) * b⁻¹ ^ 2) / (r ^ d) ^ 2)
    with hPol
  have hX := hint.trans_eq (show _ = C₁ * Acal d e N r ^ 2 * (1 / N + 1 / (N ^ 2 * r ^ (d - 1) * h)) +
      (N : ℝ) ^ 4 * (C₂ * ((N : ℝ) - 1)⁻¹ * r ^ ((d : ℝ) - alpha d e) * (h ^ 2 + b ^ (3 / 2 : ℝ))) ^ 2 +
      C₃ * Acal d e N r ^ 2 * (h * h / (N * r)) + Pol * P by rw [hPol]; ring)
  have habs := tasm_absorb (by omega : 1 ≤ d) hN2' hr0 hrl hh0 hb0 (by linarith) hC₁ hC₃ hKp0 hP0 hpol hPb hX
  -- the frozen form
  simp only [Λ, α]
  rw [hHh]
  have hrate' := hN₃ N hle₃ r hrl hrc q m₀ hpr
  set L : ℝ := Acal d e N r * ((1 / (N * r ^ (((d : ℝ) - 1) / 2) * Real.sqrt h) + 1 / Real.sqrt N +
        Real.sqrt (h * h / (N * r))) + h ^ 2 + b ^ (3 / 2 : ℝ)) with hL
  have hL0 : 0 ≤ L := by rw [hL]; exact mul_nonneg (mul_nonneg hN0.le (Real.rpow_nonneg hr0.le _)) (by positivity)
  have hC0 : 0 ≤ C := (Real.sqrt_nonneg _).trans hC
  refine ⟨?_, ?_⟩
  · -- the L² bound
    have hprob : IsProbabilityMeasure (densAtN f t N) := by
      have := isProbabilityMeasure_densAt hf₀ hf ht
      unfold densAtN; infer_instance
    have hsum : ∀ Z : Config d N, Tfine K χ ψ r₀ M δ h (alpha d e) r b h u₀ t f a₀ Zf keep src ξ
        (fun k => if k ∈ del then Zfix k else Z k) = ∑ p ∈ tasmPairs keep,
          tPair K χ ψ r₀ M δ h (alpha d e) r b h u₀ t f a₀ Zf src ξ (zdMap del Zfix Z) p.1 p.2 :=
      fun Z => (Tfine_zd_eq_sum_tPair K χ ψ r₀ M δ h (alpha d e) r b h u₀ t f a₀ Zf keep src del ξ Zfix Z).trans
        (sum_tasmPairs keep fun i j => tPair K χ ψ r₀ M δ h (alpha d e) r b h u₀ t f a₀ Zf src ξ (zdMap del Zfix Z) i j)
    have hM0 : 0 < M := Real.rpow_pos_of_pos hN0 _
    have hmeas : Measurable fun Z : Config d N => Tfine K χ ψ r₀ M δ h (alpha d e) r b h u₀ t f a₀ Zf keep src ξ
        (fun k => if k ∈ del then Zfix k else Z k) := by
      simp only [hsum]
      exact Finset.measurable_sum _ fun p _ => (measurable_tPair hd hs0 hKreg hK hrange hχ hw hf₀ hf hZ hr₀ hM0 ha₀.1
        ha₀.2.1 hψ hb0 δ h (alpha d e) hr0 h ht hu₀0 hu₀t src hξm p.1 p.2).comp (measurable_zdMap del Zfix)
    set B₁ : ℝ := ((N : ℝ) - 1)⁻¹ * (h⁻¹ * ((t - u₀) * (Cb * b⁻¹ * (CK * 2 ^ (1 + s) * r ^ (-(1 + s))))))
    have hbd : ∀ Z : Config d N, |Tfine K χ ψ r₀ M δ h (alpha d e) r b h u₀ t f a₀ Zf keep src ξ
        (fun k => if k ∈ del then Zfix k else Z k)| ≤ (tasmPairs keep).card • B₁ := by
      intro Z
      rw [hsum]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_card_nsmul _ _ _ fun p _ => ?_)
      exact hCb r₀ M δ h (alpha d e) r b h u₀ t N src ξ (zdMap del Zfix Z) p.1 p.2 hr0 hr12 hb0 hh0
        (by linarith) hξ ht hu₀0 hu₀t
    refine (eLpNorm_two_le_of_integral_sq hmeas hbd habs).trans (ENNReal.ofReal_le_ofReal ?_)
    rw [Real.sqrt_mul' _ (sq_nonneg L), Real.sqrt_sq hL0, mul_assoc]
    exact mul_le_mul_of_nonneg_right hC hL0
  · -- eq:Tbound
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left (hrate'.trans ?_) hC0
    exact Real.rpow_le_rpow_of_exponent_le hN1 (by linarith [hγ.2])

end KineticRiesz.Impl.LaneC.PropGradientAux
