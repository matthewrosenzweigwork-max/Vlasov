module

public import KineticRiesz.Impl.LaneC.LemPairAssembly
public import KineticRiesz.Impl.LaneC.LemPairTable
public import KineticRiesz.Frozen.LaneC.Sec2.WithVel
public import KineticRiesz.Frozen.LaneC.Sec2.PairBVelDeriv
public import KineticRiesz.Frozen.LaneC.Sec2.PairBScoreDeriv
public import KineticRiesz.Frozen.LaneC.Sec2.InRange1

/-!
# lem:pair: parameter choices (l.1196-1201, l.1234) and assembly of the conclusion

`lem_pair_of_row8` derives the frozen conclusion of `lem:pair` from the standing hypotheses and the
per-window row-8 statement `Row8Window` (eq:Bp and the a.e. differentiability conjuncts). The
latter is proved separately (PRD-14); this file only performs the parameter choices.
-/

set_option autoImplicit false

public section

open Set Filter Topology MeasureTheory Metric
open scoped NNReal ENNReal ContDiff

namespace KineticRiesz.Impl.LaneC.LemPairAux

open KineticRiesz KineticRiesz.Exponents KineticRiesz.LaneC.Sec2 KineticRiesz.Impl.LaneC.PairFlow
  KineticRiesz.Impl.LaneD.PairParams

variable {d : ℕ}

/-- The row-8 conjuncts of `lem:pair` (eq:Bp, the a.e. differentiability in the endpoint velocities,
and the second-range score-only bound), for every admissible window. -/
@[expose] def Row8Window (K : Pos d → Pos d) (χ : Pos d → ℝ) (ψ : ℝ → ℝ) (f : ℝ → Phase d → ℝ)
    (a₀ : Phase d → ℝ) (T : ℝ≥0) (Z : Icc (0 : ℝ) T → Icc (0 : ℝ) T → Phase d → Phase d)
    (s : ℝ) : Prop :=
  ∃ CF : ℝ≥0, ∃ Cp : ℝ → ℝ, ∀ {e : ℝ} {N : ℕ} {R r h b lam E u₀ t : ℝ} {LR : ℝ≥0}
    {cutoff : Bool} {P : Phase d × Phase d → ℝ → Phase d × Phase d},
    s ≤ alpha d e - 1 → 2 ≤ N → 0 < r → r ≤ 1 / 2 → r < h → 0 < h → h ≤ 1 → 0 ≤ u₀ → u₀ ≤ t →
    t - u₀ ≤ h → t ≤ T → 0 < lam → lam ≤ b → b ≤ 1 → LipschitzWith LR (KR K χ R) →
    ((CF : ℝ) + 2 * (((N : ℝ) - 1)⁻¹ * LR)) * h ^ 2 ≤ 1 / 32 →
    (∀ y, ‖((N : ℝ) - 1)⁻¹ • KR K χ R y‖ ≤ E) → E * h ≤ lam →
    IsPairPath K χ f N R u₀ t P →
    (∀ᵐ zz ∂((densAt f t).prod (densAt f t)), DifferentiableAt ℝ (fun vv =>
      pairB K χ ψ f (aAt a₀ Z) r b lam h u₀ t cutoff P (withVel zz vv)) (zz.1.2, zz.2.2)) ∧
    (∀ p ∈ Ioo (1 : ℝ) 2,
      eLpNorm (fun zz => ‖pairBVelDeriv K χ ψ f (aAt a₀ Z) r b lam h u₀ t cutoff P zz‖)
        (ENNReal.ofReal p) ((densAt f t).prod (densAt f t)) ≤
      ENNReal.ofReal (Cp p * r ^ (((d : ℝ) - 1) / p + 1 - alpha d e) * h ^ (1 / p) *
        (h / r + b ^ (-(max (2 - 5 / (2 * p)) 0))))) ∧
    (∀ p ∈ Ioo (1 : ℝ) 2,
      (∀ᵐ zz ∂((densAt f t).prod (densAt f t)), DifferentiableAt ℝ (fun vv =>
        ∫ u in u₀..t, (1 - (t - u) / h) *
          inner ℝ (Kr K χ r ((P zz u).1.1 - (P zz u).2.1))
            (ψ (aAt a₀ Z u (P (withVel zz vv) u).1 / b) •
              velScore (f u) (P (withVel zz vv) u).1)) (zz.1.2, zz.2.2)) ∧
      eLpNorm (fun zz => ‖pairBScoreDeriv K χ ψ f (aAt a₀ Z) r b h u₀ t P zz‖)
        (ENNReal.ofReal p) ((densAt f t).prod (densAt f t)) ≤
      ENNReal.ofReal (Cp p * r ^ (((d : ℝ) - 1) / p + 1 - alpha d e) * h ^ (1 / p) *
        b ^ (-(max (2 - 5 / (2 * p)) 0))))

/-- The pair-kernel data of one window: a Lipschitz constant of `K^{[R]}`, `R = r^{0.46}`, with the
smallness `Λ h² ≤ 1/32` for both force constants, and a bound `E` on `(N-1)⁻¹|K^{[R]}|` with
`E h ≤ λ` (eq:table for `d = 2`; `K^{[R]} = 0` for `d ≠ 2`). -/
theorem kr_window (hd : 2 ≤ d) {K : Pos d → Pos d} {χ : Pos d → ℝ}
    {s CK CKR e a κ c₀ c₁ h₀ r : ℝ} {N : ℕ} {CF CF' : ℝ≥0} (hs0 : 0 ≤ s)
    (hK : KernelBounds s CK K) (hχ : IsRadialCutoff χ) (hCK : 0 ≤ CK) (hCKR0 : 0 ≤ CKR)
    (hLipKR : ∀ R : ℝ, 0 < R → R ≤ 1 →
      LipschitzWith (Real.toNNReal (CKR * R ^ (-(2 + s)))) (KR K χ R))
    (hN : 2 ≤ N) (hr0 : 0 < r) (hr1 : r ≤ 1) (hsα : s ≤ alpha d e - 1) (hκ0 : 0 ≤ κ)
    (hc0 : 0 < c₀) (hc2 : d = 2 → c₁ = c₀) (hNr : (N : ℝ) ^ (-c₁) ≤ r)
    (hd2f : d = 2 → 0.46 * (alpha 2 e + 1) - 2 * a < 1 / c₀ ∧
      0 < a - 0.46 * alpha 2 e + alpha 2 e - 1)
    (hh₀ : 0 < h₀) (hCmh : ((CF : ℝ) + CF' + 4 * CKR + 2 * CK + 1) * h₀ ≤ 1 / 64)
    (hra1 : r ^ a ≤ 1) (ha0 : 0 ≤ r ^ a) (hlam0 : 0 < lam d e κ N r) :
    ∃ (LR : ℝ≥0) (E : ℝ), LipschitzWith LR (KR K χ (r ^ (0.46 : ℝ))) ∧
      ((CF : ℝ) + 2 * (((N : ℝ) - 1)⁻¹ * LR)) * (h₀ * r ^ a) ^ 2 ≤ 1 / 32 ∧
      ((CF' : ℝ) + 2 * (((N : ℝ) - 1)⁻¹ * LR)) * (h₀ * r ^ a) ^ 2 ≤ 1 / 32 ∧
      (∀ y, ‖((N : ℝ) - 1)⁻¹ • KR K χ (r ^ (0.46 : ℝ)) y‖ ≤ E) ∧
      E * (h₀ * r ^ a) ≤ lam d e κ N r := by
  set Cm : ℝ := (CF : ℝ) + CF' + 4 * CKR + 2 * CK + 1 with hCm
  have hCF0 : (0 : ℝ) ≤ CF := CF.2
  have hCF'0 : (0 : ℝ) ≤ CF' := CF'.2
  have hCm1 : 1 ≤ Cm := by rw [hCm]; linarith
  have hh₀1 : h₀ ≤ 1 / 64 := by
    have := le_mul_of_one_le_left hh₀.le hCm1
    linarith
  have hhh₀ : h₀ * r ^ a ≤ h₀ := mul_le_of_le_one_right hh₀.le hra1
  have hh0 : 0 ≤ h₀ * r ^ a := mul_nonneg hh₀.le ha0
  set h : ℝ := h₀ * r ^ a with hhdef
  have hh₀sq : h₀ ^ 2 ≤ h₀ := by
    rw [pow_two]; exact mul_le_of_le_one_right hh₀.le (by linarith)
  have hhsq : h ^ 2 ≤ h₀ := (pow_le_pow_left₀ hh0 hhh₀ 2).trans hh₀sq
  have hR0 : 0 < r ^ (0.46 : ℝ) := Real.rpow_pos_of_pos hr0 _
  have hR1 : r ^ (0.46 : ℝ) ≤ 1 := Real.rpow_le_one hr0.le hr1 (by norm_num)
  have hN1 : (1 : ℝ) ≤ (N : ℝ) - 1 := by
    have : (2 : ℝ) ≤ N := by exact_mod_cast hN
    linarith
  have hNi0 : 0 ≤ ((N : ℝ) - 1)⁻¹ := inv_nonneg.2 (by linarith)
  have hh₀ : 0 < h₀ ∧ True := ⟨hh₀, trivial⟩
  by_cases hd2 : d = 2
  · subst hd2
    have hX := hd2f rfl
    have hNr0 : (N : ℝ) ^ (-c₀) ≤ r := hc2 rfl ▸ hNr
    have hLRv : 0 ≤ CKR * (r ^ (0.46 : ℝ)) ^ (-(2 + s)) := by positivity
    have key1 := pair_h2L_le (h₀ := h₀) hN hc0 hNr0 hr1 hsα hX.1
    have hexp : (r ^ (0.46 : ℝ)) ^ (-(1 + s) - 1) = (r ^ (0.46 : ℝ)) ^ (-(2 + s)) := by
      congr 1; ring
    rw [hexp] at key1
    have hLR : (((N : ℝ) - 1)⁻¹ * (Real.toNNReal (CKR * (r ^ (0.46 : ℝ)) ^ (-(2 + s))) : ℝ)) *
        h ^ 2 ≤ CKR * (2 * h₀ ^ 2) := by
      rw [Real.coe_toNNReal _ hLRv]
      calc ((N : ℝ) - 1)⁻¹ * (CKR * (r ^ (0.46 : ℝ)) ^ (-(2 + s))) * h ^ 2
          = CKR * (h ^ 2 * (((N : ℝ) - 1)⁻¹ * (r ^ (0.46 : ℝ)) ^ (-(2 + s)))) := by ring
        _ ≤ CKR * (2 * h₀ ^ 2) := mul_le_mul_of_nonneg_left key1 hCKR0
    refine ⟨Real.toNNReal (CKR * (r ^ (0.46 : ℝ)) ^ (-(2 + s))),
      ((N : ℝ) - 1)⁻¹ * (CK * (r ^ (0.46 : ℝ)) ^ (-(1 + s))), hLipKR _ hR0 hR1, ?_, ?_,
      fun y => ?_, ?_⟩
    · have h1 : (CF : ℝ) * h ^ 2 ≤ CF * h₀ := mul_le_mul_of_nonneg_left hhsq hCF0
      have h2 : CKR * (2 * h₀ ^ 2) ≤ CKR * (2 * h₀) :=
        mul_le_mul_of_nonneg_left (by linarith) hCKR0
      have h3 : ((CF : ℝ) + 4 * CKR) * h₀ ≤ Cm * h₀ := by
        apply mul_le_mul_of_nonneg_right _ hh₀.1.le; rw [hCm]; linarith
      have e : ((CF : ℝ) + 2 * (((N : ℝ) - 1)⁻¹ *
          (Real.toNNReal (CKR * (r ^ (0.46 : ℝ)) ^ (-(2 + s))) : ℝ))) * h ^ 2 =
          CF * h ^ 2 + 2 * ((((N : ℝ) - 1)⁻¹ *
          (Real.toNNReal (CKR * (r ^ (0.46 : ℝ)) ^ (-(2 + s))) : ℝ)) * h ^ 2) := by ring
      have e3 : ((CF : ℝ) + 4 * CKR) * h₀ = CF * h₀ + 2 * (CKR * (2 * h₀)) := by ring
      rw [e]; linarith
    · have h1 : (CF' : ℝ) * h ^ 2 ≤ CF' * h₀ := mul_le_mul_of_nonneg_left hhsq hCF'0
      have h2 : CKR * (2 * h₀ ^ 2) ≤ CKR * (2 * h₀) :=
        mul_le_mul_of_nonneg_left (by linarith) hCKR0
      have h3 : ((CF' : ℝ) + 4 * CKR) * h₀ ≤ Cm * h₀ := by
        apply mul_le_mul_of_nonneg_right _ hh₀.1.le; rw [hCm]; linarith
      have e : ((CF' : ℝ) + 2 * (((N : ℝ) - 1)⁻¹ *
          (Real.toNNReal (CKR * (r ^ (0.46 : ℝ)) ^ (-(2 + s))) : ℝ))) * h ^ 2 =
          CF' * h ^ 2 + 2 * ((((N : ℝ) - 1)⁻¹ *
          (Real.toNNReal (CKR * (r ^ (0.46 : ℝ)) ^ (-(2 + s))) : ℝ)) * h ^ 2) := by ring
      have e3 : ((CF' : ℝ) + 4 * CKR) * h₀ = CF' * h₀ + 2 * (CKR * (2 * h₀)) := by ring
      rw [e]; linarith
    · rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hNi0]
      exact mul_le_mul_of_nonneg_left (norm_KR_le le_rfl hs0 hK hχ hR0 hR1 y) hNi0
    · have key2 := pair_disp_le_lam (κ := κ) hN hh₀.1.le hr0 hr1 hsα hκ0 hX.2
      have h2CK : 2 * CK * h₀ ≤ 1 := by
        have : 2 * CK * h₀ ≤ Cm * h₀ := by
          apply mul_le_mul_of_nonneg_right _ hh₀.1.le; rw [hCm]; linarith
        linarith
      calc ((N : ℝ) - 1)⁻¹ * (CK * (r ^ (0.46 : ℝ)) ^ (-(1 + s))) * h
          = CK * (((N : ℝ) - 1)⁻¹ * h * (r ^ (0.46 : ℝ)) ^ (-(1 + s))) := by ring
        _ ≤ CK * (2 * h₀ * lam 2 e κ N r) := mul_le_mul_of_nonneg_left key2 hCK
        _ = (2 * CK * h₀) * lam 2 e κ N r := by ring
        _ ≤ 1 * lam 2 e κ N r := mul_le_mul_of_nonneg_right h2CK hlam0.le
        _ = lam 2 e κ N r := one_mul _
  · have hKR0 : KR K χ (r ^ (0.46 : ℝ)) = 0 := funext fun y => by simp [KR, hd2]
    refine ⟨0, 0, ?_, ?_, ?_, fun y => ?_, ?_⟩
    · rw [hKR0]; exact LipschitzWith.const (0 : Pos d)
    · simp only [NNReal.coe_zero, mul_zero, add_zero]
      have := mul_le_mul_of_nonneg_left hhsq hCF0
      have h3 : (CF : ℝ) * h₀ ≤ Cm * h₀ := by
        apply mul_le_mul_of_nonneg_right _ hh₀.1.le; rw [hCm]; linarith
      linarith
    · simp only [NNReal.coe_zero, mul_zero, add_zero]
      have := mul_le_mul_of_nonneg_left hhsq hCF'0
      have h3 : (CF' : ℝ) * h₀ ≤ Cm * h₀ := by
        apply mul_le_mul_of_nonneg_right _ hh₀.1.le; rw [hCm]; linarith
      linarith
    · rw [hKR0]; simp
    · rw [zero_mul]; exact hlam0.le

theorem lem_pair_of_row8 (hd : 2 ≤ d) (K : Pos d → Pos d) (s : ℝ) (hs0 : 0 ≤ s)
    (hKreg : ContDiffOn ℝ 2 K {0}ᶜ) (CK : ℝ) (hK : KernelBounds s CK K) (hrange : EqRange d s)
    (w f₀ : Phase d → ℝ) (hw : IsAdmissibleWeight w) (hf₀ : IsLengthAdmissible w f₀)
    (a₀ : Phase d → ℝ) (Ca : ℝ)
    (ha₀ : KineticRiesz.Impl.LaneB.Vacuum.IsLengthWitness w f₀ a₀ Ca)
    (T : ℝ≥0) (hT : ENNReal.ofReal T < vlasovTStar K w f₀)
    (χ : Pos d → ℝ) (hχ : IsRadialCutoff χ) (ψ : ℝ → ℝ) (hψ : IsScoreCutoff ψ)
    (f : ℝ → Phase d → ℝ) (Φ : ℝ → Phase d → Phase d) (hf : IsWeightedCharSol K w f₀ T f Φ)
    (Z : Icc (0 : ℝ) T → Icc (0 : ℝ) T → Phase d → Phase d)
    (hZ : IsVlasovTwoTimeFlowOn K T (fun t : Icc (0 : ℝ) T => f t) Z)
    (h8 : Row8Window K χ ψ f a₀ T Z s) :
    ∃ θ₁ > 0, ∀ e₂ xs : ℝ,
      (d = 2 → s ≤ e₂ ∧ 5 - Real.sqrt 22 - θ₁ < e₂ ∧ e₂ < 5 - Real.sqrt 22) →
      (5 ≤ d → 0 < xs ∧ xs < θ₁ ∧ s ≤ ((d : ℝ) - 1) / 2 - xs) →
    ∃ ε₁ > 0, ∀ ε ∈ Ioo (0 : ℝ) ε₁, ∀ e a c₀ c₁ c₂ : ℝ, IsTableRow d e₂ xs ε e a c₀ c₁ c₂ →
    ∃ κ₁ > 0, ∀ κ ∈ Ioo (0 : ℝ) κ₁,
    ∃ C : ℝ, ∃ Cp : ℝ → ℝ,
    ∃ h0bar > 0, ∀ h₀ ∈ Ioc (0 : ℝ) h0bar,
    ∃ rbar > 0, ∃ N₀ : ℕ,
    ∀ N : ℕ, N₀ ≤ N → 2 ≤ N → ∀ n : ℕ, (2 : ℝ) ^ (-(n : ℝ)) ≤ rbar →
      (N : ℝ) ^ (-c₁) ≤ (2 : ℝ) ^ (-(n : ℝ)) →
      ∀ t ∈ Icc (0 : ℝ) T,
      ∃ P : Phase d × Phase d → ℝ → Phase d × Phase d,
        IsPairPath K χ f N (((2 : ℝ) ^ (-(n : ℝ))) ^ (0.46 : ℝ))
          (max (t - h₀ * ((2 : ℝ) ^ (-(n : ℝ))) ^ a) 0) t P ∧
        (∀ P', IsPairPath K χ f N (((2 : ℝ) ^ (-(n : ℝ))) ^ (0.46 : ℝ))
          (max (t - h₀ * ((2 : ℝ) ^ (-(n : ℝ))) ^ a) 0) t P' →
          ∀ zz, ∀ u ∈ Icc (max (t - h₀ * ((2 : ℝ) ^ (-(n : ℝ))) ^ a) 0) t, P' zz u = P zz u) ∧
        eLpNorm (pairB K χ ψ f (aAt a₀ Z) ((2 : ℝ) ^ (-(n : ℝ))) (bb d e κ N ((2 : ℝ) ^ (-(n : ℝ))))
            (lam d e κ N ((2 : ℝ) ^ (-(n : ℝ)))) (h₀ * ((2 : ℝ) ^ (-(n : ℝ))) ^ a)
            (max (t - h₀ * ((2 : ℝ) ^ (-(n : ℝ))) ^ a) 0) t
            (inRange1 N c₀ ((2 : ℝ) ^ (-(n : ℝ)))) P) 2 ((densAt f t).prod (densAt f t)) +
          ENNReal.ofReal (h₀ * ((2 : ℝ) ^ (-(n : ℝ))) ^ a) *
          eLpNorm (pairA K χ ψ f (aAt a₀ Z) ((2 : ℝ) ^ (-(n : ℝ))) (bb d e κ N ((2 : ℝ) ^ (-(n : ℝ))))
            (lam d e κ N ((2 : ℝ) ^ (-(n : ℝ)))) (h₀ * ((2 : ℝ) ^ (-(n : ℝ))) ^ a)
            (max (t - h₀ * ((2 : ℝ) ^ (-(n : ℝ))) ^ a) 0) t
            (inRange1 N c₀ ((2 : ℝ) ^ (-(n : ℝ)))) P) 2 ((densAt f t).prod (densAt f t)) ≤
          ENNReal.ofReal (C * ((2 : ℝ) ^ (-(n : ℝ))) ^ xStar e *
            Real.sqrt (h₀ * ((2 : ℝ) ^ (-(n : ℝ))) ^ a)) ∧
        (∀ z : Phase d,
          eLpNorm (fun z' => pairB K χ ψ f (aAt a₀ Z) ((2 : ℝ) ^ (-(n : ℝ)))
            (bb d e κ N ((2 : ℝ) ^ (-(n : ℝ)))) (lam d e κ N ((2 : ℝ) ^ (-(n : ℝ))))
            (h₀ * ((2 : ℝ) ^ (-(n : ℝ))) ^ a) (max (t - h₀ * ((2 : ℝ) ^ (-(n : ℝ))) ^ a) 0) t
            (inRange1 N c₀ ((2 : ℝ) ^ (-(n : ℝ)))) P (z, z')) 2 (densAt f t) +
          eLpNorm (fun z' => pairB K χ ψ f (aAt a₀ Z) ((2 : ℝ) ^ (-(n : ℝ)))
            (bb d e κ N ((2 : ℝ) ^ (-(n : ℝ)))) (lam d e κ N ((2 : ℝ) ^ (-(n : ℝ))))
            (h₀ * ((2 : ℝ) ^ (-(n : ℝ))) ^ a) (max (t - h₀ * ((2 : ℝ) ^ (-(n : ℝ))) ^ a) 0) t
            (inRange1 N c₀ ((2 : ℝ) ^ (-(n : ℝ)))) P (z', z)) 2 (densAt f t) ≤
          ENNReal.ofReal (C * (aAt a₀ Z t z + bb d e κ N ((2 : ℝ) ^ (-(n : ℝ))))⁻¹ *
            ((2 : ℝ) ^ (-(n : ℝ))) ^ xStar e * Real.sqrt (h₀ * ((2 : ℝ) ^ (-(n : ℝ))) ^ a))) ∧
        ((N : ℝ) ^ (-c₀) ≤ (2 : ℝ) ^ (-(n : ℝ)) → ∀ zz : Phase d × Phase d,
          |pairB K χ ψ f (aAt a₀ Z) ((2 : ℝ) ^ (-(n : ℝ))) (bb d e κ N ((2 : ℝ) ^ (-(n : ℝ))))
            (lam d e κ N ((2 : ℝ) ^ (-(n : ℝ)))) (h₀ * ((2 : ℝ) ^ (-(n : ℝ))) ^ a)
            (max (t - h₀ * ((2 : ℝ) ^ (-(n : ℝ))) ^ a) 0) t true P zz| ≤
          C * ((2 : ℝ) ^ (-(n : ℝ))) ^ (1 - alpha d e) / lam d e κ N ((2 : ℝ) ^ (-(n : ℝ)))) ∧
        (∀ᵐ zz ∂((densAt f t).prod (densAt f t)), DifferentiableAt ℝ (fun vv =>
          pairB K χ ψ f (aAt a₀ Z) ((2 : ℝ) ^ (-(n : ℝ))) (bb d e κ N ((2 : ℝ) ^ (-(n : ℝ))))
            (lam d e κ N ((2 : ℝ) ^ (-(n : ℝ)))) (h₀ * ((2 : ℝ) ^ (-(n : ℝ))) ^ a)
            (max (t - h₀ * ((2 : ℝ) ^ (-(n : ℝ))) ^ a) 0) t
            (inRange1 N c₀ ((2 : ℝ) ^ (-(n : ℝ)))) P (withVel zz vv)) (zz.1.2, zz.2.2)) ∧
        (∀ p ∈ Ioo (1 : ℝ) 2,
          eLpNorm (fun zz => ‖pairBVelDeriv K χ ψ f (aAt a₀ Z) ((2 : ℝ) ^ (-(n : ℝ)))
            (bb d e κ N ((2 : ℝ) ^ (-(n : ℝ)))) (lam d e κ N ((2 : ℝ) ^ (-(n : ℝ))))
            (h₀ * ((2 : ℝ) ^ (-(n : ℝ))) ^ a) (max (t - h₀ * ((2 : ℝ) ^ (-(n : ℝ))) ^ a) 0) t
            (inRange1 N c₀ ((2 : ℝ) ^ (-(n : ℝ)))) P zz‖) (ENNReal.ofReal p)
            ((densAt f t).prod (densAt f t)) ≤
          ENNReal.ofReal (Cp p * ((2 : ℝ) ^ (-(n : ℝ))) ^ (((d : ℝ) - 1) / p + 1 - alpha d e) *
            (h₀ * ((2 : ℝ) ^ (-(n : ℝ))) ^ a) ^ (1 / p) *
            ((h₀ * ((2 : ℝ) ^ (-(n : ℝ))) ^ a) / (2 : ℝ) ^ (-(n : ℝ)) +
              bb d e κ N ((2 : ℝ) ^ (-(n : ℝ))) ^ (-(max (2 - 5 / (2 * p)) 0))))) ∧
        ((2 : ℝ) ^ (-(n : ℝ)) < (N : ℝ) ^ (-c₀) → ∀ p ∈ Ioo (1 : ℝ) 2,
          (∀ᵐ zz ∂((densAt f t).prod (densAt f t)), DifferentiableAt ℝ (fun vv =>
            ∫ u in (max (t - h₀ * ((2 : ℝ) ^ (-(n : ℝ))) ^ a) 0)..t,
              (1 - (t - u) / (h₀ * ((2 : ℝ) ^ (-(n : ℝ))) ^ a)) *
              inner ℝ (Kr K χ ((2 : ℝ) ^ (-(n : ℝ))) ((P zz u).1.1 - (P zz u).2.1))
                (ψ (aAt a₀ Z u (P (withVel zz vv) u).1 / bb d e κ N ((2 : ℝ) ^ (-(n : ℝ)))) •
                  velScore (f u) (P (withVel zz vv) u).1)) (zz.1.2, zz.2.2)) ∧
          eLpNorm (fun zz => ‖pairBScoreDeriv K χ ψ f (aAt a₀ Z) ((2 : ℝ) ^ (-(n : ℝ)))
            (bb d e κ N ((2 : ℝ) ^ (-(n : ℝ)))) (h₀ * ((2 : ℝ) ^ (-(n : ℝ))) ^ a)
            (max (t - h₀ * ((2 : ℝ) ^ (-(n : ℝ))) ^ a) 0) t P zz‖) (ENNReal.ofReal p)
            ((densAt f t).prod (densAt f t)) ≤
          ENNReal.ofReal (Cp p * ((2 : ℝ) ^ (-(n : ℝ))) ^ (((d : ℝ) - 1) / p + 1 - alpha d e) *
            (h₀ * ((2 : ℝ) ^ (-(n : ℝ))) ^ a) ^ (1 / p) *
            bb d e κ N ((2 : ℝ) ^ (-(n : ℝ))) ^ (-(max (2 - 5 / (2 * p)) 0)))) := by
  classical
  obtain ⟨θT, hθT, hTab⟩ := table_facts hd hrange
  obtain ⟨CF, C₀, -, hCore⟩ := pair_core_bounds hd hs0 hKreg hK hrange hw hf₀ ha₀ hT hχ hψ hf hZ
  obtain ⟨CF', Cp, hRow⟩ := h8
  obtain ⟨CKR, hCKR0, hLipKR⟩ := lipschitz_KR hd hs0 hKreg hK hχ
  have hCK := kernelBounds_nonneg hd hK
  refine ⟨min θT (1 / 2), lt_min hθT (by norm_num), fun e₂ xs h2 h5 => ?_⟩
  have hθ1 : min θT (1 / 2) ≤ θT := min_le_left _ _
  have hθ2 : min θT (1 / 2) ≤ 1 / 2 := min_le_right _ _
  obtain ⟨ε₁, hε₁, hε⟩ := hTab e₂ xs
    (fun hd2 => ⟨(h2 hd2).1, by linarith [(h2 hd2).2.1], (h2 hd2).2.2⟩)
    (fun hd5 => ⟨(h5 hd5).1, by linarith [(h5 hd5).2.1], (h5 hd5).2.2⟩)
  refine ⟨ε₁, hε₁, fun ε hεI e a c₀ c₁ c₂ hrow => ?_⟩
  obtain ⟨hsα, ha0, ha1, hc0, -, hd2f, κ₁, hκ₁, hκ⟩ := hε ε hεI e a c₀ c₁ c₂ hrow
  have hβ : 0 ≤ beta e := by
    unfold beta
    rcases hrow with ⟨hd2, he, -⟩ | ⟨-, he, -⟩ | ⟨-, he, -⟩ | ⟨hd5, he, -⟩ | ⟨hd6, he, -⟩
    · rw [he]; linarith [(h2 hd2).1]
    · rw [he]; norm_num
    · rw [he]; norm_num
    · rw [he]; have := (h5 (by omega)).2.1; linarith
    · rw [he]; have := (h5 (by omega)).2.1; linarith
  have hc2 : d = 2 → c₁ = c₀ := by
    intro hd2
    rcases hrow with ⟨-, -, -, -, h, -⟩ | ⟨h3, -⟩ | ⟨h4, -⟩ | ⟨h5', -⟩ | ⟨h6, -⟩
    · exact h
    all_goals omega
  refine ⟨κ₁, hκ₁, fun κ hκI => ?_⟩
  obtain ⟨hk0, hk1⟩ := hκ κ hκI
  have hκ0 : 0 ≤ κ := hκI.1.le
  set Cm : ℝ := (CF : ℝ) + CF' + 4 * CKR + 2 * CK + 1 with hCm
  have hCm1 : 1 ≤ Cm := by
    have : (0 : ℝ) ≤ CF := CF.2
    have : (0 : ℝ) ≤ CF' := CF'.2
    rw [hCm]; linarith
  refine ⟨C₀, Cp, 1 / (64 * Cm), by positivity, fun h₀ hh₀ => ?_⟩
  obtain ⟨rb, hrb, hlt⟩ := exists_lt_h ha1 hh₀.1
  refine ⟨min rb (1 / 2), lt_min hrb (by norm_num), 0, fun N _ hN n hn hNr t ht => ?_⟩
  have hr0 : 0 < (2 : ℝ) ^ (-(n : ℝ)) := by positivity
  have hr12 : (2 : ℝ) ^ (-(n : ℝ)) ≤ 1 / 2 := hn.trans (min_le_right _ _)
  have hr1 : (2 : ℝ) ^ (-(n : ℝ)) ≤ 1 := by linarith
  have hrh := hlt _ hr0 (hn.trans (min_le_left _ _))
  set r : ℝ := (2 : ℝ) ^ (-(n : ℝ)) with hrdef
  have hra1 : r ^ a ≤ 1 := Real.rpow_le_one hr0.le hr1 ha0.le
  have hh₀1 : h₀ ≤ 1 / 64 := by
    refine hh₀.2.trans ?_
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  have hhh₀ : h₀ * r ^ a ≤ h₀ := mul_le_of_le_one_right hh₀.1.le hra1
  have hh0 : 0 < h₀ * r ^ a := mul_pos hh₀.1 (Real.rpow_pos_of_pos hr0 a)
  set h : ℝ := h₀ * r ^ a with hhdef
  have hh1 : h ≤ 1 / 2 := by linarith
  set u₀ : ℝ := max (t - h) 0 with hu₀def
  have hu₀ : 0 ≤ u₀ := le_max_right _ _
  have hut : u₀ ≤ t := max_le (by linarith) ht.1
  have hth : t - u₀ ≤ h := by have := le_max_left (t - h) 0; linarith
  have hR0 : 0 < r ^ (0.46 : ℝ) := Real.rpow_pos_of_pos hr0 _
  have hR1 : r ^ (0.46 : ℝ) ≤ 1 := Real.rpow_le_one hr0.le hr1 (by norm_num)
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hlam0 : 0 < lam d e κ N r := by
    unfold lam; exact mul_pos (inv_pos.2 hNpos) (Real.rpow_pos_of_pos hr0 _)
  have hlam1 : lam d e κ N r ≤ 1 := lam_le_one (by omega) hNr hk0 hk1
  have hlamb : lam d e κ N r ≤ bb d e κ N r := lam_le_bb hlam0.le hlam1
  have hb1 : bb d e κ N r ≤ 1 :=
    max_le (Real.rpow_le_one hr0.le hr1 hβ) (Real.rpow_le_one hlam0.le hlam1 (by norm_num))
  obtain ⟨P, hP, huniq⟩ := pairPath_existsUnique hd hs0 hKreg hK hrange hw hf hχ hN hR0 hR1 hu₀
    hut ht.2 (hth.trans hh1)
  have hCmh : Cm * h₀ ≤ 1 / 64 := by
    have := hh₀.2
    rw [le_div_iff₀ (by positivity)] at this
    linarith
  obtain ⟨LR, E, hKRl, hsC, hsR, hE, hEh⟩ := kr_window (CF := CF) (CF' := CF') hd hs0 hK hχ hCK
    hCKR0 hLipKR hN hr0 hr1 hsα hκ0 hc0 hc2 hNr hd2f hh₀.1 hCmh hra1
    (Real.rpow_nonneg hr0.le _) hlam0
  have core := hCore (cutoff := inRange1 N c₀ r) hsα hN hr0 hr12 hh0 (by linarith) hu₀ hut hth
    ht.2 hlam0 hlamb hb1 hKRl hsC hE hEh hP
  have row := hRow (cutoff := inRange1 N c₀ r) hsα hN hr0 hr12 hrh hh0 (by linarith) hu₀ hut hth
    ht.2 hlam0 hlamb hb1 hKRl hsR hE hEh hP
  exact ⟨P, hP, huniq, core.1, core.2.1, fun _ zz => core.2.2 zz, row.1, row.2.1,
    fun _ p hp => row.2.2 p hp⟩

end KineticRiesz.Impl.LaneC.LemPairAux
