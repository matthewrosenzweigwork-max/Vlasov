module

public import KineticRiesz.Impl.LaneC.ShiftsUDVal
public import KineticRiesz.Impl.LaneC.LemFieldderRepeatPos

/-!
# S2 (eq:good): conditional means against `f_t` (l.1939-1945 "use eq:J for the conditioned summand")

`∫ J^H(y,·) f_t ≤ C H²` (eq:J with `f_t ≤ C ω_t`) and `∫ J_far(y,·) f_t ≤ C (#scales) H`
(`∫ g_far ω² ≤ C #scales` since `ρ = d - α > 0`, then the same Tonelli/flow argument).
-/

set_option autoImplicit false

public section
noncomputable section

namespace KineticRiesz.Impl.LaneC.ShiftsAux

open MeasureTheory Set KineticRiesz KineticRiesz.LaneC.Sec2 KineticRiesz.Exponents
open scoped ENNReal NNReal

variable {d : ℕ}

/-- From a weighted `ω_t` bound to a bound against `f_t dz`. -/
theorem integral_densAt_le {w : Phase d → ℝ} {f : ℝ → Phase d → ℝ} {t C' B : ℝ}
    (hfm : Measurable (f t)) (hC' : ∀ z, ENNReal.ofReal (f t z) ≤
      ENNReal.ofReal C' * ENNReal.ofReal (shearWeight w t z)) (hC'0 : 0 ≤ C') (hB0 : 0 ≤ B)
    {φ : Phase d → ℝ} (hφm : Measurable φ) (hφ0 : ∀ x, 0 ≤ φ x)
    (hB : ∫⁻ x, ENNReal.ofReal (φ x) * ENNReal.ofReal (shearWeight w t x) ≤ ENNReal.ofReal B) :
    ∫ x, φ x ∂(densAt f t) ≤ C' * B := by
  rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall hφ0) hφm.aestronglyMeasurable]
  refine ENNReal.toReal_le_of_le_ofReal (by positivity) ?_
  unfold densAt
  rw [lintegral_withDensity_eq_lintegral_mul _ hfm.ennreal_ofReal hφm.ennreal_ofReal]
  calc ∫⁻ x, ((fun z => ENNReal.ofReal (f t z)) * fun x => ENNReal.ofReal (φ x)) x
      ≤ ∫⁻ x, ENNReal.ofReal C' * (ENNReal.ofReal (φ x) * ENNReal.ofReal (shearWeight w t x)) :=
        lintegral_mono fun x => by
          simp only [Pi.mul_apply]
          calc ENNReal.ofReal (f t x) * ENNReal.ofReal (φ x)
              ≤ ENNReal.ofReal C' * ENNReal.ofReal (shearWeight w t x) * ENNReal.ofReal (φ x) :=
                mul_le_mul' (hC' x) le_rfl
            _ = _ := by ring
    _ = ENNReal.ofReal C' * ∫⁻ x, ENNReal.ofReal (φ x) * ENNReal.ofReal (shearWeight w t x) :=
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ ≤ ENNReal.ofReal C' * ENNReal.ofReal B := mul_le_mul' le_rfl hB
    _ = ENNReal.ofReal (C' * B) := (ENNReal.ofReal_mul hC'0).symm

/-- `∫ g_far(y,·) ω_a² ≤ A 3^d (#scales)`, uniformly in `a`, `y` (`α ≤ d`, scales `≤ 1`). -/
theorem lintegral_gFar_le (hd : 2 ≤ d) {w : Phase d → ℝ} (hw : IsAdmissibleWeight w) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ (a H α r₀ M K₀ N : ℝ), 1 ≤ N → 0 < M → N ^ (-K₀) ≤ M → M ≤ H →
      r₀ ≤ 1 → α ≤ d → ∀ y : Phase d,
      ∫⁻ z', ENNReal.ofReal (gFar H α r₀ y z') * ENNReal.ofReal (shearWeight w a z') ≤
        ENNReal.ofReal (A * (max K₀ 0 / Real.log 2 * Real.log N + 1)) := by
  obtain ⟨A, hA, hpos⟩ := lintegral_posMaj_le hd hw
  refine ⟨A * 3 ^ d, by positivity, fun a H α r₀ M K₀ N hN hM hMK hMH hr₀ hαd y => ?_⟩
  obtain ⟨n, hn⟩ := exists_dyadic_lt hM
  set F := (Finset.range n).filter
    (fun m : ℕ => H < (2 : ℝ) ^ (-(m : ℝ)) ∧ (2 : ℝ) ^ (-(m : ℝ)) ≤ r₀) with hF
  have e : ∀ z' : Phase d, gFar H α r₀ y z' = ∑ m ∈ F,
      ((2 : ℝ) ^ (-(m : ℝ))) ^ (-α) * posMaj ((2 : ℝ) ^ (-(m : ℝ))) (y.1 - z'.1) := fun z' => by
    unfold gFar
    rw [hF, Finset.sum_filter]
    refine tsum_eq_sum fun m hm => ?_
    have hmn : n ≤ m := by simpa using hm
    rw [ite_eq_right_iff.2]
    exact fun h => absurd (hn m hmn) (not_lt.2 (hMH.trans h.1.le))
  have hterm : ∀ m ∈ F, ∫⁻ z', ENNReal.ofReal (((2 : ℝ) ^ (-(m : ℝ))) ^ (-α) *
      posMaj ((2 : ℝ) ^ (-(m : ℝ))) (y.1 - z'.1)) * ENNReal.ofReal (shearWeight w a z') ≤
      ENNReal.ofReal (A * 3 ^ d) := by
    intro m hm
    have hm' := (Finset.mem_filter.1 hm).2
    set L := (2 : ℝ) ^ (-(m : ℝ))
    have hL : 0 < L := by positivity
    have hL1 : L ≤ 1 := hm'.2.trans hr₀
    refine (hpos a (L ^ (-α)) L y.1 (by positivity) hL).trans (ENNReal.ofReal_le_ofReal ?_)
    have e2 : L ^ (-α) * A * (3 * L) ^ d = A * 3 ^ d * L ^ ((d : ℝ) - α) := by
      rw [mul_pow, Real.rpow_sub hL, Real.rpow_neg hL.le, Real.rpow_natCast]; field_simp
    rw [e2]
    have : L ^ ((d : ℝ) - α) ≤ 1 := Real.rpow_le_one hL.le hL1 (by linarith)
    have h3 : 0 ≤ A * 3 ^ d := by positivity
    nlinarith
  have hsum : ∀ z', ENNReal.ofReal (gFar H α r₀ y z') * ENNReal.ofReal (shearWeight w a z') ≤
      ∑ m ∈ F, ENNReal.ofReal (((2 : ℝ) ^ (-(m : ℝ))) ^ (-α) *
        posMaj ((2 : ℝ) ^ (-(m : ℝ))) (y.1 - z'.1)) * ENNReal.ofReal (shearWeight w a z') := by
    intro z'
    rw [e z', ← Finset.sum_mul]
    exact mul_le_mul' (ofReal_sum_le_sum _ _) le_rfl
  have hmeas : ∀ m ∈ F, Measurable fun z' : Phase d => ENNReal.ofReal (((2 : ℝ) ^ (-(m : ℝ))) ^ (-α) *
      posMaj ((2 : ℝ) ^ (-(m : ℝ))) (y.1 - z'.1)) * ENNReal.ofReal (shearWeight w a z') :=
    fun m _ => (ENNReal.measurable_ofReal.comp ((continuous_const.mul
      ((continuous_posMaj _).comp (continuous_const.sub continuous_fst))).measurable)).mul
      (measurable_shearWeight hw a)
  calc ∫⁻ z', ENNReal.ofReal (gFar H α r₀ y z') * ENNReal.ofReal (shearWeight w a z')
      ≤ ∫⁻ z', ∑ m ∈ F, ENNReal.ofReal (((2 : ℝ) ^ (-(m : ℝ))) ^ (-α) *
        posMaj ((2 : ℝ) ^ (-(m : ℝ))) (y.1 - z'.1)) * ENNReal.ofReal (shearWeight w a z') :=
        lintegral_mono hsum
    _ = ∑ m ∈ F, ∫⁻ z', ENNReal.ofReal (((2 : ℝ) ^ (-(m : ℝ))) ^ (-α) *
        posMaj ((2 : ℝ) ^ (-(m : ℝ))) (y.1 - z'.1)) * ENNReal.ofReal (shearWeight w a z') :=
        lintegral_finset_sum _ hmeas
    _ ≤ ∑ _m ∈ F, ENNReal.ofReal (A * 3 ^ d) := Finset.sum_le_sum hterm
    _ = ENNReal.ofReal (F.card * (A * 3 ^ d)) := by
        rw [Finset.sum_const, nsmul_eq_mul, ENNReal.ofReal_mul (Nat.cast_nonneg _),
          ENNReal.ofReal_natCast]
    _ ≤ _ := by
        refine ENNReal.ofReal_le_ofReal ?_
        have hsubF : F ⊆ (Finset.range n).filter
            (fun m : ℕ => M ≤ (2 : ℝ) ^ (-(m : ℝ)) ∧ (2 : ℝ) ^ (-(m : ℝ)) ≤ r₀) := by
          intro m hm
          rw [Finset.mem_filter] at hm ⊢
          exact ⟨hm.1, hMH.trans hm.2.1.le, hm.2.2⟩
        have hcard := (Nat.cast_le.2 (Finset.card_le_card hsubF)).trans
          (card_scales_le (r₀ := r₀) hN hMK n)
        have h3 : 0 ≤ A * 3 ^ d := by positivity
        nlinarith

section Means

variable {K : Pos d → Pos d} {s CK : ℝ} {w f₀ : Phase d → ℝ} {T : ℝ≥0}
  {f : ℝ → Phase d → ℝ} {Φ : ℝ → Phase d → Phase d}
  {Zf : Icc (0 : ℝ) T → Icc (0 : ℝ) T → Phase d → Phase d}

/-- **Conditional means** (l.1939-1945): `∫ J^H(y,·) f_t ≤ Cm H²` and
`∫ J_far(y,·) f_t ≤ Cm (#scales) H`, uniformly in the regime, `t` and `y`. -/
theorem mean_clauses (hd : 2 ≤ d) (hK2 : ContDiffOn ℝ 2 K {0}ᶜ) (hs : 0 ≤ s)
    (hKb : KernelBounds s CK K) (hr : EqRange d s) (hw : IsAdmissibleWeight w)
    (hsol : IsWeightedCharSol K w f₀ T f Φ)
    (hZ : IsVlasovTwoTimeFlowOn K T (fun t : Icc (0 : ℝ) T => f t) Zf) (e : ℝ) :
    ∃ Cm : ℝ, 0 ≤ Cm ∧ ∀ (κ K₀ r₀ δ N H M : ℝ), ShiftRegime d e κ K₀ r₀ δ N H M → r₀ ≤ 1 →
      ∀ t ∈ Icc (0 : ℝ) T, ∀ y : Phase d,
      (∫ x, Jmaj N δ H (alpha d e) M r₀ Zf t y x ∂(densAt f t) ≤ Cm * H ^ 2) ∧
      (∫ x, Jfar H (alpha d e) r₀ Zf t y x ∂(densAt f t) ≤
        Cm * ((max K₀ 0 / Real.log 2 * Real.log N + 1) * H)) := by
  obtain ⟨C0, hC0, hg⟩ := lintegral_gMaj_le hd hw e
  obtain ⟨A, hA, hgf⟩ := lintegral_gFar_le hd hw
  obtain ⟨Cw, hCw, Kc, hKc, hT⟩ := lintegral_timeIntegral_flow_le hd hK2 hs hKb hr hw hsol hZ
  obtain ⟨C', hC'0, hC'⟩ := LemFieldderAux.f_le_shear hw hsol
  set Kr := Kc.toReal
  refine ⟨C' * (Cw * Kr * (C0 + A)), by positivity,
    fun κ K₀ r₀ δ N H M hR hr₀ t ht y => ?_⟩
  have hN : 0 < N := by linarith [hR.1]
  have hN1 : 1 ≤ N := by linarith [hR.1]
  have hMK : N ^ (-K₀) ≤ M := hR.2.2.2.2.2.1
  have hM : 0 < M := lt_of_lt_of_le (Real.rpow_pos_of_pos hN _) hMK
  have hMH : M ≤ H := hR.2.2.2.2.2.2.1
  have hH : 0 < H := hM.trans_le hMH
  have hαd : alpha d e ≤ d := by
    have h1 := hR.2.1; unfold rho at h1; linarith
  have hat : max (t - H) 0 ≤ t := max_le (by linarith) ht.1
  have hta : t - max (t - H) 0 ≤ H := by have := le_max_left (t - H) 0; linarith
  have hfm : Measurable (f t) := (hsol.regular t ht).1.continuous.measurable
  have hlN : 0 ≤ Real.log N := Real.log_nonneg hN1
  set S := max K₀ 0 / Real.log 2 * Real.log N + 1 with hS
  have hS0 : 0 ≤ S := by
    have : 0 ≤ max K₀ 0 / Real.log 2 := div_nonneg (le_max_right _ _) (Real.log_pos
      (by norm_num)).le
    positivity
  -- generic step
  have gen : ∀ (g : Phase d → Phase d → ℝ) (Bg : ℝ), 0 ≤ Bg → (∀ y y', 0 ≤ g y y') →
      Continuous (fun p : Phase d × Phase d => g p.1 p.2) →
      (∀ u ∈ Icc (0 : ℝ) T, ∀ y, ∫⁻ z', ENNReal.ofReal (g y z') *
        ENNReal.ofReal (shearWeight w u z') ≤ ENNReal.ofReal Bg) →
      ∫ x, (∫ w' in (max (t - H) 0)..t, g (flowAt Zf w' t y) (flowAt Zf w' t x)) ∂(densAt f t) ≤
        C' * (Cw * Kr * Bg * H) := by
    intro g Bg hBg hg0 hgc hgB
    obtain ⟨hJc, hJl⟩ := hT g (ENNReal.ofReal Bg) hg0 hgc hgB t ht _ (le_max_right _ _) hat y
    refine integral_densAt_le hfm (hC' t ht) hC'0 (by positivity) hJc.measurable
      (fun x => intervalIntegral.integral_nonneg hat fun w' _ => hg0 _ _) ?_
    have hJ0 : ∀ x, 0 ≤ ∫ w' in (max (t - H) 0)..t, g (flowAt Zf w' t y) (flowAt Zf w' t x) :=
      fun x => intervalIntegral.integral_nonneg hat fun w' _ => hg0 _ _
    calc ∫⁻ x, ENNReal.ofReal (∫ w' in (max (t - H) 0)..t, g (flowAt Zf w' t y) (flowAt Zf w' t x)) *
          ENNReal.ofReal (shearWeight w t x)
        = ∫⁻ x, ENNReal.ofReal ((∫ w' in (max (t - H) 0)..t,
            g (flowAt Zf w' t y) (flowAt Zf w' t x)) * shearWeight w t x) :=
          lintegral_congr fun x => (ENNReal.ofReal_mul (hJ0 x)).symm
      _ ≤ ENNReal.ofReal Cw * (Kc * ENNReal.ofReal Bg) * ENNReal.ofReal (t - max (t - H) 0) := hJl
      _ ≤ ENNReal.ofReal Cw * (Kc * ENNReal.ofReal Bg) * ENNReal.ofReal H :=
          mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal hta)
      _ = ENNReal.ofReal (Cw * Kr * Bg * H) := by
          rw [← ENNReal.ofReal_toReal hKc, ← ENNReal.ofReal_mul (by positivity),
            ← ENNReal.ofReal_mul hCw.le, ← ENNReal.ofReal_mul (by positivity)]
          congr 1; rw [show Kr = Kc.toReal from rfl]; ring
  have hKr : 0 ≤ Kr := ENNReal.toReal_nonneg
  constructor
  · have h := gen (gMaj N δ H (alpha d e) M r₀) (C0 * H) (by positivity)
      (fun y y' => gMaj_nonneg hN hH.le hM y y') (continuous_gMaj₂ hM)
      (fun u _ y => hg u κ K₀ r₀ δ N H M hR y)
    refine (le_of_eq_of_le (by rfl) h).trans ?_
    have : C' * (Cw * Kr * (C0 * H) * H) = C' * (Cw * Kr * C0) * H ^ 2 := by ring
    rw [this]
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg H)
    refine mul_le_mul_of_nonneg_left ?_ hC'0
    nlinarith [mul_nonneg (mul_nonneg hCw.le hKr) hA]
  · have h := gen (gFar H (alpha d e) r₀) (A * S) (by positivity)
      (fun y y' => gFar_nonneg _ _ _ y y') (continuous_gFar₂ hH)
      (fun u _ y => hgf u H (alpha d e) r₀ M K₀ N hN1 hM hMK hMH hr₀ hαd y)
    refine (le_of_eq_of_le (by rfl) h).trans ?_
    have : C' * (Cw * Kr * (A * S) * H) = C' * (Cw * Kr * A) * (S * H) := by ring
    rw [this]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    refine mul_le_mul_of_nonneg_left ?_ hC'0
    nlinarith [mul_nonneg (mul_nonneg hCw.le hKr) hC0]

end Means

end KineticRiesz.Impl.LaneC.ShiftsAux
