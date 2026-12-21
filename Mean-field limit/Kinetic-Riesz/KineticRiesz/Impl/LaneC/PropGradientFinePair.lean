module

public import KineticRiesz.Impl.LaneC.PropGradientFinePairAux
public import KineticRiesz.Impl.LaneC.PropGradientFineMean
public import KineticRiesz.Impl.LaneC.PropGradientPairs
public import KineticRiesz.Impl.LaneC.PropGradientSquare
public import KineticRiesz.Impl.LaneC.ShiftsGoodChernoff
public import Mathlib.MeasureTheory.Function.L2Space

/-!
# prop:gradient G7f, F4-F7 (author E, reviewer C): the pair bound of the third range

Source l.2595-2647 (`#fine-mean`). For a pair `i ≠ j` with the exterior `Z` fixed, average the pair term `tPair` over both
endpoints `a = z_i, c = z_j` (each `f_t dz`):
- F4: `tPair = (N-1)⁻¹ h⁻¹ ∫_{u₀}^t G(a,c,u) du` with `G` jointly Borel and bounded (clamped time, continuous shifts from the
  staged `Eshift_eq_continuous`), so Fubini moves `du` outside (`integral_prod`, `integral_integral_swap`).
- F3 + F1 + F2 at fixed `u ∈ (u₀, t]`: transport both endpoints to time `u` (`integral_densAt_flowAt`), so the integrand is
  `ξ(u) ⟪ℓ_u[b](y), K_r((y.1 + E_i(y)) - (y'.1 + E_j(y')))⟫` with `E_i, E_j` the shifts of their own endpoint only; the
  inner integral is the shifted field `shiftField` of G7c3 evaluated at `y + (E_i y, 0)`.
- G7c (dual defect, `fine_dual_defect_le`) + G7d (vector mean, `fine_vector_mean_le`) + G7c3/G7e (`fine_shiftField_le`, with
  `y ↦ (E_j y, 0)` Lipschitz-small by `fine_shift_lip`): `|·| ≤ C r^{d-α} (h² + b^{3/2})` at each `u`.
- F7: the good event is assumed for every value of the two endpoints (`resample {i, j} Z Y`, B-1 form).
- F5: `h⁻¹ (t - u₀) ≤ 1`.
The constants `C, Cl, ε₀` are chosen before `κ, K₀, δ, h, M, N` and the regime `ShiftRegime d e κ K₀ r₀ δ N h M` is a
hypothesis inside (no constant depends on `M`; LANES G5 lesson). The smallness `Cl N^{-δ/4} ≤ ε₀` is discharged by the export (F6).
-/

set_option autoImplicit false

@[expose] public section
noncomputable section

namespace KineticRiesz.Impl.LaneC.PropGradientAux

open MeasureTheory Set Filter Topology KineticRiesz KineticRiesz.LaneC.Sec2 KineticRiesz.Exponents
open KineticRiesz.Impl.LaneC.ShiftsAux KineticRiesz.Impl.LaneB.Vacuum
open scoped ENNReal NNReal InnerProductSpace

variable {d : ℕ}

/-- Resampling `S ∋ i` from `update Z i a` gives `update Z i a`. -/
theorem resample_update_self {N : ℕ} {S : Finset (Fin N)} (Z : Config d N) {i : Fin N} (hi : i ∈ S)
    (a : Phase d) : resample S Z (Function.update Z i a) = Function.update Z i a := by
  funext l
  by_cases hl : l ∈ S
  · rw [resample_of_mem _ _ hl]
  · rw [resample_of_not_mem _ _ hl]
    have hli : l ≠ i := fun h => hl (h ▸ hi)
    rw [Function.update_of_ne hli]

/-- `a_u` only reads the clamped time. -/
theorem aAt_projIcc (a₀ : Phase d → ℝ) {T : ℝ≥0} (Zf : Icc (0 : ℝ) T → Icc (0 : ℝ) T → Phase d → Phase d)
    (u : ℝ) (z : Phase d) :
    aAt a₀ Zf ((projIcc 0 (T : ℝ) T.2 u : Icc (0 : ℝ) T) : ℝ) z = aAt a₀ Zf u z := by
  have h : projIcc 0 (T : ℝ) T.2 ((projIcc 0 (T : ℝ) T.2 u : Icc (0 : ℝ) T) : ℝ) =
      projIcc 0 (T : ℝ) T.2 u := projIcc_val T.2 _
  unfold aAt
  exact congrArg (fun p => a₀ (Zf ⟨0, left_mem_Icc.2 T.2⟩ p z)) h

section Main

variable {K : Pos d → Pos d} {χ : Pos d → ℝ} {ψ : ℝ → ℝ} {s CK Ca : ℝ} {w f₀ a₀ : Phase d → ℝ} {T : ℝ≥0}
  {f : ℝ → Phase d → ℝ} {Φ : ℝ → Phase d → Phase d}
  {Zf : Icc (0 : ℝ) T → Icc (0 : ℝ) T → Phase d → Phase d}

/-- **G7f core (F4-F7).** For a pair `i ≠ j` with the exterior `Z` fixed, on the good event for every
value of the two endpoints, the pair term averaged over both endpoints (`f_t dz ⊗ f_t dz`) is
`≤ C (N-1)⁻¹ r^{d-α} (h² + b^{3/2})`. The constants are chosen before `κ, K₀, δ, h, M, N` (the regime). -/
theorem fine_pair_le (hd : 2 ≤ d) (hs : 0 ≤ s) (hK2 : ContDiffOn ℝ 2 K {0}ᶜ)
    (hKb : KernelBounds s CK K) (hr : EqRange d s) (hχ : IsRadialCutoff χ)
    (hw : IsAdmissibleWeight w) (hf₀ : IsLengthAdmissible w f₀) (ha₀ : IsLengthWitness w f₀ a₀ Ca)
    (hT : ENNReal.ofReal T < vlasovTStar K w f₀) (hsol : IsWeightedCharSol K w f₀ T f Φ)
    (hZ : IsVlasovTwoTimeFlowOn K T (fun t : Icc (0 : ℝ) T => f t) Zf) (hψ : IsScoreCutoff ψ)
    {e r₀ : ℝ} (hαs : 1 + s ≤ alpha d e) (hr₀ : 0 < r₀) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ Cl : ℝ, 0 < Cl ∧ ∃ ε₀ : ℝ, 0 < ε₀ ∧
      ∀ (κ K₀ δ h M : ℝ) (N : ℕ), 0 < κ → ShiftRegime d e κ K₀ r₀ δ N h M →
      Cl * (N : ℝ) ^ (-(δ / 4)) ≤ ε₀ →
      ∀ t ∈ Icc (0 : ℝ) T, ∀ src : Finset (Fin N), ∀ (Z : Config d N) (i j : Fin N), i ≠ j →
      ∀ r ∈ Ioc (0 : ℝ) (1 / 2), ∀ b ∈ Ioc (0 : ℝ) 1, ∀ ξ : ℝ → ℝ, Measurable ξ → (∀ u, |ξ u| ≤ 1) →
      (∀ Y : Config d N, GoodEvent 2 e r₀ δ h M Zf t src (resample {i, j} Z Y)) →
      |∫ a, ∫ c, tPair K χ ψ r₀ M δ h (alpha d e) r b h (max (t - h) 0) t f a₀ Zf src ξ
          (Function.update (Function.update Z i a) j c) i j ∂densAt f t ∂densAt f t| ≤
        C * ((N : ℝ) - 1)⁻¹ * r ^ ((d : ℝ) - alpha d e) * (h ^ 2 + b ^ (3 / 2 : ℝ)) := by
  classical
  obtain ⟨Cd, hCd, Cl₁, hCl₁, ε₁, hε₁, hdual⟩ :=
    fine_dual_defect_le hd hs hK2 hKb hr hχ hw hf₀ ha₀ hT hsol hZ hψ hαs hr₀
  obtain ⟨CL, hCL, hlip⟩ := fine_shift_lip hd hs hK2 hKb hr hχ hw hf₀ hsol hZ hαs hr₀
  obtain ⟨Ce, hCe, ε₂, hε₂, henv⟩ := fine_shiftField_le hd hs hK2 hKb hχ hw hsol hαs
  obtain ⟨Cm, hCm, hmean⟩ := fine_vector_mean_le hd hK2 hs hKb hr hw hf₀ ha₀ hT hsol hZ hψ
  obtain ⟨Cs, hCs0, hCs⟩ := regScore_le_inv hd hs hK2 hKb hr hw hf₀ hsol hZ ha₀ hT hψ
  refine ⟨Ce * (Cd + Cm), by positivity, max Cl₁ CL, lt_max_of_lt_left hCl₁, min ε₁ (ε₂ : ℝ),
    lt_min hε₁ (by exact_mod_cast hε₂),
    fun κ K₀ δ h M N hκ hR hsmall t ht src Z i j hij r hrr b hb ξ hξm hξ hG => ?_⟩
  obtain ⟨hN2, hM0, hh, -, -, -, -, -⟩ := regime_basic hκ hR
  have hx0 : 0 ≤ (N : ℝ) ^ (-(δ / 4)) := Real.rpow_nonneg (by linarith) _
  have hsm₁ : Cl₁ * (N : ℝ) ^ (-(δ / 4)) ≤ ε₁ :=
    (mul_le_mul_of_nonneg_right (le_max_left _ _) hx0).trans (hsmall.trans (min_le_left _ _))
  have hsm₂ : CL * (N : ℝ) ^ (-(δ / 4)) ≤ ε₂ :=
    (mul_le_mul_of_nonneg_right (le_max_right _ _) hx0).trans (hsmall.trans (min_le_right _ _))
  have hu₀0 : 0 ≤ max (t - h) 0 := le_max_right _ _
  have hu₀t : max (t - h) 0 ≤ t := max_le (by linarith) ht.1
  have htu₀ : t - max (t - h) 0 ≤ h := by have := le_max_left (t - h) 0; linarith
  have hprob : IsProbabilityMeasure (densAt f t) := isProbabilityMeasure_densAt hf₀ hsol ht
  have hNm1 : 0 < (N : ℝ) - 1 := by linarith
  have hb0 : 0 < b := hb.1
  have hr0 : 0 < r := hrr.1
  -- the integrand, with the clamped time and continuous shifts
  obtain ⟨-, hfc, -, -⟩ := LemFieldderAux.flowAt_regular hd hK2 hs hKb hr hw hsol hZ
  have hS := regScore_proj_measurable hd hs hK2 hKb hr hw hf₀ hsol hZ ha₀.1 ha₀.2.1 hψ hb0
  have hKrc : Continuous (Kr K χ r) := (LemFieldderAux.Kr_contDiff hχ hK2 hr0).continuous
  obtain ⟨Ei, hEic, hEi⟩ :=
    Eshift_eq_continuous hd hs hK2 hKb hr hχ hw hf₀ hsol hZ hr₀ hM0 δ h (alpha d e) src i j ht
  obtain ⟨Ej, hEjc, hEj⟩ :=
    Eshift_eq_continuous hd hs hK2 hKb hr hχ hw hf₀ hsol hZ hr₀ hM0 δ h (alpha d e) src j i ht
  obtain ⟨G, hGdef⟩ : ∃ G : Phase d × Phase d → ℝ → ℝ, G = fun p u => ξ u *
      ⟪ψ (aAt a₀ Zf u (flowAt Zf u t p.1) / b) •
          velScore (f ((projIcc 0 (T : ℝ) T.2 u : Icc (0 : ℝ) T) : ℝ)) (flowAt Zf u t p.1),
        Kr K χ r (((flowAt Zf u t p.1).1 + Ei (u, Function.update (Function.update Z i p.1) j p.2)) -
          ((flowAt Zf u t p.2).1 + Ej (u, Function.update (Function.update Z i p.1) j p.2)))⟫_ℝ :=
    ⟨_, rfl⟩
  have hWc : Continuous fun q : (Phase d × Phase d) × ℝ =>
      Function.update (Function.update Z i q.1.1) j q.1.2 := by
    have h1 : Continuous fun q : (Phase d × Phase d) × ℝ => Function.update Z i q.1.1 :=
      continuous_const.update i (continuous_fst.comp continuous_fst)
    exact h1.update j (continuous_snd.comp continuous_fst)
  have hfl : ∀ g : Phase d × Phase d → Phase d, Continuous g →
      Continuous fun q : (Phase d × Phase d) × ℝ => flowAt Zf q.2 t (g q.1) := fun g hg =>
    hfc.comp (continuous_snd.prodMk (continuous_const.prodMk (hg.comp continuous_fst)))
  have hGm : Measurable (Function.uncurry G) := by
    rw [hGdef]
    have harg : Continuous fun q : (Phase d × Phase d) × ℝ =>
        ((flowAt Zf q.2 t q.1.1).1 + Ei (q.2, Function.update (Function.update Z i q.1.1) j q.1.2)) -
          ((flowAt Zf q.2 t q.1.2).1 + Ej (q.2, Function.update (Function.update Z i q.1.1) j q.1.2)) :=
      (((hfl _ continuous_fst).fst).add (hEic.comp (continuous_snd.prodMk hWc))).sub
        (((hfl _ continuous_snd).fst).add (hEjc.comp (continuous_snd.prodMk hWc)))
    exact (hξm.comp measurable_snd).mul (Measurable.inner
      (hS.comp (measurable_snd.prodMk (hfl _ continuous_fst).measurable)) (hKrc.comp harg).measurable)
  set Bd : ℝ := Cs * b⁻¹ * (CK * 2 ^ (1 + s) * r ^ (-(1 + s))) with hBd
  have hGb : ∀ p u, ‖G p u‖ ≤ Bd := fun p u => by
    rw [hGdef]
    set u' : Icc (0 : ℝ) T := projIcc 0 (T : ℝ) T.2 u
    have h1 := hCs b hb0 (u' : ℝ) u'.2 (flowAt Zf u t p.1)
    rw [aAt_projIcc] at h1
    have h2 := Kr_norm_le_const hd hs hKb hχ hr0 hrr.2
      (((flowAt Zf u t p.1).1 + Ei (u, Function.update (Function.update Z i p.1) j p.2)) -
          ((flowAt Zf u t p.2).1 + Ej (u, Function.update (Function.update Z i p.1) j p.2)))
    rw [Real.norm_eq_abs, abs_mul]
    calc |ξ u| * |⟪_, _⟫_ℝ| ≤ 1 * (‖_‖ * ‖_‖) :=
          mul_le_mul (hξ u) (abs_real_inner_le_norm _ _) (abs_nonneg _) zero_le_one
      _ ≤ 1 * (Cs * b⁻¹ * (CK * 2 ^ (1 + s) * r ^ (-(1 + s)))) := by
          gcongr
      _ = Bd := one_mul _
  have hνfin : IsFiniteMeasure (volume.restrict (Ioc (max (t - h) 0) t)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_Ioc_lt_top⟩
  have hint : Integrable (Function.uncurry G)
      (((densAt f t).prod (densAt f t)).prod (volume.restrict (Ioc (max (t - h) 0) t))) :=
    Integrable.of_bound hGm.aestronglyMeasurable Bd (Eventually.of_forall fun q => hGb q.1 q.2)
  have hGum : ∀ u, Measurable fun p : Phase d × Phase d => G p u := fun u =>
    hGm.comp (measurable_id.prodMk measurable_const)
  have hintu : ∀ u, Integrable (fun p => G p u) ((densAt f t).prod (densAt f t)) := fun u =>
    Integrable.of_bound (hGum u).aestronglyMeasurable Bd (Eventually.of_forall fun p => hGb p u)
  -- F4: the pair term as `(N-1)⁻¹ h⁻¹ ∫_{u₀}^t G`
  have hT1 : ∀ a c : Phase d, tPair K χ ψ r₀ M δ h (alpha d e) r b h (max (t - h) 0) t f a₀ Zf src ξ
      (Function.update (Function.update Z i a) j c) i j =
        ((N : ℝ) - 1)⁻¹ * (h⁻¹ * ∫ u in Ioc (max (t - h) 0) t, G (a, c) u) := by
    intro a c
    unfold tPair
    rw [intervalIntegral.integral_of_le hu₀t]
    congr 2
    refine setIntegral_congr_fun measurableSet_Ioc fun u hu => ?_
    have huT : u ∈ Icc (0 : ℝ) T := ⟨hu₀0.trans hu.1.le, hu.2.trans ht.2⟩
    have hpu : ((projIcc 0 (T : ℝ) T.2 u : Icc (0 : ℝ) T) : ℝ) = u :=
      congrArg Subtype.val (projIcc_of_mem _ huT)
    rw [hGdef]
    simp only [Xhat, hpu, hEi u huT, hEj u huT, Function.update_self, Function.update_of_ne hij]
  -- F3-F7 at a fixed time `u`
  have hcent : ∀ u ∈ Ioc (max (t - h) 0) t, |∫ p, G p u ∂((densAt f t).prod (densAt f t))| ≤
      Ce * (Cd + Cm) * r ^ ((d : ℝ) - alpha d e) * (h ^ 2 + b ^ (3 / 2 : ℝ)) := by
    intro u hu
    have huT : u ∈ Icc (0 : ℝ) T := ⟨hu₀0.trans hu.1.le, hu.2.trans ht.2⟩
    have hu' : u ∈ Icc (max (t - h) 0) t := ⟨hu.1.le, hu.2⟩
    have hpu : ((projIcc 0 (T : ℝ) T.2 u : Icc (0 : ℝ) T) : ℝ) = u :=
      congrArg Subtype.val (projIcc_of_mem _ huT)
    obtain ⟨Ea, hEa⟩ : ∃ Ea : Phase d → Pos d, Ea = fun y => Eshift K χ r₀ M δ h (alpha d e) f Zf src
        (Function.update Z i (flowAt Zf t u y)) i j t u := ⟨_, rfl⟩
    obtain ⟨Eb, hEb⟩ : ∃ Eb : Phase d → Pos d, Eb = fun y => Eshift K χ r₀ M δ h (alpha d e) f Zf src
        (Function.update Z j (flowAt Zf t u y)) j i t u := ⟨_, rfl⟩
    obtain ⟨R, hRdef⟩ : ∃ R : Phase d → Pos d, R = regScore ψ b (aAt a₀ Zf u) (f u) := ⟨_, rfl⟩
    have hEbc : Continuous Eb := by
      have h1 : Eb = fun y => Ej (u, Function.update Z j (flowAt Zf t u y)) := by
        rw [hEb]; funext y; exact hEj u huT _
      have h2 : Continuous fun y : Phase d => Function.update Z j (flowAt Zf t u y) :=
        continuous_const.update j (flowAt_continuous hd hs hK2 hKb hr hw hsol hZ t u)
      rw [h1]
      exact hEjc.comp (continuous_const.prodMk h2)
    -- the integrand at transported endpoints (F1, F2)
    have hpt : ∀ y y' : Phase d, G (flowAt Zf t u y, flowAt Zf t u y') u =
        ξ u * ⟪R y, Kr K χ r ((y.1 + Ea y) - (y'.1 + Eb y'))⟫_ℝ := by
      intro y y'
      rw [hGdef, hEa, hEb, hRdef]
      simp only [hpu, regScore, flowAt_flowAt_cancel hd hs hK2 hKb hr hw hsol hZ ht huT, ← hEi u huT,
        ← hEj u huT, Eshift_pair_left K χ r₀ M δ h (alpha d e) f Zf src Z hij,
        Eshift_pair_right K χ r₀ M δ h (alpha d e) f Zf src Z hij]
    -- F3: transport both endpoints to time `u`
    have hI : ∫ p, G p u ∂((densAt f t).prod (densAt f t)) =
        ∫ y, f u y • ∫ y', f u y' • G (flowAt Zf t u y, flowAt Zf t u y') u := by
      rw [integral_prod _ (hintu u)]
      refine (integral_densAt_flowAt hd hs hK2 hKb hr hw hsol hZ ht huT
        (G := fun a => ∫ c, G (a, c) u ∂densAt f t)
        (hGum u).stronglyMeasurable.integral_prod_right'.aestronglyMeasurable).trans ?_
      rw [integral_densAt_eq hsol huT]
      refine integral_congr_ae (Eventually.of_forall fun y => ?_)
      simp only
      rw [integral_densAt_flowAt hd hs hK2 hKb hr hw hsol hZ ht huT
        (G := fun c => G (flowAt Zf t u y, c) u)
        ((hGum u).comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable,
        integral_densAt_eq hsol huT]
    have hfi := LemFieldderAux.f_integrable hf₀ hsol huT
    have hfc : Continuous (f u) := (hsol.regular u huT).1.continuous
    have hinner : ∀ y, ∫ y', f u y' • G (flowAt Zf t u y, flowAt Zf t u y') u =
        ξ u * ⟪R y, shiftField K χ r (f u) Eb (y + ((Ea y, 0) : Phase d))⟫_ℝ := by
      intro y
      have hFi : Integrable (fun y' => f u y' • Kr K χ r ((y.1 + Ea y) - (y'.1 + Eb y'))) := by
        refine (hfi.norm.mul_const (CK * 2 ^ (1 + s) * r ^ (-(1 + s)))).mono' ?_
          (Eventually.of_forall fun y' => ?_)
        · exact (hfc.smul (hKrc.comp (continuous_const.sub (continuous_fst.add hEbc)))).aestronglyMeasurable
        · rw [norm_smul]
          exact mul_le_mul_of_nonneg_left (Kr_norm_le_const hd hs hKb hχ hr0 hrr.2 _) (norm_nonneg _)
      simp only [hpt]
      calc ∫ y', f u y' • (ξ u * ⟪R y, Kr K χ r ((y.1 + Ea y) - (y'.1 + Eb y'))⟫_ℝ)
          = ∫ y', ξ u * ⟪R y, f u y' • Kr K χ r ((y.1 + Ea y) - (y'.1 + Eb y'))⟫_ℝ := by
            congr 1; funext y'; rw [smul_eq_mul, real_inner_smul_right]; ring
        _ = ξ u * ⟪R y, ∫ y', f u y' • Kr K χ r ((y.1 + Ea y) - (y'.1 + Eb y'))⟫_ℝ := by
            rw [integral_const_mul, integral_inner hFi]
        _ = _ := rfl
    have houter : ∫ y, f u y • (ξ u * ⟪R y, shiftField K χ r (f u) Eb (y + ((Ea y, 0) : Phase d))⟫_ℝ) =
        ξ u * ∫ y, ⟪f u y • R y, shiftField K χ r (f u) Eb (y + ((Ea y, 0) : Phase d))⟫_ℝ := by
      rw [← integral_const_mul]
      congr 1; funext y; rw [smul_eq_mul, real_inner_smul_left]; ring
    rw [hI]
    simp only [hinner]
    rw [houter]
    -- F7: good events at both endpoints
    have hGi : ∀ y, GoodEvent 2 e r₀ δ h M Zf t src (Function.update Z i (flowAt Zf t u y)) := fun y => by
      have h1 := hG (Function.update Z i (flowAt Zf t u y))
      rwa [resample_update_self Z (show i ∈ ({i, j} : Finset (Fin N)) by simp)] at h1
    have hGj : ∀ y, GoodEvent 2 e r₀ δ h M Zf t src (Function.update Z j (flowAt Zf t u y)) := fun y => by
      have h1 := hG (Function.update Z j (flowAt Zf t u y))
      rwa [resample_update_self Z (show j ∈ ({i, j} : Finset (Fin N)) by simp)] at h1
    -- the second endpoint's shift is Lipschitz-small (G7a), so the shifted field is bounded (G7c3, G7e)
    have hCx : 0 ≤ CL * (N : ℝ) ^ (-(δ / 4)) := by positivity
    have hlipE : LipschitzWith (Real.toNNReal (CL * (N : ℝ) ^ (-(δ / 4))))
        (fun y => ((Eb y, 0) : Phase d)) := by
      refine LipschitzWith.of_dist_le_mul fun y y' => ?_
      rw [dist_eq_norm, dist_eq_norm, Prod.mk_sub_mk, sub_zero, norm_inl_zero, Real.coe_toNNReal _ hCx]
      have h1 := (hlip κ K₀ δ h M N hκ hR t ht src Z j i u hu' 2 le_rfl hGj).2 y' y
      simp only [hEb]
      exact h1
    have hε : Real.toNNReal (CL * (N : ℝ) ^ (-(δ / 4))) ≤ ε₂ :=
      Real.toNNReal_le_iff_le_coe.2 hsm₂
    obtain ⟨hΨm, hΨb⟩ := henv u huT r hrr Eb _ hlipE hε
    have hA : |(∫ y, ⟪f u y • R y, shiftField K χ r (f u) Eb (y + ((Ea y, 0) : Phase d))⟫_ℝ) -
        ∫ y, ⟪f u y • R y, shiftField K χ r (f u) Eb y⟫_ℝ| ≤
          Ce * r ^ ((d : ℝ) - alpha d e) * (Cd * h ^ 2) := by
      rw [hEa, hRdef]
      exact hdual κ K₀ δ h M N hκ hR hsm₁ t ht src Z i j u hu' b hb hGi (shiftField K χ r (f u) Eb)
        _ hΨm hΨb
    have hB : |∫ y, ⟪f u y • R y, shiftField K χ r (f u) Eb y⟫_ℝ| ≤
        Ce * r ^ ((d : ℝ) - alpha d e) * (Cm * b ^ (3 / 2 : ℝ)) := by
      rw [hRdef]
      exact hmean b hb u huT (fun x => shiftField K χ r (f u) Eb (x, 0)) _
        (hΨm.comp_measurable (measurable_id.prodMk measurable_const)) (fun x => hΨb _)
    have hr' : 0 ≤ r ^ ((d : ℝ) - alpha d e) := Real.rpow_nonneg hr0.le _
    have hb' : 0 ≤ b ^ (3 / 2 : ℝ) := Real.rpow_nonneg hb0.le _
    have hpos : 0 ≤ Ce * r ^ ((d : ℝ) - alpha d e) * (Cd * b ^ (3 / 2 : ℝ) + Cm * h ^ 2) := by positivity
    set A := ∫ y, ⟪f u y • R y, shiftField K χ r (f u) Eb (y + ((Ea y, 0) : Phase d))⟫_ℝ
    set B := ∫ y, ⟪f u y • R y, shiftField K χ r (f u) Eb y⟫_ℝ
    calc |ξ u * A| = |ξ u| * |A| := abs_mul _ _
      _ ≤ 1 * |A| := mul_le_mul_of_nonneg_right (hξ u) (abs_nonneg _)
      _ ≤ |A - B| + |B| := by rw [one_mul]; have := abs_sub_abs_le_abs_sub A B; linarith
      _ ≤ Ce * r ^ ((d : ℝ) - alpha d e) * (Cd * h ^ 2) +
          Ce * r ^ ((d : ℝ) - alpha d e) * (Cm * b ^ (3 / 2 : ℝ)) := add_le_add hA hB
      _ ≤ Ce * (Cd + Cm) * r ^ ((d : ℝ) - alpha d e) * (h ^ 2 + b ^ (3 / 2 : ℝ)) := by nlinarith [hpos]
  -- F5: the time integral, after Fubini
  simp only [hT1, integral_const_mul]
  rw [show (∫ a, ∫ c, (∫ u in Ioc (max (t - h) 0) t, G (a, c) u) ∂densAt f t ∂densAt f t) =
      ∫ p, (∫ u in Ioc (max (t - h) 0) t, G p u) ∂((densAt f t).prod (densAt f t)) from
      (integral_prod _ hint.integral_prod_left).symm, integral_integral_swap hint]
  have hI := norm_setIntegral_le_of_norm_le_const (μ := volume) (s := Ioc (max (t - h) 0) t)
    (f := fun u => ∫ p, G p u ∂((densAt f t).prod (densAt f t))) measure_Ioc_lt_top
    (fun u hu => by rw [Real.norm_eq_abs]; exact hcent u hu)
  rw [Real.volume_real_Ioc_of_le hu₀t, Real.norm_eq_abs] at hI
  have hB0 : 0 ≤ Ce * (Cd + Cm) * r ^ ((d : ℝ) - alpha d e) * (h ^ 2 + b ^ (3 / 2 : ℝ)) := by
    have := Real.rpow_nonneg hr0.le ((d : ℝ) - alpha d e)
    have := Real.rpow_nonneg hb0.le (3 / 2 : ℝ)
    positivity
  rw [abs_mul, abs_mul, abs_of_pos (inv_pos.2 hNm1), abs_of_pos (inv_pos.2 hh)]
  have htime : h⁻¹ * ((Ce * (Cd + Cm) * r ^ ((d : ℝ) - alpha d e) * (h ^ 2 + b ^ (3 / 2 : ℝ))) *
      (t - max (t - h) 0)) ≤ Ce * (Cd + Cm) * r ^ ((d : ℝ) - alpha d e) * (h ^ 2 + b ^ (3 / 2 : ℝ)) := by
    rw [show ∀ X : ℝ, h⁻¹ * (X * (t - max (t - h) 0)) = X * ((t - max (t - h) 0) / h) from
      fun X => by ring]
    exact mul_le_of_le_one_right hB0 ((div_le_one hh).2 htu₀)
  calc ((N : ℝ) - 1)⁻¹ * (h⁻¹ * |∫ u in Ioc (max (t - h) 0) t,
        ∫ p, G p u ∂((densAt f t).prod (densAt f t))|)
      ≤ ((N : ℝ) - 1)⁻¹ * (h⁻¹ * ((Ce * (Cd + Cm) * r ^ ((d : ℝ) - alpha d e) *
          (h ^ 2 + b ^ (3 / 2 : ℝ))) * (t - max (t - h) 0))) := by gcongr
    _ ≤ ((N : ℝ) - 1)⁻¹ * (Ce * (Cd + Cm) * r ^ ((d : ℝ) - alpha d e) * (h ^ 2 + b ^ (3 / 2 : ℝ))) :=
        mul_le_mul_of_nonneg_left htime (inv_nonneg.2 hNm1.le)
    _ = Ce * (Cd + Cm) * ((N : ℝ) - 1)⁻¹ * r ^ ((d : ℝ) - alpha d e) * (h ^ 2 + b ^ (3 / 2 : ℝ)) := by
        ring

end Main

end KineticRiesz.Impl.LaneC.PropGradientAux
