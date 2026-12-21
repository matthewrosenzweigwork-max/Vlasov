module

public import KineticRiesz.Impl.LaneC.LemFieldderA2Sum
public import KineticRiesz.Impl.LaneC.LemFieldderA3
public import KineticRiesz.Impl.LaneC.LemFieldderMeanZeroD
public import KineticRiesz.Impl.LaneC.LemFieldderA1
public import KineticRiesz.Impl.LaneC.LemFieldderYoung
public import KineticRiesz.Impl.LaneC.LemFieldderConj1
public import KineticRiesz.Impl.LaneC.ShiftsGoodChernoff
public import KineticRiesz.Impl.LaneA.KernelGradBound

/-!
# lem:fieldder node 13 (A2), concrete binding (l.2285-2375; PRD-47 route)

`fieldder_A2_gen`: for `μ = P_t = f_t dz` and `L_t(x,y) = K(x₁-y₁) - F_t(x₁)`, at a fixed target `z₀` and for any
jointly continuous pair kernel `P` (`PikU`, `PikE`: `PikU_continuous`, `PikE_continuous`) whose two velocity
derivatives have `ω_t`-moments `≤ Cp^{p₀}` (eq:fieldlp, `fieldder_fieldlp`) and whose target derivative is
`f_t`-centred (`PikU/PikE_fderiv_mean_zero`):
`E‖Σ_{k∈S} Σ_{n∈S, n≠k} (∂₁P(z₀,z_k) L_t(z₀,z_n) + ∂₂P(z₀,z_k) L_t(z_k,z_n))‖ ≤ C Cp N^{2-η_*}`.
Exponents: `p₀ < p` from `young_exponents` (needs the d=5 `xs` premise; the provider takes `θ₁ ≤ 1/4`),
`p₂ = 1/(1-η_*)`, `1/p₁ = 1 + 1/p₂ - 1/p₀` (A3, `a2_gamma` via `a3_young`).
Generic pieces: `a2_fixed` (LemFieldderA2Sum), `a3_young` (LemFieldderA3).
Consumer: the lem:fieldder v2 provider (A2 part of `Σ_l (∂_{v_l}P_i)Δ_l`, with the factor `(N-1)^{-2}`).
-/

set_option autoImplicit false

public section
noncomputable section

namespace KineticRiesz.Impl.LaneC.LemFieldderAux

open MeasureTheory Set Filter Topology KineticRiesz KineticRiesz.LaneC.Sec2 KineticRiesz.Exponents
open scoped NNReal ENNReal Interval

variable {d : ℕ} {w : Phase d → ℝ}

theorem PikU_continuous (hd : 2 ≤ d) {K : Pos d → Pos d} {χ : Pos d → ℝ}
    (hK2 : ContDiffOn ℝ 2 K {0}ᶜ) {s CK : ℝ} (hs : 0 ≤ s) (hKb : KernelBounds s CK K)
    (hr : EqRange d s) (hχ : IsRadialCutoff χ) {w f₀ : Phase d → ℝ} (hw : IsAdmissibleWeight w)
    {T : ℝ≥0} {f : ℝ → Phase d → ℝ} {Φ : ℝ → Phase d → Phase d} (hf₀ : IsLengthAdmissible w f₀)
    (hsol : IsWeightedCharSol K w f₀ T f Φ)
    {Zf : Icc (0 : ℝ) T → Icc (0 : ℝ) T → Phase d → Phase d}
    (hZ : IsVlasovTwoTimeFlowOn K T (fun t : Icc (0 : ℝ) T => f t) Zf)
    {r₀ M : ℝ} (hr₀ : 0 < r₀) (hM : 0 < M) (N δ : ℝ) {H : ℝ} (hH : 0 ≤ H) (α : ℝ)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T) :
    Continuous fun q : Phase d × Phase d => PikU K χ r₀ M N δ H α f Zf t q.1 q.2 := by
  obtain ⟨-, hfl, -, -⟩ := flowAt_regular hd hK2 hs hKb hr hw hsol hZ
  have hat : max (t - H) 0 ≤ t := max_le (by linarith) ht.1
  have h := pint_continuous hd hs hK2 hKb hχ hf₀ hsol hr₀ hM N δ H α (le_max_right _ _) hat ht.2
    (V := Phase d × Phase d)
    (Mf := fun r _ => (1 - (t - r) / H) • ContinuousLinearMap.id ℝ (Pos d))
    (A := fun r q => flowAt Zf r t q.1) (B := fun r q => flowAt Zf r t q.2)
    (((continuous_const.sub ((continuous_const.sub continuous_fst).div_const H)).smul
      continuous_const))
    (hfl.comp' (continuous_fst.prodMk (continuous_const.prodMk (continuous_fst.comp continuous_snd))))
    (hfl.comp' (continuous_fst.prodMk (continuous_const.prodMk (continuous_snd.comp continuous_snd))))
  refine h.congr fun q => ?_
  unfold PikU
  simp only [ContinuousLinearMap.smul_apply, ContinuousLinearMap.id_apply]

theorem PikE_continuous (hd : 2 ≤ d) {K : Pos d → Pos d} {χ : Pos d → ℝ}
    (hK2 : ContDiffOn ℝ 2 K {0}ᶜ) {s CK : ℝ} (hs : 0 ≤ s) (hKb : KernelBounds s CK K)
    (hr : EqRange d s) (hχ : IsRadialCutoff χ) {w f₀ : Phase d → ℝ} (hw : IsAdmissibleWeight w)
    {T : ℝ≥0} {f : ℝ → Phase d → ℝ} {Φ : ℝ → Phase d → Phase d} (hf₀ : IsLengthAdmissible w f₀)
    (hsol : IsWeightedCharSol K w f₀ T f Φ)
    {Zf : Icc (0 : ℝ) T → Icc (0 : ℝ) T → Phase d → Phase d}
    (hZ : IsVlasovTwoTimeFlowOn K T (fun t : Icc (0 : ℝ) T => f t) Zf)
    {r₀ M : ℝ} (hr₀ : 0 < r₀) (hM : 0 < M) (N δ H α : ℝ)
    {u t : ℝ} (hu : 0 ≤ u) (hut : u ≤ t) (htT : t ≤ T) :
    Continuous fun q : Phase d × Phase d => PikE K χ r₀ M N δ H α f Zf t u q.1 q.2 := by
  obtain ⟨-, hfl, -, -⟩ := flowAt_regular hd hK2 hs hKb hr hw hsol hZ
  obtain ⟨hJ, -⟩ := velJacAt_props hd hK2 hs hKb hr hw hsol hZ u
  have hA : Continuous fun q : ℝ × (Phase d × Phase d) => flowAt Zf q.1 t q.2.1 :=
    hfl.comp' (continuous_fst.prodMk (continuous_const.prodMk (continuous_fst.comp continuous_snd)))
  exact pint_continuous hd hs hK2 hKb hχ hf₀ hsol hr₀ hM N δ H α hu hut htT
    (V := Phase d × Phase d)
    (Mf := fun r q => (-(t - u)⁻¹) • velJacAt Zf u r (flowAt Zf r t q.1))
    (A := fun r q => flowAt Zf r t q.1) (B := fun r q => flowAt Zf r t q.2)
    ((hJ.comp' (continuous_fst.prodMk hA)).const_smul (-(t - u)⁻¹)) hA
    (hfl.comp' (continuous_fst.prodMk (continuous_const.prodMk (continuous_snd.comp continuous_snd))))

/-- Arithmetic of the explicit A2 bound: `a2Bound ≤ Kc · B · N^{2-η}`. -/
theorem a2Bound_le {p₀ p p₂ η : ℝ} (hp0 : 0 < p₀) (hp : 0 < p) (hp2 : 0 < p₂)
    (h1 : 1 / p₀ + 1 / p ≤ 2 - η) (h3 : 1 + 1 / p₂ ≤ 2 - η) {N : ℕ} (hN : 1 ≤ N)
    (B Cc CL A : ℝ≥0∞) :
    a2Bound d N p₀ p p₂ (B ^ p₀) Cc (CL ^ p₂ * A * B ^ p₂) ≤
      4 * (cClm d p₀ ^ (1 / p₀) * Cc ^ (1 / p) + (cVec d p₀ * 2 ^ p₀) ^ (1 / p₀) * Cc ^ (1 / p) +
        cVec d p₂ ^ (1 / p₂) * CL * A ^ (1 / p₂)) * B * (N : ℝ≥0∞) ^ (2 - η) := by
  unfold a2Bound
  set n : ℝ≥0∞ := (N : ℝ≥0∞) with hn
  have hn0 : n ≠ 0 := by rw [hn]; exact_mod_cast (show N ≠ 0 by omega)
  have hnT : n ≠ ⊤ := ENNReal.natCast_ne_top N
  have hn1 : 1 ≤ n := by rw [hn]; exact_mod_cast hN
  have q0 : 0 ≤ 1 / p₀ := by positivity
  have q1 : 0 ≤ 1 / p := by positivity
  have q2 : 0 ≤ 1 / p₂ := by positivity
  have hX : n ^ (1 / p₀) * n ^ (1 / p) ≤ n ^ (2 - η) := by
    rw [← ENNReal.rpow_add _ _ hn0 hnT]; exact ENNReal.rpow_le_rpow_of_exponent_le hn1 h1
  have hY : n * n ^ (1 / p₂) ≤ n ^ (2 - η) := by
    have e : n * n ^ (1 / p₂) = n ^ (1 + 1 / p₂) := by
      rw [ENNReal.rpow_add _ _ hn0 hnT, ENNReal.rpow_one]
    rw [e]; exact ENNReal.rpow_le_rpow_of_exponent_le hn1 h3
  have hB0 : (B ^ p₀) ^ (1 / p₀) = B := by
    rw [← ENNReal.rpow_mul, mul_one_div_cancel hp0.ne', ENNReal.rpow_one]
  have hB2 : (B ^ p₂) ^ (1 / p₂) = B := by
    rw [← ENNReal.rpow_mul, mul_one_div_cancel hp2.ne', ENNReal.rpow_one]
  have hL2 : (CL ^ p₂) ^ (1 / p₂) = CL := by
    rw [← ENNReal.rpow_mul, mul_one_div_cancel hp2.ne', ENNReal.rpow_one]
  have hCn : ((Cc * n) ^ (p₀ / p)) ^ (1 / p₀) = Cc ^ (1 / p) * n ^ (1 / p) := by
    rw [← ENNReal.rpow_mul, show p₀ / p * (1 / p₀) = 1 / p by field_simp,
      ENNReal.mul_rpow_of_nonneg _ _ q1]
  have e1 : (cClm d p₀ * n * B ^ p₀) ^ (1 / p₀) * (Cc * n) ^ (1 / p) =
      cClm d p₀ ^ (1 / p₀) * Cc ^ (1 / p) * B * (n ^ (1 / p₀) * n ^ (1 / p)) := by
    simp only [ENNReal.mul_rpow_of_nonneg _ _ q0, ENNReal.mul_rpow_of_nonneg _ _ q1, hB0]; ring
  have e2 : (cVec d p₀ * n * (2 ^ p₀ * (B ^ p₀ * (Cc * n) ^ (p₀ / p)))) ^ (1 / p₀) =
      (cVec d p₀ * 2 ^ p₀) ^ (1 / p₀) * Cc ^ (1 / p) * B * (n ^ (1 / p₀) * n ^ (1 / p)) := by
    rw [ENNReal.mul_rpow_of_nonneg _ _ q0, ENNReal.mul_rpow_of_nonneg _ _ q0,
      ENNReal.mul_rpow_of_nonneg _ _ q0, ENNReal.mul_rpow_of_nonneg _ _ q0, hB0, hCn,
      ENNReal.mul_rpow_of_nonneg (cVec d p₀) _ q0]
    ring
  have e3 : n * (cVec d p₂ * n * (CL ^ p₂ * A * B ^ p₂)) ^ (1 / p₂) =
      cVec d p₂ ^ (1 / p₂) * CL * A ^ (1 / p₂) * B * (n * n ^ (1 / p₂)) := by
    simp only [ENNReal.mul_rpow_of_nonneg _ _ q2, hB2, hL2]; ring
  rw [e1, e2, e3]
  calc 4 * (cClm d p₀ ^ (1 / p₀) * Cc ^ (1 / p) * B * (n ^ (1 / p₀) * n ^ (1 / p)) +
        ((cVec d p₀ * 2 ^ p₀) ^ (1 / p₀) * Cc ^ (1 / p) * B * (n ^ (1 / p₀) * n ^ (1 / p)) +
          cVec d p₂ ^ (1 / p₂) * CL * A ^ (1 / p₂) * B * (n * n ^ (1 / p₂))))
      ≤ 4 * (cClm d p₀ ^ (1 / p₀) * Cc ^ (1 / p) * B * n ^ (2 - η) +
        ((cVec d p₀ * 2 ^ p₀) ^ (1 / p₀) * Cc ^ (1 / p) * B * n ^ (2 - η) +
          cVec d p₂ ^ (1 / p₂) * CL * A ^ (1 / p₂) * B * n ^ (2 - η))) := by gcongr
    _ = _ := by ring

theorem measurable_D1 {P : Phase d → Phase d → Pos d}
    (hP : Continuous fun q : Phase d × Phase d => P q.1 q.2) (a : Phase d) :
    Measurable fun x : Phase d => fderiv ℝ (fun v => P (a.1, v) x) a.2 := by
  have hc : Continuous fun q : Phase d × Pos d => P (a.1, q.2) q.1 :=
    hP.comp ((continuous_const.prodMk continuous_snd).prodMk continuous_fst)
  have hm := measurable_fderiv_with_param ℝ
    (f := fun (x : Phase d) (v : Pos d) => P (a.1, v) x) hc
  exact hm.comp (measurable_id.prodMk measurable_const)

theorem measurable_D2 {P : Phase d → Phase d → Pos d}
    (hP : Continuous fun q : Phase d × Phase d => P q.1 q.2) (a : Phase d) :
    Measurable fun x : Phase d => fderiv ℝ (fun v => P a (x.1, v)) x.2 := by
  have hc : Continuous fun q : Pos d × Pos d => P a (q.1, q.2) :=
    hP.comp (continuous_const.prodMk (continuous_fst.prodMk continuous_snd))
  exact measurable_fderiv_with_param ℝ (f := fun (x₁ : Pos d) (v : Pos d) => P a (x₁, v)) hc

/-- Moments against `ω_t` transfer to `P_t = f_t dz`. -/
theorem moment_densAt {f : ℝ → Phase d → ℝ} {t Cf : ℝ}
    (hCf : ∀ (G : Phase d → ℝ≥0∞) (B p : ℝ), 0 ≤ B → 0 < p →
      ∫⁻ z, G z * ENNReal.ofReal (shearWeight w t z) ≤ ENNReal.ofReal B ^ p →
      ∫⁻ z, G z * ENNReal.ofReal (f t z) ≤ ENNReal.ofReal (Cf ^ (1 / p) * B) ^ p)
    (hfm : Measurable (f t)) {D : Phase d → (Pos d →L[ℝ] Pos d)} {p₀ Cp : ℝ} (hp0 : 0 < p₀)
    (hCp : 0 ≤ Cp)
    (hb : ∫⁻ z, ENNReal.ofReal ‖D z‖ ^ p₀ * ENNReal.ofReal (shearWeight w t z) ≤
      ENNReal.ofReal Cp ^ p₀) :
    ∫⁻ z, ‖D z‖ₑ ^ p₀ ∂densAt f t ≤ ENNReal.ofReal (Cf ^ (1 / p₀) * Cp) ^ p₀ := by
  unfold densAt
  rw [lintegral_withDensity_eq_lintegral_mul_non_measurable _ hfm.ennreal_ofReal
    (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  have h := hCf (fun z => ‖D z‖ₑ ^ p₀) Cp p₀ hCp hp0 (by simpa only [ofReal_norm] using hb)
  simpa only [Pi.mul_apply, mul_comm] using h

/-- A3 bound for the mean kernel `g(y) = ∫ D(x) L_t(x,y) dν(x)` (Young, `a3_young`). -/
theorem a2_gamma (hd : 1 ≤ d) {K : Pos d → Pos d} {s CK : ℝ} (hKb : KernelBounds s CK K)
    (hs : 0 ≤ s) {α : ℝ} (hαs : 1 + s ≤ α) {F : Pos d → Pos d} {B : ℝ} (hB0 : 0 ≤ B)
    (hF : ∀ x, ‖F x‖ ≤ B) {g : Phase d → ℝ≥0∞} (hgm : Measurable g)
    [IsProbabilityMeasure (volume.withDensity g)] {R : ℝ≥0∞} (hR : ∀ x, ∫⁻ v, g (x, v) ≤ R)
    {p₀ p₁ p₂ : ℝ} (hp01 : 1 ≤ p₀) (hp11 : 1 ≤ p₁) (hp21 : 1 ≤ p₂)
    (hY : 1 / p₀ + 1 / p₁ = 1 + 1 / p₂) {D : Phase d → (Pos d →L[ℝ] Pos d)} (hDm : Measurable D)
    {b : ℝ≥0∞} (hDp : ∫⁻ z, ‖D z‖ₑ ^ p₀ ∂(volume.withDensity g) ≤ b ^ p₀) :
    ∫⁻ y, ‖∫ x, D x (K (x.1 - y.1) - F x.1) ∂(volume.withDensity g)‖ₑ ^ p₂
        ∂(volume.withDensity g) ≤
      ENNReal.ofReal (2 * max CK 0 + B) ^ p₂ * a3Const d R α p₀ p₁ p₂ * b ^ p₂ := by
  set ν := volume.withDensity g
  set CL : ℝ := 2 * max CK 0 + B with hCL
  have hCL0 : 0 ≤ CL := by positivity
  have hα0 : 0 ≤ α := by linarith
  have hp20 : 0 < p₂ := by linarith
  have hpt : ∀ y : Phase d, ‖∫ x, D x (K (x.1 - y.1) - F x.1) ∂ν‖ₑ ≤
      ENNReal.ofReal CL * ∫⁻ x, ‖D x‖ₑ * ENNReal.ofReal (1 + ‖x.1 - y.1‖ ^ (-α)) ∂ν := by
    intro y
    calc _ ≤ ∫⁻ x, ‖D x (K (x.1 - y.1) - F x.1)‖ₑ ∂ν := enorm_integral_le_lintegral_enorm _
      _ ≤ ∫⁻ x, ENNReal.ofReal CL * (‖D x‖ₑ * ENNReal.ofReal (1 + ‖x.1 - y.1‖ ^ (-α))) ∂ν := by
          refine lintegral_mono_ae (((ae_fst_ne hd y.1).filter_mono
            (withDensity_absolutelyContinuous _ _).ae_le).mono fun x hx => ?_)
          have h1 := Lt_norm_le hKb hs hαs (F := F x.1) hB0 (hF x.1) hx
          have h2 := (D x).le_opNorm (K (x.1 - y.1) - F x.1)
          rw [← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_mul (norm_nonneg _),
            ← ENNReal.ofReal_mul hCL0]
          refine ENNReal.ofReal_le_ofReal ?_
          calc ‖D x (K (x.1 - y.1) - F x.1)‖ ≤ ‖D x‖ * ‖K (x.1 - y.1) - F x.1‖ := h2
            _ ≤ ‖D x‖ * (CL * (1 + ‖x.1 - y.1‖ ^ (-α))) :=
                mul_le_mul_of_nonneg_left h1 (norm_nonneg _)
            _ = CL * (‖D x‖ * (1 + ‖x.1 - y.1‖ ^ (-α))) := by ring
      _ = _ := lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
  calc ∫⁻ y, ‖∫ x, D x (K (x.1 - y.1) - F x.1) ∂ν‖ₑ ^ p₂ ∂ν
      ≤ ∫⁻ y, ENNReal.ofReal CL ^ p₂ *
          (∫⁻ x, ‖D x‖ₑ * ENNReal.ofReal (1 + ‖x.1 - y.1‖ ^ (-α)) ∂ν) ^ p₂ ∂ν :=
        lintegral_mono fun y => (ENNReal.rpow_le_rpow (hpt y) hp20.le).trans_eq
          (ENNReal.mul_rpow_of_nonneg _ _ hp20.le)
    _ = ENNReal.ofReal CL ^ p₂ *
          ∫⁻ y, (∫⁻ x, ‖D x‖ₑ * ENNReal.ofReal (1 + ‖x.1 - y.1‖ ^ (-α)) ∂ν) ^ p₂ ∂ν :=
        lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg hp20.le ENNReal.ofReal_ne_top)
    _ ≤ ENNReal.ofReal CL ^ p₂ * (a3Const d R α p₀ p₁ p₂ * b ^ p₂) :=
        mul_le_mul' le_rfl (a3_young hgm hR hα0 hp01 hp11 hp21 hY (G := fun x => ‖D x‖ₑ)
          hDm.enorm hDp)
    _ = _ := by ring

/-- **lem:fieldder node 13 (A2), concrete form** (l.2285-2375, PRD-47 route): at a fixed target `z₀`,
for any jointly continuous pair kernel `P` whose two velocity derivatives have `ω_t`-moments
`≤ Cp^{p₀}` and whose target derivative is `f_t`-centred, the off-diagonal field sum has
`E‖·‖ ≤ C Cp N^{2-η_*}`. -/
theorem fieldder_A2_gen (hd35 : 3 ≤ d ∧ d ≤ 5) {K : Pos d → Pos d} (hK2 : ContDiffOn ℝ 2 K {0}ᶜ)
    {s CK : ℝ} (hs : 0 ≤ s) (hKb : KernelBounds s CK K) (hr : EqRange d s)
    {f₀ : Phase d → ℝ} (hw : IsAdmissibleWeight w) (hf₀ : IsLengthAdmissible w f₀)
    {T : ℝ≥0} {f : ℝ → Phase d → ℝ} {Φ : ℝ → Phase d → Phase d}
    (hsol : IsWeightedCharSol K w f₀ T f Φ)
    {Zf : Icc (0 : ℝ) T → Icc (0 : ℝ) T → Phase d → Phase d}
    (hZ : IsVlasovTwoTimeFlowOn K T (fun t : Icc (0 : ℝ) T => f t) Zf)
    {e₂ xs ε e a c₀ c₁ c₂ : ℝ} (hrow : IsTableRow d e₂ xs ε e a c₀ c₁ c₂)
    (hxs : d = 5 → 0 < xs ∧ xs < 1 / 4) (hαs : 1 + s ≤ alpha d e) :
    ∃ p₀ : ℝ, 1 ≤ p₀ ∧ (alpha d e + 1) * p₀ < d ∧ ∃ C : ℝ, 0 ≤ C ∧
      ∀ t ∈ Icc (0 : ℝ) T, ∀ P : Phase d → Phase d → Pos d,
      Continuous (fun q : Phase d × Phase d => P q.1 q.2) →
      ∀ Cp : ℝ, 0 ≤ Cp → ∀ z₀ : Phase d,
      (∫ z, f t z • fderiv ℝ (fun v => P (z₀.1, v) z) z₀.2 = 0) →
      (∫⁻ z, ENNReal.ofReal ‖fderiv ℝ (fun v => P (z₀.1, v) z) z₀.2‖ ^ p₀ *
        ENNReal.ofReal (shearWeight w t z) ≤ ENNReal.ofReal Cp ^ p₀) →
      (∫⁻ z, ENNReal.ofReal ‖fderiv ℝ (fun v => P z₀ (z.1, v)) z.2‖ ^ p₀ *
        ENNReal.ofReal (shearWeight w t z) ≤ ENNReal.ofReal Cp ^ p₀) →
      ∀ N : ℕ, 1 ≤ N → ∀ S : Finset (Fin N),
      ∫⁻ Z, ‖∑ k ∈ S, ∑ n ∈ S.filter (· ≠ k),
          (fderiv ℝ (fun v => P (z₀.1, v) (Z k)) z₀.2
              (K (z₀.1 - (Z n).1) - vlasovForce K (f t) z₀.1) +
            fderiv ℝ (fun v => P z₀ ((Z k).1, v)) (Z k).2
              (K ((Z k).1 - (Z n).1) - vlasovForce K (f t) (Z k).1))‖ₑ ∂densAtN f t N ≤
        ENNReal.ofReal (C * Cp * (N : ℝ) ^ (2 - etaStar d)) := by
  have hd : 2 ≤ d := by omega
  obtain ⟨p₀, p, hp01, hp0p, hp2, hp0d, hpd, hy1, -, hy3, hy4⟩ := young_exponents hd35 hrow hxs
  have hα0 : 0 < alpha d e := by linarith
  have hdpos : (0 : ℝ) < d := by have : (2 : ℝ) ≤ d := by exact_mod_cast hd
                                 linarith
  have hη : 0 ≤ etaStar d ∧ etaStar d ≤ 1 / 2 := by
    unfold etaStar; split_ifs <;> norm_num
  set p₂ : ℝ := 1 / (1 - etaStar d) with hp₂
  have hp2i : 1 / p₂ = 1 - etaStar d := by rw [hp₂, one_div_one_div]
  have hp21 : 1 ≤ p₂ := (one_le_div (by linarith)).2 (by linarith)
  have hp22 : p₂ ≤ 2 := (div_le_iff₀ (by linarith)).2 (by linarith)
  set q₁ : ℝ := 1 + (1 - etaStar d) - 1 / p₀ with hq₁
  have hq₁0 : 0 < q₁ := lt_trans (div_pos hα0 hdpos) hy3
  set p₁ : ℝ := 1 / q₁ with hp₁
  have hp11 : 1 ≤ p₁ := (one_le_div hq₁0).2 hy4.le
  have hαp : alpha d e * p₁ < d := by
    rw [hp₁, mul_one_div, div_lt_iff₀ hq₁0]
    have := (div_lt_iff₀ hdpos).1 hy3; linarith
  have hY : 1 / p₀ + 1 / p₁ = 1 + 1 / p₂ := by rw [hp₁, one_div_one_div, hp2i, hq₁]; ring
  have hps : (1 + s) * p < d := by
    have h1 := (lt_div_iff₀ hα0).1 hpd
    nlinarith
  have hp0d' : (alpha d e + 1) * p₀ < d := by
    have := (lt_div_iff₀ (by linarith)).1 hp0d; linarith
  obtain ⟨Cf, hCf0, hCf⟩ := lintegral_f_le_of_shear hw hsol
  obtain ⟨Cc, hCc0, hCc⟩ := centered_field_pmoment hd hK2 hs hKb hr hw hf₀ hsol hZ (p := p)
    (by linarith) hp2.le hps
  obtain ⟨C1, hC10, hC1⟩ := centered_field_L1 hd hK2 hs hKb hr hw hf₀ hsol hZ (p := 1) le_rfl
    one_le_two (by rw [mul_one]; exact KineticRiesz.Impl.LaneA.ForceC1.one_add_lt_of_eqRange hr)
  have hmz := centered_integrable_mean_zero hd hK2 hs hKb hr hw hf₀ hsol hZ
  obtain ⟨CF, hCF⟩ := KineticRiesz.Impl.LaneA.ForceC1.forceC1 hd hK2 hs hKb hr hw hsol
  obtain ⟨C', hC'0, hC'⟩ := f_le_shear hw hsol
  obtain ⟨Mw, hMw, hMwb⟩ := KineticRiesz.LaneA.lintegral_shear_le hd hw
  set R : ℝ≥0∞ := ENNReal.ofReal C' * Mw with hRdef
  have hR : R ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top hMw
  set A3 := a3Const d R (alpha d e) p₀ p₁ p₂ with hA3def
  have hA3 : A3 ≠ ⊤ := a3Const_ne_top hR hα0.le hp01.le hp11 hp21 hαp
  set CL : ℝ := 2 * max CK 0 + CF with hCL
  set Kc : ℝ≥0∞ := 4 * (cClm d p₀ ^ (1 / p₀) * ENNReal.ofReal Cc ^ (1 / p) +
      (cVec d p₀ * 2 ^ p₀) ^ (1 / p₀) * ENNReal.ofReal Cc ^ (1 / p) +
      cVec d p₂ ^ (1 / p₂) * ENNReal.ofReal CL * A3 ^ (1 / p₂)) *
      ENNReal.ofReal (Cf ^ (1 / p₀)) with hKcdef
  have rt : ∀ x : ℝ≥0∞, x ≠ ⊤ → ∀ r : ℝ, 0 ≤ r → x ^ r ≠ ⊤ :=
    fun x hx r hr => ENNReal.rpow_ne_top_of_nonneg hr hx
  have hdT : (d : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top d
  have h2T : (2 : ℝ≥0∞) ≠ ⊤ := ENNReal.ofNat_ne_top
  have hcClm : ∀ q : ℝ, 0 ≤ q → cClm d q ≠ ⊤ := fun q hq => by
    unfold cClm
    exact ENNReal.mul_ne_top (ENNReal.mul_ne_top (rt _ hdT _ hq) (ENNReal.mul_ne_top
      (ENNReal.mul_ne_top (rt _ hdT _ hq) hdT) (rt _ h2T _ hq))) hdT
  have hcVec : ∀ q : ℝ, 0 ≤ q → cVec d q ≠ ⊤ := fun q hq => by
    unfold cVec
    exact ENNReal.mul_ne_top (ENNReal.mul_ne_top (rt _ hdT _ hq) hdT) (rt _ h2T _ hq)
  have q0 : (0 : ℝ) ≤ 1 / p₀ := one_div_nonneg.2 (by linarith)
  have q1 : (0 : ℝ) ≤ 1 / p := one_div_nonneg.2 (by linarith)
  have q2 : (0 : ℝ) ≤ 1 / p₂ := one_div_nonneg.2 (by linarith)
  have hKc : Kc ≠ ⊤ := by
    refine ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofNat_ne_top
      (ENNReal.add_ne_top.2 ⟨ENNReal.add_ne_top.2 ⟨?_, ?_⟩, ?_⟩)) ENNReal.ofReal_ne_top
    · exact ENNReal.mul_ne_top (rt _ (hcClm _ (by linarith)) _ q0) (rt _ ENNReal.ofReal_ne_top _ q1)
    · exact ENNReal.mul_ne_top (rt _ (ENNReal.mul_ne_top (hcVec _ (by linarith))
        (rt _ h2T _ (by linarith))) _ q0) (rt _ ENNReal.ofReal_ne_top _ q1)
    · exact ENNReal.mul_ne_top (ENNReal.mul_ne_top (rt _ (hcVec _ (by linarith)) _ q2)
        ENNReal.ofReal_ne_top) (rt _ hA3 _ q2)
  refine ⟨p₀, hp01.le, hp0d', Kc.toReal, ENNReal.toReal_nonneg,
    fun t ht P hP Cp hCp z₀ hc hb1 hb2 N hN S => ?_⟩
  have hprob : IsProbabilityMeasure (densAt f t) :=
    KineticRiesz.Impl.LaneC.ShiftsAux.isProbabilityMeasure_densAt hf₀ hsol ht
  have hfm : Measurable (f t) := (hsol.regular t ht).1.continuous.measurable
  have hB₁ : 0 ≤ Cf ^ (1 / p₀) * Cp := by positivity
  have hD₁m := measurable_D1 hP z₀
  have hD₂m := measurable_D2 hP z₀
  have hD₁p := moment_densAt (hCf t ht) hfm (by linarith) hCp hb1
  have hD₂p := moment_densAt (hCf t ht) hfm (by linarith) hCp hb2
  have hβ : ENNReal.ofReal (Cf ^ (1 / p₀) * Cp) ^ p₀ ≠ ⊤ :=
    ENNReal.rpow_ne_top_of_nonneg (by linarith) ENNReal.ofReal_ne_top
  have hD₁c : Integrable (fun x : Phase d => fderiv ℝ (fun v => P (z₀.1, v) x) z₀.2) (densAt f t) ∧
      ∫ x, fderiv ℝ (fun v => P (z₀.1, v) x) z₀.2 ∂densAt f t = 0 := by
    refine ⟨⟨hD₁m.aestronglyMeasurable, ?_⟩, ?_⟩
    · show ∫⁻ x, ‖fderiv ℝ (fun v => P (z₀.1, v) x) z₀.2‖ₑ ∂densAt f t < ⊤
      calc _ ≤ (∫⁻ x, ‖fderiv ℝ (fun v => P (z₀.1, v) x) z₀.2‖ₑ ^ p₀ ∂densAt f t) ^ (1 / p₀) :=
            lintegral_le_rpow_of_moment hD₁m.enorm.aemeasurable hp01.le
        _ ≤ (ENNReal.ofReal (Cf ^ (1 / p₀) * Cp) ^ p₀) ^ (1 / p₀) :=
            ENNReal.rpow_le_rpow hD₁p q0
        _ < ⊤ := ENNReal.rpow_lt_top_of_nonneg q0 hβ
    · unfold densAt
      have e : (fun z => ENNReal.ofReal (f t z)) = fun z => (((f t z).toNNReal : ℝ≥0) : ℝ≥0∞) :=
        rfl
      rw [e, integral_withDensity_eq_integral_smul hfm.real_toNNReal, ← hc]
      refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
      simp only [NNReal.smul_def, Real.coe_toNNReal _ (hsol.nonneg t ht z)]
  have hKm : Measurable K := measurable_of_continuousOn_compl_singleton 0 hK2.continuousOn
  have hFc : Continuous (vlasovForce K (f t)) := (hCF t ht).1.continuous
  have hLm : Measurable (Function.uncurry fun x y : Phase d =>
      K (x.1 - y.1) - vlasovForce K (f t) x.1) :=
    (hKm.comp (measurable_fst.fst.sub measurable_snd.fst)).sub
      (hFc.measurable.comp measurable_fst.fst)
  have hL1 : ∀ x : Phase d, ∫⁻ y, ‖K (x.1 - y.1) - vlasovForce K (f t) x.1‖ₑ ∂densAt f t ≤
      ENNReal.ofReal C1 := by
    intro x
    have hg : Measurable fun y : Phase d => ‖K (x.1 - y.1) - vlasovForce K (f t) x.1‖ₑ :=
      (hLm.comp (measurable_const.prodMk measurable_id)).enorm
    have hmp := measurePreserving_eval (fun _ : Fin 1 => densAt f t) 0
    have h := hC1 t ht x 1 Finset.univ
    calc ∫⁻ y, ‖K (x.1 - y.1) - vlasovForce K (f t) x.1‖ₑ ∂densAt f t
        = ∫⁻ Z : Fin 1 → Phase d, ‖K (x.1 - (Z 0).1) - vlasovForce K (f t) x.1‖ₑ
            ∂(Measure.pi fun _ : Fin 1 => densAt f t) := (hmp.lintegral_comp hg).symm
      _ ≤ ENNReal.ofReal C1 := by simpa [densAtN] using h
  have hR' : ∀ x : Pos d, ∫⁻ v, ENNReal.ofReal (f t (x, v)) ≤ R := fun x =>
    calc ∫⁻ v, ENNReal.ofReal (f t (x, v))
        ≤ ∫⁻ v, ENNReal.ofReal C' * ENNReal.ofReal (w (x - t • v, v)) :=
          lintegral_mono fun v => hC' t ht (x, v)
      _ = ENNReal.ofReal C' * ∫⁻ v, ENNReal.ofReal (w (x - t • v, v)) :=
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ ≤ R := mul_le_mul' le_rfl (hMwb t x)
  have : IsProbabilityMeasure (volume.withDensity fun z => ENNReal.ofReal (f t z)) := hprob
  have hgp := a2_gamma (by omega) hKb hs hαs (F := vlasovForce K (f t)) (B := CF) CF.2
    (fun x => ((hCF t ht).2.1 x).1) hfm.ennreal_ofReal hR' hp01.le hp11 hp21 hY hD₂m hD₂p
  have hmain := a2_fixed (μ := densAt f t) hp01.le (by linarith) hp0p.le hp21 hp22 S z₀
    (D₁ := fun x : Phase d => fderiv ℝ (fun v => P (z₀.1, v) x) z₀.2)
    (D₂ := fun x : Phase d => fderiv ℝ (fun v => P z₀ (x.1, v)) x.2)
    (L := fun x y : Phase d => K (x.1 - y.1) - vlasovForce K (f t) x.1)
    hD₁m hD₂m hD₁c hβ hD₁p hD₂p hLm ENNReal.ofReal_ne_top hL1 (fun x => (hmz t ht x.1).2)
    (fun x A => hCc t ht x N A) hgp
  have h1' : 1 / p₀ + 1 / p ≤ 2 - etaStar d := by linarith
  have h3' : 1 + 1 / p₂ ≤ 2 - etaStar d := by rw [hp2i]; linarith
  refine (hmain.trans (a2Bound_le (d := d) (by linarith) (by linarith) (by linarith) h1' h3' hN
    _ _ _ _)).trans_eq ?_
  have hr0 : (0 : ℝ) ≤ 2 - etaStar d := by linarith
  have eR : ENNReal.ofReal (Kc.toReal * Cp * (N : ℝ) ^ (2 - etaStar d)) =
      Kc * ENNReal.ofReal Cp * (N : ℝ≥0∞) ^ (2 - etaStar d) := by
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul ENNReal.toReal_nonneg,
      ENNReal.ofReal_toReal hKc, ← ENNReal.ofReal_rpow_of_nonneg (Nat.cast_nonneg N) hr0,
      ENNReal.ofReal_natCast]
  have hCfp : (0 : ℝ) ≤ Cf ^ (1 / p₀) := by positivity
  rw [eR, ENNReal.ofReal_mul hCfp, hKcdef]
  ring

end KineticRiesz.Impl.LaneC.LemFieldderAux
