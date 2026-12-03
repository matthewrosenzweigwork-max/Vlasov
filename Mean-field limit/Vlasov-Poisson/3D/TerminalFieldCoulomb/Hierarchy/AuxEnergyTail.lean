import Mathlib
import HRS.Stochastic.Ito
import TerminalFieldCoulomb.Hierarchy.AuxGlobal

/-!
# Exponential tail of the auxiliary energy (supporting estimate `aux_energy_tail`, manuscript the corresponding source passage)

Source (the corresponding source passage). "For the accepted auxiliary process write `Y = √(1 + H^a)`. Formula
`eq:energy` gives an upper drift bound `C_T` for `Y` and quadratic variation rate at most `ν/N`
for its martingale part. The accepted initial energy is at most `C + R/N`. For all large `N`, the
exponential martingale inequality therefore gives `P_aux(sup_{s≤T} H^a(s) > C_T) ≤ e^{-c_T N/ν}`,
by choosing the level so that reaching it requires a martingale excursion of at least one."

HRS provides no exponential martingale inequality (only Doob `L²` and BDG `p = 2, 4`), so it is
proved here in the form needed, by optional stopping (no maximal inequality is used):
* calculus: second-order chain rule `fderiv_fderiv_comp_real_apply` (also the chain rule needed for
  `w = e^{d(u-m)}`, A13 G1), the profile `expSqrt λ h = exp(λ √(1+h))` with
  `φ'' ≤ φ λ²/(4(1+h))`, and `isC12On_expMul`: `(t, y) ↦ e^{-αt} F(y)` is `C^{1,2}`;
* `inner_sum_le_sqrt` (Cauchy–Schwarz, uniform in `N`) and `expDrift_le`: the generator of
  `exp(λ √(1+H))` is at most `(λ(3ν/2 + C_F) + λ²ν/(2N)) exp(λ √(1+H))` (this is the source's drift
  bound `C_T` for `Y` and quadratic-variation rate `ν/N`);
* `measure_tail_core`: `e^{-αt} exp(λ √(1+H))`, `α = λ C_Y + λ²ν/(2N)`, is stopped at the exit of
  the energy sublevel (HRS localized Itô formula), giving
  `P(H(0) ≤ M₀, |X(0)| ≤ R₀, τ ≤ T or sup_{t≤T} H ≥ M) ≤ exp(λ√(1+M₀) + αT - λ√(1+M))`;
* `pairEnergy_tail`: level `tailLevel M₀ C_Y T = (√(1+M₀) + C_Y T + 1)² - 1` (an excursion of `Y` of
  at least one), `λ = N/(νT)`, union over `R₀`: bound `exp(-N/(2νT))`, i.e. `c_T = 1/(2T)`;
* `aux_energy_tail` (constants chosen before `(Ω, P, W)`, `0 < ν ≤ 1`, every `N ≥ 1` once
  `H^a(0) ≤ M₀` a.s.; the consumer supplies `M₀ ≥ C + R/N`) and the VP instance
  `aux_energy_tail_vpField` (`E = clampField 1 f T₀`, advisory A4).
-/

namespace TerminalFieldCoulomb.Hierarchy

open Set Function Filter Topology

section Chain

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- First-order chain rule for a real outer function. -/
theorem fderiv_comp_real_apply {g : E → ℝ} {φ : ℝ → ℝ} {y : E} (hg : DifferentiableAt ℝ g y)
    (hφ : DifferentiableAt ℝ φ (g y)) (d : E) :
    fderiv ℝ (φ ∘ g) y d = deriv φ (g y) * fderiv ℝ g y d := by
  rw [(hφ.hasDerivAt.comp_hasFDerivAt y hg.hasFDerivAt).fderiv]
  simp

theorem contDiffAt_deriv_of_two {φ : ℝ → ℝ} {h : ℝ} (hφ : ContDiffAt ℝ 2 φ h) :
    ContDiffAt ℝ 1 (deriv φ) h := by
  have := (hφ.fderiv_right (m := 1) (by norm_num)).clm_apply (contDiffAt_const (c := (1 : ℝ)))
  exact this

/-- **Second-order chain rule** for a real outer function:
`D²(φ ∘ g)[d,d] = φ''(g) (Dg[d])² + φ'(g) D²g[d,d]`. -/
theorem fderiv_fderiv_comp_real_apply {g : E → ℝ} {φ : ℝ → ℝ} {y : E}
    (hg : ContDiffAt ℝ 2 g y) (hφ : ContDiffAt ℝ 2 φ (g y)) (d : E) :
    fderiv ℝ (fderiv ℝ (φ ∘ g)) y d d =
      deriv (deriv φ) (g y) * (fderiv ℝ g y d) ^ 2 + deriv φ (g y) * fderiv ℝ (fderiv ℝ g) y d d := by
  have hgev : ∀ᶠ z in 𝓝 y, ContDiffAt ℝ 2 g z := hg.eventually (by simp)
  have hφev : ∀ᶠ z in 𝓝 y, ContDiffAt ℝ 2 φ (g z) :=
    hg.continuousAt.tendsto.eventually (hφ.eventually (by simp))
  have hev : fderiv ℝ (φ ∘ g) =ᶠ[𝓝 y] fun z => deriv φ (g z) • fderiv ℝ g z := by
    filter_upwards [hgev, hφev] with z h1 h2
    ext e
    rw [fderiv_comp_real_apply (h1.differentiableAt (by norm_num))
      (h2.differentiableAt (by norm_num))]
    simp
  have hdφ : HasDerivAt (deriv φ) (deriv (deriv φ) (g y)) (g y) :=
    ((contDiffAt_deriv_of_two hφ).differentiableAt one_ne_zero).hasDerivAt
  have hc : HasFDerivAt (fun z => deriv φ (g z)) (deriv (deriv φ) (g y) • fderiv ℝ g y) y :=
    hdφ.comp_hasFDerivAt y (hg.differentiableAt (by norm_num)).hasFDerivAt
  have hF : HasFDerivAt (fderiv ℝ g) (fderiv ℝ (fderiv ℝ g) y) y :=
    ((hg.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)).hasFDerivAt
  have hS := hc.smul hF
  rw [hev.fderiv_eq, show (fun z => deriv φ (g z) • fderiv ℝ g z) =
    (fun z => deriv φ (g z)) • fderiv ℝ g from rfl, hS.fderiv]
  simp only [add_apply, smul_apply,
    ContinuousLinearMap.smulRight_apply, smul_eq_mul]
  ring

end Chain

/-! ### The profile `φ(h) = exp(λ √(1+h))` -/

/-- `φ_λ(h) = exp(λ √(1 + h))`. -/
noncomputable def expSqrt (lam : ℝ) (h : ℝ) : ℝ := Real.exp (lam * Real.sqrt (1 + h))

/-- `φ'(h) = φ(h) λ / (2√(1+h))` for `h > -1`. -/
noncomputable def expSqrtD (lam : ℝ) (h : ℝ) : ℝ := expSqrt lam h * (lam / (2 * Real.sqrt (1 + h)))

theorem hasDerivAt_expSqrt (lam : ℝ) {h : ℝ} (hh : -1 < h) :
    HasDerivAt (expSqrt lam) (expSqrtD lam h) h := by
  have h1 : (1 + h) ≠ 0 := by linarith
  have hs : HasDerivAt (fun x => Real.sqrt (1 + x)) (1 / (2 * Real.sqrt (1 + h))) h := by
    have := ((hasDerivAt_id h).const_add 1).sqrt h1
    simpa using this
  have := (hs.const_mul lam).exp
  unfold expSqrtD expSqrt
  convert this using 1
  ring

theorem contDiffAt_expSqrt (lam : ℝ) {h : ℝ} (hh : -1 < h) : ContDiffAt ℝ 2 (expSqrt lam) h := by
  unfold expSqrt
  have h1 : (1 + h) ≠ 0 := by linarith
  exact (contDiffAt_const.mul ((contDiffAt_const.add contDiffAt_id).sqrt h1)).exp

theorem deriv_expSqrt (lam : ℝ) {h : ℝ} (hh : -1 < h) : deriv (expSqrt lam) h = expSqrtD lam h :=
  (hasDerivAt_expSqrt lam hh).deriv

/-- `φ''(h) ≤ φ(h) λ²/(4(1+h))` for `h > -1`, `λ ≥ 0`. -/
theorem deriv_deriv_expSqrt_le {lam : ℝ} (hlam : 0 ≤ lam) {h : ℝ} (hh : -1 < h) :
    deriv (deriv (expSqrt lam)) h ≤ expSqrt lam h * (lam ^ 2 / (4 * (1 + h))) := by
  have hev : deriv (expSqrt lam) =ᶠ[𝓝 h] expSqrtD lam :=
    (eventually_gt_nhds hh).mono fun x hx => deriv_expSqrt lam hx
  rw [hev.deriv_eq]
  have h1 : (1 + h) ≠ 0 := by linarith
  have hpos : 0 < 1 + h := by linarith
  have hsq : 0 < Real.sqrt (1 + h) := Real.sqrt_pos.2 hpos
  have hs : HasDerivAt (fun x => Real.sqrt (1 + x)) (1 / (2 * Real.sqrt (1 + h))) h := by
    have := ((hasDerivAt_id h).const_add 1).sqrt h1
    simpa using this
  have hinv : HasDerivAt (fun x => (2 * Real.sqrt (1 + x))⁻¹)
      (-(2 * (1 / (2 * Real.sqrt (1 + h)))) / (2 * Real.sqrt (1 + h)) ^ 2) h :=
    (hs.const_mul 2).inv (by positivity)
  have hD : HasDerivAt (expSqrtD lam)
      (expSqrtD lam h * (lam / (2 * Real.sqrt (1 + h))) +
        expSqrt lam h * (lam * (-(2 * (1 / (2 * Real.sqrt (1 + h)))) /
          (2 * Real.sqrt (1 + h)) ^ 2))) h := by
    have := (hasDerivAt_expSqrt lam hh).mul (hinv.const_mul lam)
    convert this using 1
    · funext x
      simp only [expSqrtD, div_eq_mul_inv, Pi.mul_apply]
    · simp only [expSqrtD, div_eq_mul_inv]
  rw [hD.deriv]
  have hφ : 0 < expSqrt lam h := Real.exp_pos _
  have hneg : expSqrt lam h * (lam * (-(2 * (1 / (2 * Real.sqrt (1 + h)))) /
      (2 * Real.sqrt (1 + h)) ^ 2)) ≤ 0 := by
    apply mul_nonpos_of_nonneg_of_nonpos hφ.le
    apply mul_nonpos_of_nonneg_of_nonpos hlam
    apply div_nonpos_of_nonpos_of_nonneg _ (by positivity)
    have : 0 ≤ 2 * (1 / (2 * Real.sqrt (1 + h))) := by positivity
    linarith
  have hmain : expSqrtD lam h * (lam / (2 * Real.sqrt (1 + h))) =
      expSqrt lam h * (lam ^ 2 / (4 * (1 + h))) := by
    unfold expSqrtD
    have : Real.sqrt (1 + h) ^ 2 = 1 + h := Real.sq_sqrt hpos.le
    field_simp
    rw [this]
    ring
  linarith

/-! ### `C^{1,2}` regularity of `e^{-α t} F(y)` -/

section C12

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem fderiv_expMul {F : E → ℝ} (c : ℝ) (hc : c ≠ 0) :
    fderiv ℝ (fun y => c * F y) = c • fderiv ℝ F := by
  have := invertibleOfNonzero hc
  funext x
  exact fderiv_const_smul_of_invertible (f := F) c

theorem fderiv_fderiv_expMul {F : E → ℝ} (c : ℝ) (hc : c ≠ 0) (x : E) :
    fderiv ℝ (fderiv ℝ (fun y => c * F y)) x = c • fderiv ℝ (fderiv ℝ F) x := by
  rw [fderiv_expMul c hc]
  have := invertibleOfNonzero hc
  exact fderiv_const_smul_of_invertible (f := fderiv ℝ F) c

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
theorem derivWithin_expMul {T : ℝ} (hT : 0 < T) (F : E → ℝ) (α : ℝ) (x : E) {t : ℝ}
    (ht : t ∈ Icc 0 T) :
    derivWithin (fun r => Real.exp (-α * r) * F x) (Icc 0 T) t =
      -α * Real.exp (-α * t) * F x := by
  have h : HasDerivAt (fun r => Real.exp (-α * r) * F x) (-α * Real.exp (-α * t) * F x) t := by
    have := (((hasDerivAt_id t).const_mul (-α)).exp).mul_const (F x)
    convert this using 1 <;> simp only [id_eq]
    ring
  exact h.hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc hT t ht)

/-- `(t, y) ↦ e^{-α t} F(y)` is `C^{1,2}` on `[0,T] × U` when `F` is `C²` on the open set `U`. -/
theorem isC12On_expMul {T : ℝ} (hT : 0 < T) {U : Set E} (hU : IsOpen U) {F : E → ℝ}
    (hF : ContDiffOn ℝ 2 F U) (α : ℝ) :
    HRS.IsC12On T U (fun t y => Real.exp (-α * t) * F y) := by
  have hat : ∀ x ∈ U, ContDiffAt ℝ 2 F x := fun x hx => hF.contDiffAt (hU.mem_nhds hx)
  have hd1 : ContDiffOn ℝ 1 (fderiv ℝ F) U := hF.fderiv_of_isOpen hU (by norm_num)
  have hD : ∀ t, fderiv ℝ (fun y => Real.exp (-α * t) * F y) =
      Real.exp (-α * t) • fderiv ℝ F := fun t => fderiv_expMul _ (Real.exp_pos _).ne'
  have hD2 : ∀ t x, fderiv ℝ (fderiv ℝ (fun y => Real.exp (-α * t) * F y)) x =
      Real.exp (-α * t) • fderiv ℝ (fderiv ℝ F) x := by
    intro t x
    rw [hD t]
    have := invertibleOfNonzero (Real.exp_pos (-α * t)).ne'
    exact fderiv_const_smul_of_invertible (f := fderiv ℝ F) _
  have hexp : Continuous fun p : ℝ × E => Real.exp (-α * p.1) :=
    Real.continuous_exp.comp (continuous_const.mul continuous_fst)
  have htime : ∀ x, ∀ t ∈ Icc 0 T, derivWithin (fun r => Real.exp (-α * r) * F x) (Icc 0 T) t =
      -α * Real.exp (-α * t) * F x := by
    intro x t ht
    have h : HasDerivAt (fun r => Real.exp (-α * r) * F x) (-α * Real.exp (-α * t) * F x) t := by
      have := (((hasDerivAt_id t).const_mul (-α)).exp).mul_const (F x)
      convert this using 1 <;> simp only [id_eq]
      ring
    exact h.hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc hT t ht)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact hexp.continuousOn.mul (hF.continuousOn.comp continuousOn_snd fun p hp => hp.2)
  · intro t _ x hx
    exact (((hat x hx).differentiableAt (by norm_num)).const_mul _).hasFDerivAt
  · intro t _ x hx
    rw [hD2 t x, hD t]
    exact ((((hat x hx).fderiv_right (m := 1) (by norm_num)).differentiableAt
      (by norm_num)).hasFDerivAt).const_smul _
  · simp only [hD]
    exact hexp.continuousOn.smul ((hF.continuousOn_fderiv_of_isOpen hU (by norm_num)).comp
      continuousOn_snd fun p hp => hp.2)
  · simp only [hD2]
    exact hexp.continuousOn.smul ((hd1.continuousOn_fderiv_of_isOpen hU le_rfl).comp
      continuousOn_snd fun p hp => hp.2)
  · intro x _ t _
    exact ((((hasDerivAt_id t).const_mul (-α)).exp.mul_const (F x)).differentiableAt
      |>.differentiableWithinAt).hasDerivWithinAt
  · refine ContinuousOn.congr (f := fun p : ℝ × E => -α * Real.exp (-α * p.1) * F p.2) ?_ ?_
    · exact (continuous_const.mul hexp).continuousOn.mul
        (hF.continuousOn.comp continuousOn_snd fun p hp => hp.2)
    · intro p hp
      exact htime p.2 p.1 hp.1

end C12

/-! ### The drift of `exp(λ √(1 + H))` -/

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal RealInnerProductSpace
open TerminalFieldCoulomb.Potential TerminalFieldCoulomb.Existence TerminalFieldCoulomb.Glassey

variable {G : Space → ℝ} {KG : Space → Space} {N : ℕ}

/-- Cauchy–Schwarz: `N⁻¹ ∑ᵢ ⟪vᵢ, Fᵢ⟫ ≤ C_F √(2H)` when `|Fᵢ| ≤ C_F` (uniform in `N`). -/
theorem inner_sum_le_sqrt (hG0 : ∀ x : Space, x ≠ 0 → 0 ≤ G x) {y : PS N} (hy : y ∈ noColl N)
    {CF : ℝ} (hCF : 0 ≤ CF) {Fv : Cfg N} (hF : ∀ i, ‖Fv i‖ ≤ CF) :
    (N : ℝ)⁻¹ * ∑ i, ⟪y.2 i, Fv i⟫ ≤ CF * Real.sqrt (2 * pairEnergy G N y) := by
  rcases Nat.eq_zero_or_pos N with rfl | hNpos
  · simp only [CharP.cast_eq_zero, inv_zero, zero_mul]
    positivity
  have hN : (0 : ℝ) < N := by exact_mod_cast hNpos
  set S := ∑ i, ‖y.2 i‖ with hS
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have h1 : ∑ i, ⟪y.2 i, Fv i⟫ ≤ CF * S := by
    rw [hS, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => (real_inner_le_norm _ _).trans ?_
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right (hF i) (norm_nonneg _)
  have h2 : S ^ 2 ≤ N * ∑ i, ‖y.2 i‖ ^ 2 := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : Fin N => (1 : ℝ))
      (fun i => ‖y.2 i‖)
    simpa [hS] using h
  have hkin : (N : ℝ)⁻¹ * ∑ i, ‖y.2 i‖ ^ 2 ≤ 2 * pairEnergy G N y := by
    have hp := pairPot_nonneg hG0 hy
    unfold pairEnergy
    rw [← Finset.sum_div]
    have : (N : ℝ)⁻¹ * ((∑ i, ‖y.2 i‖ ^ 2) / 2) * 2 = (N : ℝ)⁻¹ * ∑ i, ‖y.2 i‖ ^ 2 := by ring
    linarith
  have h3 : (N : ℝ)⁻¹ * S ≤ Real.sqrt (2 * pairEnergy G N y) := by
    refine Real.le_sqrt_of_sq_le ?_
    have : ((N : ℝ)⁻¹ * S) ^ 2 ≤ (N : ℝ)⁻¹ * ∑ i, ‖y.2 i‖ ^ 2 := by
      rw [mul_pow]
      calc ((N : ℝ)⁻¹) ^ 2 * S ^ 2 ≤ ((N : ℝ)⁻¹) ^ 2 * (N * ∑ i, ‖y.2 i‖ ^ 2) :=
            mul_le_mul_of_nonneg_left h2 (by positivity)
        _ = (N : ℝ)⁻¹ * ∑ i, ‖y.2 i‖ ^ 2 := by field_simp
    linarith
  calc (N : ℝ)⁻¹ * ∑ i, ⟪y.2 i, Fv i⟫ ≤ (N : ℝ)⁻¹ * (CF * S) :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = CF * ((N : ℝ)⁻¹ * S) := by ring
    _ ≤ CF * Real.sqrt (2 * pairEnergy G N y) := mul_le_mul_of_nonneg_left h3 hCF

/-- **Drift bound for `Φ = exp(λ √(1+H))`** along the force drift with additive noise:
`DΦ[b] + ½ ∑ₖ D²Φ[σₖ,σₖ] ≤ (λ (3ν/2 + C_F) + λ² ν/(2N)) Φ` (the source's drift bound `C_T` and
quadratic-variation rate `ν/N` for `Y = √(1+H)`, the corresponding source passage). -/
theorem expDrift_le (hG : IsPairPotential G KG) (hG0 : ∀ x : Space, x ≠ 0 → 0 ≤ G x)
    (hN : N ≠ 0) {ν : ℝ} (hν : 0 ≤ ν) {lam : ℝ} (hlam : 0 ≤ lam) {CF : ℝ} (hCF : 0 ≤ CF)
    (F : ℝ → PS N → Cfg N) (s : ℝ) {y : PS N} (hy : y ∈ noColl N)
    (hF : ∀ i, ‖F s y i‖ ≤ CF) :
    fderiv ℝ (expSqrt lam ∘ pairEnergy G N) y (forceDrift KG N F s y) +
      (1 / 2 : ℝ) * ∑ k, fderiv ℝ (fderiv ℝ (expSqrt lam ∘ pairEnergy G N)) y
        (noiseVec N ν k) (noiseVec N ν k) ≤
      (lam * (3 * ν / 2 + CF) + lam ^ 2 * ν / (2 * N)) * expSqrt lam (pairEnergy G N y) := by
  set H := pairEnergy G N y with hHdef
  have hH0 : 0 ≤ H := pairEnergy_nonneg hG0 hy
  have hH1 : -1 < H := by linarith
  have hgC : ContDiffAt ℝ 2 (pairEnergy G N) y := contDiffAt_pairEnergy hG hy
  have hφC := contDiffAt_expSqrt lam hH1
  rw [fderiv_comp_real_apply (hgC.differentiableAt two_ne_zero)
    (hφC.differentiableAt two_ne_zero)]
  simp only [fderiv_fderiv_comp_real_apply hgC hφC]
  rw [deriv_expSqrt lam hH1]
  have hgen := generator_pairEnergy hG hN hν F s hy
  have hQ := qv_le hG hG0 hN hν hy
  set Q := ∑ k, (fderiv ℝ (pairEnergy G N) y (noiseVec N ν k)) ^ 2 with hQdef
  have hQ0 : 0 ≤ Q := Finset.sum_nonneg fun _ _ => sq_nonneg _
  set D2 := ∑ k, fderiv ℝ (fderiv ℝ (pairEnergy G N)) y (noiseVec N ν k) (noiseVec N ν k)
  set a := expSqrtD lam H with ha
  set c := deriv (deriv (expSqrt lam)) H with hc
  have e : a * fderiv ℝ (pairEnergy G N) y (forceDrift KG N F s y) +
      (1 / 2 : ℝ) * ∑ k, (c * (fderiv ℝ (pairEnergy G N) y (noiseVec N ν k)) ^ 2 +
        a * fderiv ℝ (fderiv ℝ (pairEnergy G N)) y (noiseVec N ν k) (noiseVec N ν k)) =
      a * (fderiv ℝ (pairEnergy G N) y (forceDrift KG N F s y) + (1 / 2 : ℝ) * D2) +
        (1 / 2 : ℝ) * c * Q := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    ring
  rw [e, hgen]
  set φ := expSqrt lam H with hφ
  have hφ0 : 0 < φ := Real.exp_pos _
  set sq := Real.sqrt (1 + H) with hsq
  have hsq1 : 1 ≤ sq := by
    rw [hsq, Real.le_sqrt (by norm_num) (by linarith)]; linarith
  have h2H : Real.sqrt (2 * H) ≤ 2 * sq := by
    rw [Real.sqrt_le_iff]
    refine ⟨by positivity, ?_⟩
    rw [mul_pow, hsq, Real.sq_sqrt (by linarith)]
    linarith
  have hcs := inner_sum_le_sqrt hG0 hy hCF hF
  rw [← hHdef] at hcs
  -- first term
  have hb1 : a * (3 * ν + (N : ℝ)⁻¹ * ∑ i, ⟪y.2 i, F s y i⟫) ≤ φ * (lam * (3 * ν / 2 + CF)) := by
    have ha0 : 0 ≤ a := by rw [ha]; unfold expSqrtD; positivity
    have h1 : a * (3 * ν + (N : ℝ)⁻¹ * ∑ i, ⟪y.2 i, F s y i⟫) ≤
        a * (3 * ν + CF * Real.sqrt (2 * H)) := mul_le_mul_of_nonneg_left (by linarith) ha0
    have hq : lam / (2 * sq) * (3 * ν + CF * Real.sqrt (2 * H)) ≤ lam * (3 * ν / 2 + CF) := by
      rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      have k1 : 3 * ν ≤ 3 * ν * sq := by nlinarith
      have k2 : CF * Real.sqrt (2 * H) ≤ CF * (2 * sq) := mul_le_mul_of_nonneg_left h2H hCF
      have k3 : lam * (3 * ν + CF * Real.sqrt (2 * H)) ≤ lam * (3 * ν * sq + CF * (2 * sq)) :=
        mul_le_mul_of_nonneg_left (by linarith) hlam
      linarith
    calc a * (3 * ν + (N : ℝ)⁻¹ * ∑ i, ⟪y.2 i, F s y i⟫)
        ≤ a * (3 * ν + CF * Real.sqrt (2 * H)) := h1
      _ = φ * (lam / (2 * sq) * (3 * ν + CF * Real.sqrt (2 * H))) := by
          rw [ha, hφ, hsq]; unfold expSqrtD; ring
      _ ≤ φ * (lam * (3 * ν / 2 + CF)) := mul_le_mul_of_nonneg_left hq hφ0.le
  -- second term
  have hb2 : (1 / 2 : ℝ) * c * Q ≤ φ * (lam ^ 2 * ν / (2 * N)) := by
    have hcle := deriv_deriv_expSqrt_le hlam hH1
    rw [← hc, ← hφ] at hcle
    have hNpos : (0 : ℝ) < N := Nat.cast_pos.2 (Nat.pos_of_ne_zero hN)
    have hB0 : 0 ≤ φ * (lam ^ 2 / (4 * (1 + H))) := by positivity
    calc (1 / 2 : ℝ) * c * Q ≤ (1 / 2 : ℝ) * (φ * (lam ^ 2 / (4 * (1 + H)))) * Q := by
          have := mul_le_mul_of_nonneg_right hcle hQ0
          linarith
      _ ≤ (1 / 2 : ℝ) * (φ * (lam ^ 2 / (4 * (1 + H)))) * (4 * ν * H / N) :=
          mul_le_mul_of_nonneg_left hQ (by positivity)
      _ = φ * (lam ^ 2 * ν / (2 * N)) * (H / (1 + H)) := by field_simp
      _ ≤ φ * (lam ^ 2 * ν / (2 * N)) * 1 := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          rw [div_le_one (by linarith)]; linarith
      _ = φ * (lam ^ 2 * ν / (2 * N)) := mul_one _
  have : (lam * (3 * ν / 2 + CF) + lam ^ 2 * ν / (2 * N)) * φ =
      φ * (lam * (3 * ν / 2 + CF)) + φ * (lam ^ 2 * ν / (2 * N)) := by ring
  rw [this]
  linarith

theorem contDiffOn_expSqrt_pairEnergy (hG : IsPairPotential G KG)
    (hG0 : ∀ x : Space, x ≠ 0 → 0 ≤ G x) (lam : ℝ) :
    ContDiffOn ℝ 2 (expSqrt lam ∘ pairEnergy G N) (noColl N) := fun y hy =>
  ((contDiffAt_expSqrt lam (by linarith [pairEnergy_nonneg hG0 hy])).comp y
    (contDiffAt_pairEnergy hG hy)).contDiffWithinAt


/-! ### Exponential tail by optional stopping -/

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {ℱ : Filtration ℝ mΩ} {W : ℝ≥0 → Ω → Fin N × Fin 3 → ℝ}

/-- **Exponential-supermartingale tail bound, fixed initial position cut** (the corresponding source passage).
For the force drift with `|Fᵢ| ≤ C_F` on `[0,T]` and `C_Y ≥ 3ν/2 + C_F`,
`e^{-α t} exp(λ √(1 + H))`, `α = λ C_Y + λ² ν/(2N)`, is a supermartingale up to the exit from the
energy sublevel `{H < M}`; optional stopping gives
`P(H(0) ≤ M₀, |X(0)| ≤ R₀, τ ≤ T or sup_{t ≤ T, t < τ} H(Y_t) ≥ M)
  ≤ exp(λ √(1+M₀) + α T - λ √(1+M))`. -/
theorem measure_tail_core (hW : HRS.IsBrownianFiltration P ℱ W) (hN : N ≠ 0)
    {ν : ℝ} (hν : 0 ≤ ν) (hG : IsPairPotential G KG) (hGm : Measurable G)
    (hG0 : ∀ x : Space, x ≠ 0 → 0 ≤ G x) (hGinf : Tendsto G (𝓝[≠] 0) atTop)
    {F : ℝ → PS N → Cfg N} (hbL : HRS.IsLocLipschitzDrift (noColl N) (forceDrift KG N F))
    {T CF CY : ℝ} (hT : 0 < T) (hCF : 0 ≤ CF) (hCY : 3 * ν / 2 + CF ≤ CY)
    (hFb : ∀ s ∈ Icc 0 T, ∀ y i, ‖F s y i‖ ≤ CF)
    {Y₀ : Ω → PS N} (hY₀ : ∀ t : ℝ, Measurable[ℱ t] Y₀) (hY₀U : ∀ ω, Y₀ ω ∈ noColl N)
    {τ : Ω → WithTop ℝ} {Y : ℝ → Ω → PS N}
    (hsol : HRS.IsAdditiveSDESolution P ℱ W (forceDrift KG N F) (noiseVec N ν) Y₀ τ Y)
    (hYU : ∀ᵐ ω ∂P, ∀ t : ℝ, 0 ≤ t → (t : WithTop ℝ) < τ ω → Y t ω ∈ noColl N)
    (hmax : ∀ (τ' : Ω → WithTop ℝ) (Y' : ℝ → Ω → PS N),
      HRS.IsAdditiveSDESolution P ℱ W (forceDrift KG N F) (noiseVec N ν) Y₀ τ' Y' →
      (∀ᵐ ω ∂P, ∀ t : ℝ, 0 ≤ t → (t : WithTop ℝ) < τ' ω → Y' t ω ∈ noColl N) →
      ∀ᵐ ω ∂P, τ' ω ≤ τ ω)
    {M₀ R₀ M lam : ℝ} (hM₀ : 0 ≤ M₀) (hM : M₀ < M) (hlam : 0 ≤ lam) :
    P ({ω | pairEnergy G N (Y₀ ω) ≤ M₀ ∧ ‖(Y₀ ω).1‖ ≤ R₀} ∩
      {ω | τ ω ≤ (T : WithTop ℝ) ∨
        ∃ t ∈ Icc 0 T, (t : WithTop ℝ) < τ ω ∧ M ≤ pairEnergy G N (Y t ω)}) ≤
      ENNReal.ofReal (Real.exp (lam * Real.sqrt (1 + M₀) +
        (lam * CY + lam ^ 2 * ν / (2 * N)) * T - lam * Real.sqrt (1 + M))) := by
  classical
  have hT0 : 0 ≤ T := hT.le
  have hMpos : 0 < M := lt_of_le_of_lt hM₀ hM
  set V := Real.sqrt (2 * N * M) with hV
  have hV0 : 0 ≤ V := Real.sqrt_nonneg _
  set D := 3 * ν + CF * V with hD
  have hD0 : 0 ≤ D := by positivity
  obtain ⟨δ, hδ, hδG⟩ := exists_sep_of_tendsto hGinf ((N : ℝ) ^ 2 * M)
  set R : ℝ := R₀ + T * V + 1 with hR
  set O := energySublevelO G N M R with hO
  set K := energySublevelK G N M R δ with hKdef
  have hK : IsCompact K := isCompact_energySublevelK hG hδ
  have hKU : K ⊆ noColl N := energySublevelK_subset_noColl hδ
  have hOK : O ⊆ K := energySublevelO_subset_K hG0 hδG
  have hOo : IsOpen O := isOpen_energySublevelO hG M R
  obtain ⟨b', hb', hb'eq⟩ := HRS.exists_trunc_drift (noColl N) (isOpen_noColl N) _ hbL hK hKU
  set Z : ℝ → Ω → PS N := fun t ω => HRS.picardLim b' (noiseVec N ν) (fun s => W s ω) (Y₀ ω) t
    with hZdef
  have hZm : ∀ t, Measurable[ℱ t] (Z t) := fun t =>
    HRS.measurable_picardLim hW b' hb' (noiseVec N ν) hY₀ t
  have hZc : ∀ ω, Continuous fun t => Z t ω := fun ω =>
    HRS.continuous_picardLim b' hb' (noiseVec N ν) (hW.cont ω) (Y₀ ω)
  have hZsol : ∀ ω, HRS.IsPathSolution b' (noiseVec N ν) (fun s => W s ω) (Y₀ ω) ⊤
      (fun t => Z t ω) :=
    fun ω => HRS.isPathSolution_picardLim b' hb' (noiseVec N ν) (hW.cont ω) (hW.zero ω) (Y₀ ω)
  have hZ0 : ∀ ω, Z 0 ω = Y₀ ω := fun ω => (hZsol ω).1
  set ρ : Ω → WithTop ℝ := HRS.exitTime Z O 0 with hρdef
  have hρ : IsStoppingTime ℱ ρ := HRS.isStoppingTime_exitTime ℱ Z hZm hZc hOo 0
  have hρ0 : ∀ ω, (0 : WithTop ℝ) ≤ ρ ω := fun ω => le_hittingAfter (u := Z) (s := Oᶜ) (n := 0) ω
  have hF1 : ∀ ω (t : ℝ), 0 ≤ t → (t : WithTop ℝ) < ρ ω → Z t ω ∈ O :=
    fun ω t ht htρ => HRS.mem_of_lt_exitTime Z O 0 ω t ht htρ
  have hF2 : ∀ ω, Y₀ ω ∈ O → ∀ t : ℝ, 0 ≤ t → (t : WithTop ℝ) ≤ ρ ω → Z t ω ∈ K := by
    intro ω h0 t ht htρ
    rcases lt_or_eq_of_le htρ with hlt | heq
    · exact hOK (hF1 ω t ht hlt)
    · rcases eq_or_lt_of_le ht with h0t | h0t
      · subst h0t; rw [hZ0]; exact hOK h0
      · have hev : ∀ᶠ s in 𝓝[<] t, Z s ω ∈ K := by
          filter_upwards [Ioo_mem_nhdsLT h0t] with s hs
          exact hOK (hF1 ω s hs.1.le (lt_of_lt_of_le (WithTop.coe_lt_coe.2 hs.2) htρ))
        exact hK.isClosed.mem_of_tendsto
          ((hZc ω).continuousAt.tendsto.mono_left nhdsWithin_le_nhds) hev
  -- position bound
  have hF3 : ∀ ω, ‖(Y₀ ω).1‖ ≤ R₀ → Y₀ ω ∈ O → ∀ t : ℝ, 0 ≤ t → t ≤ T →
      (t : WithTop ℝ) ≤ ρ ω → ‖(Z t ω).1‖ < R := by
    intro ω hx h0 t ht htT htρ
    obtain ⟨_, hint, heq⟩ := (hZsol ω).2 t ht (WithTop.coe_lt_top _)
    have hfst : (Z t ω).1 = (Y₀ ω).1 + ∫ s in Icc 0 t, (b' s (Z s ω)).1 := by
      have := congrArg Prod.fst heq
      simp only [Prod.fst_add, integral_noise_fst, add_zero] at this
      rw [fst_integral hint] at this
      exact this
    have hbound : ∀ s ∈ Icc 0 t, ‖(b' s (Z s ω)).1‖ ≤ V := by
      intro s hs
      have hsK : Z s ω ∈ K := hF2 ω h0 s hs.1 (le_trans (WithTop.coe_le_coe.2 hs.2) htρ)
      rw [hb'eq s hs.1 _ hsK]
      exact hsK.2.1
    have hI : ‖∫ s in Icc 0 t, (b' s (Z s ω)).1‖ ≤ V * t := by
      have := norm_setIntegral_le_of_norm_le_const (μ := volume) (s := Icc 0 t)
        (by simp) hbound
      simpa [Real.volume_real_Icc_of_le ht] using this
    rw [hfst]
    calc ‖(Y₀ ω).1 + ∫ s in Icc 0 t, (b' s (Z s ω)).1‖ ≤ R₀ + V * t :=
          (norm_add_le _ _).trans (add_le_add hx hI)
      _ ≤ R₀ + T * V := by nlinarith
      _ < R := by linarith
  -- at a finite exit time before `T` the energy has reached `M`
  have hF4 : ∀ ω, ‖(Y₀ ω).1‖ ≤ R₀ → Y₀ ω ∈ O → ∀ c : ℝ, ρ ω = c → c ≤ T →
      M ≤ pairEnergy G N (Z c ω) := by
    intro ω hx h0 c hc hcT
    have hc0 : 0 ≤ c := by
      have := hρ0 ω; rw [hc] at this; exact_mod_cast this
    have hnot : Z c ω ∉ O := HRS.notMem_of_exitTime_eq Z O hOo 0 ω (hZc ω) c hc
    have hKc : Z c ω ∈ K := hF2 ω h0 c hc0 hc.ge
    have hpos := hF3 ω hx h0 c hc0 hcT hc.ge
    by_contra hlt
    exact hnot ⟨hKU hKc, not_le.1 hlt, hpos⟩
  -- maximality: `ρ ≤ τ` a.s.
  have hsolρ : HRS.IsAdditiveSDESolution P ℱ W (forceDrift KG N F) (noiseVec N ν) Y₀ ρ Z := by
    refine ⟨hZm, hZ0, fun ω t _ _ => (hZc ω).continuousOn,
      Eventually.of_forall fun ω t ht htρ => ?_⟩
    obtain ⟨_, hint, heq⟩ := (hZsol ω).2 t ht (WithTop.coe_lt_top _)
    have hEq : EqOn (fun s => b' s (Z s ω)) (fun s => forceDrift KG N F s (Z s ω)) (Icc 0 t) := by
      intro s hs
      exact hb'eq s hs.1 _ (hOK (hF1 ω s hs.1 (lt_of_le_of_lt (WithTop.coe_le_coe.2 hs.2) htρ)))
    refine ⟨hint.congr_fun hEq measurableSet_Icc, ?_⟩
    rw [← setIntegral_congr_fun measurableSet_Icc hEq]
    simpa [HRS.ofNNRealTime] using heq
  have hρτ : ∀ᵐ ω ∂P, ρ ω ≤ τ ω :=
    hmax ρ Z hsolρ (Eventually.of_forall fun ω t ht htρ => hKU (hOK (hF1 ω t ht htρ)))
  -- the truncated global solution as an Itô process
  set bproc : ℝ → Ω → PS N := fun s ω => b' (max s 0) (Z s ω) with hbprocdef
  have hbm : ∀ t, Measurable[ℱ t] (bproc t) := fun t =>
    (hb'.continuous_slice t).measurable.comp (hZm t)
  have hbc : ∀ ω, Continuous fun s => bproc s ω := fun ω =>
    HRS.continuous_bpos_comp b' hb' (hZc ω)
  have hbprog : IsProgressive ℱ bproc :=
    (StronglyAdapted.isStronglyProgressive_of_continuous
      (fun t => (hbm t).stronglyMeasurable) hbc).isProgressive
  have hb : HRS.IsProgressiveLocL1 P ℱ bproc :=
    ⟨hbprog, fun _ => Eventually.of_forall fun ω => (hbc ω).integrableOn_Icc⟩
  have hΦ : HRS.IsProgressiveLocL2E P ℱ (fun (_ : ℝ) (_ : Ω) => noiseVec N ν) := by
    refine ⟨isProgressive_const ℱ _, fun _ => ae_of_all _ fun ω => ?_⟩
    rw [lintegral_const]
    exact ENNReal.mul_lt_top (by simp) (by simp)
  set X := HRS.itoProcess P ℱ W Y₀ bproc (fun _ _ => noiseVec N ν) with hXdef
  have hXZ : ∀ᵐ ω ∂P, ∀ t : ℝ, 0 ≤ t → X t ω = Z t ω := by
    filter_upwards [HRS.localItoIntegralE_const hW (noiseVec N ν)] with ω hω t ht
    obtain ⟨_, _, heq⟩ := (hZsol ω).2 t ht (WithTop.coe_lt_top _)
    simp only [hXdef, HRS.itoProcess, hω t]
    rw [show Z t ω = (fun t => Z t ω) t from rfl, heq]
    congr 2
    · refine setIntegral_congr_fun measurableSet_Icc fun s hs => ?_
      simp only [hbprocdef, max_eq_left hs.1]
  -- the initial event and the stopping time `ρA`
  set A : Set Ω := {ω | pairEnergy G N (Y₀ ω) ≤ M₀ ∧ ‖(Y₀ ω).1‖ ≤ R₀} with hAdef
  have hAm : ∀ t, MeasurableSet[ℱ t] A := fun t =>
    (measurableSet_le ((measurable_pairEnergy hGm N).comp (hY₀ t)) measurable_const).inter
      (measurableSet_le ((measurable_fst.norm).comp (hY₀ t)) measurable_const)
  have hAO : ∀ ω ∈ A, Y₀ ω ∈ O := by
    intro ω hω
    refine ⟨hY₀U ω, lt_of_le_of_lt hω.1 hM, ?_⟩
    have := mul_nonneg hT0 hV0
    linarith [hω.2]
  set ρA : Ω → WithTop ℝ := fun ω => if ω ∈ Aᶜ then (((-1 : ℝ)) : WithTop ℝ) else ρ ω
    with hρAdef
  have hρA : IsStoppingTime ℱ ρA := by
    convert HRS.isStoppingTime_modify hρ (fun t => (hAm t).compl) (-1)
  have hρA_in : ∀ ω ∈ A, ρA ω = ρ ω := fun ω hω => by simp [hρAdef, hω]
  have hρA_out : ∀ ω ∉ A, ρA ω = ((-1 : ℝ) : WithTop ℝ) := fun ω hω => by simp [hρAdef, hω]
  have hXK : ∀ᵐ ω ∂P, ∀ t ∈ Icc 0 T, (t : WithTop ℝ) ≤ ρA ω → X t ω ∈ K := by
    filter_upwards [hXZ] with ω hω t ht hle
    rw [hω t ht.1]
    by_cases hA : ω ∈ A
    · rw [hρA_in ω hA] at hle
      exact hF2 ω (hAO ω hA) t ht.1 hle
    · rw [hρA_out ω hA] at hle
      have := WithTop.coe_le_coe.1 hle
      linarith [ht.1]
  have hbX : ∀ᵐ ω ∂P, ∀ t ∈ Icc 0 T, (t : WithTop ℝ) ≤ ρA ω →
      bproc t ω = forceDrift KG N F t (X t ω) := by
    filter_upwards [hXZ, hXK] with ω hω hk t ht hle
    have hZK : Z t ω ∈ K := by rw [← hω t ht.1]; exact hk t ht hle
    rw [hω t ht.1]
    simp only [hbprocdef, max_eq_left ht.1]
    exact hb'eq t ht.1 _ hZK
  -- the exponential supermartingale `f(t, y) = e^{-α t} exp(λ √(1 + H(y)))`
  set α : ℝ := lam * CY + lam ^ 2 * ν / (2 * N) with hαdef
  have hCY0 : 0 ≤ CY := by linarith
  have hα0 : 0 ≤ α := add_nonneg (mul_nonneg hlam hCY0) (by positivity)
  set Fx : PS N → ℝ := expSqrt lam ∘ pairEnergy G N with hFxdef
  set f : ℝ → PS N → ℝ := fun t y => Real.exp (-α * t) * Fx y with hfdef
  have hf : HRS.IsC12On T (noColl N) f :=
    isC12On_expMul hT (isOpen_noColl N) (contDiffOn_expSqrt_pairEnergy hG hG0 lam) α
  have hito := HRS.ito_formula_localized hW hT0 (noColl N) (isOpen_noColl N) K hK hKU f hf Y₀ hY₀
    bproc hb (fun _ _ => noiseVec N ν) hΦ ρA hρA hXK
  dsimp only at hito
  -- the Itô drift is nonpositive before the exit
  have hdrift : ∀ ω, (∀ t : ℝ, 0 ≤ t → X t ω = Z t ω) → ω ∈ A → ∀ t : ℝ, 0 ≤ t → t ≤ T →
      (t : WithTop ℝ) ≤ ρ ω → ∀ s ∈ Icc 0 t,
      HRS.itoDrift T f X bproc (fun _ _ => noiseVec N ν) s ω ≤ 0 := by
    intro ω hω hA t ht htT htρ s hs
    have hsT : s ∈ Icc 0 T := ⟨hs.1, hs.2.trans htT⟩
    have hsK : Z s ω ∈ K := hF2 ω (hAO ω hA) s hs.1 (le_trans (WithTop.coe_le_coe.2 hs.2) htρ)
    have hsU := hKU hsK
    have hb's : bproc s ω = forceDrift KG N F s (Z s ω) := by
      simp only [hbprocdef, max_eq_left hs.1]; exact hb'eq s hs.1 _ hsK
    have he : Real.exp (-α * s) ≠ 0 := (Real.exp_pos _).ne'
    have hd := expDrift_le (KG := KG) hG hG0 hN hν hlam hCF F s hsU (fun i => hFb s hsT _ i)
    simp only [HRS.itoDrift, hω s hs.1, hb's, hfdef, derivWithin_expMul hT Fx α _ hsT,
      fderiv_fderiv_expMul _ he]
    simp only [fderiv_expMul _ he, Pi.smul_apply, smul_apply, smul_eq_mul]
    rw [← Finset.mul_sum]
    have hFx0 : 0 ≤ Fx (Z s ω) := (Real.exp_pos _).le
    have hcmp : (lam * (3 * ν / 2 + CF) + lam ^ 2 * ν / (2 * N)) * Fx (Z s ω) ≤ α * Fx (Z s ω) :=
      mul_le_mul_of_nonneg_right (by rw [hαdef]; nlinarith) hFx0
    have hd' : fderiv ℝ Fx (Z s ω) (forceDrift KG N F s (Z s ω)) +
        (1 / 2 : ℝ) * ∑ k, fderiv ℝ (fderiv ℝ Fx) (Z s ω) (noiseVec N ν k) (noiseVec N ν k) ≤
        α * Fx (Z s ω) := hd.trans hcmp
    have hep := Real.exp_pos (-α * s)
    have : -α * Real.exp (-α * s) * Fx (Z s ω) +
        Real.exp (-α * s) * fderiv ℝ Fx (Z s ω) (forceDrift KG N F s (Z s ω)) +
        (1 / 2 : ℝ) * (Real.exp (-α * s) *
          ∑ k, fderiv ℝ (fderiv ℝ Fx) (Z s ω) (noiseVec N ν k) (noiseVec N ν k)) =
        Real.exp (-α * s) * (fderiv ℝ Fx (Z s ω) (forceDrift KG N F s (Z s ω)) +
          (1 / 2 : ℝ) * ∑ k, fderiv ℝ (fderiv ℝ Fx) (Z s ω) (noiseVec N ν k) (noiseVec N ν k) -
          α * Fx (Z s ω)) := by ring
    rw [this]
    exact mul_nonpos_of_nonneg_of_nonpos hep.le (by linarith)
  set Ψ := HRS.itoIntegrand T K f X (fun _ _ => noiseVec N ν) with hΨdef
  set Mart := HRS.localItoIntegral P ℱ W (HRS.stopIntegrand Ψ ρA) with hMartdef
  have hI : ∀ᵐ ω ∂P, ω ∈ A → ∀ t : ℝ, 0 ≤ t → t ≤ T → (t : WithTop ℝ) ≤ ρ ω →
      f t (Z t ω) ≤ f 0 (Y₀ ω) + Mart t ω := by
    filter_upwards [hito, hXZ] with ω h1 h2 hA t ht htT htρ
    obtain ⟨_, he⟩ := h1 t ⟨ht, htT⟩ (by rw [hρA_in ω hA]; exact htρ)
    rw [← hXdef, h2 t ht] at he
    rw [he]
    have hneg : ∫ s in Icc 0 t, HRS.itoDrift T f X bproc (fun _ _ => noiseVec N ν) s ω ≤ 0 :=
      setIntegral_nonpos measurableSet_Icc (hdrift ω h2 hA t ht htT htρ)
    linarith
  have hf0 : ∀ y, 0 < f 0 y ∧ ∀ t, 0 < f t y := fun y =>
    ⟨mul_pos (Real.exp_pos _) (Real.exp_pos _), fun t => mul_pos (Real.exp_pos _) (Real.exp_pos _)⟩
  set E₀ : ℝ := Real.exp (lam * Real.sqrt (1 + M₀)) with hE₀
  have hE₀pos : 0 < E₀ := Real.exp_pos _
  have hfA : ∀ ω ∈ A, f 0 (Y₀ ω) ≤ E₀ := by
    intro ω hA
    simp only [hfdef, mul_zero, Real.exp_zero, one_mul, hFxdef, Function.comp_apply, expSqrt, hE₀]
    exact Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left
      (Real.sqrt_le_sqrt (by linarith [hA.1])) hlam)
  set L : ℝ := Real.exp (lam * Real.sqrt (1 + M) - α * T) with hLdef
  have hLpos : 0 < L := Real.exp_pos _
  have hfB : ∀ ω (c : ℝ), c ≤ T → M ≤ pairEnergy G N (Z c ω) → L ≤ f c (Z c ω) := by
    intro ω c hcT hMc
    simp only [hfdef, hFxdef, Function.comp_apply, expSqrt, hLdef, ← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    have h1 : lam * Real.sqrt (1 + M) ≤ lam * Real.sqrt (1 + pairEnergy G N (Z c ω)) :=
      mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by linarith)) hlam
    have h2 : -α * T ≤ -α * c := by nlinarith
    linarith
  -- the stopped martingale term
  have hXprog : IsProgressive ℱ X := HRS.isProgressive_itoProcess Y₀ hY₀ bproc hbprog _
  have hXc : ∀ᵐ ω ∂P, Continuous fun t => X t ω := HRS.continuous_itoProcess Y₀ bproc hb _
  have hΨloc : HRS.IsProgressiveLocL2 P ℱ Ψ :=
    HRS.isProgressiveLocL2_itoIntegrand K hK.isClosed (noColl N) hKU _ hf X hXprog hXc _ hΦ
  have hS := HRS.localItoIntegral_stopIntegrand hW hΨloc hρA
  have hψ : HRS.IsProgressiveL2 P ℱ
      (HRS.stopIntegrand (fun s ω k => ‖(fun (_ : ℝ) (_ : Ω) => noiseVec N ν) s ω k‖) ρA) :=
    (HRS.IsProgressiveL2.const P ℱ (fun k => ‖noiseVec N ν k‖)).stopIntegrand hρA
  have hL2 : HRS.IsProgressiveL2 P ℱ (HRS.stopIntegrand Ψ ρA) :=
    HRS.isProgressiveL2_stop_itoIntegrand hf hK hKU hXprog hΦ.prog hρA hψ
  have hLeq := HRS.localItoIntegral_eq_itoIntegral hW hL2
  have hMint : Integrable (HRS.itoIntegral P ℱ W (HRS.stopIntegrand Ψ ρA) T) P :=
    (HRS.memLp_two_itoIntegral hW hL2 T).integrable one_le_two
  have hMmean : ∫ ω, HRS.itoIntegral P ℱ W (HRS.stopIntegrand Ψ ρA) T ω ∂P = 0 :=
    HRS.integral_itoIntegral hW hL2 T
  -- pointwise inequality `L 1_{A ∩ {ρ ≤ T}} ≤ E₀ + M_T`
  set B : Set Ω := A ∩ {ω | ρ ω ≤ (T : WithTop ℝ)} with hBdef
  have hBm : MeasurableSet B := (ℱ.le 0 _ (hAm 0)).inter (ℱ.le T _ (hρ T))
  have hPI : ∀ᵐ ω ∂P, B.indicator (fun _ => L) ω ≤
      E₀ + HRS.itoIntegral P ℱ W (HRS.stopIntegrand Ψ ρA) T ω := by
    filter_upwards [hI, hS, hLeq] with ω h1 h2 h3
    rw [← h3 T]
    by_cases hA : ω ∈ A
    · have hρAω := hρA_in ω hA
      have hE := hfA ω hA
      by_cases hρT : ρ ω ≤ (T : WithTop ℝ)
      · obtain ⟨c, hc⟩ : ∃ c : ℝ, ρ ω = c :=
          ⟨(ρ ω).untop (ne_top_of_le_ne_top WithTop.coe_ne_top hρT), by simp⟩
        have hcT : c ≤ T := by rw [hc] at hρT; exact_mod_cast hρT
        have hc0' : 0 ≤ c := by have := hρ0 ω; rw [hc] at this; exact_mod_cast this
        have hB : ω ∈ B := ⟨hA, hρT⟩
        rw [Set.indicator_of_mem hB]
        have e1 := h1 hA c hc0' hcT hc.ge
        have e2 : Mart c ω = Mart T ω := by
          simp only [hMartdef]
          rw [h2 c, h2 T, HRS.stoppedProcess_apply_coe (hρAω.trans hc),
            HRS.stoppedProcess_apply_coe (hρAω.trans hc), min_self, min_eq_right hcT]
        have hLc := hfB ω c hcT (hF4 ω hA.2 (hAO ω hA) c hc hcT)
        linarith
      · have hB : ω ∉ B := fun h => hρT h.2
        rw [Set.indicator_of_notMem hB]
        have e1 := h1 hA T hT0 le_rfl (le_of_lt (not_le.1 hρT))
        have := (hf0 (Z T ω)).2 T
        linarith
    · have hB : ω ∉ B := fun h => hA h.1
      rw [Set.indicator_of_notMem hB, h2 T, HRS.stoppedProcess_apply_coe (hρA_out ω hA),
        HRS.localItoIntegral_of_nonpos P ℱ W _ (by simp)]
      linarith
  have hint2 : Integrable (fun ω => E₀ +
      HRS.itoIntegral P ℱ W (HRS.stopIntegrand Ψ ρA) T ω) P := (integrable_const _).add hMint
  have hineq := integral_mono_ae (f := B.indicator (fun _ => L))
    ((integrable_const L).indicator hBm) hint2 hPI
  rw [integral_indicator_const _ hBm, integral_add (integrable_const _) hMint, hMmean,
    integral_const] at hineq
  simp only [probReal_univ, smul_eq_mul, one_mul, add_zero] at hineq
  have hBle : P.real B ≤ Real.exp (lam * Real.sqrt (1 + M₀) + α * T - lam * Real.sqrt (1 + M)) := by
    have e : Real.exp (lam * Real.sqrt (1 + M₀) + α * T - lam * Real.sqrt (1 + M)) = E₀ / L := by
      rw [hE₀, hLdef, ← Real.exp_sub]; ring_nf
    rw [e, le_div_iff₀ hLpos]
    linarith
  -- the target event is contained in `B` up to a null set
  have hUq := HRS.sde_pathwise_unique hW (noColl N) (isOpen_noColl N) _ hbL _ Y₀ hsolρ hsol
    (Eventually.of_forall fun ω t ht htρ => hKU (hOK (hF1 ω t ht htρ))) hYU
  calc P ({ω | pairEnergy G N (Y₀ ω) ≤ M₀ ∧ ‖(Y₀ ω).1‖ ≤ R₀} ∩
      {ω | τ ω ≤ (T : WithTop ℝ) ∨
        ∃ t ∈ Icc 0 T, (t : WithTop ℝ) < τ ω ∧ M ≤ pairEnergy G N (Y t ω)})
      ≤ P B := by
        refine measure_mono_ae ?_
        filter_upwards [hρτ, hUq] with ω h1 h2 hmem
        refine ⟨hmem.1, ?_⟩
        by_contra hρT
        have hTρ : (T : WithTop ℝ) < ρ ω := not_le.1 hρT
        rcases hmem.2 with hτT | ⟨t, ht, htτ, hMt⟩
        · exact hρT (h1.trans hτT)
        · have htρ : (t : WithTop ℝ) < ρ ω := lt_of_le_of_lt (WithTop.coe_le_coe.2 ht.2) hTρ
          have hYZ := h2 t ht.1 (lt_min htρ htτ)
          have hO' := hF1 ω t ht.1 htρ
          rw [← hYZ] at hMt
          exact absurd hO'.2.1 (not_lt.2 hMt)
    _ = ENNReal.ofReal (P.real B) := (ofReal_measureReal (measure_ne_top P B)).symm
    _ ≤ _ := ENNReal.ofReal_le_ofReal hBle


/-- The tail level `(√(1 + M₀) + C_Y T + 1)² - 1`: reaching it from `H(0) ≤ M₀` needs a
martingale excursion of `√(1+H)` of at least one (the corresponding source passage). -/
noncomputable def tailLevel (M₀ CY T : ℝ) : ℝ := (Real.sqrt (1 + M₀) + CY * T + 1) ^ 2 - 1

/-- **Exponential tail of the energy** (the corresponding source passage, general force drift): if `H(0) ≤ M₀` a.s.,
`|Fᵢ| ≤ C_F` on `[0,T]` and `C_Y ≥ 3ν/2 + C_F`, the maximal collision-free solution satisfies
`P(τ ≤ T or sup_{t ≤ T, t < τ} H(Y_t) ≥ tailLevel M₀ C_Y T) ≤ exp(-N/(2νT))`. -/
theorem pairEnergy_tail (hW : HRS.IsBrownianFiltration P ℱ W) (hN : N ≠ 0)
    {ν : ℝ} (hν : 0 < ν) (hG : IsPairPotential G KG) (hGm : Measurable G)
    (hG0 : ∀ x : Space, x ≠ 0 → 0 ≤ G x) (hGinf : Tendsto G (𝓝[≠] 0) atTop)
    {F : ℝ → PS N → Cfg N} (hbL : HRS.IsLocLipschitzDrift (noColl N) (forceDrift KG N F))
    {T CF CY : ℝ} (hT : 0 < T) (hCF : 0 ≤ CF) (hCY : 3 * ν / 2 + CF ≤ CY)
    (hFb : ∀ s ∈ Icc 0 T, ∀ y i, ‖F s y i‖ ≤ CF)
    {Y₀ : Ω → PS N} (hY₀ : ∀ t : ℝ, Measurable[ℱ t] Y₀) (hY₀U : ∀ ω, Y₀ ω ∈ noColl N)
    {τ : Ω → WithTop ℝ} {Y : ℝ → Ω → PS N}
    (hsol : HRS.IsAdditiveSDESolution P ℱ W (forceDrift KG N F) (noiseVec N ν) Y₀ τ Y)
    (hYU : ∀ᵐ ω ∂P, ∀ t : ℝ, 0 ≤ t → (t : WithTop ℝ) < τ ω → Y t ω ∈ noColl N)
    (hmax : ∀ (τ' : Ω → WithTop ℝ) (Y' : ℝ → Ω → PS N),
      HRS.IsAdditiveSDESolution P ℱ W (forceDrift KG N F) (noiseVec N ν) Y₀ τ' Y' →
      (∀ᵐ ω ∂P, ∀ t : ℝ, 0 ≤ t → (t : WithTop ℝ) < τ' ω → Y' t ω ∈ noColl N) →
      ∀ᵐ ω ∂P, τ' ω ≤ τ ω)
    {M₀ : ℝ} (hM₀ : 0 ≤ M₀) (hH₀ : ∀ᵐ ω ∂P, pairEnergy G N (Y₀ ω) ≤ M₀) :
    P {ω | τ ω ≤ (T : WithTop ℝ) ∨
        ∃ t ∈ Icc 0 T, (t : WithTop ℝ) < τ ω ∧ tailLevel M₀ CY T ≤ pairEnergy G N (Y t ω)} ≤
      ENNReal.ofReal (Real.exp (-((N : ℝ) / (2 * ν * T)))) := by
  have hCY0 : 0 ≤ CY := by linarith
  set x := Real.sqrt (1 + M₀) + CY * T + 1 with hx
  have hx0 : 0 ≤ x := by positivity
  have hsqM : Real.sqrt (1 + tailLevel M₀ CY T) = x := by
    rw [tailLevel, ← hx, show 1 + (x ^ 2 - 1) = x ^ 2 by ring, Real.sqrt_sq hx0]
  have hM : M₀ < tailLevel M₀ CY T := by
    have h1 : Real.sqrt (1 + M₀) ^ 2 = 1 + M₀ := Real.sq_sqrt (by linarith)
    have h2 : 0 ≤ Real.sqrt (1 + M₀) := Real.sqrt_nonneg _
    have h3 : Real.sqrt (1 + M₀) + 1 ≤ x := by rw [hx]; nlinarith
    rw [tailLevel, ← hx]
    nlinarith
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.2 (Nat.pos_of_ne_zero hN)
  set lam : ℝ := N / (ν * T) with hlamdef
  have hlam : 0 ≤ lam := by positivity
  set s : ℕ → Set Ω := fun R => {ω | pairEnergy G N (Y₀ ω) ≤ M₀ ∧ ‖(Y₀ ω).1‖ ≤ R} ∩
    {ω | τ ω ≤ (T : WithTop ℝ) ∨
      ∃ t ∈ Icc 0 T, (t : WithTop ℝ) < τ ω ∧ tailLevel M₀ CY T ≤ pairEnergy G N (Y t ω)}
    with hsdef
  have hmono : Monotone s := fun R R' h ω hω =>
    ⟨⟨hω.1.1, hω.1.2.trans (by exact_mod_cast h)⟩, hω.2⟩
  have hexp : lam * Real.sqrt (1 + M₀) + (lam * CY + lam ^ 2 * ν / (2 * N)) * T -
      lam * Real.sqrt (1 + tailLevel M₀ CY T) = -((N : ℝ) / (2 * ν * T)) := by
    rw [hsqM, hx, hlamdef]
    field_simp
    ring
  have hbound : ∀ R : ℕ, P (s R) ≤ ENNReal.ofReal (Real.exp (-((N : ℝ) / (2 * ν * T)))) := by
    intro R
    have := measure_tail_core hW hN hν.le hG hGm hG0 hGinf hbL hT hCF hCY hFb hY₀ hY₀U hsol hYU
      hmax (R₀ := (R : ℝ)) hM₀ hM hlam
    rwa [hexp] at this
  calc P {ω | τ ω ≤ (T : WithTop ℝ) ∨
        ∃ t ∈ Icc 0 T, (t : WithTop ℝ) < τ ω ∧ tailLevel M₀ CY T ≤ pairEnergy G N (Y t ω)}
      ≤ P (⋃ R, s R) := by
        refine measure_mono_ae ?_
        filter_upwards [hH₀] with ω h hmem
        exact Set.mem_iUnion.2 ⟨⌈‖(Y₀ ω).1‖⌉₊, ⟨h, Nat.le_ceil _⟩, hmem⟩
    _ = ⨆ R, P (s R) := hmono.measure_iUnion
    _ ≤ _ := iSup_le hbound

/-! ### The auxiliary system: `aux_energy_tail` -/

universe u

variable {ψ : Space → ℝ} {ξ : ℝ → ℝ} {a : ℝ} {b : ℝ → ℝ} {E : ℝ → Space → Space}

/-- **`aux_energy_tail`** (the corresponding source passage). For `eq:aux` with local energy `H^a` (`G = g_L`), a
continuous positive threshold `b` and a prescribed field `E` bounded on bounded time intervals,
and every `T > 0`, there is `C_Y ≥ 0` (depending only on `T`, `sup |E|`, `sup_{[0,T]} b`) such
that for every initial-energy bound `M₀`, every `N ≥ 1`, every `0 < ν ≤ 1`, every Brownian
filtration and every adapted collision-free initial datum with `H^a(0) ≤ M₀` a.s., the maximal
collision-free solution `(τ, Y)` satisfies
`P(τ ≤ T or sup_{t ≤ T, t < τ} H^a(Y_t) ≥ C_T) ≤ e^{-c_T N/ν}`, with
`C_T = tailLevel M₀ C_Y T` and `c_T = 1/(2T)`. The constants are chosen before `(Ω, P, W)`. -/
theorem aux_energy_tail (hψ : IsRadialMollifier ψ) (hξ : IsClipProfile ξ) (ha : 0 < a)
    (hb : Continuous b) (hbpos : ∀ s, 0 < b s) (hE : IsLipSpaceField E)
    (hEb : ∀ T : ℝ, ∃ C, ∀ s ∈ Icc 0 T, ∀ x, ‖E s x‖ ≤ C) {T : ℝ} (hT : 0 < T) :
    ∃ CY : ℝ, 0 ≤ CY ∧ ∀ (M₀ : ℝ), 0 ≤ M₀ → ∀ {Ω : Type u} {mΩ : MeasurableSpace Ω}
      (P : Measure Ω) [IsProbabilityMeasure P] (ℱ : Filtration ℝ mΩ) (N : ℕ)
      (W : ℝ≥0 → Ω → Fin N × Fin 3 → ℝ), HRS.IsBrownianFiltration P ℱ W → N ≠ 0 →
      ∀ ν : ℝ, 0 < ν → ν ≤ 1 → ∀ Y₀ : Ω → PS N, (∀ t : ℝ, Measurable[ℱ t] Y₀) →
      (∀ ω, Y₀ ω ∈ noColl N) → (∀ᵐ ω ∂P, pairEnergy (potentialLocal ψ a) N (Y₀ ω) ≤ M₀) →
      ∀ (τ : Ω → WithTop ℝ) (Y : ℝ → Ω → PS N),
      HRS.IsAdditiveSDESolution P ℱ W (auxDrift ψ ξ a b E N) (noiseVec N ν) Y₀ τ Y →
      (∀ᵐ ω ∂P, ∀ t : ℝ, 0 ≤ t → (t : WithTop ℝ) < τ ω → Y t ω ∈ noColl N) →
      (∀ (τ' : Ω → WithTop ℝ) (Y' : ℝ → Ω → PS N),
        HRS.IsAdditiveSDESolution P ℱ W (auxDrift ψ ξ a b E N) (noiseVec N ν) Y₀ τ' Y' →
        (∀ᵐ ω ∂P, ∀ t : ℝ, 0 ≤ t → (t : WithTop ℝ) < τ' ω → Y' t ω ∈ noColl N) →
        ∀ᵐ ω ∂P, τ' ω ≤ τ ω) →
      P {ω | τ ω ≤ (T : WithTop ℝ) ∨ ∃ t ∈ Icc 0 T, (t : WithTop ℝ) < τ ω ∧
          tailLevel M₀ CY T ≤ pairEnergy (potentialLocal ψ a) N (Y t ω)} ≤
        ENNReal.ofReal (Real.exp (-((N : ℝ) / (2 * ν * T)))) := by
  obtain ⟨C, hC⟩ := hEb T
  obtain ⟨B, hB⟩ := (isCompact_Icc.image hb).bddAbove
  set CF : ℝ := max C 0 + 2 * max B 0 with hCFdef
  have hCF : 0 ≤ CF := by positivity
  refine ⟨3 / 2 + CF, by positivity, fun M₀ hM₀ Ω mΩ P _ ℱ N W hW hN ν hν hν1 Y₀ hY₀ hY₀U hH₀
    τ Y hsol hYU hmax => ?_⟩
  have hFb : ∀ s ∈ Icc 0 T, ∀ (y : PS N) (i : Fin N),
      ‖E s (y.1 i) + clipTerm ψ ξ a b E N s y.1 i‖ ≤ CF := by
    intro s hs y i
    have h1 := hC s hs (y.1 i)
    have h2 := norm_clipTerm_le (ψ := ψ) hξ (hbpos s) E a N y.1 i
    have h3 : b s ≤ B := hB ⟨s, hs, rfl⟩
    calc ‖E s (y.1 i) + clipTerm ψ ξ a b E N s y.1 i‖
        ≤ ‖E s (y.1 i)‖ + ‖clipTerm ψ ξ a b E N s y.1 i‖ := norm_add_le _ _
      _ ≤ CF := by rw [hCFdef]; linarith [le_max_left C 0, le_max_left B 0]
  have hL := isLocLipschitzDrift_auxDrift hψ hξ ha hb hbpos hE N
  rw [auxDrift_eq_forceDrift] at hL hsol hmax
  exact pairEnergy_tail hW hN hν (isPairPotential_local hψ ha) (measurable_potentialLocal hψ ha)
    (fun x hx => hψ.potentialLocal_nonneg ha hx) (hψ.tendsto_potentialLocal_atTop ha) hL hT hCF
    (by linarith) hFb hY₀ hY₀U hsol hYU hmax hM₀ hH₀

/-- **Instance: the prescribed VP field** `E = clampField 1 f T₀` (advisory A4); boundedness by
`Prescribed.vpField_isC1SpaceField`. -/
theorem aux_energy_tail_vpField {T₀ : ℝ} (hT₀ : 0 ≤ T₀) {f₀ : Phase → ℝ} {f : ℝ → Phase → ℝ}
    (hf : IsC1VlasovPoissonSolution 1 f₀ f) (hfs : HasLocallyBoundedSupport f)
    (hψ : IsRadialMollifier ψ) (hξ : IsClipProfile ξ) (ha : 0 < a) (hb : Continuous b)
    (hbpos : ∀ s, 0 < b s) {T : ℝ} (hT : 0 < T) :
    ∃ CY : ℝ, 0 ≤ CY ∧ ∀ (M₀ : ℝ), 0 ≤ M₀ → ∀ {Ω : Type u} {mΩ : MeasurableSpace Ω}
      (P : Measure Ω) [IsProbabilityMeasure P] (ℱ : Filtration ℝ mΩ) (N : ℕ)
      (W : ℝ≥0 → Ω → Fin N × Fin 3 → ℝ), HRS.IsBrownianFiltration P ℱ W → N ≠ 0 →
      ∀ ν : ℝ, 0 < ν → ν ≤ 1 → ∀ Y₀ : Ω → PS N, (∀ t : ℝ, Measurable[ℱ t] Y₀) →
      (∀ ω, Y₀ ω ∈ noColl N) → (∀ᵐ ω ∂P, pairEnergy (potentialLocal ψ a) N (Y₀ ω) ≤ M₀) →
      ∀ (τ : Ω → WithTop ℝ) (Y : ℝ → Ω → PS N),
      HRS.IsAdditiveSDESolution P ℱ W (auxDrift ψ ξ a b (clampField 1 f T₀) N) (noiseVec N ν)
        Y₀ τ Y →
      (∀ᵐ ω ∂P, ∀ t : ℝ, 0 ≤ t → (t : WithTop ℝ) < τ ω → Y t ω ∈ noColl N) →
      (∀ (τ' : Ω → WithTop ℝ) (Y' : ℝ → Ω → PS N),
        HRS.IsAdditiveSDESolution P ℱ W (auxDrift ψ ξ a b (clampField 1 f T₀) N)
          (noiseVec N ν) Y₀ τ' Y' →
        (∀ᵐ ω ∂P, ∀ t : ℝ, 0 ≤ t → (t : WithTop ℝ) < τ' ω → Y' t ω ∈ noColl N) →
        ∀ᵐ ω ∂P, τ' ω ≤ τ ω) →
      P {ω | τ ω ≤ (T : WithTop ℝ) ∨ ∃ t ∈ Icc 0 T, (t : WithTop ℝ) < τ ω ∧
          tailLevel M₀ CY T ≤ pairEnergy (potentialLocal ψ a) N (Y t ω)} ≤
        ENNReal.ofReal (Real.exp (-((N : ℝ) / (2 * ν * T)))) := by
  obtain ⟨DE, hDE, -, ⟨M, -, hM⟩, -⟩ := Prescribed.vpField_isC1SpaceField hT₀ hf hfs
  exact aux_energy_tail hψ hξ ha hb hbpos hDE.toIsLipSpaceField
    (fun _ => ⟨M, fun s _ x => hM s x⟩) hT

end TerminalFieldCoulomb.Hierarchy
