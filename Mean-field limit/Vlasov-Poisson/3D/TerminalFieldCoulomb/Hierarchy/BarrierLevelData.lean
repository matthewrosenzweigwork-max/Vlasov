import Mathlib
import TerminalFieldCoulomb.Hierarchy.BarrierInputs
import TerminalFieldCoulomb.Hierarchy.PresMarkTest
import TerminalFieldCoulomb.Prescribed.PresProp

/-!
# Concrete level data for the barrier composition (nodes `cmp_norm_ineq`, `cmp_barrier`,
`hier_smooth_regularity`; the corresponding source passage, A43, A45, A48(b), A49)

* `lqAbsorbedData_level_cast`: `lqAbsorbedData_level` at a level `k + m = N` for a density on
  `PS N`, with `M_j = levelNormQ N … ^ (1/q)` (the form consumed by `barrier_of_fixedChi`).
* `weightVelGrad`, `weightBracketFn`: the concrete weight-calculus objects `pφᵢ = ∇_{vᵢ} log P_k`
  and `β = 𝓛_kφ + ν|∇_Vφ|² − ν(1 − 2/q)Δ_Vφ`; `sum_norm_sq_weightVelGrad_le` (`hcp`) and
  `weightBracketFn_le_mollify` (`hβ`, one `M_E` for every mollifier).
* `velDerivNorm_comp_toPhaseL`, `velSupA1_comp_toPhaseL_le`: the `pres_w_estimates` velocity
  gradient bound transported to `Phase1`; one `A₁` bound for all `s ∈ [0, t]`.
* `retWeight_le_of_retEnergy_le`, `integral_retWeight_rpow_init_le`, `levelNormQ_rpow_init_le`:
  the initial bound `M_k(0) ≤ c(1 + C)^{8k}e^{16R}‖f₀‖_q^k` from `H_k(0) ≤ c f₀^{⊗k}` and
  `e_k ≤ Ck + 2R` on the support (the corresponding source passage), abstractly.
* `integrable_retWeight_mul_rpow`: the `hint` of `levelNormQ_pos`;
  `integrable_retWeight_rpow_mul_unif`: domination with one bound for all `r ∈ [0, t]` (A49(c)).
* `norm_fderiv_logWeight_le`, `hasFDerivAt_retWeight`, `norm_fderiv_retWeight_le_poly`,
  `norm_fderiv_retWeight_mul_le_poly`: `‖∇P_k‖ ≤ C(1 + ‖Z‖)^{16k+1}` and
  `‖∇(P_k H)‖ ≤ C(1 + ‖Z‖)^{16k+1}(|H| + ‖∇H‖)`.
-/

namespace TerminalFieldCoulomb.Hierarchy

open Set Function Filter Topology MeasureTheory
open scoped NNReal ENNReal RealInnerProductSpace
open TerminalFieldCoulomb.Potential TerminalFieldCoulomb.Existence TerminalFieldCoulomb.Glassey

section Cast

variable {ψ : Space → ℝ} {ξ : ℝ → ℝ} {ζ a : ℝ} {b : ℝ → ℝ} {E : ℝ → Space → Space}
  {Gp : Space → ℝ} {p q ν ME : ℝ}

theorem lqAbsorbedData_level_cast (hψ : IsRadialMollifier ψ) (hξ : IsClipProfile ξ) (hζ : 0 < ζ)
    (hζa : ζ < a) (hb : Continuous b) (hbpos : ∀ s, 0 < b s) (hEc : Continuous (Function.uncurry E))
    (hGp0 : ∀ x, 0 ≤ Gp x) (hGpm : Measurable Gp) (hpq : p.HolderConjugate q) (hq : 4 ≤ q)
    (hν : 0 < ν) (hν1 : ν ≤ 1) {N k m : ℕ} (h : k + m = N)
    {G : PS N → ℝ} (hG : Measurable G) (hGi : Integrable G) (hG0 : ∀ z, 0 ≤ G z)
    (hsym : ∀ (σ : Equiv.Perm (Fin N)) {f : PS N → ℝ}, Measurable f →
      (∃ c, ∀ y, |f y| ≤ c) → ∫ y, G y * f (relabel σ y) = ∫ y, G y * f y)
    {w : Phase1 → ℝ} (hwc : Continuous w) (hDwc : Continuous (fderiv ℝ w)) (hw0 : ∀ z, 0 ≤ w z)
    {Cw A1 D : ℝ} (hw : ∀ z, |w z| ≤ Cw) (hDwB : ∀ z, ‖fderiv ℝ w z‖ ≤ Cw)
    (hDw : ∀ z, velDerivNorm w z ≤ A1)
    (hD : ∫⁻ z : Phase, ‖velGradVec w (WithLp.ofLp z)‖ₑ ^ p *
      ENNReal.ofReal (Comparison.sigmaW z) ≤ ENNReal.ofReal D ^ p) (hD0 : 0 ≤ D) (u : ℝ)
    (hMk : Integrable fun Z => ‖retWeight N Gp Z * markedMarginalCast k m h G w Z‖ ^ q)
    (hM1 : ∀ m' (h' : k + 1 + m' = N), Integrable fun Z => ‖retWeight N Gp Z *
      markedMarginalCast (k + 1) m' h' G w Z‖ ^ q)
    (hM2 : ∀ m' (h' : k + 2 + m' = N), Integrable fun Z => ‖retWeight N Gp Z *
      markedMarginalCast (k + 2) m' h' G w Z‖ ^ q)
    {gF pφ : Fin k → (Fin k → Phase1) → Space} {β : (Fin k → Phase1) → ℝ}
    (hβ : ∀ Z, β Z ≤ (8 * (2 + ME ^ 2) + 64 * ν) * k)
    (hcp : ∀ Z, ∑ i, ‖pφ i Z‖ ^ 2 ≤ 64 * k)
    (hI1 : Integrable (fun Z => (retWeight N Gp Z * markedMarginalCast k m h G w Z) ^ (q - 2) *
      ∑ i, ‖gF i Z‖ ^ 2))
    (hI2 : Integrable (fun Z => (retWeight N Gp Z * markedMarginalCast k m h G w Z) ^ q * β Z))
    (hI3 : ∀ i, Integrable (fun Z =>
      (q - 1) * (retWeight N Gp Z * markedMarginalCast k m h G w Z) ^ (q - 2) *
        ⟪gF i Z, retWeight N Gp Z • fluxJ ψ ζ a k m (fun z => G (castPS h z)) w Z i +
          retWeight N Gp Z • fluxC ψ ξ a b E u (fun z => G (castPS h z)) w Z i⟫ +
      (retWeight N Gp Z * markedMarginalCast k m h G w Z) ^ (q - 1) *
        ⟪pφ i Z, retWeight N Gp Z • fluxJ ψ ζ a k m (fun z => G (castPS h z)) w Z i +
          retWeight N Gp Z • fluxC ψ ξ a b E u (fun z => G (castPS h z)) w Z i⟫))
    (hI4 : Integrable (fun Z => (retWeight N Gp Z * markedMarginalCast k m h G w Z) ^ (q - 1) *
      (retWeight N Gp Z * srcS1 ψ ζ a k m (fun z => G (castPS h z)) w Z +
        retWeight N Gp Z * srcS2 ψ ζ a k m (fun z => G (castPS h z)) w Z +
        retWeight N Gp Z * omSource (fun z => G (castPS h z)) w
          (fun j y => clipTerm ψ ξ a b E (k + m) u y.1 (Fin.natAdd k j)) Z))) :
    LqAbsorbedData k N q ν (Comparison.kappa a q) (8 * (2 + ME ^ 2) + 104)
      (Comparison.fluxConst * Cw) Comparison.fluxConst (Comparison.fluxConst * Cw) (b u) A1 D
      (q * lqRHS volume ν q (fun Z => retWeight N Gp Z * markedMarginalCast k m h G w Z) gF pφ
        (fun i Z => retWeight N Gp Z • fluxJ ψ ζ a k m (fun z => G (castPS h z)) w Z i)
        (fun i Z => retWeight N Gp Z • fluxC ψ ξ a b E u (fun z => G (castPS h z)) w Z i) β
        (fun Z => retWeight N Gp Z * srcS1 ψ ζ a k m (fun z => G (castPS h z)) w Z)
        (fun Z => retWeight N Gp Z * srcS2 ψ ζ a k m (fun z => G (castPS h z)) w Z)
        (fun Z => retWeight N Gp Z * omSource (fun z => G (castPS h z)) w
          (fun j y => clipTerm ψ ξ a b E (k + m) u y.1 (Fin.natAdd k j)) Z))
      (levelNormQ N Gp q G w k ^ (1 / q)) (levelNormQ N Gp q G w (k + 1) ^ (1 / q))
      (levelNormQ N Gp q G w (k + 2) ^ (1 / q)) := by
  subst h
  exact lqAbsorbedData_level hψ hξ hζ hζa hb hbpos hEc hGp0 hGpm hpq hq hν hν1 hG hGi hG0 hsym
    hwc hDwc hw0 hw hDwB hDw hD hD0 u hMk hM1 hM2 hβ hcp hI1 hI2 hI3 hI4

end Cast

section WeightCalculus

variable {N k : ℕ}

/-- `∇_{vᵢ} φ(Z)` as a vector of `Space`, `φ = log P_k` (`logWeight`): the Riesz representative
of `X ↦ Dφ(Z)(vIn i X)`. The concrete `pφ` of `lqAbsorbedData_level`. -/
noncomputable def weightVelGrad (N : ℕ) (Gp : Space → ℝ) (i : Fin k) (Z : Fin k → Phase1) :
    Space :=
  (InnerProductSpace.toDual ℝ Space).symm ((fderiv ℝ (logWeight N Gp) Z).comp (vIn i))

theorem inner_weightVelGrad (Gp : Space → ℝ) (i : Fin k) (Z : Fin k → Phase1) (X : Space) :
    ⟪weightVelGrad N Gp i Z, X⟫ = fderiv ℝ (logWeight N Gp) Z (vIn i X) := by
  simp [weightVelGrad, InnerProductSpace.toDual_symm_apply]

theorem norm_weightVelGrad (Gp : Space → ℝ) (i : Fin k) (Z : Fin k → Phase1) :
    ‖weightVelGrad N Gp i Z‖ = ‖(fderiv ℝ (logWeight N Gp) Z).comp (vIn i)‖ := by
  simp [weightVelGrad]

/-- **`hcp` for the concrete `pφ`** (the corresponding source passage): `∑ᵢ |∇_{vᵢ} φ|² ≤ 64k`. -/
theorem sum_norm_sq_weightVelGrad_le {Gp : Space → ℝ} {KG : Space → Space}
    (hG : ContDiff ℝ 2 Gp) (hGK : ∀ x, HasFDerivAt Gp (-(innerSL ℝ (KG x))) x)
    (hG0 : ∀ x, 0 ≤ Gp x) (Z : Fin k → Phase1) :
    ∑ i, ‖weightVelGrad N Gp i Z‖ ^ 2 ≤ 64 * k := by
  simp only [norm_weightVelGrad]
  exact sum_norm_sq_velGrad_logWeight_le hG hGK hG0 Z

/-- The weight bracket `𝓛_k φ + ν|∇_Vφ|² − ν(1 − 2/q)Δ_Vφ` (the corresponding source passage) at a point, for the field
`retField ψ ζ a N E s`: the concrete `β` of `lqAbsorbedData_level`. -/
noncomputable def weightBracketFn (ψ : Space → ℝ) (ζ a : ℝ) (N : ℕ) (Gp : Space → ℝ)
    (E : ℝ → Space → Space) (s ν q : ℝ) (Z : Fin k → Phase1) : ℝ :=
  fderiv ℝ (logWeight N Gp) Z (retField ψ ζ a N E s Z) +
    ν * ∑ i, ‖weightVelGrad N Gp i Z‖ ^ 2 -
    ν * (1 - 2 / q) * ∑ i, ∑ c, fderiv ℝ (fderiv ℝ (logWeight N Gp)) Z
      (velBasis i c) (velBasis i c)

open Prescribed in
/-- **`hβ` for the concrete `β`**, uniformly in the mollification (the corresponding source passage, the corresponding source passage): one
`M_E ≥ 0` serves every admissible mollifier `ρ`, every time, level and `N`, for
`E = ρ * E^{clamp}` and the ζ-regularised pair potential. -/
theorem weightBracketFn_le_mollify {ψ : Space → ℝ} (hψ : IsRadialMollifier ψ) {ζ a : ℝ}
    (hζ : 0 < ζ) (hζa : ζ < a) {T : ℝ} (hT : 0 ≤ T) {f₀ : Phase → ℝ} {f : ℝ → Phase → ℝ}
    (hf : IsC1VlasovPoissonSolution 1 f₀ f) (hfs : HasLocallyBoundedSupport f) :
    ∃ ME : ℝ, 0 ≤ ME ∧ ∀ ρ : Space → ℝ, ContDiff ℝ 1 ρ → HasCompactSupport ρ →
      (∀ y, 0 ≤ ρ y) → ∫ y, ρ y = 1 → ∀ (N k : ℕ) (s ν q : ℝ), 0 ≤ ν → 2 ≤ q →
        ∀ Z : Fin k → Phase1,
          weightBracketFn ψ ζ a N (fun x => potentialSmooth ψ ζ x - potentialSmooth ψ a x)
              (spaceMollify ρ (clampField 1 f T)) s ν q Z ≤
            (8 * (2 + ME ^ 2) + 64 * ν) * k := by
  obtain ⟨ME, hME, h⟩ := weightBracket_le_mollify hψ hζ hζa hT hf hfs
  refine ⟨ME, hME, fun ρ hρ hρc hρ0 hρ1 N k s ν q hν hq Z => ?_⟩
  have := h ρ hρ hρc hρ0 hρ1 N k s ν q hν hq Z
  simpa only [weightBracketFn, norm_weightVelGrad, velBasis] using this

end WeightCalculus

section VelSup

open Prescribed

/-- The velocity-derivative norm on `Phase1` of `F ∘ toPhaseL` is the `velGrad` of `F` on
`Phase` (`pres_w_estimates`), transported by the carrier map. -/
theorem velDerivNorm_comp_toPhaseL {F : Phase → ℝ} {z : Phase1}
    (hd : DifferentiableAt ℝ (fun z' => F (toPhaseL z')) z) :
    velDerivNorm (fun z' => F (toPhaseL z')) z = velGrad F (toPhaseL z) := by
  set e : Phase1 ≃L[ℝ] Phase := (WithLp.prodContinuousLinearEquiv 2 ℝ Space Space).symm
  have he : ∀ y, e y = toPhaseL y := fun _ => rfl
  have hF : DifferentiableAt ℝ F (toPhaseL z) := by
    have h1 : F = (fun z' => F (toPhaseL z')) ∘ e.symm := by
      funext p; simp only [Function.comp_apply, ← he, ContinuousLinearEquiv.apply_symm_apply]
    rw [h1]
    refine DifferentiableAt.comp _ ?_ e.symm.differentiableAt
    simpa [← he] using hd
  have hL : fderiv ℝ (fun z' => F (toPhaseL z')) z = (fderiv ℝ F (toPhaseL z)).comp toPhaseL :=
    (hF.hasFDerivAt.comp z toPhaseL.hasFDerivAt).fderiv
  have hR : fderiv ℝ (fun v => F (phase (toPhaseL z).pos v)) (toPhaseL z).vel =
      (fderiv ℝ F (toPhaseL z)).comp (toPhaseL.comp (ContinuousLinearMap.inr ℝ Space Space)) := by
    have hin : HasFDerivAt (fun v : Space => toPhaseL (z.1, v))
        (toPhaseL.comp (ContinuousLinearMap.inr ℝ Space Space)) z.2 :=
      toPhaseL.hasFDerivAt.comp z.2 (hasFDerivAt_prodMk_right z.1 z.2)
    have hz : toPhaseL (z.1, z.2) = toPhaseL z := rfl
    exact (hF.hasFDerivAt.comp z.2 (hz ▸ hin)).fderiv
  unfold velDerivNorm velGrad
  rw [hL, hR]
  rfl

/-- **One `A₁` bound for all `s ∈ [0, t]`** (A45): from the `pres_w_estimates` bound
`|∇_v w(s)| ≤ C|d|(t − s)/a³` on `Phase`, the transported mark satisfies
`|∇_u w(s)| ≤ C|d|t/a³` and `A₁(s) = velSupA1 (w s) ≤ C|d|t/a³`, uniformly in `s`. -/
theorem velSupA1_comp_toPhaseL_le {W : ℝ → Phase → ℝ} {C d t a : ℝ} (hC : 0 ≤ C) (ha : 0 < a)
    (hd : ∀ s ∈ Icc 0 t, ∀ z, DifferentiableAt ℝ (fun z' => W s (toPhaseL z')) z)
    (hB : ∀ s ∈ Icc 0 t, ∀ z, velGrad (W s) z ≤ C * |d| * (t - s) * (a ^ 3)⁻¹) :
    ∀ s ∈ Icc 0 t, (∀ z, velDerivNorm (fun z' => W s (toPhaseL z')) z ≤
        C * |d| * t * (a ^ 3)⁻¹) ∧
      velSupA1 (fun z' => W s (toPhaseL z')) ≤ C * |d| * t * (a ^ 3)⁻¹ := by
  intro s hs
  have h : ∀ z, velDerivNorm (fun z' => W s (toPhaseL z')) z ≤ C * |d| * t * (a ^ 3)⁻¹ :=
    fun z => by
      rw [velDerivNorm_comp_toPhaseL (hd s hs z)]
      refine (hB s hs _).trans ?_
      have : t - s ≤ t := by linarith [hs.1]
      gcongr
  exact ⟨h, velSupA1_le h⟩

end VelSup

section Init

variable {N k : ℕ} {Gp : Space → ℝ}

/-- On `{e_k ≤ C k + 2R}`, `P_k ≤ (1 + C)^{8k} e^{16R}` (the corresponding source passage). -/
theorem retWeight_le_of_retEnergy_le (hGp0 : ∀ x, 0 ≤ Gp x) {C R : ℝ} (hC : 0 ≤ C) (hR : 0 ≤ R)
    {Z : Fin k → Phase1} (hZ : retEnergy N Gp Z ≤ C * k + 2 * R) :
    retWeight N Gp Z ≤ (1 + C) ^ (8 * k) * Real.exp (16 * R) := by
  rw [retWeight_eq_pow]
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp only [mul_zero, pow_zero, one_mul]; exact Real.one_le_exp (by positivity)
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have he0 := retEnergy_nonneg (N := N) hGp0 Z
  have hb : 1 + retEnergy N Gp Z / k ≤ (1 + C) * Real.exp (2 * R / k) := by
    have h1 : retEnergy N Gp Z / k ≤ C + 2 * R / k := by
      rw [div_le_iff₀ hk']; rw [add_mul, div_mul_cancel₀ _ hk'.ne']; linarith
    have h2 : 1 + 2 * R / k ≤ Real.exp (2 * R / k) := by
      have := Real.add_one_le_exp (2 * R / k); linarith
    have h3 : 0 ≤ 2 * R / k := by positivity
    nlinarith
  calc (1 + retEnergy N Gp Z / k) ^ (8 * k) ≤ ((1 + C) * Real.exp (2 * R / k)) ^ (8 * k) :=
        pow_le_pow_left₀ (by positivity) hb _
    _ = (1 + C) ^ (8 * k) * Real.exp (16 * R) := by
        rw [mul_pow, ← Real.exp_nat_mul]; congr 2; push_cast; field_simp; ring

/-- **The initial bound `M_k(0) ≤ c C₀^k e^{16R}`** (the corresponding source passage), abstractly: if `0 ≤ H ≤ c f₀^{⊗k}`
and `e_k ≤ Ck + 2R` on `{H ≠ 0}`, then `(∫ (P_k H)^q)^{1/q} ≤ c (1 + C)^{8k} e^{16R} ‖f₀‖_q^k`,
`‖f₀‖_q = (∫ f₀^q)^{1/q}`. With `c = p_N⁻¹ ≤ 2` this is `2 C₀^k e^{16R}`,
`C₀ = (1 + C)^8 ‖f₀‖_q`. -/
theorem integral_retWeight_rpow_init_le (hGp0 : ∀ x, 0 ≤ Gp x) (hGpm : Measurable Gp)
    {q : ℝ} (hq : 0 < q) {C R c : ℝ} (hC : 0 ≤ C) (hR : 0 ≤ R) (hc : 0 ≤ c)
    {f₀ : Phase1 → ℝ} (hf₀0 : ∀ z, 0 ≤ f₀ z)
    (hf₀q : Integrable fun z => f₀ z ^ q)
    {H : (Fin k → Phase1) → ℝ} (hHm : Measurable H) (hH0 : ∀ Z, 0 ≤ H Z)
    (hHf : ∀ Z, H Z ≤ c * ∏ i, f₀ (Z i))
    (hsupp : ∀ Z, H Z ≠ 0 → retEnergy N Gp Z ≤ C * k + 2 * R) :
    Integrable (fun Z => (retWeight N Gp Z * H Z) ^ q) ∧
      (∫ Z, (retWeight N Gp Z * H Z) ^ q) ^ (1 / q) ≤
        c * (1 + C) ^ (8 * k) * Real.exp (16 * R) * (∫ z, f₀ z ^ q) ^ ((k : ℝ) / q) := by
  set A : ℝ := c * (1 + C) ^ (8 * k) * Real.exp (16 * R) with hA
  have hA0 : 0 ≤ A := by positivity
  have hP0 : ∀ Z : Fin k → Phase1, 0 ≤ retWeight N Gp Z := fun Z =>
    (Comparison.weightP_pos hGp0 _).le
  have hpt : ∀ Z, retWeight N Gp Z * H Z ≤ A * ∏ i, f₀ (Z i) := fun Z => by
    by_cases hZ : H Z = 0
    · rw [hZ, mul_zero]; exact mul_nonneg hA0 (Finset.prod_nonneg fun i _ => hf₀0 _)
    · have h1 := retWeight_le_of_retEnergy_le hGp0 hC hR (hsupp Z hZ)
      calc retWeight N Gp Z * H Z ≤ ((1 + C) ^ (8 * k) * Real.exp (16 * R)) *
            (c * ∏ i, f₀ (Z i)) := mul_le_mul h1 (hHf Z) (hH0 Z) (by positivity)
        _ = A * ∏ i, f₀ (Z i) := by rw [hA]; ring
  have hptq : ∀ Z, (retWeight N Gp Z * H Z) ^ q ≤ A ^ q * ∏ i, f₀ (Z i) ^ q := fun Z => by
    calc (retWeight N Gp Z * H Z) ^ q ≤ (A * ∏ i, f₀ (Z i)) ^ q :=
          Real.rpow_le_rpow (mul_nonneg (hP0 Z) (hH0 Z)) (hpt Z) hq.le
      _ = A ^ q * ∏ i, f₀ (Z i) ^ q := by
          rw [Real.mul_rpow hA0 (Finset.prod_nonneg fun i _ => hf₀0 _),
            Real.finsetProd_rpow _ _ fun i _ => hf₀0 _]
  have hprod : Integrable (fun Z : Fin k → Phase1 => ∏ i, f₀ (Z i) ^ q) :=
    Integrable.fintype_prod (f := fun _ z => f₀ z ^ q) fun _ => hf₀q
  have hm : AEStronglyMeasurable (fun Z => (retWeight N Gp Z * H Z) ^ q) :=
    (((measurable_retWeight hGpm).mul hHm).pow_const q).aestronglyMeasurable
  have hnn : ∀ Z, 0 ≤ (retWeight N Gp Z * H Z) ^ q := fun Z =>
    Real.rpow_nonneg (mul_nonneg (hP0 Z) (hH0 Z)) _
  have hI : Integrable (fun Z => (retWeight N Gp Z * H Z) ^ q) :=
    (hprod.const_mul (A ^ q)).mono' hm (ae_of_all _ fun Z => by
      rw [Real.norm_of_nonneg (hnn Z)]; exact hptq Z)
  refine ⟨hI, ?_⟩
  have hint : ∫ Z, (retWeight N Gp Z * H Z) ^ q ≤ A ^ q * (∫ z, f₀ z ^ q) ^ k := by
    refine (integral_mono hI (hprod.const_mul _) hptq).trans_eq ?_
    rw [integral_const_mul, integral_fintype_prod_volume_eq_pow (fun z => f₀ z ^ q)]
    simp
  have hJ0 : 0 ≤ ∫ z, f₀ z ^ q := integral_nonneg fun z => Real.rpow_nonneg (hf₀0 z) _
  calc (∫ Z, (retWeight N Gp Z * H Z) ^ q) ^ (1 / q) ≤
        (A ^ q * (∫ z, f₀ z ^ q) ^ k) ^ (1 / q) :=
        Real.rpow_le_rpow (integral_nonneg hnn) hint (by positivity)
    _ = A * (∫ z, f₀ z ^ q) ^ ((k : ℝ) / q) := by
        rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hA0,
          mul_one_div_cancel hq.ne', Real.rpow_one, ← Real.rpow_natCast,
          ← Real.rpow_mul hJ0]
        congr 2; ring

/-- The initial bound at a level `k + m = N` for `N_k = levelNormQ`: `M_k(0) = N_k^{1/q} ≤
c (1 + C)^{8k} e^{16R} ‖f₀‖_q^k` when `H_k = markedMarginalCast k m h G w ≤ c f₀^{⊗k}` and
`e_k ≤ Ck + 2R` on `{H_k ≠ 0}` (the corresponding source passage). -/
theorem levelNormQ_rpow_init_le (hGp0 : ∀ x, 0 ≤ Gp x) (hGpm : Measurable Gp)
    {q : ℝ} (hq : 0 < q) {C R c : ℝ} (hC : 0 ≤ C) (hR : 0 ≤ R) (hc : 0 ≤ c)
    {f₀ : Phase1 → ℝ} (hf₀0 : ∀ z, 0 ≤ f₀ z) (hf₀q : Integrable fun z => f₀ z ^ q)
    {G : PS N → ℝ} (hG : Measurable G) (hG0 : ∀ z, 0 ≤ G z) {w : Phase1 → ℝ}
    (hwm : Measurable w) (hw0 : ∀ z, 0 ≤ w z) {m : ℕ} (h : k + m = N)
    (hHf : ∀ Z, markedMarginalCast k m h G w Z ≤ c * ∏ i, f₀ (Z i))
    (hsupp : ∀ Z, markedMarginalCast k m h G w Z ≠ 0 → retEnergy N Gp Z ≤ C * k + 2 * R) :
    levelNormQ N Gp q G w k ^ (1 / q) ≤
      c * (1 + C) ^ (8 * k) * Real.exp (16 * R) * (∫ z, f₀ z ^ q) ^ ((k : ℝ) / q) := by
  rw [levelNormQ_eq_rpow hGp0 hG0 hw0 h]
  exact (integral_retWeight_rpow_init_le hGp0 hGpm hq hC hR hc hf₀0 hf₀q
    (measurable_markedMarginal k m (hG.comp (measurable_castPS h)) hwm)
    (markedMarginal_nonneg k m (fun _ => hG0 _) hw0) hHf hsupp).2

end Init

section Hint

variable {N k : ℕ} {Gp : Space → ℝ}

/-- **`hint` of `levelNormQ_pos`** from `integrable_retWeight_rpow` (`j = 0`): for `q ≥ 1`,
`0 ≤ H ≤ C_H` with `∫ (1 + ‖Z‖)^{⌈16kq⌉} |H| < ∞`, `(P_k H)^q` is integrable. -/
theorem integrable_retWeight_mul_rpow {BG CH : ℝ} (hG0 : ∀ x, 0 ≤ Gp x) (hGB : ∀ x, Gp x ≤ BG)
    (hGm : Measurable Gp) (hCH : 0 ≤ CH) {q : ℝ} (hq : 1 ≤ q)
    {H : (Fin k → Phase1) → ℝ} (hHm : Measurable H) (hH0 : ∀ Z, 0 ≤ H Z) (hHB : ∀ Z, H Z ≤ CH)
    {c : ℝ} (hc : 0 ≤ c)
    (hHc : ∫⁻ Z, ENNReal.ofReal ((1 + ‖Z‖) ^ (⌈16 * (k : ℝ) * q⌉₊ + 0)) * ‖H Z‖ₑ ≤
      ENNReal.ofReal c) :
    Integrable fun Z => (retWeight N Gp Z * H Z) ^ q := by
  obtain ⟨_, _, h⟩ := integrable_retWeight_rpow (N := N) (k := k) hG0 hGB hGm hCH hq 0
  simpa using (h hHm hH0 hHB hc hHc).1

/-- **Uniform-in-time domination** (A49(c)): for a family `H r`, `r ∈ [0, t]`, with one bound
`0 ≤ H r ≤ C_H` and one polynomial-weight bound `c` (as supplied by `MarginalWeightUnif`, whose
constants are uniform in `t ≤ T`), `F_r^s (1 + ‖Z‖)^j ‖Y_r‖` is integrable with one bound
`K` for all `r ∈ [0, t]`. -/
theorem integrable_retWeight_rpow_mul_unif {BG CH : ℝ} (hG0 : ∀ x, 0 ≤ Gp x)
    (hGB : ∀ x, Gp x ≤ BG) (hGm : Measurable Gp) (hCH : 0 ≤ CH) {s : ℝ} (hs : 0 ≤ s) (j : ℕ)
    {V : Type*} [NormedAddCommGroup V] {t c : ℝ} (hc : 0 ≤ c)
    {H : ℝ → (Fin k → Phase1) → ℝ} {Y : ℝ → (Fin k → Phase1) → V}
    (hHm : ∀ r ∈ Icc 0 t, Measurable (H r)) (hH0 : ∀ r ∈ Icc 0 t, ∀ Z, 0 ≤ H r Z)
    (hHB : ∀ r ∈ Icc 0 t, ∀ Z, H r Z ≤ CH)
    (hY : ∀ r ∈ Icc 0 t, AEStronglyMeasurable (Y r))
    (hYc : ∀ r ∈ Icc 0 t, ∫⁻ Z, ENNReal.ofReal ((1 + ‖Z‖) ^ (⌈16 * (k : ℝ) * s⌉₊ + j)) *
      ‖Y r Z‖ₑ ≤ ENNReal.ofReal c) :
    ∃ K : ℝ, ∀ r ∈ Icc 0 t,
      Integrable (fun Z => (retWeight N Gp Z * H r Z) ^ s * (1 + ‖Z‖) ^ j * ‖Y r Z‖) ∧
        ∫ Z, (retWeight N Gp Z * H r Z) ^ s * (1 + ‖Z‖) ^ j * ‖Y r Z‖ ≤ K := by
  obtain ⟨C, -, h⟩ := integrable_retWeight_rpow_mul (N := N) (k := k) hG0 hGB hGm hCH hs j
  exact ⟨C * c, fun r hr => h (hHm r hr) (hH0 r hr) (hHB r hr) (hY r hr) hc (hYc r hr)⟩

end Hint

section GradWeight

variable {N k : ℕ} {Gp : Space → ℝ} {KG : Space → Space}

theorem abs_dRetEnergy_le {BK : ℝ} (hBK : ∀ x, ‖KG x‖ ≤ BK) (Z D : Fin k → Phase1) :
    |dRetEnergy N KG Z D| ≤ (4 * k * ‖Z‖ + 4 * (k : ℝ) ^ 2 * BK) * ‖D‖ := by
  have hBK0 : 0 ≤ BK := (norm_nonneg _).trans (hBK 0)
  have hZ1 : ∀ i, ‖(Z i).1‖ ≤ ‖Z‖ := fun i => (norm_fst_le _).trans (norm_le_pi_norm Z i)
  have hZ2 : ∀ i, ‖(Z i).2‖ ≤ ‖Z‖ := fun i => (norm_snd_le _).trans (norm_le_pi_norm Z i)
  have hD1 : ∀ i, ‖(D i).1‖ ≤ ‖D‖ := fun i => (norm_fst_le _).trans (norm_le_pi_norm D i)
  have hD2 : ∀ i, ‖(D i).2‖ ≤ ‖D‖ := fun i => (norm_snd_le _).trans (norm_le_pi_norm D i)
  have h1 : |∑ i, (2 * ⟪(Z i).1, (D i).1⟫ + 2 * ⟪(Z i).2, (D i).2⟫)| ≤ 4 * k * ‖Z‖ * ‖D‖ := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ i, |2 * ⟪(Z i).1, (D i).1⟫ + 2 * ⟪(Z i).2, (D i).2⟫| ≤
        ∑ _i : Fin k, 4 * ‖Z‖ * ‖D‖ := Finset.sum_le_sum fun i _ => by
          have a1 := abs_real_inner_le_norm (Z i).1 (D i).1
          have a2 := abs_real_inner_le_norm (Z i).2 (D i).2
          have b1 : ‖(Z i).1‖ * ‖(D i).1‖ ≤ ‖Z‖ * ‖D‖ :=
            mul_le_mul (hZ1 i) (hD1 i) (norm_nonneg _) (norm_nonneg _)
          have b2 : ‖(Z i).2‖ * ‖(D i).2‖ ≤ ‖Z‖ * ‖D‖ :=
            mul_le_mul (hZ2 i) (hD2 i) (norm_nonneg _) (norm_nonneg _)
          refine (abs_add_le _ _).trans ?_
          rw [abs_mul, abs_mul, abs_two]
          linarith
      _ = 4 * k * ‖Z‖ * ‖D‖ := by simp; ring
  have h2 : |∑ i, ∑ j ∈ Finset.Ioi i, ⟪KG ((Z i).1 - (Z j).1), (D i).1 - (D j).1⟫| ≤
      (k : ℝ) ^ 2 * (2 * BK * ‖D‖) := by
    have hb : ∀ i j, |⟪KG ((Z i).1 - (Z j).1), (D i).1 - (D j).1⟫| ≤ 2 * BK * ‖D‖ := fun i j => by
      refine (abs_real_inner_le_norm _ _).trans ?_
      have : ‖(D i).1 - (D j).1‖ ≤ 2 * ‖D‖ := (norm_sub_le _ _).trans (by linarith [hD1 i, hD1 j])
      calc ‖KG ((Z i).1 - (Z j).1)‖ * ‖(D i).1 - (D j).1‖ ≤ BK * (2 * ‖D‖) :=
            mul_le_mul (hBK _) this (norm_nonneg _) hBK0
        _ = 2 * BK * ‖D‖ := by ring
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ i, |∑ j ∈ Finset.Ioi i, ⟪KG ((Z i).1 - (Z j).1), (D i).1 - (D j).1⟫| ≤
        ∑ _i : Fin k, ∑ _j : Fin k, 2 * BK * ‖D‖ := Finset.sum_le_sum fun i _ => by
          refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
          calc ∑ j ∈ Finset.Ioi i, |⟪KG ((Z i).1 - (Z j).1), (D i).1 - (D j).1⟫| ≤
              ∑ j ∈ Finset.Ioi i, 2 * BK * ‖D‖ := Finset.sum_le_sum fun j _ => hb i j
            _ ≤ ∑ _j : Fin k, 2 * BK * ‖D‖ :=
                Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => by
                  positivity
      _ = (k : ℝ) ^ 2 * (2 * BK * ‖D‖) := by simp; ring
  have hN : (2 / (N : ℝ)) ≤ 2 := by
    rcases Nat.eq_zero_or_pos N with h | h
    · simp [h]
    · rw [div_le_iff₀ (by exact_mod_cast h)]
      have : (1 : ℝ) ≤ N := by exact_mod_cast h
      linarith
  have hN0 : 0 ≤ (2 / (N : ℝ)) := by positivity
  unfold dRetEnergy
  refine (abs_sub _ _).trans ?_
  rw [abs_mul, abs_of_nonneg hN0]
  have h3 : 2 / (N : ℝ) * |∑ i, ∑ j ∈ Finset.Ioi i, ⟪KG ((Z i).1 - (Z j).1), (D i).1 - (D j).1⟫| ≤
      2 * ((k : ℝ) ^ 2 * (2 * BK * ‖D‖)) :=
    mul_le_mul hN h2 (abs_nonneg _) (by norm_num)
  nlinarith

/-- **`|∇φ| ≤ 8(4k|Z| + 4k² B_K)`** for `φ = log P_k` with `|K_G| ≤ B_K`. -/
theorem norm_fderiv_logWeight_le (hG : ContDiff ℝ 2 Gp)
    (hGK : ∀ x, HasFDerivAt Gp (-(innerSL ℝ (KG x))) x) (hG0 : ∀ x, 0 ≤ Gp x) {BK : ℝ}
    (hBK : ∀ x, ‖KG x‖ ≤ BK) (Z : Fin k → Phase1) :
    ‖fderiv ℝ (logWeight N Gp) Z‖ ≤ 8 * (4 * k * ‖Z‖ + 4 * (k : ℝ) ^ 2 * BK) := by
  have hBK0 : 0 ≤ BK := (norm_nonneg _).trans (hBK 0)
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · have : logWeight (k := 0) N Gp = fun _ => 0 := funext fun Z => by simp [logWeight]
    rw [this, fderiv_const_apply]; simp
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun D => ?_
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have he := retEnergy_nonneg (N := N) hG0 Z
  rw [fderiv_logWeight_apply hG hGK hG0 hk, Real.norm_eq_abs, abs_mul,
    abs_of_pos (by positivity : (0 : ℝ) < 8 * k / (k + retEnergy N Gp Z))]
  have hr : 8 * k / (k + retEnergy N Gp Z) ≤ 8 := by
    rw [div_le_iff₀ (by positivity)]; nlinarith
  calc 8 * k / (k + retEnergy N Gp Z) * |dRetEnergy N KG Z D| ≤
      8 * ((4 * k * ‖Z‖ + 4 * (k : ℝ) ^ 2 * BK) * ‖D‖) :=
        mul_le_mul hr (abs_dRetEnergy_le hBK Z D) (abs_nonneg _) (by norm_num)
    _ = 8 * (4 * k * ‖Z‖ + 4 * (k : ℝ) ^ 2 * BK) * ‖D‖ := by ring

/-- `∇P_k = P_k ∇φ`. -/
theorem hasFDerivAt_retWeight (hG : ContDiff ℝ 2 Gp) (hG0 : ∀ x, 0 ≤ Gp x)
    (Z : Fin k → Phase1) :
    HasFDerivAt (retWeight N Gp) (retWeight N Gp Z • fderiv ℝ (logWeight N Gp) Z) Z := by
  have hd : DifferentiableAt ℝ (logWeight N Gp) Z := by
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · have : logWeight (k := 0) N Gp = fun _ => 0 := funext fun Z => by simp [logWeight]
      rw [this]; exact differentiableAt_const _
    · rw [logWeight_eq_comp]
      exact (contDiffAt_logProfile hk (retEnergy_nonneg hG0 Z)).differentiableAt
        (by norm_num) |>.comp Z ((contDiff_retEnergy hG).differentiable (by norm_num) Z)
  have := hd.hasFDerivAt.exp
  rw [exp_logWeight hG0 Z] at this
  exact this.congr_of_eventuallyEq (Eventually.of_forall fun Z => (exp_logWeight hG0 Z).symm)

/-- **Polynomial bound on `∇P_k`** (item for the exhaustion domination):
`‖∇P_k(Z)‖ ≤ C (1 + ‖Z‖)^{16k + 1}` for `0 ≤ G ≤ B_G`, `|K_G| ≤ B_K`. -/
theorem norm_fderiv_retWeight_le_poly (hG : ContDiff ℝ 2 Gp)
    (hGK : ∀ x, HasFDerivAt Gp (-(innerSL ℝ (KG x))) x) (hG0 : ∀ x, 0 ≤ Gp x) {BG BK : ℝ}
    (hGB : ∀ x, Gp x ≤ BG) (hBK : ∀ x, ‖KG x‖ ≤ BK) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ Z : Fin k → Phase1,
      ‖fderiv ℝ (retWeight N Gp) Z‖ ≤ C * (1 + ‖Z‖) ^ (16 * k + 1) := by
  have hBG : 0 ≤ BG := (hG0 0).trans (hGB 0)
  have hBK0 : 0 ≤ BK := (norm_nonneg _).trans (hBK 0)
  set A : ℝ := (2 + 2 * k * BG) ^ (8 * k)
  refine ⟨A * (32 * k + 32 * (k : ℝ) ^ 2 * BK), by positivity, fun Z => ?_⟩
  have h1 : 1 ≤ 1 + ‖Z‖ := le_add_of_nonneg_right (norm_nonneg _)
  have hP := retWeight_le_poly (N := N) hG0 hGB Z
  have hP0 : 0 ≤ retWeight N Gp Z := (Comparison.weightP_pos hG0 _).le
  rw [(hasFDerivAt_retWeight hG hG0 Z).fderiv, norm_smul, Real.norm_of_nonneg hP0]
  have hφ := norm_fderiv_logWeight_le (N := N) hG hGK hG0 hBK Z
  have hφ' : 8 * (4 * k * ‖Z‖ + 4 * (k : ℝ) ^ 2 * BK) ≤
      (32 * k + 32 * (k : ℝ) ^ 2 * BK) * (1 + ‖Z‖) := by
    have := norm_nonneg Z; nlinarith [mul_nonneg (mul_nonneg (sq_nonneg (k : ℝ)) hBK0) this]
  calc retWeight N Gp Z * ‖fderiv ℝ (logWeight N Gp) Z‖ ≤
      (A * (1 + ‖Z‖) ^ (16 * k)) * ((32 * k + 32 * (k : ℝ) ^ 2 * BK) * (1 + ‖Z‖)) :=
        mul_le_mul hP (hφ.trans hφ') (norm_nonneg _) (by positivity)
    _ = A * (32 * k + 32 * (k : ℝ) ^ 2 * BK) * (1 + ‖Z‖) ^ (16 * k + 1) := by ring

/-- **Domination of `∇F`, `F = P_k H`**: `∇F = H ∇P_k + P_k ∇H`, so
`‖∇F(Z)‖ ≤ C (1 + ‖Z‖)^{16k + 1} (|H(Z)| + ‖∇H(Z)‖)` with `C` independent of `H`. -/
theorem norm_fderiv_retWeight_mul_le_poly (hG : ContDiff ℝ 2 Gp)
    (hGK : ∀ x, HasFDerivAt Gp (-(innerSL ℝ (KG x))) x) (hG0 : ∀ x, 0 ≤ Gp x) {BG BK : ℝ}
    (hGB : ∀ x, Gp x ≤ BG) (hBK : ∀ x, ‖KG x‖ ≤ BK) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {H : (Fin k → Phase1) → ℝ} {Z : Fin k → Phase1},
      DifferentiableAt ℝ H Z →
      ‖fderiv ℝ (fun Z' => retWeight N Gp Z' * H Z') Z‖ ≤
        C * (1 + ‖Z‖) ^ (16 * k + 1) * (|H Z| + ‖fderiv ℝ H Z‖) := by
  have hBG : 0 ≤ BG := (hG0 0).trans (hGB 0)
  obtain ⟨C1, hC1, h1⟩ := norm_fderiv_retWeight_le_poly (N := N) (k := k) hG hGK hG0 hGB hBK
  set A : ℝ := (2 + 2 * k * BG) ^ (8 * k)
  refine ⟨C1 + A, by positivity, fun {H Z} hH => ?_⟩
  have hx : 1 ≤ 1 + ‖Z‖ := le_add_of_nonneg_right (norm_nonneg _)
  have hpow : (1 + ‖Z‖) ^ (16 * k) ≤ (1 + ‖Z‖) ^ (16 * k + 1) :=
    pow_le_pow_right₀ hx (Nat.le_succ _)
  have hP := retWeight_le_poly (N := N) hG0 hGB Z
  have hP0 : 0 ≤ retWeight N Gp Z := (Comparison.weightP_pos hG0 _).le
  have hd := (hasFDerivAt_retWeight (N := N) hG hG0 Z).mul hH.hasFDerivAt
  rw [show (fun Z' => retWeight N Gp Z' * H Z') = retWeight N Gp * H from rfl, hd.fderiv]
  set X := retWeight N Gp Z • fderiv ℝ (logWeight N Gp) Z
  have hfd : fderiv ℝ (retWeight N Gp) Z = X := (hasFDerivAt_retWeight (N := N) hG hG0 Z).fderiv
  have hA : ‖X‖ ≤ C1 * (1 + ‖Z‖) ^ (16 * k + 1) := by rw [← hfd]; exact h1 Z
  have hn := norm_add_le (retWeight N Gp Z • fderiv ℝ H Z) (H Z • X)
  have ha : ‖retWeight N Gp Z • fderiv ℝ H Z‖ = retWeight N Gp Z * ‖fderiv ℝ H Z‖ := by
    rw [norm_smul, Real.norm_of_nonneg hP0]
  have hb : ‖H Z • X‖ = |H Z| * ‖X‖ := by rw [norm_smul, Real.norm_eq_abs]
  have hB : retWeight N Gp Z * ‖fderiv ℝ H Z‖ ≤ A * (1 + ‖Z‖) ^ (16 * k + 1) * ‖fderiv ℝ H Z‖ :=
    mul_le_mul_of_nonneg_right (hP.trans (mul_le_mul_of_nonneg_left hpow (by positivity)))
      (norm_nonneg _)
  have hC : |H Z| * ‖X‖ ≤ |H Z| * (C1 * (1 + ‖Z‖) ^ (16 * k + 1)) :=
    mul_le_mul_of_nonneg_left hA (abs_nonneg _)
  have hy : 0 ≤ (1 + ‖Z‖) ^ (16 * k + 1) := by positivity
  have hA0 : (0 : ℝ) ≤ A := by positivity
  have u0 := abs_nonneg (H Z)
  have u00 := norm_nonneg (fderiv ℝ H Z)
  have u1 := mul_nonneg hC1 hy
  have u2 := mul_nonneg hA0 hy
  rw [ha, hb] at hn
  nlinarith

end GradWeight

end TerminalFieldCoulomb.Hierarchy
