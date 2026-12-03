import Mathlib
import TerminalFieldCoulomb.Hierarchy.NormFluxBridge
import TerminalFieldCoulomb.Hierarchy.NormAbsorb
import TerminalFieldCoulomb.Prescribed.MollifyVP

/-!
# Closing pieces of `eq:normineq` (`cmp_norm_ineq`, the corresponding source passage)

* `integral_rpow_weighted_pos`, `integral_markedMarginalCast_pos`, `normN_pos`: positivity
  `N(s) = ∫ (P_k H_k)^q > 0` (the corresponding source passage: "The densities have positive mass because the marks are
  positive"), for `G ≥ 0` with `∫ G > 0` and `w > 0`.
* `weightBracket_le_mollify`: the weight bracket constant `c_β = (8(2 + M_E²) + 64ν) k` with one
  `M_E` uniform over the mollifiers `ρ` (the `j`-uniform `sup|E_j|` of `vpField_mollify_C2`).
* `hasDerivAt_of_integral_identity`, `hasDerivAt_of_integral_identity_continuous`: an FTC bridge,
  so that the `L^q` identity in time-integrated form with an integrand continuous at `s` yields the
  derivative form `hd` of `norm_ineq_of_lq_identity`.
-/

namespace TerminalFieldCoulomb.Hierarchy

open MeasureTheory Set Function Filter Topology
open scoped ENNReal RealInnerProductSpace

/-! ### Positivity -/

section Positivity

variable {α : Type*} [MeasurableSpace α] {μ : Measure α}

theorem integral_rpow_weighted_pos {P H : α → ℝ} {q : ℝ} (hq : 0 < q) (hP : ∀ x, 0 < P x)
    (hH0 : ∀ x, 0 ≤ H x) (hint : Integrable (fun x => (P x * H x) ^ q) μ)
    (hmass : 0 < ∫ x, H x ∂μ) : 0 < ∫ x, (P x * H x) ^ q ∂μ := by
  have hHi : Integrable H μ := by
    by_contra h; rw [integral_undef h] at hmass; exact lt_irrefl _ hmass
  rw [integral_pos_iff_support_of_nonneg (fun x => hH0 x) hHi] at hmass
  rw [integral_pos_iff_support_of_nonneg
    (fun x => Real.rpow_nonneg (mul_nonneg (hP x).le (hH0 x)) _) hint]
  convert hmass using 2
  ext x
  simp only [mem_support, ne_eq]
  rw [Real.rpow_eq_zero (mul_nonneg (hP x).le (hH0 x)) hq.ne', mul_eq_zero]
  simp [(hP x).ne']

end Positivity

/-- **The marked marginal has positive mass** (the corresponding source passage): `∫ H_k = ∫ G ∏_{j>k} w(z_j) > 0` for
`G ≥ 0` integrable with `∫ G > 0` and `w > 0` bounded measurable. -/
theorem integral_markedMarginalCast_pos {N : ℕ} (k m : ℕ) (h : k + m = N)
    {G : Existence.PS N → ℝ} (hG : Measurable G) (hGi : Integrable G) (hG0 : ∀ z, 0 ≤ G z)
    (hGpos : 0 < ∫ z, G z) {w : Phase1 → ℝ} (hw : Measurable w) (hwpos : ∀ z, 0 < w z) {B : ℝ}
    (hwB : ∀ z, |w z| ≤ B) :
    0 < ∫ Z, markedMarginalCast k m h G w Z := by
  subst h
  have e := integral_mul_markedMarginal k m (G := fun z => G (castPS rfl z)) hG hGi hw hwB
    (φ := fun _ => 1) measurable_const (c := 1) (fun _ => by simp)
  simp only [one_mul] at e
  unfold markedMarginalCast
  simp only [castPS_rfl] at e ⊢
  rw [e]
  set g : Existence.PS (k + m) → ℝ := fun z => G z * ∏ j, w ((markSplit k m z).2 j)
  have hgm : Measurable g := hG.mul (Finset.measurable_prod _ fun j _ =>
    hw.comp ((measurable_pi_apply j).comp (measurable_snd.comp (markSplit k m).measurable)))
  have hgi : Integrable g := by
    refine (hGi.mul_const (B ^ m)).mono' hgm.aestronglyMeasurable (ae_of_all _ fun z => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hG0 z)]
    exact mul_le_mul_of_nonneg_left (abs_prod_mark_le hwB _) (hG0 z)
  have hGi' : Integrable G := hGi
  rw [integral_pos_iff_support_of_nonneg hG0 hGi'] at hGpos
  rw [integral_pos_iff_support_of_nonneg
    (fun z => mul_nonneg (hG0 z) (Finset.prod_nonneg fun j _ => (hwpos _).le)) hgi]
  convert hGpos using 2
  ext z
  simp only [mem_support, ne_eq, mul_eq_zero, not_or]
  simp [Finset.prod_ne_zero_iff, (hwpos _).ne']

/-- **`N(s) = ∫ (P_k H_k)^q > 0`** (the corresponding source passage) on the marked carrier. -/
theorem normN_pos {Np : ℕ} {Gp : Space → ℝ} (hGp0 : ∀ x, 0 ≤ Gp x) {N : ℕ} (k m : ℕ)
    (h : k + m = N) {G : Existence.PS N → ℝ} (hG : Measurable G) (hGi : Integrable G)
    (hG0 : ∀ z, 0 ≤ G z) (hGpos : 0 < ∫ z, G z) {w : Phase1 → ℝ} (hw : Measurable w)
    (hwpos : ∀ z, 0 < w z) {B : ℝ} (hwB : ∀ z, |w z| ≤ B) {q : ℝ} (hq : 0 < q)
    (hint : Integrable fun Z => (retWeight Np Gp Z * markedMarginalCast k m h G w Z) ^ q) :
    0 < ∫ Z, (retWeight Np Gp Z * markedMarginalCast k m h G w Z) ^ q :=
  integral_rpow_weighted_pos hq (fun _ => Comparison.weightP_pos hGp0 _)
    (markedMarginal_nonneg k m (fun _ => hG0 _) fun z => (hwpos z).le) hint
    (integral_markedMarginalCast_pos k m h hG hGi hG0 hGpos hw hwpos hwB)

/-! ### The weight-bracket constant, uniform in the mollification -/

open Prescribed Potential Glassey in
/-- **`c_β` uniform in `j`** (the corresponding source passage, the corresponding source passage): for the VP field of `vpField_mollify_C2`, one
`M_E ≥ 0` serves every admissible mollifier `ρ`, every time and every level:
`𝓛_k φ + ν|∇_Vφ|² − ν(1 − 2/q)Δ_Vφ ≤ (8(2 + M_E²) + 64ν) k` with `E = ρ * E^{clamp}`. -/
theorem weightBracket_le_mollify {ψ : Space → ℝ} (hψ : IsRadialMollifier ψ) {ζ a : ℝ}
    (hζ : 0 < ζ) (hζa : ζ < a) {T : ℝ} (hT : 0 ≤ T) {f₀ : Phase → ℝ} {f : ℝ → Phase → ℝ}
    (hf : IsC1VlasovPoissonSolution 1 f₀ f) (hfs : HasLocallyBoundedSupport f) :
    ∃ ME : ℝ, 0 ≤ ME ∧ ∀ ρ : Space → ℝ, ContDiff ℝ 1 ρ → HasCompactSupport ρ →
      (∀ y, 0 ≤ ρ y) → ∫ y, ρ y = 1 → ∀ (N k : ℕ) (s ν q : ℝ), 0 ≤ ν → 2 ≤ q →
        ∀ Z : Fin k → Phase1,
          fderiv ℝ (logWeight N (fun x => potentialSmooth ψ ζ x - potentialSmooth ψ a x)) Z
              (retField ψ ζ a N (spaceMollify ρ (clampField 1 f T)) s Z) +
            ν * ∑ i, ‖(fderiv ℝ (logWeight N
              (fun x => potentialSmooth ψ ζ x - potentialSmooth ψ a x)) Z).comp (vIn i)‖ ^ 2 -
            ν * (1 - 2 / q) * ∑ i, ∑ c, fderiv ℝ (fderiv ℝ (logWeight N
              (fun x => potentialSmooth ψ ζ x - potentialSmooth ψ a x))) Z
                (Pi.single i (velUnit1 c)) (Pi.single i (velUnit1 c)) ≤
          (8 * (2 + ME ^ 2) + 64 * ν) * k := by
  obtain ⟨DE, M, B, hM0, -, -, -, -, -, hmol⟩ := vpField_mollify_C2 hT hf hfs
  obtain ⟨hG, hGK, hG0, hodd⟩ := zetaPotential_weight_hyp hψ hζ hζa
  refine ⟨M, hM0, fun ρ hρ hρc hρ0 hρ1 N k s ν q hν hq Z => ?_⟩
  exact weightBracket_le hG hGK hG0 hodd (s := s) (fun x => (hmol ρ hρ hρc hρ0 hρ1).2.1 s x)
    hν hq Z

/-! ### FTC bridge -/

/-- **From the time-integrated identity to the derivative form** (FTC): if near `s`,
`N(t) = N(s₀) + ∫_{s₀}^t q R`, with `q R` interval integrable, strongly measurable near `s` and
continuous at `s`, then `N'(s) = q R(s)` (the hypothesis `hd` of `norm_ineq_of_lq_identity`). -/
theorem hasDerivAt_of_integral_identity {N R : ℝ → ℝ} {q s₀ s : ℝ}
    (hN : ∀ᶠ t in 𝓝 s, N t = N s₀ + ∫ u in s₀..t, q * R u)
    (hi : IntervalIntegrable (fun u => q * R u) volume s₀ s)
    (hm : StronglyMeasurableAtFilter (fun u => q * R u) (𝓝 s))
    (hc : ContinuousAt (fun u => q * R u) s) :
    HasDerivAt N (q * R s) s := by
  have h := (intervalIntegral.integral_hasDerivAt_right hi hm hc).const_add (N s₀)
  exact h.congr_of_eventuallyEq hN

/-- The FTC bridge for an integrand continuous everywhere. -/
theorem hasDerivAt_of_integral_identity_continuous {N R : ℝ → ℝ} {q s₀ : ℝ}
    (hR : Continuous R) (hN : ∀ t, N t = N s₀ + ∫ u in s₀..t, q * R u) (s : ℝ) :
    HasDerivAt N (q * R s) s :=
  hasDerivAt_of_integral_identity (Eventually.of_forall hN)
    ((continuous_const.mul hR).intervalIntegrable _ _)
    ((continuous_const.mul hR).stronglyMeasurableAtFilter _ _) (continuous_const.mul hR).continuousAt

end TerminalFieldCoulomb.Hierarchy
