import Mathlib
import TerminalFieldCoulomb.Cube.PathWeightRegular

/-!
# Path potential and moments of the path-weighted density (`cube_smooth_regularity`, the corresponding source passage/the corresponding source passage)

* `pathPotential` (the corresponding source passage): the scalar potential `V(σ, y) = ∑ⱼ cⱼ(σ, y) · ∇_v u(σ, zⱼ)` of the
  path weight `exp[-d ∫₀ˢ V(σ, Z(σ)) dσ]`, with `cⱼ = clipTerm` (`eq:aux`'s clip compensator) and
  `∇_v u · c = Du (0, c)` for a function `u(σ) : Phase1 → ℝ` of position and velocity.
* `pathWeightedDens_nonneg`, `abs_pathAction_le`, `pathWeightedDens_polyWeight`: the density is
  nonnegative, the weight is bounded by `exp(|d| c₀ T)`, and `F_N(t)` has bounded polynomial-weighted
  mass uniformly in `t ∈ [0, T]` (domination by the unweighted transported density).
-/

set_option linter.unusedSectionVars false

namespace TerminalFieldCoulomb.Hierarchy

open Set Function Filter Topology MeasureTheory ProbabilityTheory Metric
open scoped NNReal ENNReal
open TerminalFieldCoulomb.Potential TerminalFieldCoulomb.Existence TerminalFieldCoulomb.Glassey

section DensityMoments

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ mΩ}
  {ψ : Space → ℝ} {ξ : ℝ → ℝ}

/-- The path weight is bounded: `|pathAction| ≤ T c₀` when `|V| ≤ c₀` on `[0, T]`. -/
theorem abs_pathAction_le {N : ℕ} (b : ℝ → PS N → PS N) (σn : Fin N × Fin 3 → PS N)
    {V : ℝ → PS N → ℝ} {T c₀ : ℝ} (hV0 : ∀ σ ∈ Icc 0 T, ∀ y, |V σ y| ≤ c₀)
    (w : ℝ≥0 → Fin N × Fin 3 → ℝ) {s : ℝ} (hs : s ∈ Icc 0 T) (y : PS N) :
    |pathAction b σn V w s y| ≤ c₀ * T := by
  have hc₀ : 0 ≤ c₀ := (abs_nonneg _).trans (hV0 0 ⟨le_rfl, hs.1.trans hs.2⟩ y)
  unfold pathAction
  have := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := s)
    (f := fun σ => V σ (HRS.picardLim b σn w y σ)) (C := c₀) (fun σ hσ => by
      rw [Set.uIoc_of_le hs.1] at hσ
      simpa [Real.norm_eq_abs] using hV0 σ ⟨hσ.1.le, hσ.2.trans hs.2⟩ _)
  rw [Real.norm_eq_abs, sub_zero, abs_of_nonneg hs.1] at this
  exact this.trans (mul_le_mul_of_nonneg_left hs.2 hc₀)

/-- **Polynomial moments of the path-weighted endpoint density `F_N(t)`** (the corresponding source passage: "the translated
support boxes still give all polynomial moments needed for integration by parts"): the weight is
bounded by `exp(|d| c₀ T)`, so `F_N` is dominated by the unweighted transported density and the
registered `zetaAux_density_polyWeight_unif` applies. -/
theorem pathWeightedDens_polyWeight [IsProbabilityMeasure P] {N : ℕ}
    {W' : ℝ≥0 → Ω → Fin N × Fin 3 → ℝ} (hW' : HRS.IsBrownianFiltration P ℱ W')
    (hψ : IsRadialMollifier ψ) (hξ : IsClipProfile ξ) {ζ a : ℝ} (hζ : 0 < ζ) (ha : 0 < a)
    {b : ℝ → ℝ} (hb : Continuous b) (hbpos : ∀ s, 0 < b s) {E : ℝ → Space → Space}
    (hE : IsLipSpaceField E) {ME : ℝ} (hEM : ∀ s x, ‖E s x‖ ≤ ME) (ν : ℝ)
    {G₀ : PS N → ℝ} (hG₀m : Measurable G₀) {M₀ : ℝ} (hG₀M : ∀ y, |G₀ y| ≤ M₀) {R : ℝ}
    (hR : 0 ≤ R) (hsupp : ∀ y, G₀ y ≠ 0 → ‖y‖ ≤ R) (d : ℝ) {T : ℝ} (hT : 0 ≤ T)
    {V : ℝ → PS N → ℝ} {c₀ : ℝ}
    (hV0 : ∀ σ ∈ Icc 0 T, ∀ y, |V σ y| ≤ c₀) (p : ℕ) :
    ∃ C : ℝ, ∀ {t : ℝ}, t ∈ Icc 0 T → ∀ (Ψ : Ω → PS N ≃ₜ PS N),
      (∀ ω y, Ψ ω (HRS.picardLim (zetaAuxDrift ψ ξ ζ a b E N) (noiseVec N ν)
        (fun s => W' s ω) y t) = y) →
      (Measurable fun q : Ω × PS N => Ψ q.1 q.2) →
        ∫⁻ y, ENNReal.ofReal ((1 + ‖y‖) ^ p) * ‖pathWeightedDens P G₀ Ψ
          (zetaAuxDrift ψ ξ ζ a b E N) (noiseVec N ν) V W' d t y‖ₑ ≤ ENNReal.ofReal C := by
  obtain ⟨C₁, hC₁⟩ := zetaAux_density_polyWeight_unif (P := P) hW' hψ hξ hζ ha hb hbpos hE hEM ν
    (G₀ := fun y => |G₀ y|) hG₀m.abs (M₀ := M₀) (fun y => by simpa using hG₀M y) hR
    (fun y hy => hsupp y fun h => hy (by simp [h])) hT p
  have hc₀ : 0 ≤ c₀ := (abs_nonneg _).trans (hV0 0 ⟨le_rfl, hT⟩ 0)
  set Cw : ℝ := Real.exp (|d| * (c₀ * T)) with hCw
  have hCw0 : 0 < Cw := Real.exp_pos _
  refine ⟨Cw * C₁, fun {t} ht Ψ hΨ hjm => ?_⟩
  have hwt : ∀ ω y, |Real.exp (-d * pathAction (zetaAuxDrift ψ ξ ζ a b E N) (noiseVec N ν) V
      (fun s => W' s ω) t y)| ≤ Cw := fun ω y => by
    rw [abs_of_pos (Real.exp_pos _)]
    refine Real.exp_le_exp.2 ((le_abs_self _).trans ?_)
    rw [abs_mul, abs_neg]
    exact mul_le_mul_of_nonneg_left (abs_pathAction_le _ _ hV0 _ ht y) (abs_nonneg _)
  have hgm : ∀ y, Measurable fun ω => |G₀ (Ψ ω y)| := fun y =>
    (hG₀m.comp (hjm.comp (measurable_id.prodMk measurable_const))).abs
  have hgb : ∀ ω y, |G₀ (Ψ ω y)| ≤ M₀ := fun ω y => hG₀M _
  have hint : ∀ y, Integrable (fun ω => |G₀ (Ψ ω y)|) P := fun y =>
    Integrable.of_bound (hgm y).aestronglyMeasurable M₀ (Eventually.of_forall fun ω => by
      rw [Real.norm_eq_abs, abs_abs]; exact hgb ω y)
  have hpt : ∀ y, ‖pathWeightedDens P G₀ Ψ (zetaAuxDrift ψ ξ ζ a b E N) (noiseVec N ν) V W' d t y‖ₑ ≤
      ENNReal.ofReal Cw * ‖∫ ω, |G₀ (Ψ ω y)| ∂P‖ₑ := by
    intro y
    have h1 : ‖pathWeightedDens P G₀ Ψ (zetaAuxDrift ψ ξ ζ a b E N) (noiseVec N ν) V W' d t y‖ ≤
        Cw * ∫ ω, |G₀ (Ψ ω y)| ∂P := by
      unfold pathWeightedDens
      refine (norm_integral_le_integral_norm _).trans ?_
      rw [← integral_const_mul]
      refine integral_mono_of_nonneg (Eventually.of_forall fun ω => norm_nonneg _)
        ((hint y).const_mul Cw) (Eventually.of_forall fun ω => ?_)
      show ‖G₀ (Ψ ω y) * _‖ ≤ Cw * |G₀ (Ψ ω y)|
      rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, mul_comm Cw]
      exact mul_le_mul (le_of_eq rfl) (hwt ω (Ψ ω y)) (abs_nonneg _) (abs_nonneg _)
    have h0 : 0 ≤ ∫ ω, |G₀ (Ψ ω y)| ∂P := integral_nonneg fun ω => abs_nonneg _
    rw [← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_mul hCw0.le]
    exact ENNReal.ofReal_le_ofReal (h1.trans (by rw [Real.norm_eq_abs, abs_of_nonneg h0]))
  calc ∫⁻ y, ENNReal.ofReal ((1 + ‖y‖) ^ p) * ‖pathWeightedDens P G₀ Ψ
          (zetaAuxDrift ψ ξ ζ a b E N) (noiseVec N ν) V W' d t y‖ₑ
      ≤ ∫⁻ y, ENNReal.ofReal Cw * (ENNReal.ofReal ((1 + ‖y‖) ^ p) *
          ‖∫ ω, |G₀ (Ψ ω y)| ∂P‖ₑ) := by
        refine lintegral_mono fun y => ?_
        rw [mul_left_comm]
        gcongr
        exact hpt y
    _ = ENNReal.ofReal Cw * ∫⁻ y, ENNReal.ofReal ((1 + ‖y‖) ^ p) *
          ‖∫ ω, |G₀ (Ψ ω y)| ∂P‖ₑ := lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ ≤ ENNReal.ofReal Cw * ENNReal.ofReal C₁ := by
        gcongr
        exact hC₁ ht Ψ hΨ hjm
    _ = ENNReal.ofReal (Cw * C₁) := (ENNReal.ofReal_mul hCw0.le).symm

/-- **The path potential of the corresponding source passage**: `V(σ, y) = ∑ⱼ cⱼ(σ, y) · ∇_v u(σ, zⱼ)`, where `zⱼ = (xⱼ, vⱼ)`,
`cⱼ = clipTerm` is the clip compensator of the auxiliary dynamics and `∇_v u · c = Du(σ)(zⱼ)(0, c)`.
The path weight of the corresponding source passage is `exp(-d · pathAction … V)` with `d = ±ϑ/N`. -/
noncomputable def pathPotential (ψ : Space → ℝ) (ξ : ℝ → ℝ) (a : ℝ) (b : ℝ → ℝ)
    (E : ℝ → Space → Space) (N : ℕ) (u : ℝ → Phase1 → ℝ) (σ : ℝ) (y : PS N) : ℝ :=
  ∑ j, fderiv ℝ (u σ) (y.1 j, y.2 j) (0, clipTerm ψ ξ a b E N σ y.1 j)

/-- The path-weighted density is nonnegative for a nonnegative launch density. -/
theorem pathWeightedDens_nonneg {N : ℕ} (P : Measure Ω) {G₀ : PS N → ℝ} (hG₀0 : ∀ y, 0 ≤ G₀ y)
    (Ψ : Ω → PS N ≃ₜ PS N) (b : ℝ → PS N → PS N) (σn : Fin N × Fin 3 → PS N)
    (V : ℝ → PS N → ℝ) (W' : ℝ≥0 → Ω → Fin N × Fin 3 → ℝ) (d s : ℝ) (z : PS N) :
    0 ≤ pathWeightedDens P G₀ Ψ b σn V W' d s z :=
  integral_nonneg fun _ => mul_nonneg (hG₀0 _) (Real.exp_pos _).le

end DensityMoments

end TerminalFieldCoulomb.Hierarchy
