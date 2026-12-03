import Mathlib
import TerminalFieldCoulomb.Hierarchy.AuxMarkedMarginal
import TerminalFieldCoulomb.Hierarchy.AuxMarginalDensity
import TerminalFieldCoulomb.Potential.PresKernelIntegrals

/-!
# `marked_zero` (supporting estimate, manuscript the corresponding source passage: `eq:marked`, `eq:zero`)

Built on the registered `markedMarginal` and `zetaAux_markedMarginal` (eq:marked).

* `markedMarginal_full`: `H_N = G_N` (`m = 0`, the corresponding source passage): with no omitted label the marked marginal
  is `G` itself.
* `expMark_measurable_bounded`: the mark `w(z) = Z⁻¹ exp(d K_a^ℓ(x - y))` is measurable and bounded,
  since `K_a` is bounded at fixed `a`.
* `prod_expMark`: `∏_{j} w(z_j) = Z^{-m} exp(d ∑_j K_a^ℓ(x - x_j))`.
* `marked_zero`: `eq:zero`: `H_0(t) = Z^{-N} E_aux exp(d ∑_j K_a^ℓ(x - X_j(t)))`, where `H_0` is
  `markedMarginal 0 N G_N w` evaluated at the unique point of `(Fin 0 → Space × Space)`.

Here `N = 0 + m` (the registered `markedMarginal k m` has `N = k + m`); the labels are the labels
`Fin.natAdd 0 j`, `j : Fin m`, of `PS (0 + m)` (`Fin.natAdd 0 j = Fin.cast _ j`). For a general
`k ≤ N` a consumer writes `obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk`. The normalizer `Z` is an
arbitrary real number in this layer (it is the `Z` of the tests at the application).
-/

namespace TerminalFieldCoulomb.Hierarchy

open Set Function Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal
open TerminalFieldCoulomb.Potential TerminalFieldCoulomb.Existence TerminalFieldCoulomb.Glassey

/-- The mark of `eq:zero`: `w(y, v) = Z⁻¹ exp(d K_a^ℓ(x - y))`. -/
noncomputable def expMark (χ : Space → ℝ) (a : ℝ) (x : Space) (ℓ : Fin 3) (d Zc : ℝ)
    (z : Phase1) : ℝ :=
  Zc⁻¹ * Real.exp (d * kernelComponent χ a x ℓ z.1)

/-- `H_N = G_N` (the corresponding source passage): no omitted labels. -/
theorem markedMarginal_full (k : ℕ) (G : PS (k + 0) → ℝ) (w : Phase1 → ℝ)
    (Zk : Fin k → Phase1) :
    markedMarginal k 0 G w Zk = G ((markSplit k 0).symm (Zk, fun j => isEmptyElim j)) := by
  unfold markedMarginal
  have h : (volume : Measure (Fin 0 → Phase1)) = Measure.dirac (fun j => isEmptyElim j) := by
    rw [volume_pi]; exact Measure.pi_of_empty _ _
  rw [h, integral_dirac]
  simp

theorem expMark_measurable_bounded {χ : Space → ℝ} (hχ : IsRadialMollifier χ) {a : ℝ} (ha : 0 < a)
    (x : Space) (ℓ : Fin 3) (d Zc : ℝ) :
    Measurable (expMark χ a x ℓ d Zc) ∧ ∃ B : ℝ, ∀ z, |expMark χ a x ℓ d Zc z| ≤ B := by
  obtain ⟨C₀, hC₀0, hC₀⟩ := hχ.exists_bound_kernelSmooth_zero
  have hc : Continuous (kernelComponent χ a x ℓ) := (hχ.contDiff_kernelComponent ha x ℓ).continuous
  refine ⟨?_, |Zc⁻¹| * Real.exp (|d| * (C₀ * (a ^ 2)⁻¹)), fun z => ?_⟩
  · unfold expMark
    exact (measurable_const.mul (Real.measurable_exp.comp
      (measurable_const.mul (hc.measurable.comp measurable_fst))))
  · unfold expMark
    rw [abs_mul, abs_of_pos (Real.exp_pos _)]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (abs_nonneg _)
    have h1 : |kernelComponent χ a x ℓ z.1| ≤ C₀ * (a ^ 2)⁻¹ := by
      have h' : |kernelComponent χ a x ℓ z.1| ≤ ‖kernelSmooth χ a (x - z.1)‖ := by
        simpa [kernelComponent, Real.norm_eq_abs] using
          PiLp.norm_apply_le (kernelSmooth χ a (x - z.1)) ℓ
      refine h'.trans ((hC₀ a ha _).trans (mul_le_mul_of_nonneg_left ?_ hC₀0))
      exact inv_anti₀ (by positivity) (pow_le_pow_left₀ ha.le (le_max_right _ _) 2)
    calc d * kernelComponent χ a x ℓ z.1 ≤ |d * kernelComponent χ a x ℓ z.1| := le_abs_self _
      _ = |d| * |kernelComponent χ a x ℓ z.1| := abs_mul _ _
      _ ≤ |d| * (C₀ * (a ^ 2)⁻¹) := mul_le_mul_of_nonneg_left h1 (abs_nonneg d)

theorem prod_expMark (χ : Space → ℝ) (a : ℝ) (x : Space) (ℓ : Fin 3) (d Zc : ℝ) {m : ℕ}
    (X : Fin m → Phase1) :
    ∏ j, expMark χ a x ℓ d Zc (X j) =
      (Zc⁻¹) ^ m * Real.exp (d * ∑ j, kernelComponent χ a x ℓ (X j).1) := by
  unfold expMark
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    ← Real.exp_sum, Finset.mul_sum]

/-- The position of the `j`-th of the last `m` labels of a configuration of `0 + m` particles. -/
noncomputable def markPos {m : ℕ} (z : PS (0 + m)) (j : Fin m) : Space :=
  ((markSplit 0 m z).2 j).1

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ mΩ}
  {ψ : Space → ℝ} {ξ : ℝ → ℝ}

/-- **`marked_zero`** (the corresponding source passage, `eq:zero`): for `N = 0 + m`, the level-zero marked marginal of the
auxiliary density is `Z^{-N}` times the auxiliary expectation of `exp(d ∑_j K_a^ℓ(x - X_j(t)))`. -/
theorem marked_zero [IsProbabilityMeasure P] (m : ℕ)
    {W W' : ℝ≥0 → Ω → Fin (0 + m) × Fin 3 → ℝ}
    (hW' : HRS.IsBrownianFiltration P ℱ W') (hae : ∀ᵐ ω ∂P, ∀ t, W' t ω = W t ω)
    (hψ : IsRadialMollifier ψ) (hξ : IsClipProfile ξ) {ζ a : ℝ} (hζ : 0 < ζ) (ha : 0 < a)
    {b : ℝ → ℝ} (hb : Continuous b) (hbpos : ∀ s, 0 < b s) {E : ℝ → Space → Space}
    {DE : ℝ → Space → Space →L[ℝ] Space} (hE : IsC1SpaceField E DE) {ME : ℝ}
    (hEM : ∀ s x, ‖E s x‖ ≤ ME) {ν : ℝ} {Y₀ : Ω → PS (0 + m)}
    (hY₀ : ∀ t : ℝ, Measurable[ℱ t] Y₀) {Y : ℝ → Ω → PS (0 + m)}
    (hY : HRS.IsAdditiveSDESolution P ℱ W (zetaAuxDrift ψ ξ ζ a b E (0 + m)) (noiseVec (0 + m) ν)
      Y₀ (fun _ => ⊤) Y)
    {G₀ : PS (0 + m) → ℝ} (hG₀m : Measurable G₀) (hG₀0 : ∀ y, 0 ≤ G₀ y) {M₀ : ℝ}
    (hG₀M : ∀ y, G₀ y ≤ M₀) {R : ℝ} (hR : 0 ≤ R) (hsupp : ∀ y, G₀ y ≠ 0 → ‖y‖ ≤ R)
    (hlaw : P.map Y₀ = volume.withDensity fun y => ENNReal.ofReal (G₀ y))
    {t : ℝ} (ht : 0 ≤ t) (Ψ : Ω → PS (0 + m) ≃ₜ PS (0 + m))
    (hΨ : ∀ ω y, Ψ ω (HRS.picardLim (zetaAuxDrift ψ ξ ζ a b E (0 + m)) (noiseVec (0 + m) ν)
      (fun s => W' s ω) y t) = y)
    (hΨμ : ∀ ω, MeasurePreserving (Ψ ω) volume volume)
    (hjm : Measurable fun p : Ω × PS (0 + m) => Ψ p.1 p.2)
    {χ : Space → ℝ} (hχ : IsRadialMollifier χ) (x : Space) (ℓ : Fin 3) (d Zc : ℝ) :
    markedMarginal 0 m (fun z => ∫ ω, G₀ (Ψ ω z) ∂P) (expMark χ a x ℓ d Zc)
        (fun j => isEmptyElim j) =
      (Zc⁻¹) ^ m * ∫ ω, Real.exp (d * ∑ j : Fin m,
        kernelComponent χ a x ℓ (markPos (Y t ω) j)) ∂P := by
  obtain ⟨hwm, B, hwB⟩ := expMark_measurable_bounded hχ ha x ℓ d Zc
  obtain ⟨-, -, h3⟩ := zetaAux_markedMarginal 0 m hW' hae hψ hξ hζ ha hb hbpos hE hEM hY₀ hY
    hG₀m hG₀0 hG₀M hR hsupp hlaw ht Ψ hΨ hΨμ hjm hwm hwB
  have h := h3 (fun _ => 1) measurable_const ⟨1, fun _ => by simp⟩
  have hv : (volume : Measure (Fin 0 → Phase1)) = Measure.dirac (fun j => isEmptyElim j) := by
    rw [volume_pi]; exact Measure.pi_of_empty _ _
  rw [hv, integral_dirac] at h
  simp only [one_mul] at h
  rw [h, ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
  simp only
  rw [prod_expMark]
  rfl

end TerminalFieldCoulomb.Hierarchy
