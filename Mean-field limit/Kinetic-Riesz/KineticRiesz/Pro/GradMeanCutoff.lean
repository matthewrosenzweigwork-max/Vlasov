module

public import KineticRiesz.Impl.LaneAG.G8P0Lipschitz
public import KineticRiesz.Impl.LaneC.PropGradientInterQEndU
public import KineticRiesz.Impl.LaneC.PropGradientSquare

/-!
# Second-range mean, support of the regularized score

The G8 statement quantifies over all positive b. At and above 1 the
length witness places the argument of the cutoff in its zero set.
The score, the full pair integrand and the exterior second moment then vanish.
-/

set_option autoImplicit false

@[expose] public section
noncomputable section

namespace KineticRiesz.Pro.GradMean

open MeasureTheory Set Metric KineticRiesz KineticRiesz.LaneC.Sec2 KineticRiesz.Exponents
open KineticRiesz.Impl.LaneC.ShiftsAux KineticRiesz.Impl.LaneC.PropGradientAux
open KineticRiesz.Impl.LaneB.Vacuum KineticRiesz.Impl.LaneAG
open scoped ENNReal NNReal InnerProductSpace

variable {d : ℕ} {K : Pos d → Pos d} {s CK : ℝ} {w f₀ : Phase d → ℝ} {T : ℝ≥0} {f : ℝ → Phase d → ℝ}
  {Φ : ℝ → Phase d → Phase d} {Zf : Icc (0 : ℝ) T → Icc (0 : ℝ) T → Phase d → Phase d}
  {a₀ : Phase d → ℝ} {C₀ : ℝ} {ψ : ℝ → ℝ}

theorem cutoff_zero (hψ : IsScoreCutoff ψ) (ha₀ : IsLengthWitness w f₀ a₀ C₀)
    {b : ℝ} (hb : 1 ≤ b) (u : ℝ) (z : Phase d) :
    ψ (aAt a₀ Zf u z / b) = 0 := by
  have ha : aAt a₀ Zf u z ∈ Icc (0 : ℝ) 1 := ha₀.2.1 _
  have hb0 := zero_lt_one.trans_le hb
  exact hψ.2.2.1 _ ⟨div_nonneg ha.1 hb0.le, (div_le_one hb0).2 (ha.2.trans hb)⟩

theorem score_min (hψ : IsScoreCutoff ψ) (ha₀ : IsLengthWitness w f₀ a₀ C₀)
    (b u : ℝ) : regScore ψ b (aAt a₀ Zf u) (f u) =
    regScore ψ (min b 1) (aAt a₀ Zf u) (f u) := by
  rcases le_total b 1 with hb | hb
  · rw [min_eq_left hb]
  rw [min_eq_right hb]
  funext z
  unfold regScore
  rw [cutoff_zero hψ ha₀ hb, cutoff_zero hψ ha₀ le_rfl]

theorem pair_zero (hψ : IsScoreCutoff ψ) (ha₀ : IsLengthWitness w f₀ a₀ C₀)
    {χ : Pos d → ℝ} {r₀ M δ H α r b h u₀ t ζ : ℝ} (hb : 1 ≤ b)
    {N : ℕ} {keep : Finset (Fin N)} {ξ : ℝ → ℝ} {P : ℝ → Phase d → Pos d →L[ℝ] Pos d}
    {Achoice scoreAt orient : Bool} {I₂ : Finset (Fin N)} {Y : Config d N} {i j : Fin N} :
    qPair K χ ψ r₀ M δ H α r b h u₀ t ζ f a₀ Zf keep ξ P Achoice scoreAt orient I₂ Y i j = 0 := by
  simp only [qPair, qIntegrand, cutoff_zero hψ ha₀ hb, zero_smul, inner_zero_left,
    mul_zero, intervalIntegral.integral_zero]

theorem mean_square_zero (hψ : IsScoreCutoff ψ) (ha₀ : IsLengthWitness w f₀ a₀ C₀)
    {χ : Pos d → ℝ} {r₀ M δ H α r b h u₀ t ζ : ℝ} (hb : 1 ≤ b)
    {N : ℕ} {keep : Finset (Fin N)} {ξ : ℝ → ℝ} {P : ℝ → Phase d → Pos d →L[ℝ] Pos d}
    {Achoice scoreAt orient : Bool} {I₂ : Finset (Fin N)} {p q : Fin N × Fin N} :
    (∫ Z, cmean (fun _ : Fin N => densAt f t) (pairSet p)
        (fun Y => qPair K χ ψ r₀ M δ H α r b h u₀ t ζ f a₀ Zf (keep \ pairSet q)
          ξ P Achoice scoreAt orient I₂ Y p.1 p.2) Z ^ 2 ∂densAtN f t N) = 0 := by
  simp only [cmean_eq, pair_zero hψ ha₀ hb, integral_zero, zero_pow (by decide : 2 ≠ 0)]

/-- Exact G8 right side in the large-parameter case. No conditions on the constants are needed. -/
theorem qasm_mean_le_large (hψ : IsScoreCutoff ψ) (ha₀ : IsLengthWitness w f₀ a₀ C₀)
    {χ : Pos d → ℝ} {r₀ M δ H e r b h u₀ t ζ : ℝ} (hb : 1 ≤ b)
    {N : ℕ} {keep : Finset (Fin N)} {ξ : ℝ → ℝ} {P : ℝ → Phase d → Pos d →L[ℝ] Pos d}
    {Achoice scoreAt orient : Bool} {I₂ : Finset (Fin N)} {p q : Fin N × Fin N}
    {C CA Cq K₀ : ℝ} :
    (∫ Z, cmean (fun _ : Fin N => densAt f t) (pairSet p)
        (fun Y => qPair K χ ψ r₀ M δ H (alpha d e) r b h u₀ t ζ f a₀ Zf (keep \ pairSet q)
          ξ P Achoice scoreAt orient I₂ Y p.1 p.2) Z ^ 2 ∂densAtN f t N) ≤
      (C * ((N : ℝ) - 1)⁻¹ * h^2 * r^(rho d e - 1) * ((N : ℝ)^(-(1/2 : ℝ)) * H^(-e)) *
        ((N : ℝ)^(-(1/2 : ℝ)) * H^(3/2 : ℝ) * M^(-(1 - xStar e)) + r * H^e)) ^ 2 +
      (h / ((N : ℝ) - 1) * (h * (Cq * b⁻¹ * (r^(-(1 + s + 1)) *
        afieldBndU CA K₀ δ H M (alpha d e) N)))) ^ 2 *
        (densAtN f t N {Y | ¬ GoodEvent 1 e r₀ δ H M Zf t keep Y}).toReal := by
  rw [mean_square_zero hψ ha₀ hb]
  exact add_nonneg (sq_nonneg _) (mul_nonneg (sq_nonneg _) ENNReal.toReal_nonneg)

/-- Extends the two unshifted marginal estimates uniformly to every positive b. -/
theorem marginal_lip (hψ : IsScoreCutoff ψ)
    (hd : 2 ≤ d) (hs : 0 ≤ s) (hK2 : ContDiffOn ℝ 2 K {0}ᶜ) (hKb : KernelBounds s CK K)
    (hr : EqRange d s) (hw : IsAdmissibleWeight w) (hf₀ : IsLengthAdmissible w f₀)
    (ha₀ : IsLengthWitness w f₀ a₀ C₀)
    (hT : ENNReal.ofReal T < vlasovTStar K w f₀) (hsol : IsWeightedCharSol K w f₀ T f Φ)
    (hZ : IsVlasovTwoTimeFlowOn K T (fun t : Icc (0 : ℝ) T => f t) Zf) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ b : ℝ, 0 < b → ∀ u ∈ Icc (0 : ℝ) T, ∀ x x' : Pos d,
      |(∫ v, f u (x, v)) - ∫ v, f u (x', v)| ≤ L * ‖x - x'‖ ∧
      ‖(∫ v, f u (x, v) • regScore ψ b (aAt a₀ Zf u) (f u) (x, v)) -
        ∫ v, f u (x', v) • regScore ψ b (aAt a₀ Zf u) (f u) (x', v)‖ ≤
        L * ‖x - x'‖ := by
  obtain ⟨L, hL, h⟩ := g8_p0_lipschitz hψ hd hs hK2 hKb hr hw hf₀ ha₀ hT hsol hZ
  refine ⟨L, hL, fun b hb u hu x x' => ?_⟩
  simp only [score_min (Zf := Zf) (f := f) hψ ha₀ b u]
  exact h _ ⟨lt_min hb zero_lt_one, min_le_right _ _⟩ u hu x x'

#print axioms qasm_mean_le_large
#print axioms marginal_lip

end KineticRiesz.Pro.GradMean
