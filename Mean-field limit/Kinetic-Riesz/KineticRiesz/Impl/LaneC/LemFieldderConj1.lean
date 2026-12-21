module

public import KineticRiesz.Impl.LaneC.LemFieldderEshiftI
public import KineticRiesz.Frozen.LaneC.Sec2.DensAtN

/-!
# lem:fieldder, conjunct 1 (assembled)

Consumer: the provider `lem_fieldder`, first conjunct. For `P = U` (second range) or `P = E(u)/τ`
(third range): `P_t`-a.e., for every `k`, `v ↦ P(Z with v_k = v)` is differentiable at `v_k`.
-/

set_option autoImplicit false

public section

open Set Filter Topology MeasureTheory
open scoped NNReal ENNReal

namespace KineticRiesz.Impl.LaneC.LemFieldderAux

open KineticRiesz KineticRiesz.LaneC.Sec2

variable {d : ℕ}

theorem densAt_sigmaFinite (f : ℝ → Phase d → ℝ) (t : ℝ) : SigmaFinite (densAt f t) := by
  unfold densAt; infer_instance

theorem densAt_ac (f : ℝ → Phase d → ℝ) (t : ℝ) : densAt f t ≪ volume := by
  unfold densAt; exact withDensity_absolutelyContinuous _ _

/-- Conjunct 1 of lem:fieldder, for either range (the condition `cond` selects the range). -/
theorem fieldder_conj1 (hd : 2 ≤ d) {K : Pos d → Pos d} {χ : Pos d → ℝ}
    {s CK : ℝ} (hs : 0 ≤ s) (hK2 : ContDiffOn ℝ 2 K {0}ᶜ) (hKb : KernelBounds s CK K)
    (hr : EqRange d s) (hχ : IsRadialCutoff χ) {w f₀ : Phase d → ℝ} (hw : IsAdmissibleWeight w)
    {T : ℝ≥0} {f : ℝ → Phase d → ℝ} {Φ : ℝ → Phase d → Phase d}
    (hf₀ : IsLengthAdmissible w f₀) (hsol : IsWeightedCharSol K w f₀ T f Φ)
    {Zf : Icc (0 : ℝ) T → Icc (0 : ℝ) T → Phase d → Phase d}
    (hZ : IsVlasovTwoTimeFlowOn K T (fun t : Icc (0 : ℝ) T => f t) Zf)
    {r₀ M : ℝ} (hr₀ : 0 < r₀) (hM : 0 < M) (δ H α : ℝ) {N : ℕ}
    (src : Finset (Fin N)) (i j : Fin N) {t u : ℝ}
    (ht : t ∈ Icc 0 (T : ℝ)) (hu : u ∈ Icc 0 (T : ℝ)) (cond : Prop) [Decidable cond]
    (hH : cond → 0 ≤ H) :
    ∀ᵐ Z ∂(densAtN f t N), ∀ k : Fin N, DifferentiableAt ℝ (fun v : Pos d =>
      if cond then Ushift K χ r₀ M δ H α f Zf src (Function.update Z k ((Z k).1, v)) i j t
      else (t - u)⁻¹ • Eshift K χ r₀ M δ H α f Zf src (Function.update Z k ((Z k).1, v)) i j t u)
      (Z k).2 := by
  by_cases hc : cond
  · simp only [hc, ↓reduceIte]
    exact Eventually.of_forall fun Z k => Ushift_differentiableAt hd hs hK2 hKb hr hχ hw hf₀ hsol
      hZ hr₀ hM δ (hH hc) α src Z i j k ht _
  · simp only [hc, ↓reduceIte]
    rw [ae_all_iff]
    intro k
    by_cases hk : k = i
    · subst hk
      haveI := densAt_sigmaFinite f t
      exact Eshift_ae_differentiableAt_self hd hs hK2 hKb hr hχ hw hf₀ hsol hZ hr₀ hM δ H α src k
        j ht hu (t - u)⁻¹ (densAt f t) (densAt_ac f t)
    · exact Eventually.of_forall fun Z => Eshift_differentiableAt_ne hd hs hK2 hKb hr hχ hw hf₀
        hsol hZ hr₀ hM δ H α src Z i j k hk ht hu (t - u)⁻¹ _

end KineticRiesz.Impl.LaneC.LemFieldderAux
