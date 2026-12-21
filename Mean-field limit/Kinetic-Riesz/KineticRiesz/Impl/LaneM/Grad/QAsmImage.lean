module

public import KineticRiesz.Impl.LaneM.Grad.QAsmSliceCov
public import KineticRiesz.Impl.LaneC.PropGradientHilbertHit

/-!
# prop:gradient G8, node B3: image-density bounds

Author M (Lane M); mirrors the proof of `single_hit` (`PropGradientHilbertHit`, staged) with a general nonnegative
function `g` of the position in place of a ball indicator, and E's `exists_eps_lintegral` slice-wise.

* `lintegral_comp_slicePhi_le` (B3a, generic): `∫⁻ G ∘ Φ ≤ 2 ∫⁻ G` for the slice shift `Φ(x, v) = (x, v + e x v)`, `e` slice-Lipschitz
  with a small constant (no differentiability, no weights).
* `image_density_flow` (B3b, carrier): `∫⁻ ω_t²(p) g(X_{u,t} p) dp ≤ C ∫⁻ g`, `u, t ∈ [0,T]`, uniformly.
-/

set_option autoImplicit false

public section
noncomputable section

namespace KineticRiesz.Impl.LaneM.Grad.QAsmImage

open MeasureTheory Set KineticRiesz KineticRiesz.LaneC.Sec2
open KineticRiesz.Impl.LaneC.PropGradientAux KineticRiesz.Impl.LaneC.ShiftsAux
open KineticRiesz.Impl.LaneM.Grad.QAsmSliceCov
open scoped NNReal ENNReal

variable {d : ℕ}

/-- **B3a.** `∫⁻ G (Φ z) dz ≤ 2 ∫⁻ G` for `Φ = slicePhi e`, slice-wise (E's `exists_eps_lintegral`) and Tonelli. -/
theorem lintegral_comp_slicePhi_le :
    ∃ ε₀ : ℝ≥0, 0 < ε₀ ∧ ε₀ < 1 ∧ ∀ (e : Pos d → Pos d → Pos d) (ε : ℝ≥0),
      Continuous (Function.uncurry e) → (∀ x, LipschitzWith ε (e x)) → ε ≤ ε₀ →
      ∀ G : Phase d → ℝ≥0∞, Measurable G →
        ∫⁻ z, G (slicePhi e z) ≤ 2 * ∫⁻ z, G z := by
  obtain ⟨ε₀, h0, h1, hl⟩ := exists_eps_lintegral (volume : Measure (Pos d)) (E := Pos d)
  refine ⟨ε₀, h0, h1, fun e ε hc he hε G hG => ?_⟩
  have hvol : (volume : Measure (Phase d)) = (volume : Measure (Pos d)).prod volume :=
    Measure.volume_eq_prod _ _
  have hGΦ : Measurable fun z => G (slicePhi e z) := hG.comp (measurable_slicePhi hc)
  rw [hvol, lintegral_prod _ hGΦ.aemeasurable, lintegral_prod _ hG.aemeasurable,
    ← lintegral_const_mul' _ _ (by norm_num : (2 : ℝ≥0∞) ≠ ⊤)]
  refine lintegral_mono fun x => ?_
  have hGx : Measurable fun v : Pos d => G (x, v) := hG.comp measurable_prodMk_left
  exact (hl (e x) ε (he x) hε _ hGx).1

section Flow

variable {K : Pos d → Pos d} {s CK : ℝ} {w f₀ : Phase d → ℝ} {T : ℝ≥0} {f : ℝ → Phase d → ℝ}
  {Φ : ℝ → Phase d → Phase d} {Zf : Icc (0 : ℝ) T → Icc (0 : ℝ) T → Phase d → Phase d}

/-- **B3b.** The push-forward of `ω_t² dp` under the position `X_{u,t}` has a bounded density. -/
theorem image_density_flow (hd : 2 ≤ d) (hK2 : ContDiffOn ℝ 2 K {0}ᶜ) (hs : 0 ≤ s)
    (hKb : KernelBounds s CK K) (hr : EqRange d s) (hw : IsAdmissibleWeight w)
    (hsol : IsWeightedCharSol K w f₀ T f Φ)
    (hZ : IsVlasovTwoTimeFlowOn K T (fun t : Icc (0 : ℝ) T => f t) Zf) :
    ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ u ∈ Icc (0 : ℝ) T, ∀ t ∈ Icc (0 : ℝ) T, ∀ g : Pos d → ℝ≥0∞, Measurable g →
      ∫⁻ p, ENNReal.ofReal (shearWeight w t p) * g ((flowAt Zf u t p).1) ≤ C * ∫⁻ x, g x := by
  obtain ⟨Cw, hCw, hCwle⟩ := shearWeight_flowAt_le hd hK2 hs hKb hr hw hsol hZ
  obtain ⟨Kc, hKc, hKcle⟩ := lintegral_flowAt_le hd hK2 hs hKb hr hw hsol hZ
  obtain ⟨Msh, hMsh, hpos⟩ := lintegral_pos_shearWeight_le hd hw
  refine ⟨ENNReal.ofReal Cw * (Kc * Msh), ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (ENNReal.mul_ne_top hKc hMsh), fun u hu t ht g hg => ?_⟩
  set G : Phase d → ℝ≥0∞ := fun z => g z.1 * ENNReal.ofReal (shearWeight w u z) with hG
  have hGm : Measurable G := (hg.comp measurable_fst).mul (measurable_shearWeight hw u)
  calc ∫⁻ p, ENNReal.ofReal (shearWeight w t p) * g ((flowAt Zf u t p).1)
      ≤ ∫⁻ p, ENNReal.ofReal Cw * G (flowAt Zf u t p) := lintegral_mono fun p => by
        simp only [hG]
        calc ENNReal.ofReal (shearWeight w t p) * g ((flowAt Zf u t p).1)
            ≤ ENNReal.ofReal (Cw * shearWeight w u (flowAt Zf u t p)) * g ((flowAt Zf u t p).1) :=
              mul_le_mul' (ENNReal.ofReal_le_ofReal (hCwle u hu t ht p)) le_rfl
          _ = _ := by rw [ENNReal.ofReal_mul hCw.le]; ring
    _ = ENNReal.ofReal Cw * ∫⁻ p, G (flowAt Zf u t p) :=
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ ≤ ENNReal.ofReal Cw * (Kc * ∫⁻ z, G z) := mul_le_mul' le_rfl (hKcle u hu t ht G hGm)
    _ ≤ ENNReal.ofReal Cw * (Kc * (Msh * ∫⁻ x, g x)) :=
        mul_le_mul' le_rfl (mul_le_mul' le_rfl (hpos u g hg))
    _ = ENNReal.ofReal Cw * (Kc * Msh) * ∫⁻ x, g x := by ring

end Flow

end KineticRiesz.Impl.LaneM.Grad.QAsmImage
