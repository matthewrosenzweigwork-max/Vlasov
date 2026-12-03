import Mathlib
import TerminalFieldCoulomb.Hierarchy.LqCastResidualFree

/-!
# `hier_smooth_regularity` at the source weight `G_L` (`hier_smooth_regularity`, the corresponding source passage)

`hier_smooth_regularity_GL`: conjuncts (A)–(D) exactly as in `hier_smooth_regularity`, and (E) the
time-integrated `L^q` identity with the pair weight FIXED to the source's regularized local
potential `G_L = Φ_ζ − Φ_a` (`0 < ζ < a`, the corresponding source passage, the corresponding source passage, the corresponding source passage), with no hypotheses on the weight.
-/

namespace TerminalFieldCoulomb.Hierarchy

open Set Function Filter Topology MeasureTheory
open scoped NNReal ENNReal
open TerminalFieldCoulomb.Potential TerminalFieldCoulomb.Existence TerminalFieldCoulomb.Glassey

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ mΩ}
  {ψ : Space → ℝ} {ξ : ℝ → ℝ} {ζ a : ℝ} {b : ℝ → ℝ} {E : ℝ → Space → Space} {ν : ℝ}

/-- **`hier_smooth_regularity` with conjunct (E) at `G_L`** (the corresponding source passage): as
`hier_smooth_regularity_rf` with the pair weight fixed to `G_L = Φ_ζ − Φ_a`, `ζ < a`; its smoothness,
positivity, boundedness and bounded force are discharged, not assumed. -/
theorem hier_smooth_regularity_GL [IsProbabilityMeasure P] {k m : ℕ}
    {W W' : ℝ≥0 → Ω → Fin (k + m) × Fin 3 → ℝ}
    (hW' : HRS.IsBrownianFiltration P ℱ W') (hae : ∀ᵐ ω ∂P, ∀ t, W' t ω = W t ω)
    (hψ : IsRadialMollifier ψ) (hξ : IsClipProfile ξ) (hζ : 0 < ζ) (ha : 0 < a)
    (hb : Continuous b) (hbpos : ∀ s, 0 < b s) {DE : ℝ → Space → Space →L[ℝ] Space}
    {D2E : ℝ → Space → Space →L[ℝ] (Space →L[ℝ] Space)}
    (hE : IsC1SpaceField E DE) (hE2 : ∀ t x, HasFDerivAt (DE t) (D2E t x) x)
    (hD2Ec : Continuous (uncurry D2E)) {BE₁ BE₂ : ℝ} (hBE₁ : ∀ t x, ‖DE t x‖ ≤ BE₁)
    (hBE₂ : ∀ t x, ‖D2E t x‖ ≤ BE₂) {ME : ℝ} (hEM : ∀ s x, ‖E s x‖ ≤ ME) (hν : 0 ≤ ν)
    {Y₀ : Ω → PS (k + m)} (hY₀ : ∀ t : ℝ, Measurable[ℱ t] Y₀) {Y : ℝ → Ω → PS (k + m)}
    (hY : HRS.IsAdditiveSDESolution P ℱ W (zetaAuxDrift ψ ξ ζ a b E (k + m))
      (noiseVec (k + m) ν) Y₀ (fun _ => ⊤) Y)
    {G₀ : PS (k + m) → ℝ} (hG₀ : ContDiff ℝ 2 G₀) (hG₀s : HasCompactSupport G₀)
    (hG₀0 : ∀ y, 0 ≤ G₀ y)
    (hlaw : P.map Y₀ = volume.withDensity fun y => ENNReal.ofReal (G₀ y))
    (hG₀σ : ∀ (σ : Equiv.Perm (Fin (k + m))) y, G₀ (relabel σ y) = G₀ y) {T : ℝ} (hT : 0 < T)
    (hζa : ζ < a) :
    ∃ Ψ : ℝ → Ω → PS (k + m) ≃ₜ PS (k + m),
      (∀ t, 0 ≤ t → ∀ ω y, Ψ t ω (HRS.picardLim (zetaAuxDrift ψ ξ ζ a b E (k + m))
        (noiseVec (k + m) ν) (fun s => W' s ω) y t) = y) ∧
      (∀ t, 0 ≤ t → Measurable fun p : Ω × PS (k + m) => Ψ t p.1 p.2) ∧
      (∀ s z, 0 ≤ auxDens P G₀ Ψ s z) ∧
      (∀ s, 0 ≤ s → Measurable (auxDens P G₀ Ψ s) ∧ Integrable (auxDens P G₀ Ψ s) ∧
        ∫ z, auxDens P G₀ Ψ s z = 1) ∧
      (∀ s, 0 ≤ s → ∀ h : PS (k + m) → ℝ, Measurable h → (∃ c, ∀ y, |h y| ≤ c) →
        ∫ ω, h (Y s ω) ∂P = ∫ z, auxDens P G₀ Ψ s z * h z) ∧
      ContinuousOn (uncurry (auxDens P G₀ Ψ)) (Icc 0 T ×ˢ univ) ∧
      (∀ (B : ℝ) {w : ℝ → Phase1 → ℝ}, (∀ s, Measurable (w s)) → (∀ s ∈ Icc 0 T, ∀ z, |w s z| ≤ B) →
        ContinuousOn (uncurry w) (Icc 0 T ×ˢ univ) →
        (∀ s ∈ Icc (0 : ℝ) T, ContDiff ℝ 2 (markedMarginal k m (auxDens P G₀ Ψ s) (w s))) ∧
        ContinuousOn (uncurry fun s => markedMarginal k m (auxDens P G₀ Ψ s) (w s))
          (Icc 0 T ×ˢ univ) ∧
        ContinuousOn (fun p : ℝ × (Fin k → Phase1) =>
          fderiv ℝ (markedMarginal k m (auxDens P G₀ Ψ p.1) (w p.1)) p.2) (Icc 0 T ×ˢ univ)) ∧
    (∀ p : ℕ, ∃ C : ℝ, ∀ t ∈ Icc 0 T,
      ∫⁻ y, ENNReal.ofReal ((1 + ‖y‖) ^ p) * ‖auxDens P G₀ Ψ t y‖ₑ ≤ ENNReal.ofReal C) ∧
    (∀ (B : ℝ) (p : ℕ), ∃ c₀ c₁ c₂ : ℝ, ∀ t ∈ Icc 0 T, ∀ {w : Phase1 → ℝ}, Measurable w →
      (∀ z, |w z| ≤ B) →
        (∫⁻ Zk, ENNReal.ofReal ((1 + ‖Zk‖) ^ p) *
            ‖markedMarginal k m (auxDens P G₀ Ψ t) w Zk‖ₑ ≤ ENNReal.ofReal c₀) ∧
        (∫⁻ Zk, ENNReal.ofReal ((1 + ‖Zk‖) ^ p) *
            ‖fderiv ℝ (markedMarginal k m (auxDens P G₀ Ψ t) w) Zk‖ₑ ≤ ENNReal.ofReal c₁) ∧
        (∫⁻ Zk, ENNReal.ofReal ((1 + ‖Zk‖) ^ p) *
            ‖fderiv ℝ (fderiv ℝ (markedMarginal k m (auxDens P G₀ Ψ t) w)) Zk‖ₑ ≤
              ENNReal.ofReal c₂)) ∧
    (∀ {T₁ : ℝ}, 0 ≤ T₁ → ∀ {f : ℝ → PS (k + m) → ℝ}, HRS.IsC12On T₁ univ f → ∀ {C : ℝ},
      (∀ t ∈ Icc 0 T₁, ∀ y, |f t y| ≤ C) → (∀ t ∈ Icc 0 T₁, ∀ y, ‖fderiv ℝ (f t) y‖ ≤ C) →
      (∀ t ∈ Icc 0 T₁, ∀ y,
        |genDrift T₁ f (zetaAuxDrift ψ ξ ζ a b E (k + m)) (noiseVec (k + m) ν) t y| ≤ C) →
      ∀ {t : ℝ}, t ∈ Icc 0 T₁ →
        ∫ z, auxDens P G₀ Ψ t z * f t z = (∫ z, auxDens P G₀ Ψ 0 z * f 0 z) +
          ∫ s in Icc 0 t, ∫ z, auxDens P G₀ Ψ s z *
            genDrift T₁ f (zetaAuxDrift ψ ξ ζ a b E (k + m)) (noiseVec (k + m) ν) s z) ∧
    (∀ {T₁ : ℝ}, 0 < T₁ → ∀ {φ : ℝ → (Fin k → Phase1) → ℝ}, HRS.IsC12On T₁ univ φ →
        ∀ {ρ : ℝ}, (∀ s ∈ Icc 0 T₁, ∀ Z, ρ < ‖Z‖ → φ s Z = 0) →
        ∀ {w : ℝ → Phase1 → ℝ}, HRS.IsC12On T₁ univ w → IsBackwardSol T₁ ν E w → ∀ {B : ℝ},
        (∀ s ∈ Icc 0 T₁, ∀ z, |w s z| ≤ B) → (∀ s ∈ Icc 0 T₁, ∀ z, ‖fderiv ℝ (w s) z‖ ≤ B) →
        ∀ {t : ℝ}, t ∈ Icc 0 T₁ →
        ∫ Z, φ t Z * markedMarginal k m (auxDens P G₀ Ψ t) (w t) Z =
          (∫ Z, φ 0 Z * markedMarginal k m (auxDens P G₀ Ψ 0) (w 0) Z) +
            ∫ s in Icc 0 t,
              ((∫ Z, retGen T₁ ν φ ψ ζ a (k + m) E s Z * markedMarginal k m (auxDens P G₀ Ψ s) (w s) Z) +
                (∑ i, ∫ Z, fderiv ℝ (φ s) Z (vIn i (fluxJ ψ ζ a k m (auxDens P G₀ Ψ s) (w s) Z i))) +
                (∑ i, ∫ Z, fderiv ℝ (φ s) Z (vIn i (fluxC ψ ξ a b E s (auxDens P G₀ Ψ s) (w s) Z i))) +
                (∫ Z, φ s Z * srcS1 ψ ζ a k m (auxDens P G₀ Ψ s) (w s) Z) +
                (∫ Z, φ s Z * srcS2 ψ ζ a k m (auxDens P G₀ Ψ s) (w s) Z) +
                ∫ Z, φ s Z * omSource (auxDens P G₀ Ψ s) (w s)
                  (fun j y => clipTerm ψ ξ a b E (k + m) s y.1 (Fin.natAdd k j)) Z)) ∧
    (∀ {w : ℝ → Phase1 → ℝ} (hw : HRS.IsC12On T univ w) (hbw : IsBackwardSol T ν E w)
    (hw0 : ∀ s ∈ Icc 0 T, ∀ z, 0 ≤ w s z) {B : ℝ} (hwB : ∀ s ∈ Icc 0 T, ∀ z, |w s z| ≤ B)
    (hDwB : ∀ s ∈ Icc 0 T, ∀ z, ‖fderiv ℝ (w s) z‖ ≤ B)
    {q : ℝ} (hq : 2 ≤ q),
    IntervalIntegrable (fun r => ∫ x, lqACast k m rfl P G₀ Ψ T w (fun x => potentialSmooth ψ ζ x - potentialSmooth ψ a x) q ν ψ ξ ζ a b E r x) volume 0 T ∧
      ContinuousOn (fun t => ∫ x, lqUCast k m rfl P G₀ Ψ T w (fun x => potentialSmooth ψ ζ x - potentialSmooth ψ a x) q t x) (Icc 0 T) ∧
      ∀ t ∈ Icc 0 T, ∫ x, lqUCast k m rfl P G₀ Ψ T w (fun x => potentialSmooth ψ ζ x - potentialSmooth ψ a x) q t x =
        (∫ x, lqUCast k m rfl P G₀ Ψ T w (fun x => potentialSmooth ψ ζ x - potentialSmooth ψ a x) q 0 x) +
          ∫ r in (0 : ℝ)..t, ∫ x, lqACast k m rfl P G₀ Ψ T w (fun x => potentialSmooth ψ ζ x - potentialSmooth ψ a x) q ν ψ ξ ζ a b E r x) := by
  obtain ⟨Ψ, hΨ, hjm, h0, hmass, hdens, hGcont, hreg, hB1, hB2, hC, hD, hE'⟩ :=
    hier_smooth_regularity_rf hW' hae hψ hξ hζ ha hb hbpos hE hE2 hD2Ec hBE₁ hBE₂ hEM hν hY₀ hY hG₀
      hG₀s hG₀0 hlaw hG₀σ hT
  refine ⟨Ψ, hΨ, hjm, h0, hmass, hdens, hGcont, hreg, hB1, hB2, hC, hD, ?_⟩
  intro w hw hbw hw0 B hwB hDwB q hq
  obtain ⟨hGp, hGK, hGp0, -⟩ := zetaPotential_weight_hyp hψ hζ hζa
  obtain ⟨BK, -, hBK⟩ := exists_norm_kLoc_le hψ hζ ha
  obtain ⟨BG, hGB⟩ := exists_pairPot_le hψ hζ ha
  exact hE' hw hbw hw0 hwB hDwB hGp hGp0 hGB hGK hBK hq

end TerminalFieldCoulomb.Hierarchy
