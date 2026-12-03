import Mathlib
import TerminalFieldCoulomb.Hierarchy.MarkedZero

/-!
# General `k ≤ N` marked marginals (node `hier_smooth_regularity`; advisory A34 (i))

The registered `markedMarginal k m` and `zetaAux_markedMarginal` are stated for `N = k + m`
syntactically.  For a general `N` and `k ≤ N` (`m = N - k`, or any `m` with `k + m = N`), a
configuration of `N` particles is transported to `k + m` particles by the label cast
`castPS h : PS (k + m) → PS N` (`h : k + m = N`), which is the identity after `subst`.

* `markedMarginalCast k m h G w`: `H_k` of a density `G` on `PS N`, the omitted labels being the
  last `m = N - k`.
* `zetaAux_markedMarginal_cast`: `zetaAux_markedMarginal` for the density `G_N` on `PS N`.
* `marked_zero_cast`: `eq:zero` (`marked_zero`) for `N` particles, with the sum over the labels
  `j : Fin N` of the positions `X_j(t)`.
-/

namespace TerminalFieldCoulomb.Hierarchy

open Set Function Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal
open TerminalFieldCoulomb.Potential TerminalFieldCoulomb.Existence TerminalFieldCoulomb.Glassey

/-- Cast of the particle number: `PS n → PS n'` for `n = n'` (the identity after `subst`). -/
def castPS {n n' : ℕ} (h : n = n') (z : PS n) : PS n' := h ▸ z

@[simp] theorem castPS_rfl {n : ℕ} (z : PS n) : castPS rfl z = z := rfl

/-- `H_k` of a density on `PS N` for `N = k + m` (omitted labels: the last `m`). -/
noncomputable def markedMarginalCast {N : ℕ} (k m : ℕ) (h : k + m = N) (G : PS N → ℝ)
    (w : Phase1 → ℝ) (Zk : Fin k → Phase1) : ℝ :=
  markedMarginal k m (fun z => G (castPS h z)) w Zk

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ mΩ}
  {ψ : Space → ℝ} {ξ : ℝ → ℝ}

/-- **Marked marginals of `G_N` for general `k ≤ N`** (eq:marked, the corresponding source passage, the corresponding source passage): the
statement of `zetaAux_markedMarginal` for a density on `PS N`, `N = k + m`. -/
theorem zetaAux_markedMarginal_cast [IsProbabilityMeasure P] {N : ℕ} (k m : ℕ) (hkm : k + m = N)
    {W W' : ℝ≥0 → Ω → Fin N × Fin 3 → ℝ}
    (hW' : HRS.IsBrownianFiltration P ℱ W') (hae : ∀ᵐ ω ∂P, ∀ t, W' t ω = W t ω)
    (hψ : IsRadialMollifier ψ) (hξ : IsClipProfile ξ) {ζ a : ℝ} (hζ : 0 < ζ) (ha : 0 < a)
    {b : ℝ → ℝ} (hb : Continuous b) (hbpos : ∀ s, 0 < b s) {E : ℝ → Space → Space}
    {DE : ℝ → Space → Space →L[ℝ] Space} (hE : IsC1SpaceField E DE) {ME : ℝ}
    (hEM : ∀ s x, ‖E s x‖ ≤ ME) {ν : ℝ} {Y₀ : Ω → PS N}
    (hY₀ : ∀ t : ℝ, Measurable[ℱ t] Y₀) {Y : ℝ → Ω → PS N}
    (hY : HRS.IsAdditiveSDESolution P ℱ W (zetaAuxDrift ψ ξ ζ a b E N) (noiseVec N ν)
      Y₀ (fun _ => ⊤) Y)
    {G₀ : PS N → ℝ} (hG₀m : Measurable G₀) (hG₀0 : ∀ y, 0 ≤ G₀ y) {M₀ : ℝ}
    (hG₀M : ∀ y, G₀ y ≤ M₀) {R : ℝ} (hR : 0 ≤ R) (hsupp : ∀ y, G₀ y ≠ 0 → ‖y‖ ≤ R)
    (hlaw : P.map Y₀ = volume.withDensity fun y => ENNReal.ofReal (G₀ y))
    {t : ℝ} (ht : 0 ≤ t) (Ψ : Ω → PS N ≃ₜ PS N)
    (hΨ : ∀ ω y, Ψ ω (HRS.picardLim (zetaAuxDrift ψ ξ ζ a b E N) (noiseVec N ν)
      (fun s => W' s ω) y t) = y)
    (hΨμ : ∀ ω, MeasurePreserving (Ψ ω) volume volume)
    (hjm : Measurable fun p : Ω × PS N => Ψ p.1 p.2)
    {w : Phase1 → ℝ} (hw : Measurable w) {B : ℝ} (hwB : ∀ z, |w z| ≤ B) :
    (∀ p : ℕ, Integrable fun z => (1 + ‖z‖) ^ p * ∫ ω, G₀ (Ψ ω z) ∂P) ∧
    (∀ p : ℕ, Integrable fun Zk =>
      (1 + ‖Zk‖) ^ p *
        markedMarginalCast k m hkm (fun z => ∫ ω, G₀ (Ψ ω z) ∂P) w Zk) ∧
    ∀ φ : (Fin k → Phase1) → ℝ, Measurable φ → (∃ c, ∀ Z, |φ Z| ≤ c) →
      ∫ Zk, φ Zk * markedMarginalCast k m hkm (fun z => ∫ ω, G₀ (Ψ ω z) ∂P) w Zk =
        ∫ ω, φ (markSplit k m (castPS hkm.symm (Y t ω))).1 *
          ∏ j, w ((markSplit k m (castPS hkm.symm (Y t ω))).2 j) ∂P := by
  subst hkm
  exact zetaAux_markedMarginal k m hW' hae hψ hξ hζ ha hb hbpos hE hEM hY₀ hY hG₀m hG₀0 hG₀M hR
    hsupp hlaw ht Ψ hΨ hΨμ hjm hw hwB

theorem markPos_eq {m : ℕ} (z : PS (0 + m)) (j : Fin m) : markPos z j = z.1 (Fin.natAdd 0 j) := by
  simp [markPos, markSplit, splitEquiv_apply_snd, labelEquiv_apply]

/-- **`eq:zero` for `N` particles** (the corresponding source passage, `marked_zero`): `H_0(t) = Z^{-m}
E_aux exp(d ∑_j K_a^ℓ(x − X_j(t)))` for the density `G_N` on `PS N`, `N = 0 + m`; the sum is over
the labels `j : Fin m`, read in `Fin N` through `finCongr`. -/
theorem marked_zero_cast [IsProbabilityMeasure P] {N : ℕ} (m : ℕ) (hkm : 0 + m = N)
    {W W' : ℝ≥0 → Ω → Fin N × Fin 3 → ℝ}
    (hW' : HRS.IsBrownianFiltration P ℱ W') (hae : ∀ᵐ ω ∂P, ∀ t, W' t ω = W t ω)
    (hψ : IsRadialMollifier ψ) (hξ : IsClipProfile ξ) {ζ a : ℝ} (hζ : 0 < ζ) (ha : 0 < a)
    {b : ℝ → ℝ} (hb : Continuous b) (hbpos : ∀ s, 0 < b s) {E : ℝ → Space → Space}
    {DE : ℝ → Space → Space →L[ℝ] Space} (hE : IsC1SpaceField E DE) {ME : ℝ}
    (hEM : ∀ s x, ‖E s x‖ ≤ ME) {ν : ℝ} {Y₀ : Ω → PS N}
    (hY₀ : ∀ t : ℝ, Measurable[ℱ t] Y₀) {Y : ℝ → Ω → PS N}
    (hY : HRS.IsAdditiveSDESolution P ℱ W (zetaAuxDrift ψ ξ ζ a b E N) (noiseVec N ν)
      Y₀ (fun _ => ⊤) Y)
    {G₀ : PS N → ℝ} (hG₀m : Measurable G₀) (hG₀0 : ∀ y, 0 ≤ G₀ y) {M₀ : ℝ}
    (hG₀M : ∀ y, G₀ y ≤ M₀) {R : ℝ} (hR : 0 ≤ R) (hsupp : ∀ y, G₀ y ≠ 0 → ‖y‖ ≤ R)
    (hlaw : P.map Y₀ = volume.withDensity fun y => ENNReal.ofReal (G₀ y))
    {t : ℝ} (ht : 0 ≤ t) (Ψ : Ω → PS N ≃ₜ PS N)
    (hΨ : ∀ ω y, Ψ ω (HRS.picardLim (zetaAuxDrift ψ ξ ζ a b E N) (noiseVec N ν)
      (fun s => W' s ω) y t) = y)
    (hΨμ : ∀ ω, MeasurePreserving (Ψ ω) volume volume)
    (hjm : Measurable fun p : Ω × PS N => Ψ p.1 p.2)
    {χ : Space → ℝ} (hχ : IsRadialMollifier χ) (x : Space) (ℓ : Fin 3) (d Zc : ℝ) :
    markedMarginalCast 0 m hkm (fun z => ∫ ω, G₀ (Ψ ω z) ∂P) (expMark χ a x ℓ d Zc)
        (fun j => isEmptyElim j) =
      (Zc⁻¹) ^ m * ∫ ω, Real.exp (d * ∑ j : Fin m,
        kernelComponent χ a x ℓ ((Y t ω).1 (Fin.cast hkm (Fin.natAdd 0 j)))) ∂P := by
  subst hkm
  have h := marked_zero m hW' hae hψ hξ hζ ha hb hbpos hE hEM hY₀ hY hG₀m hG₀0
    hG₀M hR hsupp hlaw ht Ψ hΨ hΨμ hjm hχ x ℓ d Zc
  simp only [markPos_eq] at h
  exact h

/-- The same with the sum over all labels `j : Fin N` (`m = N`). -/
theorem marked_zero_full [IsProbabilityMeasure P] {N : ℕ}
    {W W' : ℝ≥0 → Ω → Fin N × Fin 3 → ℝ}
    (hW' : HRS.IsBrownianFiltration P ℱ W') (hae : ∀ᵐ ω ∂P, ∀ t, W' t ω = W t ω)
    (hψ : IsRadialMollifier ψ) (hξ : IsClipProfile ξ) {ζ a : ℝ} (hζ : 0 < ζ) (ha : 0 < a)
    {b : ℝ → ℝ} (hb : Continuous b) (hbpos : ∀ s, 0 < b s) {E : ℝ → Space → Space}
    {DE : ℝ → Space → Space →L[ℝ] Space} (hE : IsC1SpaceField E DE) {ME : ℝ}
    (hEM : ∀ s x, ‖E s x‖ ≤ ME) {ν : ℝ} {Y₀ : Ω → PS N}
    (hY₀ : ∀ t : ℝ, Measurable[ℱ t] Y₀) {Y : ℝ → Ω → PS N}
    (hY : HRS.IsAdditiveSDESolution P ℱ W (zetaAuxDrift ψ ξ ζ a b E N) (noiseVec N ν)
      Y₀ (fun _ => ⊤) Y)
    {G₀ : PS N → ℝ} (hG₀m : Measurable G₀) (hG₀0 : ∀ y, 0 ≤ G₀ y) {M₀ : ℝ}
    (hG₀M : ∀ y, G₀ y ≤ M₀) {R : ℝ} (hR : 0 ≤ R) (hsupp : ∀ y, G₀ y ≠ 0 → ‖y‖ ≤ R)
    (hlaw : P.map Y₀ = volume.withDensity fun y => ENNReal.ofReal (G₀ y))
    {t : ℝ} (ht : 0 ≤ t) (Ψ : Ω → PS N ≃ₜ PS N)
    (hΨ : ∀ ω y, Ψ ω (HRS.picardLim (zetaAuxDrift ψ ξ ζ a b E N) (noiseVec N ν)
      (fun s => W' s ω) y t) = y)
    (hΨμ : ∀ ω, MeasurePreserving (Ψ ω) volume volume)
    (hjm : Measurable fun p : Ω × PS N => Ψ p.1 p.2)
    {χ : Space → ℝ} (hχ : IsRadialMollifier χ) (x : Space) (ℓ : Fin 3) (d Zc : ℝ) :
    markedMarginalCast 0 N (Nat.zero_add N) (fun z => ∫ ω, G₀ (Ψ ω z) ∂P)
        (expMark χ a x ℓ d Zc) (fun j => isEmptyElim j) =
      (Zc⁻¹) ^ N * ∫ ω, Real.exp (d * ∑ j : Fin N,
        kernelComponent χ a x ℓ ((Y t ω).1 j)) ∂P := by
  rw [marked_zero_cast N (Nat.zero_add N) hW' hae hψ hξ hζ ha hb hbpos hE hEM hY₀ hY hG₀m hG₀0
    hG₀M hR hsupp hlaw ht Ψ hΨ hΨμ hjm hχ x ℓ d Zc]
  have hj : ∀ j : Fin N, Fin.cast (Nat.zero_add N) (Fin.natAdd 0 j) = j := fun j =>
    Fin.ext (by simp)
  simp only [hj]

end TerminalFieldCoulomb.Hierarchy



