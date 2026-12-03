import Mathlib
import TerminalFieldCoulomb.Hierarchy.MarkedS3
import TerminalFieldCoulomb.Hierarchy.AuxDensityMod
import TerminalFieldCoulomb.Hierarchy.PreparedSymm

/-!
# `cmp_marked_eq` with the auxiliary density `G_N` (`cmp_marked_eq`, the corresponding source passage; A35(ii), A38)

`cmp_marked_eq` takes a density `G` of the time marginals as a hypothesis.  Here `G` is produced
from `zetaAux_marginal_density_mod` (a.s. continuous noise `W` with Brownian modification `W'`):
`G_N(s, z) = ∫ G₀(Ψ_s(ω, z)) dP(ω)` is nonnegative, bounded by any bound of `G₀`, measurable,
integrable of mass one, a density of `Y_s`, relabelling symmetric, satisfies eq:markedeq in weak
form, and obeys `|Cᵢ| ≤ 2b H_k` and `|S₃| ≤ 2(N−k) b ∫ |∇_u w| H_{k+1}` for a.e. `Z_k`
(`cmp_marked_eq_exists`).  `cmp_marked_eq_exists_prepared` specialises the launch density to
the prepared density `preparedDensityPS` (the corresponding source passage) via `hlaw`.
-/

namespace TerminalFieldCoulomb.Hierarchy

open Set Function Filter Topology MeasureTheory
open scoped NNReal
open TerminalFieldCoulomb.Potential TerminalFieldCoulomb.Existence TerminalFieldCoulomb.Glassey
  TerminalFieldCoulomb.Prep

variable {k m : ℕ} {ψ : Space → ℝ} {ξ : ℝ → ℝ} {ζ a : ℝ}
  {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ mΩ}
  {b : ℝ → ℝ} {E : ℝ → Space → Space} {ν : ℝ}

/-- **`cmp_marked_eq` for the auxiliary density `G_N`** (the corresponding source passage): existence of `G_N` with the
density, positivity and symmetry properties, eq:markedeq in weak form, and the a.e. bounds
`|Cᵢ| ≤ 2b H_k`, `|S₃| ≤ 2(N−k) b ∫ |∇_u w| H_{k+1}` (positive marks). -/
theorem cmp_marked_eq_exists [IsProbabilityMeasure P] {W W' : ℝ≥0 → Ω → Fin (k + m) × Fin 3 → ℝ}
    (hW' : HRS.IsBrownianFiltration P ℱ W') (hae : ∀ᵐ ω ∂P, ∀ t, W' t ω = W t ω)
    (hψ : IsRadialMollifier ψ) (hξ : IsClipProfile ξ) (hζ : 0 < ζ) (ha : 0 < a)
    (hb : Continuous b) (hbpos : ∀ s, 0 < b s) {DE : ℝ → Space → Space →L[ℝ] Space}
    (hE : IsC1SpaceField E DE) {ME : ℝ} (hEM : ∀ s x, ‖E s x‖ ≤ ME) (hν : 0 ≤ ν)
    {Y₀ : Ω → PS (k + m)} (hY₀ : ∀ t : ℝ, Measurable[ℱ t] Y₀) {Y : ℝ → Ω → PS (k + m)}
    (hY : HRS.IsAdditiveSDESolution P ℱ W (zetaAuxDrift ψ ξ ζ a b E (k + m))
      (noiseVec (k + m) ν) Y₀ (fun _ => ⊤) Y)
    {G₀ : PS (k + m) → ℝ} (hG₀m : Measurable G₀) (hG₀0 : ∀ y, 0 ≤ G₀ y)
    (hlaw : P.map Y₀ = volume.withDensity fun y => ENNReal.ofReal (G₀ y))
    (hG₀σ : ∀ (σ : Equiv.Perm (Fin (k + m))) y, G₀ (relabel σ y) = G₀ y) :
    ∃ G : ℝ → PS (k + m) → ℝ,
      (∀ s z, 0 ≤ G s z) ∧
      (∀ M : ℝ, (∀ y, G₀ y ≤ M) → ∀ s z, G s z ≤ M) ∧
      (∀ s, 0 ≤ s → Measurable (G s) ∧ Integrable (G s) ∧ ∫ z, G s z = 1) ∧
      (∀ s, 0 ≤ s → ∀ h : PS (k + m) → ℝ, Measurable h → (∃ c, ∀ y, |h y| ≤ c) →
        ∫ ω, h (Y s ω) ∂P = ∫ z, G s z * h z) ∧
      (∀ s, 0 ≤ s → ∀ (σ : Equiv.Perm (Fin (k + m))) {h : PS (k + m) → ℝ}, Measurable h →
        (∃ c, ∀ y, |h y| ≤ c) → ∫ y, G s y * h (relabel σ y) = ∫ y, G s y * h y) ∧
      (∀ {T : ℝ}, 0 < T → ∀ {φ : ℝ → (Fin k → Phase1) → ℝ}, HRS.IsC12On T univ φ →
        ∀ {ρ : ℝ}, (∀ s ∈ Icc 0 T, ∀ Z, ρ < ‖Z‖ → φ s Z = 0) →
        ∀ {w : ℝ → Phase1 → ℝ}, HRS.IsC12On T univ w → IsBackwardSol T ν E w → ∀ {B : ℝ},
        (∀ s ∈ Icc 0 T, ∀ z, |w s z| ≤ B) → (∀ s ∈ Icc 0 T, ∀ z, ‖fderiv ℝ (w s) z‖ ≤ B) →
        ∀ {t : ℝ}, t ∈ Icc 0 T →
        ∫ Z, φ t Z * markedMarginal k m (G t) (w t) Z =
          (∫ Z, φ 0 Z * markedMarginal k m (G 0) (w 0) Z) +
            ∫ s in Icc 0 t,
              ((∫ Z, retGen T ν φ ψ ζ a (k + m) E s Z * markedMarginal k m (G s) (w s) Z) +
                (∑ i, ∫ Z, fderiv ℝ (φ s) Z (vIn i (fluxJ ψ ζ a k m (G s) (w s) Z i))) +
                (∑ i, ∫ Z, fderiv ℝ (φ s) Z (vIn i (fluxC ψ ξ a b E s (G s) (w s) Z i))) +
                (∫ Z, φ s Z * srcS1 ψ ζ a k m (G s) (w s) Z) +
                (∫ Z, φ s Z * srcS2 ψ ζ a k m (G s) (w s) Z) +
                ∫ Z, φ s Z * omSource (G s) (w s)
                  (fun j y => clipTerm ψ ξ a b E (k + m) s y.1 (Fin.natAdd k j)) Z)) ∧
      (∀ s, 0 ≤ s → ∀ {w : Phase1 → ℝ}, Measurable w → (∀ z, 0 ≤ w z) → ∀ {B : ℝ},
        (∀ z, |w z| ≤ B) →
        (∀ i, ∀ᵐ Z, ‖fluxC ψ ξ a b E s (G s) w Z i‖ ≤ 2 * b s * markedMarginal k m (G s) w Z) ∧
        ((∀ z, ‖fderiv ℝ w z‖ ≤ B) → ∀ᵐ Z,
          |omSource (G s) w (fun j y => clipTerm ψ ξ a b E (k + m) s y.1 (Fin.natAdd k j)) Z| ≤
            srcS3Bound k (b s) m (G s) w Z)) := by
  obtain ⟨Ψ, -, -, hdens, h0, hM, hmeas, hmass, -⟩ :=
    zetaAux_marginal_density_mod hW' hae hψ hξ hζ ha hb hbpos hE hY₀ hY hG₀m hG₀0 hlaw
  set G : ℝ → PS (k + m) → ℝ := fun s z => ∫ ω, G₀ (Ψ s ω z) ∂P with hGdef
  have hGi : ∀ s, 0 ≤ s → Integrable (G s) := fun s hs =>
    Integrable.of_integral_ne_zero (by rw [hmass s hs]; exact one_ne_zero)
  have hsym : ∀ s, 0 ≤ s → ∀ (σ : Equiv.Perm (Fin (k + m))) {h : PS (k + m) → ℝ}, Measurable h →
      (∃ c, ∀ y, |h y| ≤ c) → ∫ y, G s y * h (relabel σ y) = ∫ y, G s y * h y :=
    fun s hs σ {h} hh ⟨c, hc⟩ => zetaAux_density_relabel hW' hae hψ hξ hζ ha hb hbpos
      hE.toIsLipSpaceField (hY₀ 0) hY hG₀m hlaw hG₀σ hs (hdens s hs) σ hh hc
  refine ⟨G, h0, hM, fun s hs => ⟨hmeas s hs, hGi s hs, hmass s hs⟩, hdens, hsym, ?_, ?_⟩
  · intro T hT φ hφ ρ hφρ w hw hbw B hwB hDwB t ht
    exact cmp_marked_eq hW' hae hψ hξ hζ ha hb hbpos hE.toIsLipSpaceField hEM hν hY₀ hY hG₀m hlaw
      hG₀σ hT G (fun s hs => hdens s hs.1) (fun s hs => hGi s hs.1) hφ hφρ hw hbw hwB hDwB ht
  · intro s hs w hwm hw0 B hwB
    exact ⟨fun i => norm_fluxC_le_ae hξ (hGi s hs) (h0 s) hwm hw0 hwB (hbpos s) i,
      fun hDwB => abs_omSource_clip_le_ae hξ (hGi s hs) (h0 s) (hsym s hs) hwm hw0 hwB hDwB
        (hbpos s)⟩

section Prepared

variable {N : ℕ} {χ η : ℝ → ℝ} {L R p : ℝ} {f₀ : Phase → ℝ}

theorem preparedDensityPS_nonneg (hf₀ : IsAdmissibleDatum f₀) (hχ : IsAcceptCut χ) (hp : 0 ≤ p)
    (y : PS N) : 0 ≤ preparedDensityPS χ η R p f₀ y :=
  mul_nonneg (mul_nonneg (inv_nonneg.2 hp) (Finset.prod_nonneg fun _ _ => hf₀.1 _))
    (acceptFactor_mem hχ _).1

theorem continuous_preparedDensityPS (hf₀ : IsAdmissibleDatum f₀) (hη : IsExcessCut η L)
    (hL : 0 ≤ L) (hχ : IsAcceptCut χ) (hR : 0 < R) (hN : 1 ≤ N) :
    Continuous (preparedDensityPS (N := N) χ η R p f₀) := by
  have hc := (prepared_density_C1c hf₀ hη hL hχ hR hN p).1.continuous
  have hl : Continuous fun y : PS N => fun i => phase (y.1 i) (y.2 i) := by
    unfold phase
    fun_prop
  exact hc.comp hl

/-- **`cmp_marked_eq` for the prepared launch** (the corresponding source passage, the corresponding source passage): `cmp_marked_eq_exists` with
the launch law `G_N⁰ = p⁻¹ f₀^{⊗N} · acceptFactor` (`preparedDensityPS`), whose measurability,
positivity and relabelling symmetry are discharged here. -/
theorem cmp_marked_eq_exists_prepared [IsProbabilityMeasure P]
    {W W' : ℝ≥0 → Ω → Fin (k + m) × Fin 3 → ℝ}
    (hW' : HRS.IsBrownianFiltration P ℱ W') (hae : ∀ᵐ ω ∂P, ∀ t, W' t ω = W t ω)
    (hψ : IsRadialMollifier ψ) (hξ : IsClipProfile ξ) (hζ : 0 < ζ) (ha : 0 < a)
    (hb : Continuous b) (hbpos : ∀ s, 0 < b s) {DE : ℝ → Space → Space →L[ℝ] Space}
    (hE : IsC1SpaceField E DE) {ME : ℝ} (hEM : ∀ s x, ‖E s x‖ ≤ ME) (hν : 0 ≤ ν)
    {Y₀ : Ω → PS (k + m)} (hY₀ : ∀ t : ℝ, Measurable[ℱ t] Y₀) {Y : ℝ → Ω → PS (k + m)}
    (hY : HRS.IsAdditiveSDESolution P ℱ W (zetaAuxDrift ψ ξ ζ a b E (k + m))
      (noiseVec (k + m) ν) Y₀ (fun _ => ⊤) Y)
    (hf₀ : IsAdmissibleDatum f₀) (hη : IsExcessCut η L) (hL : 0 ≤ L) (hχ : IsAcceptCut χ)
    (hR : 0 < R) (hN : 1 ≤ k + m) (hp : 0 ≤ p)
    (hlaw : P.map Y₀ = volume.withDensity fun y =>
      ENNReal.ofReal (preparedDensityPS χ η R p f₀ y)) :
    ∃ G : ℝ → PS (k + m) → ℝ,
      (∀ s z, 0 ≤ G s z) ∧
      (∀ M : ℝ, (∀ y, preparedDensityPS (N := k + m) χ η R p f₀ y ≤ M) → ∀ s z, G s z ≤ M) ∧
      (∀ s, 0 ≤ s → Measurable (G s) ∧ Integrable (G s) ∧ ∫ z, G s z = 1) ∧
      (∀ s, 0 ≤ s → ∀ h : PS (k + m) → ℝ, Measurable h → (∃ c, ∀ y, |h y| ≤ c) →
        ∫ ω, h (Y s ω) ∂P = ∫ z, G s z * h z) ∧
      (∀ s, 0 ≤ s → ∀ (σ : Equiv.Perm (Fin (k + m))) {h : PS (k + m) → ℝ}, Measurable h →
        (∃ c, ∀ y, |h y| ≤ c) → ∫ y, G s y * h (relabel σ y) = ∫ y, G s y * h y) ∧
      (∀ {T : ℝ}, 0 < T → ∀ {φ : ℝ → (Fin k → Phase1) → ℝ}, HRS.IsC12On T univ φ →
        ∀ {ρ : ℝ}, (∀ s ∈ Icc 0 T, ∀ Z, ρ < ‖Z‖ → φ s Z = 0) →
        ∀ {w : ℝ → Phase1 → ℝ}, HRS.IsC12On T univ w → IsBackwardSol T ν E w → ∀ {B : ℝ},
        (∀ s ∈ Icc 0 T, ∀ z, |w s z| ≤ B) → (∀ s ∈ Icc 0 T, ∀ z, ‖fderiv ℝ (w s) z‖ ≤ B) →
        ∀ {t : ℝ}, t ∈ Icc 0 T →
        ∫ Z, φ t Z * markedMarginal k m (G t) (w t) Z =
          (∫ Z, φ 0 Z * markedMarginal k m (G 0) (w 0) Z) +
            ∫ s in Icc 0 t,
              ((∫ Z, retGen T ν φ ψ ζ a (k + m) E s Z * markedMarginal k m (G s) (w s) Z) +
                (∑ i, ∫ Z, fderiv ℝ (φ s) Z (vIn i (fluxJ ψ ζ a k m (G s) (w s) Z i))) +
                (∑ i, ∫ Z, fderiv ℝ (φ s) Z (vIn i (fluxC ψ ξ a b E s (G s) (w s) Z i))) +
                (∫ Z, φ s Z * srcS1 ψ ζ a k m (G s) (w s) Z) +
                (∫ Z, φ s Z * srcS2 ψ ζ a k m (G s) (w s) Z) +
                ∫ Z, φ s Z * omSource (G s) (w s)
                  (fun j y => clipTerm ψ ξ a b E (k + m) s y.1 (Fin.natAdd k j)) Z)) ∧
      (∀ s, 0 ≤ s → ∀ {w : Phase1 → ℝ}, Measurable w → (∀ z, 0 ≤ w z) → ∀ {B : ℝ},
        (∀ z, |w z| ≤ B) →
        (∀ i, ∀ᵐ Z, ‖fluxC ψ ξ a b E s (G s) w Z i‖ ≤ 2 * b s * markedMarginal k m (G s) w Z) ∧
        ((∀ z, ‖fderiv ℝ w z‖ ≤ B) → ∀ᵐ Z,
          |omSource (G s) w (fun j y => clipTerm ψ ξ a b E (k + m) s y.1 (Fin.natAdd k j)) Z| ≤
            srcS3Bound k (b s) m (G s) w Z)) :=
  cmp_marked_eq_exists hW' hae hψ hξ hζ ha hb hbpos hE hEM hν hY₀ hY
    (continuous_preparedDensityPS hf₀ hη hL hχ hR hN).measurable
    (preparedDensityPS_nonneg hf₀ hχ hp) hlaw (preparedDensityPS_relabel χ η R p f₀)

end Prepared

end TerminalFieldCoulomb.Hierarchy
