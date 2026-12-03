import Mathlib
import TerminalFieldCoulomb.Hierarchy.MarkedFlux2

/-!
# eq:markedeq (`cmp_marked_eq`, the corresponding source passage)

**`cmp_marked_eq`.**  Let `G` be a density of the time marginals (on `[0, T]`) of the
ζ-regularized auxiliary system (`zetaAuxDrift`, the source's regularized local force
`K_L = K_ζ − K_a` "in this calculation", the corresponding source passage) launched from a symmetric density `G₀`, with
`N = k + m` particles, `k` retained and `m` omitted.  Let `w` be a bounded `C^{1,2}` mark with
bounded phase gradient solving the prescribed backward equation on `(0, T)`
(`IsBackwardSol`).  Then for every `C^{1,2}` retained test `φ(s, Z_k)` vanishing for
`|Z_k| > ρ` and every `t ∈ [0, T]`,

  `∫ φ(t) H_k(t) = ∫ φ(0) H_k(0) + ∫_0^t [∫ H_k (∂_s + 𝓛_k + ν Δ_V) φ
      + ∑ᵢ ∫ ∇_{vᵢ}φ · Jᵢ + ∑ᵢ ∫ ∇_{vᵢ}φ · Cᵢ + ∫ φ S₁ + ∫ φ S₂ + ∫ φ S₃] ds`,

i.e. eq:markedeq `(∂_s + 𝓛_k − ν Δ_V) H_k = −∑ᵢ ∇_{vᵢ} · (Jᵢ + Cᵢ) + S₁ + S₂ + S₃` in weak form
(`𝓛_k` is divergence free, so its adjoint is `−𝓛_k`), with `H_k = markedMarginal`,
`J = fluxJ`, `S₁ = srcS1`, `S₂ = srcS2` in the source's symmetrized form (`H_{k+1}`, `H_{k+2}`,
"terms with missing levels are zero"), `Cᵢ = fluxC` (eq:marked with `cᵢ` inserted) and
`S₃ = omSource` of the clip of the omitted labels ("one omitted label whose test is
differentiated by its clipped force").
-/

namespace TerminalFieldCoulomb.Hierarchy

open Set Function Filter Topology MeasureTheory
open scoped NNReal
open TerminalFieldCoulomb.Potential TerminalFieldCoulomb.Existence TerminalFieldCoulomb.Glassey

variable {k m : ℕ} {ψ : Space → ℝ} {ζ a : ℝ}

theorem integral_preJ_eq_fluxJ (hψ : IsRadialMollifier ψ) (hζ : 0 < ζ) (ha : 0 < a) :
    ∀ {m : ℕ} {G : PS (k + m) → ℝ}, Integrable G →
    (∀ (σ : Equiv.Perm (Fin (k + m))) {h : PS (k + m) → ℝ}, Measurable h →
      (∃ c, ∀ y, |h y| ≤ c) → ∫ y, G y * h (relabel σ y) = ∫ y, G y * h y) →
    ∀ {w : Phase1 → ℝ}, Continuous w → ∀ {B : ℝ}, 1 ≤ B → (∀ z, |w z| ≤ B) →
    ∀ {L : (Fin k → Phase1) → Space →L[ℝ] ℝ}, Continuous L → ∀ {cL : ℝ}, (∀ Z, ‖L Z‖ ≤ cL) →
    ∀ i, ∫ Z, L Z (preJ ψ ζ a G w Z i) = ∫ Z, L Z (fluxJ ψ ζ a k m G w Z i)
  | 0, G, _, _, w, _, _, _, _, L, _, _, _, i => by simp [preJ, omPair, fluxJ, omInt]
  | m + 1, _, hG, hsym, _, hwc, _, hB, hwB, _, hL, _, hLc, i =>
    integral_preJ_eq hψ hζ ha hG hsym hwc hB hwB hL hLc i

theorem integral_omSource_markRet_eq (hψ : IsRadialMollifier ψ) (hζ : 0 < ζ) (ha : 0 < a) :
    ∀ {m : ℕ} {G : PS (k + m) → ℝ}, Integrable G →
    (∀ (σ : Equiv.Perm (Fin (k + m))) {h : PS (k + m) → ℝ}, Measurable h →
      (∃ c, ∀ y, |h y| ≤ c) → ∫ y, G y * h (relabel σ y) = ∫ y, G y * h y) →
    ∀ {w : Phase1 → ℝ}, Continuous w → Continuous (fderiv ℝ w) → ∀ {B : ℝ}, 1 ≤ B →
    (∀ z, |w z| ≤ B) → (∀ z, ‖fderiv ℝ w z‖ ≤ B) →
    ∀ {φ : (Fin k → Phase1) → ℝ}, Continuous φ → ∀ {c : ℝ}, (∀ Z, |φ Z| ≤ c) →
    ∫ Z, φ Z * omSource G w (fun j y => markRet ψ ζ a j y) Z = ∫ Z, φ Z * srcS1 ψ ζ a k m G w Z
  | 0, G, _, _, w, _, _, _, _, _, _, φ, _, _, _ => by simp [omSource, srcS1, omInt]
  | m + 1, _, hG, hsym, _, hwc, hDwc, _, hB, hwB, hDwB, _, hφ, _, hφc =>
    integral_srcS1_eq hψ hζ ha hG hsym hwc hDwc hB hwB hDwB hφ hφc

theorem integral_omSource_markOm_eq (hψ : IsRadialMollifier ψ) (hζ : 0 < ζ) (ha : 0 < a) :
    ∀ {m : ℕ} {G : PS (k + m) → ℝ}, Integrable G →
    (∀ (σ : Equiv.Perm (Fin (k + m))) {h : PS (k + m) → ℝ}, Measurable h →
      (∃ c, ∀ y, |h y| ≤ c) → ∫ y, G y * h (relabel σ y) = ∫ y, G y * h y) →
    ∀ {w : Phase1 → ℝ}, Continuous w → Continuous (fderiv ℝ w) → ∀ {B : ℝ}, 1 ≤ B →
    (∀ z, |w z| ≤ B) → (∀ z, ‖fderiv ℝ w z‖ ≤ B) →
    ∀ {φ : (Fin k → Phase1) → ℝ}, Continuous φ → ∀ {c : ℝ}, (∀ Z, |φ Z| ≤ c) →
    ∫ Z, φ Z * omSource G w (fun j y => markOm ψ ζ a j y) Z = ∫ Z, φ Z * srcS2 ψ ζ a k m G w Z
  | 0, G, _, _, w, _, _, _, _, _, _, φ, _, _, _ => by simp [omSource, srcS2, omInt]
  | 1, G, _, _, w, _, _, _, _, _, _, φ, _, _, _ => by
    simp [omSource, srcS2, omInt, markOm, Prod.mk_zero_zero]
  | m + 2, _, hG, hsym, _, hwc, hDwc, _, hB, hwB, hDwB, _, hφ, _, hφc =>
    integral_srcS2_eq hψ hζ ha hG hsym hwc hDwc hB hwB hDwB hφ hφc

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ mΩ}
  {ξ : ℝ → ℝ} {b : ℝ → ℝ} {E : ℝ → Space → Space} {ν T : ℝ}
  {φ : ℝ → (Fin k → Phase1) → ℝ} {w : ℝ → Phase1 → ℝ}

/-- **`cmp_marked_eq`: eq:markedeq in weak form** (the corresponding source passage). -/
theorem cmp_marked_eq [IsProbabilityMeasure P] {W W' : ℝ≥0 → Ω → Fin (k + m) × Fin 3 → ℝ}
    (hW' : HRS.IsBrownianFiltration P ℱ W') (hae : ∀ᵐ ω ∂P, ∀ t, W' t ω = W t ω)
    (hψ : IsRadialMollifier ψ) (hξ : IsClipProfile ξ) (hζ : 0 < ζ) (ha : 0 < a)
    (hb : Continuous b) (hbpos : ∀ s, 0 < b s) (hE : IsLipSpaceField E) {ME : ℝ}
    (hEM : ∀ s x, ‖E s x‖ ≤ ME) (hν : 0 ≤ ν) {Y₀ : Ω → PS (k + m)}
    (hY₀ : ∀ t : ℝ, Measurable[ℱ t] Y₀) {Y : ℝ → Ω → PS (k + m)}
    (hY : HRS.IsAdditiveSDESolution P ℱ W (zetaAuxDrift ψ ξ ζ a b E (k + m))
      (noiseVec (k + m) ν) Y₀ (fun _ => ⊤) Y)
    {G₀ : PS (k + m) → ℝ} (hG₀m : Measurable G₀)
    (hlaw : P.map Y₀ = volume.withDensity fun y => ENNReal.ofReal (G₀ y))
    (hG₀σ : ∀ (σ : Equiv.Perm (Fin (k + m))) y, G₀ (relabel σ y) = G₀ y)
    (hT : 0 < T) (G : ℝ → PS (k + m) → ℝ)
    (hG : ∀ s ∈ Icc 0 T, ∀ h : PS (k + m) → ℝ, Measurable h → (∃ c, ∀ y, |h y| ≤ c) →
      ∫ ω, h (Y s ω) ∂P = ∫ z, G s z * h z)
    (hGi : ∀ s ∈ Icc 0 T, Integrable (G s))
    (hφ : HRS.IsC12On T univ φ) {ρ : ℝ} (hφρ : ∀ s ∈ Icc 0 T, ∀ Z, ρ < ‖Z‖ → φ s Z = 0)
    (hw : HRS.IsC12On T univ w) (hbw : IsBackwardSol T ν E w) {B : ℝ}
    (hwB : ∀ s ∈ Icc 0 T, ∀ z, |w s z| ≤ B) (hDwB : ∀ s ∈ Icc 0 T, ∀ z, ‖fderiv ℝ (w s) z‖ ≤ B)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    ∫ Z, φ t Z * markedMarginal k m (G t) (w t) Z =
      (∫ Z, φ 0 Z * markedMarginal k m (G 0) (w 0) Z) +
        ∫ s in Icc 0 t,
          ((∫ Z, retGen T ν φ ψ ζ a (k + m) E s Z * markedMarginal k m (G s) (w s) Z) +
            (∑ i, ∫ Z, fderiv ℝ (φ s) Z (vIn i (fluxJ ψ ζ a k m (G s) (w s) Z i))) +
            (∑ i, ∫ Z, fderiv ℝ (φ s) Z (vIn i (fluxC ψ ξ a b E s (G s) (w s) Z i))) +
            (∫ Z, φ s Z * srcS1 ψ ζ a k m (G s) (w s) Z) +
            (∫ Z, φ s Z * srcS2 ψ ζ a k m (G s) (w s) Z) +
            ∫ Z, φ s Z * omSource (G s) (w s)
              (fun j y => clipTerm ψ ξ a b E (k + m) s y.1 (Fin.natAdd k j)) Z) := by
  have hY' := isAdditiveSDESolution_of_ae_eq_noise hae hY
  rw [marked_eq_weak_pre hW' hψ hξ hζ ha hb hbpos hE.continuous hEM hν hY₀ hY' hT G hG hGi hφ hφρ
    hw hbw hwB hDwB ht]
  congr 1
  refine setIntegral_congr_fun (measurableSet_Icc (a := (0 : ℝ)) (b := t)) fun s hs => ?_
  have hsI : s ∈ Icc 0 T := ⟨hs.1, hs.2.trans ht.2⟩
  have hsym : ∀ (σ : Equiv.Perm (Fin (k + m))) {h : PS (k + m) → ℝ}, Measurable h →
      (∃ c, ∀ y, |h y| ≤ c) → ∫ y, G s y * h (relabel σ y) = ∫ y, G s y * h y :=
    fun σ {h} hh ⟨c, hc⟩ => zetaAux_density_relabel hW' hae hψ hξ hζ ha hb hbpos hE (hY₀ 0) hY
      hG₀m hlaw hG₀σ hsI.1 (hG s hsI) σ hh hc
  obtain ⟨Cφ, hCφ0, hCφ⟩ := exists_bound_of_vanish hφ hφρ
  have hB1 : 1 ≤ max B 1 := le_max_right _ _
  have hw1 : ∀ z, |w s z| ≤ max B 1 := fun z => (hwB s hsI z).trans (le_max_left _ _)
  have hDw1 : ∀ z, ‖fderiv ℝ (w s) z‖ ≤ max B 1 := fun z => (hDwB s hsI z).trans (le_max_left _ _)
  have hwc := isC12On_continuous_slice hw hsI
  have hDwc := isC12On_continuous_fderiv_slice hw hsI
  have hφc := isC12On_continuous_slice hφ hsI
  have hJ : ∀ i, ∫ Z, fderiv ℝ (φ s) Z (vIn i (preJ ψ ζ a (G s) (w s) Z i)) =
      ∫ Z, fderiv ℝ (φ s) Z (vIn i (fluxJ ψ ζ a k m (G s) (w s) Z i)) := fun i =>
    integral_preJ_eq_fluxJ hψ hζ ha (hGi s hsI) hsym hwc hB1 hw1
      (L := fun Z => (fderiv ℝ (φ s) Z).comp (vIn i))
      ((ContinuousLinearMap.compL ℝ Space (Fin k → Phase1) ℝ).flip (vIn i) |>.continuous.comp
        (isC12On_continuous_fderiv_slice hφ hsI))
      (cL := Cφ) (fun Z => ContinuousLinearMap.opNorm_le_bound _ hCφ0 fun X => by
        rw [ContinuousLinearMap.comp_apply]
        refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
        rw [norm_vIn_apply]
        exact mul_le_mul_of_nonneg_right (hCφ s hsI Z).2.1 (norm_nonneg _)) i
  rw [Finset.sum_congr rfl fun i _ => hJ i,
    integral_omSource_markRet_eq hψ hζ ha (hGi s hsI) hsym hwc hDwc hB1 hw1 hDw1 hφc
      (fun Z => (hCφ s hsI Z).1),
    integral_omSource_markOm_eq hψ hζ ha (hGi s hsI) hsym hwc hDwc hB1 hw1 hDw1 hφc
      (fun Z => (hCφ s hsI Z).1)]

/-- **`|Cᵢ| ≤ 2b H_k`** (the corresponding source passage, "from positivity even though `cᵢ` depends on every position"),
for almost every `Z_k`. -/
theorem norm_fluxC_le_ae (hξ : IsClipProfile ξ) {G : PS (k + m) → ℝ} (hG : Integrable G)
    (hG0 : ∀ y, 0 ≤ G y) {w' : Phase1 → ℝ} (hwm : Measurable w') (hw0 : ∀ z, 0 ≤ w' z) {B : ℝ}
    (hwB : ∀ z, |w' z| ≤ B) {s : ℝ} (hbs : 0 < b s) (i : Fin k) :
    ∀ᵐ Z, ‖fluxC ψ ξ a b E s G w' Z i‖ ≤ 2 * b s * markedMarginal k m G w' Z := by
  have := sigmaFinite_volume_pi k
  have := sigmaFinite_volume_pi m
  set g : PS (k + m) → ℝ := fun y => G y * ∏ j, w' (omProj k m j y) with hg
  have hgm : Measurable fun y : PS (k + m) => ∏ j, w' (omProj k m j y) :=
    Finset.measurable_prod _ fun j _ => hwm.comp (omProj k m j).continuous.measurable
  have hgi : Integrable g := hG.mul_bdd (c := max B 1 ^ m) hgm.aestronglyMeasurable
    (ae_of_all _ fun y => by
      rw [Real.norm_eq_abs]
      exact abs_prod_le_of_card_le _ (le_max_right B 1) (by simp) fun j =>
        (hwB _).trans (le_max_left _ _))
  have hg0 : ∀ y, 0 ≤ g y := fun y => mul_nonneg (hG0 y) (Finset.prod_nonneg fun _ _ => hw0 _)
  set e := markSplit k m
  have he := measurePreserving_markSplit k m
  have hfib := ((he.symm _).integrable_comp_emb e.symm.measurableEmbedding |>.2 hgi).prod_right_ae
  filter_upwards [hfib] with Z hZ
  rw [markedMarginal_eq_omInt]
  unfold fluxC omInt
  rw [← integral_const_mul]
  refine norm_integral_le_of_norm_le (hZ.const_mul (2 * b s)) (ae_of_all _ fun Z' => ?_)
  simp only [Function.comp_def] at hZ ⊢
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hg0 _), mul_comm]
  exact mul_le_mul_of_nonneg_right (norm_clipTerm_le hξ hbs E a (k + m) _ _) (hg0 _)

end TerminalFieldCoulomb.Hierarchy
