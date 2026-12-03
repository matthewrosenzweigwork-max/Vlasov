import Mathlib
import TerminalFieldCoulomb.Hierarchy.LqInstance

/-!
# `energy_identity_marked'` (`hier_smooth_regularity`, the corresponding source passage; A46)

Restatement of `energy_identity_marked` taking the auxiliary flow `Ψ` and its properties from
`aux_density_regular` as arguments (so that the χ → 1 exhaustion uses the SAME `Ψ`), and exporting,
for this `Ψ`: joint measurability of `J, C, S₁, S₂, S₃` (clamped in time) and the continuous
majorant bound.
-/

set_option linter.unusedSectionVars false

namespace TerminalFieldCoulomb.Hierarchy

open Set Function Filter Topology MeasureTheory
open scoped NNReal ENNReal
open TerminalFieldCoulomb.Potential TerminalFieldCoulomb.Existence TerminalFieldCoulomb.Glassey

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ mΩ}
  {ψ : Space → ℝ} {ξ : ℝ → ℝ} {ζ a : ℝ} {b : ℝ → ℝ} {E : ℝ → Space → Space} {ν : ℝ}

theorem energy_identity_marked' [IsProbabilityMeasure P] {k m : ℕ}
    {W W' : ℝ≥0 → Ω → Fin (k + m) × Fin 3 → ℝ}
    (hW' : HRS.IsBrownianFiltration P ℱ W') (hae : ∀ᵐ ω ∂P, ∀ t, W' t ω = W t ω)
    (hψ : IsRadialMollifier ψ) (hξ : IsClipProfile ξ) (hζ : 0 < ζ) (ha : 0 < a)
    (hb : Continuous b) (hbpos : ∀ s, 0 < b s) {DE : ℝ → Space → Space →L[ℝ] Space}
    (hE : IsC1SpaceField E DE) {ME : ℝ} (hEM : ∀ s x, ‖E s x‖ ≤ ME) (hν : 0 ≤ ν)
    {Y₀ : Ω → PS (k + m)} (hY₀ : ∀ t : ℝ, Measurable[ℱ t] Y₀) {Y : ℝ → Ω → PS (k + m)}
    (hY : HRS.IsAdditiveSDESolution P ℱ W (zetaAuxDrift ψ ξ ζ a b E (k + m))
      (noiseVec (k + m) ν) Y₀ (fun _ => ⊤) Y)
    {G₀ : PS (k + m) → ℝ} (hG₀ : ContDiff ℝ 2 G₀) (hG₀s : HasCompactSupport G₀)
    (hG₀0 : ∀ y, 0 ≤ G₀ y)
    (hlaw : P.map Y₀ = volume.withDensity fun y => ENNReal.ofReal (G₀ y))
    (hG₀σ : ∀ (σ : Equiv.Perm (Fin (k + m))) y, G₀ (relabel σ y) = G₀ y) {T : ℝ} (hT : 0 < T)
    (Ψ : ℝ → Ω → PS (k + m) ≃ₜ PS (k + m))
    (hΨ : ∀ t, 0 ≤ t → ∀ ω y, Ψ t ω (HRS.picardLim (zetaAuxDrift ψ ξ ζ a b E (k + m))
        (noiseVec (k + m) ν) (fun s => W' s ω) y t) = y)
    (hjm : ∀ t, 0 ≤ t → Measurable fun p : Ω × PS (k + m) => Ψ t p.1 p.2)
    (h0 : ∀ s z, 0 ≤ auxDens P G₀ Ψ s z)
    (hmass : ∀ s, 0 ≤ s → Measurable (auxDens P G₀ Ψ s) ∧ Integrable (auxDens P G₀ Ψ s) ∧
        ∫ z, auxDens P G₀ Ψ s z = 1)
    (hdens : ∀ s, 0 ≤ s → ∀ h : PS (k + m) → ℝ, Measurable h → (∃ c, ∀ y, |h y| ≤ c) →
        ∫ ω, h (Y s ω) ∂P = ∫ z, auxDens P G₀ Ψ s z * h z)
    (hGcont : ContinuousOn (uncurry (auxDens P G₀ Ψ)) (Icc 0 T ×ˢ univ))
    (hreg : ∀ (B : ℝ) {w : ℝ → Phase1 → ℝ}, (∀ s, Measurable (w s)) →
        (∀ s ∈ Icc 0 T, ∀ z, |w s z| ≤ B) → ContinuousOn (uncurry w) (Icc 0 T ×ˢ univ) →
        (∀ s ∈ Icc (0 : ℝ) T, ContDiff ℝ 2 (markedMarginal k m (auxDens P G₀ Ψ s) (w s))) ∧
        ContinuousOn (uncurry fun s => markedMarginal k m (auxDens P G₀ Ψ s) (w s))
          (Icc 0 T ×ˢ univ) ∧
        ContinuousOn (fun p : ℝ × (Fin k → Phase1) =>
          fderiv ℝ (markedMarginal k m (auxDens P G₀ Ψ p.1) (w p.1)) p.2) (Icc 0 T ×ˢ univ)) :
    ∀ {w : ℝ → Phase1 → ℝ}, HRS.IsC12On T univ w → IsBackwardSol T ν E w →
      (∀ s ∈ Icc 0 T, ∀ z, 0 ≤ w s z) → ∀ {B : ℝ}, (∀ s ∈ Icc 0 T, ∀ z, |w s z| ≤ B) →
      (∀ s ∈ Icc 0 T, ∀ z, ‖fderiv ℝ (w s) z‖ ≤ B) →
      (∀ i, Measurable fun p : ℝ × (Fin k → Phase1) =>
        fluxJ ψ ζ a k m (auxDens P G₀ Ψ (tclamp T p.1)) (w (tclamp T p.1)) p.2 i) ∧
      (∀ i, Measurable fun p : ℝ × (Fin k → Phase1) =>
        fluxC ψ ξ a b E (tclamp T p.1) (auxDens P G₀ Ψ (tclamp T p.1)) (w (tclamp T p.1)) p.2 i) ∧
      (Measurable fun p : ℝ × (Fin k → Phase1) =>
        srcS1 ψ ζ a k m (auxDens P G₀ Ψ (tclamp T p.1)) (w (tclamp T p.1)) p.2) ∧
      (Measurable fun p : ℝ × (Fin k → Phase1) =>
        srcS2 ψ ζ a k m (auxDens P G₀ Ψ (tclamp T p.1)) (w (tclamp T p.1)) p.2) ∧
      (Measurable fun p : ℝ × (Fin k → Phase1) =>
        omSource (auxDens P G₀ Ψ (tclamp T p.1)) (w (tclamp T p.1))
          (fun j y => clipTerm ψ ξ a b E (k + m) (tclamp T p.1) y.1 (Fin.natAdd k j)) p.2) ∧
      (∃ M : ℝ → (Fin k → Phase1) → ℝ, ContinuousOn (uncurry M) (Icc 0 T ×ˢ univ) ∧
        ∀ r ∈ Icc 0 T, ∀ᵐ Z ∂(volume : Measure (Fin k → Phase1)),
          (∀ i, ‖fluxJ ψ ζ a k m (auxDens P G₀ Ψ r) (w r) Z i‖ ≤ M r Z ∧
            ‖fluxC ψ ξ a b E r (auxDens P G₀ Ψ r) (w r) Z i‖ ≤ M r Z) ∧
          |srcS1 ψ ζ a k m (auxDens P G₀ Ψ r) (w r) Z| ≤ M r Z ∧
          |srcS2 ψ ζ a k m (auxDens P G₀ Ψ r) (w r) Z| ≤ M r Z ∧
          |omSource (auxDens P G₀ Ψ r) (w r)
            (fun j y => clipTerm ψ ξ a b E (k + m) r y.1 (Fin.natAdd k j)) Z| ≤ M r Z) ∧
      ∀ {e χ : (Fin k → Phase1) → ℝ}, ContDiff ℝ 2 e → ContDiff ℝ 2 χ → HasCompactSupport χ →
        (∀ z, 0 ≤ χ z) → ∀ {Θ : ℝ → ℝ}, ContDiff ℝ 3 Θ →
        (∀ a b, Θ a + deriv Θ a * (b - a) ≤ Θ b) → ∀ t ∈ Icc 0 T,
        (∫ z, χ z * Θ (e z * markedMarginal k m (auxDens P G₀ Ψ t) (w t) z)) -
            ∫ z, χ z * Θ (e z * markedMarginal k m (auxDens P G₀ Ψ 0) (w 0) z) =
          ∫ r in Ioc 0 t, ellFun volume
            (fun r Z => fluxA ν (markedMarginal k m (auxDens P G₀ Ψ r) (w r))
              (retField ψ ζ a (k + m) E r Z) Z (fluxJ ψ ζ a k m (auxDens P G₀ Ψ r) (w r) Z)
              (fun i => fluxC ψ ξ a b E r (auxDens P G₀ Ψ r) (w r) Z i))
            (fun r Z => srcS1 ψ ζ a k m (auxDens P G₀ Ψ r) (w r) Z +
              srcS2 ψ ζ a k m (auxDens P G₀ Ψ r) (w r) Z +
              omSource (auxDens P G₀ Ψ r) (w r)
                (fun j y => clipTerm ψ ξ a b E (k + m) r y.1 (Fin.natAdd k j)) Z) r
            (fun z => e z * deriv Θ (e z * markedMarginal k m (auxDens P G₀ Ψ r) (w r) z) * χ z) := by
  intro w hw hbw hw0 B hwB hDwB
  have hT0 : 0 ≤ T := hT.le
  have hclm : ∀ r, tclamp T r ∈ Icc 0 T := tclamp_mem hT0
  have hclc : Continuous (tclamp T) := continuous_tclamp T
  set G : ℝ → PS (k + m) → ℝ := auxDens P G₀ Ψ with hGdef
  set wc : ℝ → Phase1 → ℝ := fun r => w (tclamp T r) with hwcdef
  have hwcs : ∀ s ∈ Icc 0 T, wc s = w s := fun s hs => by simp only [hwcdef, tclamp_eq hs]
  have hwslice : ∀ s ∈ Icc 0 T, Continuous (w s) := fun s hs => isC12On_continuous_slice hw hs
  have hDws : ∀ s ∈ Icc 0 T, Continuous (fderiv ℝ (w s)) := fun s hs =>
    isC12On_continuous_fderiv_slice hw hs
  have hwcm : ∀ r, Measurable (wc r) := fun r => (hwslice _ (hclm r)).measurable
  have hcm : Continuous fun p : ℝ × Phase1 => (tclamp T p.1, p.2) :=
    (hclc.comp continuous_fst).prodMk continuous_snd
  have hcmem : ∀ p : ℝ × Phase1, (tclamp T p.1, p.2) ∈ Icc 0 T ×ˢ (univ : Set Phase1) :=
    fun p => ⟨hclm _, mem_univ _⟩
  have hwcc : Continuous fun p : ℝ × Phase1 => wc p.1 p.2 := hw.cont.comp_continuous hcm hcmem
  have hDwcc : Continuous fun p : ℝ × Phase1 => fderiv ℝ (wc p.1) p.2 :=
    hw.cont_fderiv.comp_continuous hcm hcmem
  have hcm2 : Continuous fun p : ℝ × PS (k + m) => (tclamp T p.1, p.2) :=
    (hclc.comp continuous_fst).prodMk continuous_snd
  have hGcc : Continuous fun p : ℝ × PS (k + m) => G (tclamp T p.1) p.2 :=
    hGcont.comp_continuous hcm2 fun p => ⟨hclm _, mem_univ _⟩
  have hwB' : ∀ s ∈ Icc 0 T, ∀ z, |wc s z| ≤ B := fun s hs z => by
    rw [hwcs s hs]; exact hwB s hs z
  obtain ⟨hC2, hHc', hHd'⟩ := hreg B hwcm hwB' hwcc.continuousOn
  set H : ℝ → (Fin k → Phase1) → ℝ := fun s => markedMarginal k m (G s) (w s) with hHdef
  have hHc : ContinuousOn (uncurry H) (Icc 0 T ×ˢ univ) :=
    hHc'.congr fun p hp => by simp only [uncurry, hHdef, hwcs p.1 hp.1]
  have hHd : ContinuousOn (fun p : ℝ × (Fin k → Phase1) => fderiv ℝ (H p.1) p.2)
      (Icc 0 T ×ˢ univ) :=
    hHd'.congr fun p hp => by simp only [hHdef, hwcs p.1 hp.1]
  have hH2 : ∀ s ∈ Icc 0 T, ContDiff ℝ 2 (H s) := fun s hs => by
    have := hC2 s hs; rw [hwcs s hs] at this; exact this
  -- constants
  obtain ⟨K, hK0, hK⟩ := exists_bound_kLoc hψ hζ ha
  obtain ⟨bB, hbB'⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := T)).image_of_continuousOn
    hb.continuousOn |>.bddAbove
  have hbB : ∀ s ∈ Icc 0 T, b s ≤ bB := fun s hs => hbB' ⟨s, hs, rfl⟩
  have hbB0 : 0 ≤ bB := (hbpos 0).le.trans (hbB 0 ⟨le_rfl, hT0⟩)
  obtain ⟨M₀, hM₀⟩ : ∃ M₀ : ℝ, ∀ y, G₀ y ≤ M₀ := by
    obtain ⟨C, hC⟩ := hG₀.continuous.bounded_above_of_compact_support hG₀s
    exact ⟨C, fun y => (le_abs_self _).trans (by simpa [Real.norm_eq_abs] using hC y)⟩
  obtain ⟨R, hR0, hRsupp⟩ : ∃ R : ℝ, 0 ≤ R ∧ ∀ y, G₀ y ≠ 0 → ‖y‖ ≤ R := by
    obtain ⟨R, hR⟩ := hG₀s.isCompact.isBounded.exists_norm_le
    exact ⟨max R 0, le_max_right _ _, fun y hy =>
      (hR y (subset_tsupport _ hy)).trans (le_max_left _ _)⟩
  have hΨ' : ∀ t ∈ Icc 0 T, ∀ ω y, Ψ t ω (HRS.picardLim (zetaAuxDrift ψ ξ ζ a b E (k + m))
      (noiseVec (k + m) ν) (fun s => W' s ω) y t) = y := fun t ht => hΨ t ht.1
  have hjm' : ∀ t ∈ Icc 0 T, Measurable fun p : Ω × PS (k + m) => Ψ t p.1 p.2 :=
    fun t ht => hjm t ht.1
  have hGi : ∀ s ∈ Icc 0 T, Integrable (G s) := fun s hs => (hmass s hs.1).2.1
  have hGnn : ∀ s z, 0 ≤ G s z := h0
  have hwB1 : ∀ s ∈ Icc 0 T, ∀ z, |wc s z| ≤ max B 1 := fun s hs z =>
    (hwB' s hs z).trans (le_max_left _ _)
  have hDwB1 : ∀ s ∈ Icc 0 T, ∀ z, ‖fderiv ℝ (wc s) z‖ ≤ max B 1 := fun s hs z => by
    rw [hwcs s hs]; exact (hDwB s hs z).trans (le_max_left _ _)
  have hw0c : ∀ s ∈ Icc 0 T, ∀ z, 0 ≤ wc s z := fun s hs z => by
    rw [hwcs s hs]; exact hw0 s hs z
  have hwslc : ∀ s ∈ Icc 0 T, Continuous (wc s) := fun s hs => by
    rw [hwcs s hs]; exact hwslice s hs
  have hDwsc : ∀ s ∈ Icc 0 T, Continuous (fderiv ℝ (wc s)) := fun s hs => by
    rw [hwcs s hs]; exact hDws s hs
  obtain ⟨c, hc0, hcb⟩ := flux_bounds_gen (P := P) (k := k) (m := m) hW' hψ hξ hζ ha hb hbpos
    hE.toIsLipSpaceField hEM ν hG₀.continuous.measurable hG₀0 hM₀ hR0 hRsupp hT0 Ψ hΨ' hjm' hGi
    hwcm hwB1 hDwB1 hDwsc hGnn hw0c hE.continuous hbB (le_max_right _ _) hwslc hK
  -- clamped fields
  set Gc : ℝ → PS (k + m) → ℝ := fun r => G (tclamp T r) with hGcdef
  have hcr : ∀ r ∈ Icc 0 T, tclamp T r = r := fun r hr => tclamp_eq hr
  have hGcm : Measurable fun p : ℝ × PS (k + m) => Gc p.1 p.2 := hGcc.measurable
  have hJm : ∀ i, Measurable fun p : ℝ × (Fin k → Phase1) =>
      fluxJ ψ ζ a k m (Gc p.1) (wc p.1) p.2 i := fun i =>
    meas_fluxJ_gen hψ hζ ha m hGcm hwcc.measurable i
  have hCm : ∀ i, Measurable fun p : ℝ × (Fin k → Phase1) =>
      fluxC ψ ξ a b E (tclamp T p.1) (Gc p.1) (wc p.1) p.2 i := fun i =>
    measurable_fluxC_joint hξ hψ ha hb hbpos hE.continuous hclc hGcm hwcc.measurable i
  have hS1m := meas_srcS1_gen hψ hζ ha m hGcm hwcc.measurable hDwcc
  have hS2m := meas_srcS2_gen hψ hζ ha m hGcm hwcc.measurable hDwcc
  have hS3m := measurable_omSource_joint hξ hψ ha hb hbpos hE.continuous hclc hGcm
    hwcc.measurable hDwcc
  -- the majorant
  set M : ℝ → (Fin k → Phase1) → ℝ := fun r Z => (K + 2 * bB) * H r Z + c with hMdef
  have hMc : ContinuousOn (uncurry M) (Icc 0 T ×ˢ univ) :=
    (continuousOn_const.mul hHc).add continuousOn_const
  have hH0 : ∀ r ∈ Icc 0 T, ∀ Z, 0 ≤ H r Z := fun r hr Z =>
    markedMarginal_nonneg k m (hGnn r) (fun z => by rw [← hwcs r hr]; exact hw0c r hr z) Z
  have hbd : ∀ r ∈ Icc 0 T, ∀ᵐ Z ∂(volume : Measure (Fin k → Phase1)),
      (∀ i, ‖fluxJ ψ ζ a k m (Gc r) (wc r) Z i‖ ≤ M r Z ∧
        ‖fluxC ψ ξ a b E (tclamp T r) (Gc r) (wc r) Z i‖ ≤ M r Z) ∧
      |srcS1 ψ ζ a k m (Gc r) (wc r) Z| ≤ M r Z ∧ |srcS2 ψ ζ a k m (Gc r) (wc r) Z| ≤ M r Z ∧
      |omSource (Gc r) (wc r)
        (fun j y => clipTerm ψ ξ a b E (k + m) (tclamp T r) y.1 (Fin.natAdd k j)) Z| ≤ M r Z := by
    intro r hr
    obtain ⟨hJ, h1, h2, h3⟩ := hcb r hr
    have hCC : ∀ i, ∀ᵐ Z ∂(volume : Measure (Fin k → Phase1)),
        ‖fluxC ψ ξ a b E r (G r) (wc r) Z i‖ ≤ 2 * b r * markedMarginal k m (G r) (wc r) Z :=
      fun i => norm_fluxC_le_ae hξ (hGi r hr) (hGnn r) (hwcm r) (hw0c r hr) (hwB' r hr) (hbpos r) i
    have hcl := hcr r hr
    simp only [hGcdef, hcl]
    have hHr : markedMarginal k m (G r) (wc r) = H r := by simp only [hHdef, hwcs r hr]
    have hHn := hH0 r hr
    filter_upwards [hJ, h1, h2, ae_all_iff.2 hCC] with Z hJZ h1Z h2Z hCZ
    have hHZ := hHn Z
    have hMZ : (K + 2 * bB) * H r Z + c = M r Z := rfl
    rw [hHr] at hCZ
    have h3Z := h3 Z
    refine ⟨fun i => ⟨(hJZ i).trans ?_, (hCZ i).trans ?_⟩, ?_, ?_, ?_⟩
    · rw [hHr]
      nlinarith [mul_nonneg hbB0 hHZ]
    · nlinarith [mul_le_mul_of_nonneg_right (hbB r hr) hHZ]
    · nlinarith [mul_nonneg (add_nonneg hK0 (mul_nonneg two_pos.le hbB0)) hHZ]
    · nlinarith [mul_nonneg (add_nonneg hK0 (mul_nonneg two_pos.le hbB0)) hHZ]
    · nlinarith [mul_nonneg (add_nonneg hK0 (mul_nonneg two_pos.le hbB0)) hHZ]
  -- the weak equation
  have hweak : ∀ ψt : (Fin k → Phase1) → ℝ, ContDiff ℝ 2 ψt → HasCompactSupport ψt →
      ∀ t ∈ Icc 0 T, ∫ Z, ψt Z * H t Z = (∫ Z, ψt Z * H 0 Z) +
        ∫ s in Icc 0 t, ((∫ Z, retGen T ν (fun _ => ψt) ψ ζ a (k + m) E s Z * H s Z) +
          (∑ i, ∫ Z, fderiv ℝ ψt Z (vIn i (fluxJ ψ ζ a k m (Gc s) (wc s) Z i))) +
          (∑ i, ∫ Z, fderiv ℝ ψt Z (vIn i (fluxC ψ ξ a b E (tclamp T s) (Gc s) (wc s) Z i))) +
          (∫ Z, ψt Z * srcS1 ψ ζ a k m (Gc s) (wc s) Z) +
          (∫ Z, ψt Z * srcS2 ψ ζ a k m (Gc s) (wc s) Z) +
          ∫ Z, ψt Z * omSource (Gc s) (wc s)
            (fun j y => clipTerm ψ ξ a b E (k + m) (tclamp T s) y.1 (Fin.natAdd k j)) Z) := by
    intro ψt hψt hψs t' ht'
    obtain ⟨ρ, hρ⟩ := exists_radius_of_compactSupport hψs
    have key := cmp_marked_eq (P := P) hW' hae hψ hξ hζ ha hb hbpos hE.toIsLipSpaceField hEM hν
      hY₀ hY hG₀.continuous.measurable hlaw hG₀σ hT G (fun s hs => hdens s hs.1) hGi
      (φ := fun _ => ψt) (isC12On_timeIndep hψt T) (ρ := ρ) (fun s _ Z hZ => hρ Z hZ) hw hbw hwB
      hDwB ht'
    refine key.trans ?_
    congr 1
    refine setIntegral_congr_fun measurableSet_Icc fun s hs => ?_
    have hsI : s ∈ Icc 0 T := ⟨hs.1, hs.2.trans ht'.2⟩
    simp only [hGcdef, hcr s hsI, hwcs s hsI]
    rfl
  have hbd' : ∀ r ∈ Icc 0 T, ∀ᵐ Z ∂(volume : Measure (Fin k → Phase1)),
      (∀ i, ‖fluxJ ψ ζ a k m (G r) (w r) Z i‖ ≤ M r Z ∧
        ‖fluxC ψ ξ a b E r (G r) (w r) Z i‖ ≤ M r Z) ∧
      |srcS1 ψ ζ a k m (G r) (w r) Z| ≤ M r Z ∧ |srcS2 ψ ζ a k m (G r) (w r) Z| ≤ M r Z ∧
      |omSource (G r) (w r)
        (fun j y => clipTerm ψ ξ a b E (k + m) r y.1 (Fin.natAdd k j)) Z| ≤ M r Z := by
    intro r hr
    have := hbd r hr
    simp only [hGcdef, hcr r hr, hwcs r hr] at this
    exact this
  refine ⟨hJm, hCm, hS1m, hS2m, hS3m, ⟨M, hMc, hbd'⟩, ?_⟩
  intro e χ he hχ hχc hχ0 Θ hΘ hΘc t ht
  have key := energy_identity_flux (ψ := ψ) (ζ := ζ) (a := a) (N := k + m) (E := E) hT
    (H := H) hHc hHd hH2 hψ hζ ha hE.continuous
    (Jf := fun r Z => fluxJ ψ ζ a k m (Gc r) (wc r) Z)
    (Cf := fun r Z i => fluxC ψ ξ a b E (tclamp T r) (Gc r) (wc r) Z i)
    (S1 := fun r Z => srcS1 ψ ζ a k m (Gc r) (wc r) Z)
    (S2 := fun r Z => srcS2 ψ ζ a k m (Gc r) (wc r) Z)
    (S3 := fun r Z => omSource (Gc r) (wc r)
      (fun j y => clipTerm ψ ξ a b E (k + m) (tclamp T r) y.1 (Fin.natAdd k j)) Z)
    hJm hCm hS1m hS2m hS3m (M := M) hMc hbd he hχ hχc hχ0 hΘ hΘc hweak t ht
  rw [key]
  refine setIntegral_congr_fun measurableSet_Ioc fun r hr => ?_
  have hrI : r ∈ Icc 0 T := ⟨hr.1.le, hr.2.trans ht.2⟩
  unfold ellFun
  refine integral_congr_ae (Eventually.of_forall fun Z => ?_)
  simp only [hGcdef, hcr r hrI, hwcs r hrI]
  rfl

end TerminalFieldCoulomb.Hierarchy
