import Mathlib
import TerminalFieldCoulomb.Hierarchy.LqEpsConcrete

set_option linter.unusedSectionVars false

namespace TerminalFieldCoulomb.Hierarchy

open Set Function Filter Topology MeasureTheory
open scoped NNReal ENNReal
open TerminalFieldCoulomb.Potential TerminalFieldCoulomb.Existence TerminalFieldCoulomb.Glassey

section Meas

variable {k : ℕ}

/-- Joint measurability of the corrected bulk integrand `a'(r, Z)` from joint continuity of
`H`, `DH`, the retained field, and joint measurability of the flux/source families. -/
theorem measurable_lqA'_joint {ν : ℝ} {φ : (Fin k → Phase1) → ℝ} (hφ : ContDiff ℝ 2 φ)
    {Hc : ℝ → (Fin k → Phase1) → ℝ} {rf : ℝ → (Fin k → Phase1) → Fin k → Phase1}
    {Jc Cc : ℝ → (Fin k → Phase1) → Fin k → Space} {Bc : ℝ → (Fin k → Phase1) → ℝ}
    {p₁ p₂ pΦ : ℝ → ℝ}
    (hHc : Continuous (uncurry Hc))
    (hHd : Continuous fun p : ℝ × (Fin k → Phase1) => fderiv ℝ (Hc p.1) p.2)
    (hH2 : ∀ s, ContDiff ℝ 2 (Hc s))
    (hrf : Continuous fun p : ℝ × (Fin k → Phase1) => rf p.1 p.2)
    (hJm : ∀ i, Measurable fun p : ℝ × (Fin k → Phase1) => Jc p.1 p.2 i)
    (hCm : ∀ i, Measurable fun p : ℝ × (Fin k → Phase1) => Cc p.1 p.2 i)
    (hBm : Measurable fun p : ℝ × (Fin k → Phase1) => Bc p.1 p.2)
    (h1 : Measurable p₁) (h2 : Measurable p₂) (hΦ : Measurable pΦ) :
    Measurable (uncurry fun r => lqA' ν φ (Hc r) (rf r) (Jc r) (Cc r) (Bc r) p₁ p₂ pΦ) := by
  have hφ1 : ContDiff ℝ 1 φ := hφ.of_le (by norm_num)
  have hH1 : ∀ s, ContDiff ℝ 1 (Hc s) := fun s => (hH2 s).of_le (by norm_num)
  have hDφ : Continuous (fderiv ℝ φ) := hφ.continuous_fderiv (by norm_num)
  have hD2 : Continuous (fderiv ℝ (fderiv ℝ φ)) :=
    (hφ.fderiv_right (m := 1) (by norm_num)).continuous_fderiv one_ne_zero
  have hDF := continuous_fderiv_expWt hφ1 hHc hHd hH1
  have he : Continuous fun p : ℝ × (Fin k → Phase1) => Real.exp (φ p.2) :=
    Real.continuous_exp.comp (hφ.continuous.comp continuous_snd)
  have hFc : Continuous fun p : ℝ × (Fin k → Phase1) => expWt φ (Hc p.1) p.2 := he.mul hHc
  have hDφp : Continuous fun p : ℝ × (Fin k → Phase1) => fderiv ℝ φ p.2 :=
    hDφ.comp continuous_snd
  have hKm : Measurable fun p : ℝ × (Fin k → Phase1) =>
      ∑ i, vIn i (Jc p.1 p.2 i + Cc p.1 p.2 i) :=
    Finset.measurable_sum _ fun i _ => (vIn i).continuous.measurable.comp ((hJm i).add (hCm i))
  have hP1 : Measurable fun p : ℝ × (Fin k → Phase1) => p₁ (expWt φ (Hc p.1) p.2) :=
    h1.comp hFc.measurable
  have hP2 : Measurable fun p : ℝ × (Fin k → Phase1) => p₂ (expWt φ (Hc p.1) p.2) :=
    h2.comp hFc.measurable
  have hPΦ : Measurable fun p : ℝ × (Fin k → Phase1) => pΦ (expWt φ (Hc p.1) p.2) :=
    hΦ.comp hFc.measurable
  have hs1 : Continuous fun p : ℝ × (Fin k → Phase1) =>
      ∑ i : Fin k, ∑ c : Fin 3, (fderiv ℝ (expWt φ (Hc p.1)) p.2 (velBasis i c)) ^ 2 :=
    continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun c _ =>
      (hDF.clm_apply continuous_const).pow 2
  have hs2 : Continuous fun p : ℝ × (Fin k → Phase1) =>
      ∑ i : Fin k, ∑ c : Fin 3, (fderiv ℝ φ p.2 (velBasis i c)) ^ 2 :=
    continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun c _ =>
      (hDφp.clm_apply continuous_const).pow 2
  have hs3 : Continuous fun p : ℝ × (Fin k → Phase1) =>
      ∑ i : Fin k, ∑ c : Fin 3,
        fderiv ℝ (fderiv ℝ φ) p.2 (velBasis i c) (velBasis i c) :=
    continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun c _ =>
      ((hD2.comp continuous_snd).clm_apply continuous_const).clm_apply continuous_const
  have hm_φK : Measurable fun p : ℝ × (Fin k → Phase1) =>
      fderiv ℝ φ p.2 (∑ i, vIn i (Jc p.1 p.2 i + Cc p.1 p.2 i)) :=
    measurable_clm_pair hDφp.measurable hKm
  have hm_FK : Measurable fun p : ℝ × (Fin k → Phase1) =>
      fderiv ℝ (expWt φ (Hc p.1)) p.2 (∑ i, vIn i (Jc p.1 p.2 i + Cc p.1 p.2 i)) :=
    measurable_clm_pair hDF.measurable hKm
  have hm_rf : Measurable fun p : ℝ × (Fin k → Phase1) => fderiv ℝ φ p.2 (rf p.1 p.2) :=
    (hDφp.clm_apply hrf).measurable
  have he' := he.measurable
  have hF' := hFc.measurable
  have hD2c : ∀ (i : Fin k) (c : Fin 3), Continuous fun p : ℝ × (Fin k → Phase1) =>
      fderiv ℝ (fderiv ℝ φ) p.2 (velBasis i c) (velBasis i c) := fun i c =>
    ((hD2.comp continuous_snd).clm_apply continuous_const).clm_apply continuous_const
  unfold lqA' lqA uncurry
  refine Measurable.sub ?_ (measurable_const.mul
    (Finset.measurable_sum _ fun i _ => Finset.measurable_sum _ fun c _ =>
      (hD2c i c).measurable.mul hPΦ))
  exact (((((((measurable_const.mul hP2).mul hs1.measurable).add
    (((measurable_const.mul hF').mul hP1).mul hs2.measurable)).add
    ((hP1.mul hF').mul hm_rf)).add ((he'.mul hP1).mul hm_φK)).add
    ((he'.mul hP2).mul hm_FK)).add ((he'.mul hP1).mul hBm))

/-- Joint measurability of the corrected boundary integrand `bd'(χ; r, Z)`. -/
theorem measurable_lqBd'_joint {ν : ℝ} {φ χ : (Fin k → Phase1) → ℝ} (hφ : ContDiff ℝ 2 φ)
    (hχ : ContDiff ℝ 2 χ)
    {Hc : ℝ → (Fin k → Phase1) → ℝ} {rf : ℝ → (Fin k → Phase1) → Fin k → Phase1}
    {Jc Cc : ℝ → (Fin k → Phase1) → Fin k → Space}
    {p₁ pΦ pG : ℝ → ℝ}
    (hHc : Continuous (uncurry Hc))
    (hHd : Continuous fun p : ℝ × (Fin k → Phase1) => fderiv ℝ (Hc p.1) p.2)
    (hrf : Continuous fun p : ℝ × (Fin k → Phase1) => rf p.1 p.2)
    (hJm : ∀ i, Measurable fun p : ℝ × (Fin k → Phase1) => Jc p.1 p.2 i)
    (hCm : ∀ i, Measurable fun p : ℝ × (Fin k → Phase1) => Cc p.1 p.2 i)
    (h1 : Measurable p₁) (hΦ : Measurable pΦ) (hG : Measurable pG) :
    Measurable (uncurry fun r => lqBd' ν φ (Hc r) χ (rf r) (Jc r) (Cc r) p₁ pΦ pG) := by
  have hDφ : Continuous (fderiv ℝ φ) := hφ.continuous_fderiv (by norm_num)
  have hDχ : Continuous (fderiv ℝ χ) := hχ.continuous_fderiv (by norm_num)
  have he : Continuous fun p : ℝ × (Fin k → Phase1) => Real.exp (φ p.2) :=
    Real.continuous_exp.comp (hφ.continuous.comp continuous_snd)
  have hFc : Continuous fun p : ℝ × (Fin k → Phase1) => expWt φ (Hc p.1) p.2 := he.mul hHc
  have hDφp : Continuous fun p : ℝ × (Fin k → Phase1) => fderiv ℝ φ p.2 :=
    hDφ.comp continuous_snd
  have hDχp : Continuous fun p : ℝ × (Fin k → Phase1) => fderiv ℝ χ p.2 :=
    hDχ.comp continuous_snd
  have hHc' : Continuous fun p : ℝ × (Fin k → Phase1) => Hc p.1 p.2 := hHc
  have hKm : Measurable fun p : ℝ × (Fin k → Phase1) =>
      ∑ i, vIn i (Jc p.1 p.2 i + Cc p.1 p.2 i) :=
    Finset.measurable_sum _ fun i _ => (vIn i).continuous.measurable.comp ((hJm i).add (hCm i))
  have hP1 : Measurable fun p : ℝ × (Fin k → Phase1) => p₁ (expWt φ (Hc p.1) p.2) :=
    h1.comp hFc.measurable
  have hPΦ : Measurable fun p : ℝ × (Fin k → Phase1) => pΦ (expWt φ (Hc p.1) p.2) :=
    hΦ.comp hFc.measurable
  have hPG : Measurable fun p : ℝ × (Fin k → Phase1) => pG (expWt φ (Hc p.1) p.2) :=
    hG.comp hFc.measurable
  have hm_χK : Measurable fun p : ℝ × (Fin k → Phase1) =>
      fderiv ℝ χ p.2 (∑ i, vIn i (Jc p.1 p.2 i + Cc p.1 p.2 i)) :=
    measurable_clm_pair hDχp.measurable hKm
  have hSDH' : Continuous fun p : ℝ × (Fin k → Phase1) =>
      ∑ i, ∑ c, fderiv ℝ (Hc p.1) p.2 (velBasis i c) * fderiv ℝ χ p.2 (velBasis i c) :=
    continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun c _ =>
      (hHd.clm_apply continuous_const).mul (hDχp.clm_apply continuous_const)
  have hfl : Measurable fun p : ℝ × (Fin k → Phase1) =>
      fderiv ℝ χ p.2 (fluxA ν (Hc p.1) (rf p.1 p.2) p.2 (Jc p.1 p.2) (Cc p.1 p.2)) := by
    have : (fun p : ℝ × (Fin k → Phase1) =>
        fderiv ℝ χ p.2 (fluxA ν (Hc p.1) (rf p.1 p.2) p.2 (Jc p.1 p.2) (Cc p.1 p.2))) = fun p =>
        Hc p.1 p.2 * fderiv ℝ χ p.2 (rf p.1 p.2) -
          ν * ∑ i, ∑ c, fderiv ℝ (Hc p.1) p.2 (velBasis i c) * fderiv ℝ χ p.2 (velBasis i c) +
          fderiv ℝ χ p.2 (∑ i, vIn i (Jc p.1 p.2 i + Cc p.1 p.2 i)) := by
      funext p
      rw [apply_fluxA ν (Hc p.1) _ _ _ _ (fderiv ℝ χ p.2)]
    rw [this]
    exact (((hHc'.mul (hDχp.clm_apply hrf)).sub (continuous_const.mul hSDH')).measurable).add
      hm_χK
  have hdc : ∀ (i : Fin k) (c : Fin 3), Continuous fun p : ℝ × (Fin k → Phase1) =>
      fderiv ℝ χ p.2 (velBasis i c) * fderiv ℝ φ p.2 (velBasis i c) := fun i c =>
    (hDχp.clm_apply continuous_const).mul (hDφp.clm_apply continuous_const)
  unfold lqBd' uncurry
  exact ((measurable_const.mul (Finset.measurable_sum _ fun i _ =>
      Finset.measurable_sum _ fun c _ => (hdc i c).measurable.mul hPΦ)).sub
    (hPG.mul (hDχp.clm_apply hrf).measurable)).add
    ((he.measurable.mul hP1).mul hfl)

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ mΩ}
  {ψ : Space → ℝ} {ξ : ℝ → ℝ} {ζ a : ℝ} {b : ℝ → ℝ} {E : ℝ → Space → Space} {ν : ℝ}

/-- **Joint measurability** (`ham`, `hbm` of `ExhaustionData`) of the concrete bulk integrand
`a = lqA'` and boundary integrands `bd n = lqBd' (χ n)` of `fixedChiIdentity_marked`. -/
theorem fixedChi_marked_measurable [IsProbabilityMeasure P] {k m : ℕ}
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
          fderiv ℝ (markedMarginal k m (auxDens P G₀ Ψ p.1) (w p.1)) p.2) (Icc 0 T ×ˢ univ))
    {w : ℝ → Phase1 → ℝ} (hw : HRS.IsC12On T univ w) (hbw : IsBackwardSol T ν E w)
    (hw0 : ∀ s ∈ Icc 0 T, ∀ z, 0 ≤ w s z) {B : ℝ} (hwB : ∀ s ∈ Icc 0 T, ∀ z, |w s z| ≤ B)
    (hDwB : ∀ s ∈ Icc 0 T, ∀ z, ‖fderiv ℝ (w s) z‖ ≤ B)
    {φ : (Fin k → Phase1) → ℝ} (hφ : ContDiff ℝ 2 φ) {q : ℝ} (hq : 2 ≤ q)
    {χ : ℕ → (Fin k → Phase1) → ℝ} (hχ : ∀ n, ContDiff ℝ 2 (χ n))
    (hχc : ∀ n, HasCompactSupport (χ n)) (hχ0 : ∀ n z, 0 ≤ χ n z) :
    (Measurable (uncurry fun r => lqA' ν φ
        (markedMarginal k m (auxDens P G₀ Ψ (tclamp T r)) (w (tclamp T r)))
        (retField ψ ζ a (k + m) E r)
        (fluxJ ψ ζ a k m (auxDens P G₀ Ψ (tclamp T r)) (w (tclamp T r)))
        (fluxC ψ ξ a b E (tclamp T r) (auxDens P G₀ Ψ (tclamp T r)) (w (tclamp T r)))
        (fun Z => srcS1 ψ ζ a k m (auxDens P G₀ Ψ (tclamp T r)) (w (tclamp T r)) Z +
          srcS2 ψ ζ a k m (auxDens P G₀ Ψ (tclamp T r)) (w (tclamp T r)) Z +
          omSource (auxDens P G₀ Ψ (tclamp T r)) (w (tclamp T r))
            (fun j y => clipTerm ψ ξ a b E (k + m) (tclamp T r) y.1 (Fin.natAdd k j)) Z)
        (fun x => q * x ^ (q - 1)) (fun x => q * (q - 1) * x ^ (q - 2))
        (fun x => (q - 2) * x ^ q))) ∧
    (∀ n, Measurable (uncurry fun r => lqBd' ν φ
        (markedMarginal k m (auxDens P G₀ Ψ (tclamp T r)) (w (tclamp T r)))
        (χ n) (retField ψ ζ a (k + m) E r)
        (fluxJ ψ ζ a k m (auxDens P G₀ Ψ (tclamp T r)) (w (tclamp T r)))
        (fluxC ψ ξ a b E (tclamp T r) (auxDens P G₀ Ψ (tclamp T r)) (w (tclamp T r)))
        (fun x => q * x ^ (q - 1)) (fun x => (q - 2) * x ^ q) (fun x => (q - 1) * x ^ q))) := by
  have hT0 : 0 ≤ T := hT.le
  have hclm : ∀ r, tclamp T r ∈ Icc 0 T := tclamp_mem hT0
  have hclc : Continuous (tclamp T) := continuous_tclamp T
  have hcr : ∀ r ∈ Icc 0 T, tclamp T r = r := fun r hr => tclamp_eq hr
  have h0T : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, hT0⟩
  have hex := energy_identity_marked' hW' hae hψ hξ hζ ha hb hbpos hE hEM hν hY₀ hY hG₀ hG₀s hG₀0
    hlaw hG₀σ hT Ψ hΨ hjm h0 hmass hdens hGcont hreg hw hbw hw0 hwB hDwB
  obtain ⟨hJm, hCm, hS1m, hS2m, hS3m, ⟨M, hMc, hbd'⟩, hid⟩ := hex
  -- clamped regularity of `w`
  have hwslice : ∀ s ∈ Icc 0 T, Continuous (w s) := fun s hs => isC12On_continuous_slice hw hs
  have hcm : Continuous fun p : ℝ × Phase1 => (tclamp T p.1, p.2) :=
    (hclc.comp continuous_fst).prodMk continuous_snd
  have hcmem : ∀ p : ℝ × Phase1, (tclamp T p.1, p.2) ∈ Icc 0 T ×ˢ (univ : Set Phase1) :=
    fun p => ⟨hclm _, mem_univ _⟩
  have hwcc : Continuous fun p : ℝ × Phase1 => w (tclamp T p.1) p.2 :=
    hw.cont.comp_continuous hcm hcmem
  have hwcm : ∀ r, Measurable (w (tclamp T r)) := fun r => (hwslice _ (hclm r)).measurable
  have hwB' : ∀ s ∈ Icc 0 T, ∀ z, |w (tclamp T s) z| ≤ B := fun s hs z => by
    rw [hcr s hs]; exact hwB s hs z
  obtain ⟨hC2, hHc', hHd'⟩ := hreg B hwcm hwB' hwcc.continuousOn
  set G : ℝ → PS (k + m) → ℝ := auxDens P G₀ Ψ with hGdef
  set H : ℝ → (Fin k → Phase1) → ℝ := fun s => markedMarginal k m (G s) (w s) with hHdef
  have hH2 : ∀ s ∈ Icc 0 T, ContDiff ℝ 2 (H s) := fun s hs => by
    have := hC2 s hs; simpa only [hcr s hs] using this
  have hHc : ContinuousOn (uncurry H) (Icc 0 T ×ˢ univ) :=
    hHc'.congr fun p hp => by simp only [uncurry, hHdef, hcr p.1 hp.1]
  have hHd : ContinuousOn (fun p : ℝ × (Fin k → Phase1) => fderiv ℝ (H p.1) p.2)
      (Icc 0 T ×ˢ univ) :=
    hHd'.congr fun p hp => by simp only [hHdef, hcr p.1 hp.1]
  have hcmK : Continuous fun p : ℝ × (Fin k → Phase1) => (tclamp T p.1, p.2) :=
    (hclc.comp continuous_fst).prodMk continuous_snd
  have hcmemK : ∀ p : ℝ × (Fin k → Phase1),
      (tclamp T p.1, p.2) ∈ Icc 0 T ×ˢ (univ : Set (Fin k → Phase1)) :=
    fun p => ⟨hclm _, mem_univ _⟩
  -- the clamped fields
  set Hc : ℝ → (Fin k → Phase1) → ℝ := fun r => H (tclamp T r) with hHcdef
  set Jc : ℝ → (Fin k → Phase1) → Fin k → Space := fun r Z =>
    fluxJ ψ ζ a k m (G (tclamp T r)) (w (tclamp T r)) Z with hJcdef
  set Cc : ℝ → (Fin k → Phase1) → Fin k → Space := fun r Z =>
    fluxC ψ ξ a b E (tclamp T r) (G (tclamp T r)) (w (tclamp T r)) Z with hCcdef
  set Bc : ℝ → (Fin k → Phase1) → ℝ := fun r Z =>
    srcS1 ψ ζ a k m (G (tclamp T r)) (w (tclamp T r)) Z +
      srcS2 ψ ζ a k m (G (tclamp T r)) (w (tclamp T r)) Z +
      omSource (G (tclamp T r)) (w (tclamp T r))
        (fun j y => clipTerm ψ ξ a b E (k + m) (tclamp T r) y.1 (Fin.natAdd k j)) Z with hBcdef
  set Mc : ℝ → (Fin k → Phase1) → ℝ := fun r Z => 3 * M (tclamp T r) Z with hMcdef
  have hHcC : Continuous (uncurry Hc) := hHc.comp_continuous hcmK hcmemK
  have hHdC : Continuous fun p : ℝ × (Fin k → Phase1) => fderiv ℝ (Hc p.1) p.2 :=
    hHd.comp_continuous hcmK hcmemK
  have hH2c : ∀ s, ContDiff ℝ 2 (Hc s) := fun s => hH2 _ (hclm s)
  have hH0c : ∀ s ∈ Icc 0 T, ∀ Z, 0 ≤ Hc s Z := fun s _ Z =>
    markedMarginal_nonneg k m (h0 _) (hw0 _ (hclm s)) Z
  have hBm : Measurable fun p : ℝ × (Fin k → Phase1) => Bc p.1 p.2 :=
    (hS1m.add hS2m).add hS3m
  have hMcC : Continuous (uncurry Mc) :=
    (continuousOn_const.mul hMc).comp_continuous hcmK hcmemK
  have hbdc : ∀ r ∈ Icc 0 T, ∀ᵐ Z ∂(volume : Measure (Fin k → Phase1)),
      (∀ i, ‖Jc r Z i‖ ≤ Mc r Z ∧ ‖Cc r Z i‖ ≤ Mc r Z) ∧ |Bc r Z| ≤ Mc r Z := by
    intro r hr
    filter_upwards [hbd' r hr] with Z hZ
    obtain ⟨hJC, h1, h2, h3⟩ := hZ
    have hM0 : 0 ≤ M r Z := (abs_nonneg _).trans h1
    simp only [hMcdef, hJcdef, hCcdef, hBcdef, hcr r hr, hGdef]
    refine ⟨fun i => ⟨(hJC i).1.trans (by linarith), (hJC i).2.trans (by linarith)⟩, ?_⟩
    refine (abs_add_three _ _ _).trans ?_
    linarith
  have hrfc : Continuous fun p : ℝ × (Fin k → Phase1) => retField ψ ζ a (k + m) E p.1 p.2 :=
    continuous_retField hψ hζ ha hE.continuous
  have hJm' : ∀ i, Measurable fun p : ℝ × (Fin k → Phase1) => Jc p.1 p.2 i := hJm
  have hCm' : ∀ i, Measurable fun p : ℝ × (Fin k → Phase1) => Cc p.1 p.2 i := hCm
  have hq0 : 0 ≤ q := by linarith
  have hp1 : Measurable fun x : ℝ => q * x ^ (q - 1) :=
    measurable_const.mul (measurable_id.pow_const _)
  have hp2 : Measurable fun x : ℝ => q * (q - 1) * x ^ (q - 2) :=
    measurable_const.mul (measurable_id.pow_const _)
  have hpΦ : Measurable fun x : ℝ => (q - 2) * x ^ q :=
    measurable_const.mul (measurable_id.pow_const _)
  have hpG : Measurable fun x : ℝ => (q - 1) * x ^ q :=
    measurable_const.mul (measurable_id.pow_const _)
  refine ⟨?_, fun n => ?_⟩
  · exact measurable_lqA'_joint hφ hHcC hHdC hH2c hrfc hJm' hCm' hBm hp1 hp2 hpΦ
  · exact measurable_lqBd'_joint hφ (hχ n) hHcC hHdC hrfc hJm' hCm' hp1 hpΦ hpG

end Meas
end TerminalFieldCoulomb.Hierarchy
