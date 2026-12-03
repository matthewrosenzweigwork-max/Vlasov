import Mathlib
import TerminalFieldCoulomb.Hierarchy.FixedChiCast
import TerminalFieldCoulomb.Hierarchy.ExhaustionConcrete
import TerminalFieldCoulomb.Hierarchy.BarrierInputs
import TerminalFieldCoulomb.Hierarchy.MarginalWeightUnif
import TerminalFieldCoulomb.Hierarchy.MarginalC2

namespace TerminalFieldCoulomb.Hierarchy

open Set Function Filter Topology MeasureTheory
open scoped NNReal ENNReal
open TerminalFieldCoulomb.Potential TerminalFieldCoulomb.Existence TerminalFieldCoulomb.Glassey

section BdInt

variable {k : ℕ}

/-- **Integrability of the corrected boundary integrand** at one time slice: it vanishes off the
compact set `tsupport χ` (every term carries `Dχ`) and is a.e. dominated there by a continuous
function, built from the continuous `H`, `DH`, `rf`, `φ` and the continuous majorant `Mc` of the
a.e.-bounded fluxes `J`, `C`. -/
theorem integrable_lqBd'_of_bound {ν : ℝ} {φ H χ : (Fin k → Phase1) → ℝ}
    (hφ : ContDiff ℝ 2 φ) (hχc : HasCompactSupport χ)
    (hH : Continuous H) (hDH : Continuous (fderiv ℝ H))
    {rf : (Fin k → Phase1) → Fin k → Phase1} (hrf : Continuous rf)
    {J C : (Fin k → Phase1) → Fin k → Space} {p₁ pΦ pG : ℝ → ℝ}
    (hp₁ : Continuous p₁) (hpΦ : Continuous pΦ) (hpG : Continuous pG)
    {Mc : (Fin k → Phase1) → ℝ} (hMc : Continuous Mc)
    (hJC : ∀ᵐ Z ∂(volume : Measure (Fin k → Phase1)),
      ∀ i, ‖J Z i‖ ≤ Mc Z ∧ ‖C Z i‖ ≤ Mc Z)
    (hχ : ContDiff ℝ 2 χ)
    (hm : AEStronglyMeasurable (lqBd' ν φ H χ rf J C p₁ pΦ pG) volume) :
    Integrable (lqBd' ν φ H χ rf J C p₁ pΦ pG) (volume : Measure (Fin k → Phase1)) := by
  have := isAddHaar_volume_markCarrier k
  have hDφ : Continuous (fderiv ℝ φ) := hφ.continuous_fderiv (by norm_num)
  have hDχ : Continuous (fderiv ℝ χ) := hχ.continuous_fderiv (by norm_num)
  have he : Continuous fun Z => Real.exp (φ Z) := Real.continuous_exp.comp hφ.continuous
  have hF : Continuous (expWt φ H) := he.mul hH
  have hA0 : Continuous fun Z => fluxA0 ν H (rf Z) Z := by
    simp only [fluxA0]
    have h2 : Continuous fun Z : Fin k → Phase1 =>
        ∑ i, ∑ c, (fderiv ℝ H Z (velBasis i c)) • velBasis i c :=
      continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun c _ =>
        Continuous.smul (f := fun Z : Fin k → Phase1 => fderiv ℝ H Z (velBasis i c))
          (hDH.clm_apply continuous_const) continuous_const
    exact (Continuous.smul hH hrf).sub (Continuous.smul (f := fun _ => ν) continuous_const h2)
  set g : (Fin k → Phase1) → ℝ := fun Z =>
    |ν| * ∑ i : Fin k, ∑ c : Fin 3, ‖velBasis i c‖ ^ 2 * ‖fderiv ℝ φ Z‖ * |pΦ (expWt φ H Z)| +
      |pG (expWt φ H Z)| * ‖rf Z‖ +
      Real.exp (φ Z) * |p₁ (expWt φ H Z)| * (‖fluxA0 ν H (rf Z) Z‖ + ∑ _i : Fin k, (Mc Z + Mc Z))
    with hg
  have hgc : Continuous g := by
    simp only [hg]
    refine ((continuous_const.mul (continuous_finsetSum _ fun i _ => continuous_finsetSum _
      fun c _ => (continuous_const.mul hDφ.norm).mul (hpΦ.comp hF).abs)).add
      ((hpG.comp hF).abs.mul hrf.norm)).add ?_
    exact (he.mul (hp₁.comp hF).abs).mul (hA0.norm.add (continuous_finsetSum _ fun i _ =>
      hMc.add hMc))
  have hdc : Continuous fun Z => ‖fderiv ℝ χ Z‖ * g Z := hDχ.norm.mul hgc
  have hsupp : HasCompactSupport fun Z => ‖fderiv ℝ χ Z‖ * g Z :=
    ((hχc.fderiv (𝕜 := ℝ)).norm).mul_right
  refine (hdc.integrable_of_hasCompactSupport hsupp).mono' hm ?_
  filter_upwards [hJC] with Z hZ
  rw [Real.norm_eq_abs]
  refine (abs_lqBd'_le ν φ H χ rf J C p₁ pΦ pG Z).trans ?_
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  unfold lqBdMajor
  simp only [hg]
  have hfl : ‖fluxA ν H (rf Z) Z (J Z) (C Z)‖ ≤
      ‖fluxA0 ν H (rf Z) Z‖ + ∑ _i : Fin k, (Mc Z + Mc Z) :=
    (norm_fluxA_le _ _ _ _ _ _).trans (add_le_add le_rfl (Finset.sum_le_sum fun i _ =>
      add_le_add (hZ i).1 (hZ i).2))
  gcongr


variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ mΩ}
  {ψ : Space → ℝ} {ξ : ℝ → ℝ} {ζ a : ℝ} {b : ℝ → ℝ} {E : ℝ → Space → Space} {ν : ℝ}

/-- **Per-slice integrability of the boundary integrands** (`int_bd` of `ExhaustionData`) for the concrete
`bd′ = lqBd′ (χₙ)` of `fixedChiIdentity_marked`: for every `n` and `r ∈ [0, T]` the slice is
integrable (compact `tsupport χₙ`, continuous domination). -/
theorem fixedChi_marked_integrable_bd [IsProbabilityMeasure P] {k m : ℕ}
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
    ∀ n, ∀ r ∈ Icc 0 T, Integrable (lqBd' ν φ
        (markedMarginal k m (auxDens P G₀ Ψ (tclamp T r)) (w (tclamp T r)))
        (χ n) (retField ψ ζ a (k + m) E r)
        (fluxJ ψ ζ a k m (auxDens P G₀ Ψ (tclamp T r)) (w (tclamp T r)))
        (fluxC ψ ξ a b E (tclamp T r) (auxDens P G₀ Ψ (tclamp T r)) (w (tclamp T r)))
        (fun x => q * x ^ (q - 1)) (fun x => (q - 2) * x ^ q) (fun x => (q - 1) * x ^ q))
      (volume : Measure (Fin k → Phase1)) := by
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
  have hjoint := fun n => measurable_lqBd'_joint (ν := ν) hφ (hχ n) hHcC hHdC hrfc hJm' hCm' hp1 hpΦ hpG
  intro n r hr
  have hmeas : Measurable fun Z => uncurry (fun r => lqBd' ν φ (Hc r) (χ n)
      (retField ψ ζ a (k + m) E r) (Jc r) (Cc r) (fun x => q * x ^ (q - 1))
      (fun x => (q - 2) * x ^ q) (fun x => (q - 1) * x ^ q)) (r, Z) :=
    (hjoint n).comp measurable_prodMk_left
  have hslc : ∀ {β : Type} [TopologicalSpace β] (f : ℝ × (Fin k → Phase1) → β), Continuous f → Continuous fun Z => f (r, Z) :=
    fun f hf => hf.comp (continuous_const.prodMk continuous_id)
  have hcq : ∀ s : ℝ, 0 ≤ s → Continuous fun x : ℝ => x ^ s := fun s hs =>
    Real.continuous_rpow_const hs
  refine integrable_lqBd'_of_bound (φ := φ) (H := Hc r) (χ := χ n) hφ (hχc n) (hH2c r).continuous
    ((hH2c r).continuous_fderiv (by norm_num))
    (hslc (fun p : ℝ × (Fin k → Phase1) => retField ψ ζ a (k + m) E p.1 p.2) hrfc) (continuous_const.mul (hcq _ (by linarith)))
    (continuous_const.mul (hcq _ (by linarith))) (continuous_const.mul (hcq _ (by linarith)))
    (hslc (uncurry Mc) hMcC) ((hbdc r hr).mono fun Z hZ => hZ.1) (hχ n) hmeas.aestronglyMeasurable

/-- **Level-cast per-slice integrability of the boundary integrands** (`int_bd`). -/
theorem fixedChi_marked_integrable_bd_cast [IsProbabilityMeasure P] {N : ℕ} (k m : ℕ) (hkm : k + m = N)
    {W W' : ℝ≥0 → Ω → Fin N × Fin 3 → ℝ}
    (hW' : HRS.IsBrownianFiltration P ℱ W') (hae : ∀ᵐ ω ∂P, ∀ t, W' t ω = W t ω)
    (hψ : IsRadialMollifier ψ) (hξ : IsClipProfile ξ) (hζ : 0 < ζ) (ha : 0 < a)
    (hb : Continuous b) (hbpos : ∀ s, 0 < b s) {DE : ℝ → Space → Space →L[ℝ] Space}
    (hE : IsC1SpaceField E DE) {ME : ℝ} (hEM : ∀ s x, ‖E s x‖ ≤ ME) (hν : 0 ≤ ν)
    {Y₀ : Ω → PS N} (hY₀ : ∀ t : ℝ, Measurable[ℱ t] Y₀) {Y : ℝ → Ω → PS N}
    (hY : HRS.IsAdditiveSDESolution P ℱ W (zetaAuxDrift ψ ξ ζ a b E N)
      (noiseVec N ν) Y₀ (fun _ => ⊤) Y)
    {G₀ : PS N → ℝ} (hG₀ : ContDiff ℝ 2 G₀) (hG₀s : HasCompactSupport G₀)
    (hG₀0 : ∀ y, 0 ≤ G₀ y)
    (hlaw : P.map Y₀ = volume.withDensity fun y => ENNReal.ofReal (G₀ y))
    (hG₀σ : ∀ (σ : Equiv.Perm (Fin N)) y, G₀ (relabel σ y) = G₀ y) {T : ℝ} (hT : 0 < T)
    (Ψ : ℝ → Ω → PS N ≃ₜ PS N)
    (hΨ : ∀ t, 0 ≤ t → ∀ ω y, Ψ t ω (HRS.picardLim (zetaAuxDrift ψ ξ ζ a b E N)
        (noiseVec N ν) (fun s => W' s ω) y t) = y)
    (hjm : ∀ t, 0 ≤ t → Measurable fun p : Ω × PS N => Ψ t p.1 p.2)
    (h0 : ∀ s z, 0 ≤ auxDens P G₀ Ψ s z)
    (hmass : ∀ s, 0 ≤ s → Measurable (auxDens P G₀ Ψ s) ∧ Integrable (auxDens P G₀ Ψ s) ∧
        ∫ z, auxDens P G₀ Ψ s z = 1)
    (hdens : ∀ s, 0 ≤ s → ∀ h : PS N → ℝ, Measurable h → (∃ c, ∀ y, |h y| ≤ c) →
        ∫ ω, h (Y s ω) ∂P = ∫ z, auxDens P G₀ Ψ s z * h z)
    (hGcont : ContinuousOn (uncurry (auxDens P G₀ Ψ)) (Icc 0 T ×ˢ univ))
    (hreg : ∀ (B : ℝ) {w : ℝ → Phase1 → ℝ}, (∀ s, Measurable (w s)) →
        (∀ s ∈ Icc 0 T, ∀ z, |w s z| ≤ B) → ContinuousOn (uncurry w) (Icc 0 T ×ˢ univ) →
        (∀ s ∈ Icc (0 : ℝ) T, ContDiff ℝ 2 (markedMarginalCast k m hkm (auxDens P G₀ Ψ s) (w s))) ∧
        ContinuousOn (uncurry fun s => markedMarginalCast k m hkm (auxDens P G₀ Ψ s) (w s))
          (Icc 0 T ×ˢ univ) ∧
        ContinuousOn (fun p : ℝ × (Fin k → Phase1) =>
          fderiv ℝ (markedMarginalCast k m hkm (auxDens P G₀ Ψ p.1) (w p.1)) p.2) (Icc 0 T ×ˢ univ))
    {w : ℝ → Phase1 → ℝ} (hw : HRS.IsC12On T univ w) (hbw : IsBackwardSol T ν E w)
    (hw0 : ∀ s ∈ Icc 0 T, ∀ z, 0 ≤ w s z) {B : ℝ} (hwB : ∀ s ∈ Icc 0 T, ∀ z, |w s z| ≤ B)
    (hDwB : ∀ s ∈ Icc 0 T, ∀ z, ‖fderiv ℝ (w s) z‖ ≤ B)
    {φ : (Fin k → Phase1) → ℝ} (hφ : ContDiff ℝ 2 φ) {q : ℝ} (hq : 2 ≤ q)
    {χ : ℕ → (Fin k → Phase1) → ℝ} (hχ : ∀ n, ContDiff ℝ 2 (χ n))
    (hχc : ∀ n, HasCompactSupport (χ n)) (hχ0 : ∀ n z, 0 ≤ χ n z) :
    ∀ n, ∀ r ∈ Icc 0 T, Integrable (lqBd' ν φ
        (markedMarginalCast k m hkm (auxDens P G₀ Ψ (tclamp T r)) (w (tclamp T r)))
        (χ n) (retField ψ ζ a N E r)
        (fluxJ ψ ζ a k m (fun z => auxDens P G₀ Ψ (tclamp T r) (castPS hkm z)) (w (tclamp T r)))
        (fluxC ψ ξ a b E (tclamp T r) (fun z => auxDens P G₀ Ψ (tclamp T r) (castPS hkm z)) (w (tclamp T r)))
        (fun x => q * x ^ (q - 1)) (fun x => (q - 2) * x ^ q) (fun x => (q - 1) * x ^ q))
      (volume : Measure (Fin k → Phase1)) := by
  subst hkm
  exact fixedChi_marked_integrable_bd hW' hae hψ hξ hζ ha hb hbpos hE hEM hν hY₀ hY hG₀ hG₀s hG₀0 hlaw hG₀σ hT Ψ hΨ hjm h0 hmass hdens hGcont hreg hw hbw hw0 hwB hDwB hφ hq hχ hχc hχ0

end BdInt
section IntU

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ mΩ}
  {ψ : Space → ℝ} {ξ : ℝ → ℝ} {ζ a : ℝ} {b : ℝ → ℝ} {E : ℝ → Space → Space}

/-- **`int_u` of `ExhaustionData`** (level-cast `logWeight` form): at every `t ∈ [0, T]` the
`L^q` integrand `(P_k H_k(t))^q` is integrable.  Polynomial-weight mass and sup bound of `H_k`
come from `MarginalWeightUnif`/`MarginalC2` (uniform in `t`), the domination from
`integrable_retWeight_rpow`. -/
theorem fixedChi_marked_integrable_u [IsProbabilityMeasure P] {N : ℕ} (k m : ℕ) (hkm : k + m = N)
    {W' : ℝ≥0 → Ω → Fin N × Fin 3 → ℝ}
    (hW' : HRS.IsBrownianFiltration P ℱ W')
    (hψ : IsRadialMollifier ψ) (hξ : IsClipProfile ξ) (hζ : 0 < ζ) (ha : 0 < a)
    (hb : Continuous b) (hbpos : ∀ s, 0 < b s) {DE : ℝ → Space → Space →L[ℝ] Space}
    {D2E : ℝ → Space → Space →L[ℝ] (Space →L[ℝ] Space)}
    (hE : IsC1SpaceField E DE) (hE2 : ∀ t x, HasFDerivAt (DE t) (D2E t x) x)
    (hD2Ec : Continuous (uncurry D2E)) {BE₁ BE₂ : ℝ} (hBE₁ : ∀ t x, ‖DE t x‖ ≤ BE₁)
    (hBE₂ : ∀ t x, ‖D2E t x‖ ≤ BE₂) {ME : ℝ} (hEM : ∀ s x, ‖E s x‖ ≤ ME) (ν : ℝ)
    {G₀ : PS N → ℝ} (hG₀ : ContDiff ℝ 2 G₀) (hG₀s : HasCompactSupport G₀)
    {T : ℝ} (hT : 0 < T)
    (Ψ : ℝ → Ω → PS N ≃ₜ PS N)
    (hΨ : ∀ t, 0 ≤ t → ∀ ω y, Ψ t ω (HRS.picardLim (zetaAuxDrift ψ ξ ζ a b E N)
        (noiseVec N ν) (fun s => W' s ω) y t) = y)
    (hjm : ∀ t, 0 ≤ t → Measurable fun p : Ω × PS N => Ψ t p.1 p.2)
    (h0 : ∀ s z, 0 ≤ auxDens P G₀ Ψ s z)
    {w : ℝ → Phase1 → ℝ} (hw : HRS.IsC12On T univ w)
    (hw0 : ∀ s ∈ Icc 0 T, ∀ z, 0 ≤ w s z) {B : ℝ} (hwB : ∀ s ∈ Icc 0 T, ∀ z, |w s z| ≤ B)
    {Gp : Space → ℝ} (hGp : ContDiff ℝ 2 Gp) (hGp0 : ∀ x, 0 ≤ Gp x) {BG : ℝ}
    (hGB : ∀ x, Gp x ≤ BG) {q : ℝ} (hq : 2 ≤ q) :
    ∀ t ∈ Icc 0 T, Integrable (fun z => (retWeight N Gp z *
      markedMarginalCast k m hkm (auxDens P G₀ Ψ (tclamp T t)) (w (tclamp T t)) z) ^ q) := by
  subst hkm
  intro t ht
  have hcr : tclamp T t = t := tclamp_eq ht
  rw [hcr]
  obtain ⟨c₀, c₁, c₂, hc⟩ := zetaAux_markedMarginal_C2 (P := P) k m hW' hψ hξ hζ ha hb hbpos hE hE2
    hD2Ec hBE₁ hBE₂ hEM ν hG₀ hG₀s hT.le B
  obtain ⟨cw, cw₁, cw₂, hcw⟩ := zetaAux_markedMarginal_polyWeight_unif (P := P) k m hW' hψ hξ hζ ha hb
    hbpos hE hE2 hD2Ec hBE₁ hBE₂ hEM ν hG₀ hG₀s hT.le B (⌈16 * (k : ℝ) * q⌉₊ + 0)
  have hwm : Measurable (w t) := (isC12On_continuous_slice hw ht).measurable
  obtain ⟨h1, h2, -, -⟩ := hc ht (Ψ t) (hΨ t ht.1) (hjm t ht.1) hwm (hwB t ht)
  obtain ⟨hmass, -, -⟩ := hcw ht (Ψ t) (hΨ t ht.1) (hjm t ht.1) hwm (hwB t ht)
  set H := markedMarginal k m (fun z => ∫ ω, G₀ (Ψ t ω z) ∂P) (w t) with hH
  have hHm : Measurable H := h1.continuous.measurable
  have hH0 : ∀ Z, 0 ≤ H Z := fun Z => markedMarginal_nonneg k m (h0 t) (hw0 t ht) Z
  have hHB : ∀ Z, H Z ≤ max c₀ 0 := fun Z =>
    ((le_abs_self _).trans (by simpa [Real.norm_eq_abs] using h2 Z)).trans (le_max_left _ _)
  obtain ⟨C, -, hC⟩ := integrable_retWeight_rpow (N := k + m) (k := k) (G := Gp) hGp0 hGB
    hGp.continuous.measurable (le_max_right _ _) (s := q) (by linarith) 0
  have hcw0 : ∀ Z, ‖H Z‖ₑ = ‖H Z‖ₑ := fun _ => rfl
  have := (hC hHm hH0 hHB (c := max cw 0) (le_max_right _ _)
    (hmass.trans (ENNReal.ofReal_le_ofReal (le_max_left _ _)))).1
  simpa [markedMarginalCast, castPS_rfl, auxDens, hH] using this

end IntU

end TerminalFieldCoulomb.Hierarchy
