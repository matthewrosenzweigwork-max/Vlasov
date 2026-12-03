import Mathlib
import TerminalFieldCoulomb.Hierarchy.LqEpsFix
import TerminalFieldCoulomb.Hierarchy.LqInstanceArg
import TerminalFieldCoulomb.Hierarchy.BarrierFixedChi

/-!
# The concrete fixed-`χ` identity for `F = e^φ H` (`hier_smooth_regularity`, the corresponding source passage; A50)

`fixedChiIdentity_marked`: from the binders of `energy_identity_marked'`, for every sequence of
`C²` compactly supported cut-offs `χ n ≥ 0` and every `C²` `φ`, `q ≥ 2`, the registered
`FixedChiIdentity` for `u(t) = (e^φ H_t)^q`, bulk integrand `a = lqA'` and boundary integrand
`bd n = lqBd' (χ n)` at the limit scalar families, where all fields are the time-clamped ones
(`H_t = markedMarginal (auxDens (tclamp T t)) (w (tclamp T t))`, and the clamped exported fluxes).
-/

set_option linter.unusedSectionVars false

namespace TerminalFieldCoulomb.Hierarchy

open Set Function Filter Topology MeasureTheory
open scoped NNReal ENNReal
open TerminalFieldCoulomb.Potential TerminalFieldCoulomb.Existence TerminalFieldCoulomb.Glassey

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ mΩ}
  {ψ : Space → ℝ} {ξ : ℝ → ℝ} {ζ a : ℝ} {b : ℝ → ℝ} {E : ℝ → Space → Space} {ν : ℝ}

theorem fixedChiIdentity_marked [IsProbabilityMeasure P] {k m : ℕ}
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
    FixedChiIdentity (volume : Measure (Fin k → Phase1)) T χ
      (fun t z => (Real.exp (φ z) * markedMarginal k m (auxDens P G₀ Ψ (tclamp T t))
        (w (tclamp T t)) z) ^ q)
      (fun r => lqA' ν φ (markedMarginal k m (auxDens P G₀ Ψ (tclamp T r)) (w (tclamp T r)))
        (retField ψ ζ a (k + m) E r)
        (fluxJ ψ ζ a k m (auxDens P G₀ Ψ (tclamp T r)) (w (tclamp T r)))
        (fluxC ψ ξ a b E (tclamp T r) (auxDens P G₀ Ψ (tclamp T r)) (w (tclamp T r)))
        (fun Z => srcS1 ψ ζ a k m (auxDens P G₀ Ψ (tclamp T r)) (w (tclamp T r)) Z +
          srcS2 ψ ζ a k m (auxDens P G₀ Ψ (tclamp T r)) (w (tclamp T r)) Z +
          omSource (auxDens P G₀ Ψ (tclamp T r)) (w (tclamp T r))
            (fun j y => clipTerm ψ ξ a b E (k + m) (tclamp T r) y.1 (Fin.natAdd k j)) Z)
        (fun x => q * x ^ (q - 1)) (fun x => q * (q - 1) * x ^ (q - 2))
        (fun x => (q - 2) * x ^ q))
      (fun n r => lqBd' ν φ (markedMarginal k m (auxDens P G₀ Ψ (tclamp T r)) (w (tclamp T r)))
        (χ n) (retField ψ ζ a (k + m) E r)
        (fluxJ ψ ζ a k m (auxDens P G₀ Ψ (tclamp T r)) (w (tclamp T r)))
        (fluxC ψ ξ a b E (tclamp T r) (auxDens P G₀ Ψ (tclamp T r)) (w (tclamp T r)))
        (fun x => q * x ^ (q - 1)) (fun x => (q - 2) * x ^ q) (fun x => (q - 1) * x ^ q)) := by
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
  intro n t ht
  have hJm' : ∀ i, Measurable fun p : ℝ × (Fin k → Phase1) => Jc p.1 p.2 i := hJm
  have hCm' : ∀ i, Measurable fun p : ℝ × (Fin k → Phase1) => Cc p.1 p.2 i := hCm
  have hpre : ∀ ε ∈ Ioc (0 : ℝ) 1, ∀ t ∈ Icc 0 T,
      (∫ z, χ n z * thetaEps q ε (Real.exp (φ z) * Hc t z)) -
          ∫ z, χ n z * thetaEps q ε (Real.exp (φ z) * Hc 0 z) =
        ∫ r in Ioc 0 t, lqEllAt ν φ (Hc r) (χ n) (retField ψ ζ a (k + m) E r) (Jc r) (Cc r) (Bc r)
          (thP1 q ε) (thP2 q ε) (thPΦ q ε) (thPG q ε) := by
    intro ε hε t ht
    have key := hid (e := fun z => Real.exp (φ z)) (Real.contDiff_exp.comp hφ) (hχ n) (hχc n) (hχ0 n)
      (contDiff_thetaEps hε.1 3) (thetaEps_tangent hε.1 hq) t ht
    refine energy_identity_thetaEps_of (T := T) hψ hζ ha hE.continuous (Hf := Hc) (Jf := Jc)
      (Cf := Cc) (Bf := Bc) (fun s _ => hH2c s) (fun r _ i => (hJm' i).comp measurable_prodMk_left)
      (fun r _ i => (hCm' i).comp measurable_prodMk_left)
      (fun r _ => hBm.comp measurable_prodMk_left) (M := Mc) hMcC.continuousOn hbdc hφ (hχ n)
      (hχc n) hε.1 ht ?_
    have h0c : tclamp T 0 = 0 := hcr 0 h0T
    have htc : tclamp T t = t := hcr t ht
    simp only [hHcdef, hHdef, hGdef, h0c, htc] at *
    rw [key]
    refine setIntegral_congr_fun measurableSet_Ioc fun r hr => ?_
    have hrI : r ∈ Icc 0 T := ⟨hr.1.le, hr.2.trans ht.2⟩
    unfold ellFun
    refine integral_congr_ae (Eventually.of_forall fun Z => ?_)
    simp only [hJcdef, hCcdef, hBcdef, hcr r hrI]
  exact lq_fixed_chi_limit' hT0 hψ hζ ha hE.continuous hHcC hHdC hH2c hH0c hJm' hCm' hBm hMcC hbdc
    hφ (hχ n) (hχc n) hq hpre ht

end TerminalFieldCoulomb.Hierarchy
