import Mathlib
import TerminalFieldCoulomb.Hierarchy.FluxForm
import TerminalFieldCoulomb.Hierarchy.MarkedEqExists
import TerminalFieldCoulomb.Hierarchy.MarkedBounded

/-!
# Concrete regularity inputs for the energy identity (`hier_smooth_regularity`, the corresponding source passage; A42)

For the explicit auxiliary density `G_N(s, z) = ∫ G₀(Ψ_s(ω, z)) dP(ω)` (`auxDens`) with
`G₀ ∈ C²_c`: `G_N` and `H_k` are jointly continuous in `(s, Z)`, `H_k(s)` is `C²`, and the
density property, mass one and nonnegativity hold.
-/

set_option linter.unusedSectionVars false

namespace TerminalFieldCoulomb.Hierarchy

open Set Function Filter Topology MeasureTheory
open scoped NNReal ENNReal
open TerminalFieldCoulomb.Potential TerminalFieldCoulomb.Existence TerminalFieldCoulomb.Glassey

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

/-- The explicit auxiliary density `G_N(s, z) = ∫ G₀(Ψ_s(ω, z)) dP(ω)`. -/
noncomputable def auxDens {N : ℕ} (P : Measure Ω) (G₀ : PS N → ℝ) (Ψ : ℝ → Ω → PS N ≃ₜ PS N)
    (s : ℝ) (z : PS N) : ℝ :=
  ∫ ω, G₀ (Ψ s ω z) ∂P


variable {P : Measure Ω} {ℱ : Filtration ℝ mΩ} {ψ : Space → ℝ} {ξ : ℝ → ℝ} {ζ a : ℝ}
  {b : ℝ → ℝ} {E : ℝ → Space → Space} {ν : ℝ}

theorem markedMarginal_zero_eq {N : ℕ} (G : PS (N + 0) → ℝ) (w : Phase1 → ℝ) (y : PS (N + 0)) :
    markedMarginal N 0 G w ((markSplitL N 0 y).1) = G y := by
  unfold markedMarginal
  have : Unique (Fin 0 → Phase1) := inferInstance
  have h1 : (volume : Measure (Fin 0 → Phase1)) = Measure.dirac default := by
    rw [show (volume : Measure (Fin 0 → Phase1)) = Measure.pi (fun _ : Fin 0 => (volume : Measure Phase1)) from rfl]
    exact Measure.pi_of_empty _ _ |>.trans (by congr)
  rw [h1, integral_dirac]
  simp only [Finset.univ_eq_empty, Finset.prod_empty, mul_one]
  congr 1
  have : ((markSplitL N 0 y).1, (default : Fin 0 → Phase1)) = markSplitL N 0 y := by
    exact Prod.ext rfl (Subsingleton.elim _ _)
  rw [← markSplitL_symm_apply, this]
  exact (markSplitL N 0).symm_apply_apply y

/-- **Level regularity** (A37 (1b), (1c)): given the density family `Ψ` with its basic properties,
`H_k(s) = markedMarginal k m (auxDens s) (w s)` is `C²` and `H_k, DH_k` are jointly continuous on
`[0,T] × (Fin k → Phase1)` for every jointly continuous bounded measurable mark `w`. -/
theorem marked_level_regular [IsProbabilityMeasure P] {k m : ℕ}
    {W' : ℝ≥0 → Ω → Fin (k + m) × Fin 3 → ℝ}
    (hW' : HRS.IsBrownianFiltration P ℱ W')
    (hψ : IsRadialMollifier ψ) (hξ : IsClipProfile ξ) (hζ : 0 < ζ) (ha : 0 < a)
    (hb : Continuous b) (hbpos : ∀ s, 0 < b s) {DE : ℝ → Space → Space →L[ℝ] Space}
    {D2E : ℝ → Space → Space →L[ℝ] (Space →L[ℝ] Space)}
    (hE : IsC1SpaceField E DE) (hE2 : ∀ t x, HasFDerivAt (DE t) (D2E t x) x)
    (hD2Ec : Continuous (uncurry D2E)) {BE₁ BE₂ : ℝ} (hBE₁ : ∀ t x, ‖DE t x‖ ≤ BE₁)
    (hBE₂ : ∀ t x, ‖D2E t x‖ ≤ BE₂) {ME : ℝ} (hEM : ∀ s x, ‖E s x‖ ≤ ME)
    {Y : ℝ → Ω → PS (k + m)}
    {G₀ : PS (k + m) → ℝ} (hG₀ : ContDiff ℝ 2 G₀) (hG₀s : HasCompactSupport G₀)
    {T : ℝ} (hT : 0 < T) (Ψ : ℝ → Ω → PS (k + m) ≃ₜ PS (k + m))
    (hΨ : ∀ t, 0 ≤ t → ∀ ω y, Ψ t ω (HRS.picardLim (zetaAuxDrift ψ ξ ζ a b E (k + m))
      (noiseVec (k + m) ν) (fun s => W' s ω) y t) = y)
    (hjm : ∀ t, 0 ≤ t → Measurable fun p : Ω × PS (k + m) => Ψ t p.1 p.2)
    (hYm : ∀ s, 0 ≤ s → Measurable (Y s))
    (hYc : ∀ ω, ContinuousOn (fun s => Y s ω) (Icc 0 T))
    (hGm : ∀ s, 0 ≤ s → Measurable (auxDens P G₀ Ψ s))
    (hGi : ∀ s, 0 ≤ s → Integrable (auxDens P G₀ Ψ s))
    (hdens : ∀ s, 0 ≤ s → ∀ h : PS (k + m) → ℝ, Measurable h → (∃ c, ∀ y, |h y| ≤ c) →
      ∫ ω, h (Y s ω) ∂P = ∫ z, auxDens P G₀ Ψ s z * h z)
    (B : ℝ) {w : ℝ → Phase1 → ℝ} (hwm : ∀ s, Measurable (w s))
    (hwB : ∀ s ∈ Icc 0 T, ∀ z, |w s z| ≤ B) (hwc : ContinuousOn (uncurry w) (Icc 0 T ×ˢ univ)) :
    (∀ s ∈ Icc (0 : ℝ) T, ContDiff ℝ 2 (markedMarginal k m (auxDens P G₀ Ψ s) (w s))) ∧
      ContinuousOn (uncurry fun s => markedMarginal k m (auxDens P G₀ Ψ s) (w s))
        (Icc 0 T ×ˢ univ) ∧
      ContinuousOn (fun p : ℝ × (Fin k → Phase1) =>
        fderiv ℝ (markedMarginal k m (auxDens P G₀ Ψ p.1) (w p.1)) p.2) (Icc 0 T ×ˢ univ) := by
  obtain ⟨c₀, c₁, c₂, hc⟩ := zetaAux_markedMarginal_C2 (P := P) k m hW' hψ hξ hζ ha
    hb hbpos hE hE2 hD2Ec hBE₁ hBE₂ hEM ν hG₀ hG₀s hT.le B
  have hs : ∀ s ∈ Icc (0 : ℝ) T, ContDiff ℝ 2 (markedMarginal k m (auxDens P G₀ Ψ s) (w s)) ∧
      (∀ Zk, ‖fderiv ℝ (markedMarginal k m (auxDens P G₀ Ψ s) (w s)) Zk‖ ≤ c₁) ∧
      (∀ Zk, ‖fderiv ℝ (fderiv ℝ (markedMarginal k m (auxDens P G₀ Ψ s) (w s))) Zk‖ ≤ c₂) :=
    fun s hs' => by
      obtain ⟨h1, -, h3, h4⟩ := hc hs' (Ψ s) (hΨ s hs'.1) (hjm s hs'.1) (hwm s) (hwB s hs')
      exact ⟨h1, h3, h4⟩
  refine ⟨fun s hs' => (hs s hs').1, ?_⟩
  exact markedMarginal_continuousOn_time (P := P) (B := B) (Y := Y) (G := auxDens P G₀ Ψ)
    hYm hYc hGm hGi hdens hwm hwB hwc hT.le (fun s hs' => (hs s hs').1)
    (fun s hs' => (hs s hs').2.1) (fun s hs' => (hs s hs').2.2)

/-- **Regularity package for the explicit density** (the corresponding source passage; A37 (1b), (1c)): the family
`Ψ` of inverse path maps from `zetaAux_marginal_density_mod`, the density `G = auxDens P G₀ Ψ`
with its properties, joint continuity of `G` on `[0,T] × PS N`, and for every bounded measurable
mark `w`, uniformly `C²` slices `H_k(s)`. -/
theorem aux_density_regular [IsProbabilityMeasure P] {k m : ℕ}
    {W W' : ℝ≥0 → Ω → Fin (k + m) × Fin 3 → ℝ}
    (hW' : HRS.IsBrownianFiltration P ℱ W') (hae : ∀ᵐ ω ∂P, ∀ t, W' t ω = W t ω)
    (hψ : IsRadialMollifier ψ) (hξ : IsClipProfile ξ) (hζ : 0 < ζ) (ha : 0 < a)
    (hb : Continuous b) (hbpos : ∀ s, 0 < b s) {DE : ℝ → Space → Space →L[ℝ] Space}
    {D2E : ℝ → Space → Space →L[ℝ] (Space →L[ℝ] Space)}
    (hE : IsC1SpaceField E DE) (hE2 : ∀ t x, HasFDerivAt (DE t) (D2E t x) x)
    (hD2Ec : Continuous (uncurry D2E)) {BE₁ BE₂ : ℝ} (hBE₁ : ∀ t x, ‖DE t x‖ ≤ BE₁)
    (hBE₂ : ∀ t x, ‖D2E t x‖ ≤ BE₂) {ME : ℝ} (hEM : ∀ s x, ‖E s x‖ ≤ ME)
    {Y₀ : Ω → PS (k + m)} (hY₀ : ∀ t : ℝ, Measurable[ℱ t] Y₀) {Y : ℝ → Ω → PS (k + m)}
    (hY : HRS.IsAdditiveSDESolution P ℱ W (zetaAuxDrift ψ ξ ζ a b E (k + m))
      (noiseVec (k + m) ν) Y₀ (fun _ => ⊤) Y)
    {G₀ : PS (k + m) → ℝ} (hG₀ : ContDiff ℝ 2 G₀) (hG₀s : HasCompactSupport G₀)
    (hG₀0 : ∀ y, 0 ≤ G₀ y)
    (hlaw : P.map Y₀ = volume.withDensity fun y => ENNReal.ofReal (G₀ y)) {T : ℝ} (hT : 0 < T) :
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
      ∀ (B : ℝ) {w : ℝ → Phase1 → ℝ}, (∀ s, Measurable (w s)) → (∀ s ∈ Icc 0 T, ∀ z, |w s z| ≤ B) →
        ContinuousOn (uncurry w) (Icc 0 T ×ˢ univ) →
        (∀ s ∈ Icc (0 : ℝ) T, ContDiff ℝ 2 (markedMarginal k m (auxDens P G₀ Ψ s) (w s))) ∧
        ContinuousOn (uncurry fun s => markedMarginal k m (auxDens P G₀ Ψ s) (w s))
          (Icc 0 T ×ˢ univ) ∧
        ContinuousOn (fun p : ℝ × (Fin k → Phase1) =>
          fderiv ℝ (markedMarginal k m (auxDens P G₀ Ψ p.1) (w p.1)) p.2) (Icc 0 T ×ˢ univ) := by
  obtain ⟨Ψ, hΨ, hjm, hdens, h0, -, hmeas, hmass, -⟩ :=
    zetaAux_marginal_density_mod hW' hae hψ hξ hζ ha hb hbpos hE hY₀
      hY hG₀.continuous.measurable hG₀0 hlaw
  have hGi : ∀ s, 0 ≤ s → Integrable (auxDens P G₀ Ψ s) := fun s hs =>
    Integrable.of_integral_ne_zero (by unfold auxDens; rw [hmass s hs]; exact one_ne_zero)
  have hYm : ∀ s, 0 ≤ s → Measurable (Y s) := fun s _ =>
    (hY.adapted s).mono (ℱ.le s) le_rfl
  have hYc : ∀ ω, ContinuousOn (fun s => Y s ω) (Icc 0 T) := fun ω =>
    hY.cont ω T hT.le (WithTop.coe_lt_top T)
  have hdens' : ∀ s, 0 ≤ s → ∀ h : PS (k + m) → ℝ, Measurable h → (∃ c, ∀ y, |h y| ≤ c) →
      ∫ ω, h (Y s ω) ∂P = ∫ z, auxDens P G₀ Ψ s z * h z := fun s hs h hh hc => hdens s hs h hh hc
  have hΨ' : ∀ t, 0 ≤ t → ∀ ω y, Ψ t ω (HRS.picardLim (zetaAuxDrift ψ ξ ζ a b E (k + m))
      (noiseVec (k + m) ν) (fun s => W' s ω) y t) = y := fun t ht ω y => (hΨ t ht ω).2 y
  have hjm' : ∀ t, 0 ≤ t → Measurable fun p : Ω × PS (k + m) => Ψ t p.1 p.2 :=
    fun t ht => hjm t ht
  have hGm : ∀ s, 0 ≤ s → Measurable (auxDens P G₀ Ψ s) := hmeas
  refine ⟨Ψ, hΨ', hjm', h0, fun s hs => ⟨hmeas s hs, hGi s hs, hmass s hs⟩, hdens, ?_, ?_⟩
  · -- joint continuity of `G` through level `(k + m, 0)` with the mark `1`
    have h := (marked_level_regular (P := P) (k := k + m) (m := 0) (W' := W') hW' hψ hξ hζ ha hb
      hbpos hE hE2 hD2Ec hBE₁ hBE₂ hEM (Y := Y) hG₀ hG₀s hT Ψ hΨ' hjm' hYm hYc hGm hGi hdens
      1 (w := fun _ _ => 1) (fun _ => measurable_const) (fun _ _ _ => by simp)
      continuousOn_const).2.1
    have hcomp : ContinuousOn (fun p : ℝ × PS (k + m) =>
        (p.1, (markSplitL (k + m) 0 p.2).1)) (Icc 0 T ×ˢ univ) :=
      (continuous_fst.prodMk (continuous_fst.comp ((markSplitL (k + m) 0).continuous.comp
        continuous_snd))).continuousOn
    refine (h.comp hcomp (fun p hp => ⟨hp.1, mem_univ _⟩)).congr fun p hp => ?_
    simp only [uncurry, comp]
    exact (markedMarginal_zero_eq _ _ _).symm
  · intro B w hwm hwB hwc
    have := marked_level_regular (P := P) (k := k) (m := m) (W' := W') hW' hψ hξ hζ ha hb hbpos hE
      hE2 hD2Ec hBE₁ hBE₂ hEM (Y := Y) hG₀ hG₀s hT Ψ hΨ' hjm' hYm hYc hGm hGi hdens B hwm hwB hwc
    exact ⟨this.1, this.2.1, this.2.2⟩

end TerminalFieldCoulomb.Hierarchy
