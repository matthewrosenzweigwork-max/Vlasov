import Mathlib
import TerminalFieldCoulomb.Hierarchy.LqCastAssembly
import TerminalFieldCoulomb.Hierarchy.LqRegular
import TerminalFieldCoulomb.Hierarchy.MarkedEqExists
import TerminalFieldCoulomb.Hierarchy.MarkedEq
import TerminalFieldCoulomb.Hierarchy.AuxDensityMod

/-!
# `hier_smooth_regularity` assembled (`hier_smooth_regularity`, the corresponding source passage)

`hier_smooth_regularity`: at fixed `N = k + m`, `ζ`, with the launch density `G₀ ∈ C²_c`, there is a
family `Ψ` of inverse path maps such that the explicit density `G = auxDens P G₀ Ψ` has
(A) the density/regularity package of `aux_density_regular`; (B) uniform polynomial-weight
integrability of `G` and of `H_k, DH_k, D²H_k`; (C) the forward equation in density form
(`zetaAux_marginal_density_mod`); (D) eq:markedeq in weak form (`cmp_marked_eq`); (E) the
time-integrated `L^q` identity at every level-cast weight `P_k = retWeight` (conclusion of
`ExhaustionData.limit` applied to `fixedChiIdentity_marked_cast_logWeight`).

(E) carries, as ANTECEDENTS and clearly labelled, only the following uniform bounds as hypotheses: `hia` (`int_a`), `hKa` (`bound_a`: `∫|a(r)| ≤ K`) and `hKb` (`bound_bd`:
`∫|bd_n(r)| ≤ c_n → 0`), plus the cutoff-family properties `hχ1`, `hχt` and the boundedness `hGB`
of the pair weight `Gp`.
-/

set_option linter.unusedSectionVars false

namespace TerminalFieldCoulomb.Hierarchy

open Set Function Filter Topology MeasureTheory
open scoped NNReal ENNReal
open TerminalFieldCoulomb.Potential TerminalFieldCoulomb.Existence TerminalFieldCoulomb.Glassey

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ mΩ}
  {ψ : Space → ℝ} {ξ : ℝ → ℝ} {ζ a : ℝ} {b : ℝ → ℝ} {E : ℝ → Space → Space} {ν : ℝ}

/-- **`hier_smooth_regularity`** (the corresponding source passage). See the module docstring; the residual hypotheses of
the last conjunct are the uniform `L^1` bounds `hia`, `hKa`, `hKb`. -/
theorem hier_smooth_regularity [IsProbabilityMeasure P] {k m : ℕ}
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
    (hG₀σ : ∀ (σ : Equiv.Perm (Fin (k + m))) y, G₀ (relabel σ y) = G₀ y) {T : ℝ} (hT : 0 < T) :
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
    {Gp : Space → ℝ} (hGp : ContDiff ℝ 2 Gp) (hGp0 : ∀ x, 0 ≤ Gp x) {BG : ℝ} (hGB : ∀ x, Gp x ≤ BG) {q : ℝ} (hq : 2 ≤ q)
    {χ : ℕ → (Fin k → Phase1) → ℝ} (hχ : ∀ n, ContDiff ℝ 2 (χ n))
    (hχc : ∀ n, HasCompactSupport (χ n)) (hχ0 : ∀ n z, 0 ≤ χ n z)
    (hχ1 : ∀ n z, χ n z ≤ 1) (hχt : ∀ z, Tendsto (fun n => χ n z) atTop (𝓝 1))
    (hia : ∀ r ∈ Icc 0 T, Integrable (lqACast k m rfl P G₀ Ψ T w Gp q ν ψ ξ ζ a b E r)
      (volume : Measure (Fin k → Phase1)))
    (hKa : ∃ K : ℝ, ∀ r ∈ Icc 0 T,
      ∫ x, |lqACast k m rfl P G₀ Ψ T w Gp q ν ψ ξ ζ a b E r x| ≤ K)
    (hKb : ∃ c : ℕ → ℝ, Tendsto c atTop (𝓝 0) ∧ ∀ n, ∀ r ∈ Icc 0 T,
      ∫ x, |lqBdCast k m rfl P G₀ Ψ T w Gp q ν ψ ξ ζ a b E χ n r x| ≤ c n),
    IntervalIntegrable (fun r => ∫ x, lqACast k m rfl P G₀ Ψ T w Gp q ν ψ ξ ζ a b E r x) volume 0 T ∧
      ContinuousOn (fun t => ∫ x, lqUCast k m rfl P G₀ Ψ T w Gp q t x) (Icc 0 T) ∧
      ∀ t ∈ Icc 0 T, ∫ x, lqUCast k m rfl P G₀ Ψ T w Gp q t x =
        (∫ x, lqUCast k m rfl P G₀ Ψ T w Gp q 0 x) +
          ∫ r in (0 : ℝ)..t, ∫ x, lqACast k m rfl P G₀ Ψ T w Gp q ν ψ ξ ζ a b E r x) := by
  have hgm : Measurable G₀ := hG₀.continuous.measurable
  obtain ⟨Ψ, hΨ, hjm, h0, hmass, hdens, hGcont, hreg⟩ := aux_density_regular hW' hae hψ hξ hζ ha hb
    hbpos hE hE2 hD2Ec hBE₁ hBE₂ hEM hY₀ hY hG₀ hG₀s hG₀0 hlaw hT
  have hGi : ∀ s, 0 ≤ s → Integrable (auxDens P G₀ Ψ s) := fun s hs => (hmass s hs).2.1
  obtain ⟨Ψ', hΨ', -, -, -, -, -, -, hfw⟩ := zetaAux_marginal_density_mod hW' hae hψ hξ hζ ha hb
    hbpos hE hY₀ hY hgm hG₀0 hlaw
  have hcongr : ∀ t, 0 ≤ t → ∀ z, ∫ ω, G₀ (Ψ' t ω z) ∂P = auxDens P G₀ Ψ t z := by
    intro t ht z
    unfold auxDens
    refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
    set Φ := fun y => HRS.picardLim (zetaAuxDrift ψ ξ ζ a b E (k + m)) (noiseVec (k + m) ν)
      (fun s => W' s ω) y t
    have h1 : Φ (Ψ t ω z) = z := (Ψ t ω).injective (by rw [hΨ t ht ω]) 
    show G₀ (Ψ' t ω z) = G₀ (Ψ t ω z)
    rw [← h1, (hΨ' t ht ω).2, hΨ t ht ω]
  obtain ⟨a₀, -, -, h₀, -, -⟩ := exists_bound_contDiff_two_compactSupport hG₀ hG₀s
  obtain ⟨R, hR0, hRsupp⟩ : ∃ R : ℝ, 0 ≤ R ∧ ∀ y, G₀ y ≠ 0 → ‖y‖ ≤ R := by
    obtain ⟨R, hR⟩ := hG₀s.isCompact.isBounded.exists_norm_le
    exact ⟨max R 0, le_max_right _ _, fun y hy =>
      (hR y (subset_tsupport _ hy)).trans (le_max_left _ _)⟩
  have hB1 : ∀ p : ℕ, ∃ C : ℝ, ∀ t ∈ Icc 0 T,
      ∫⁻ y, ENNReal.ofReal ((1 + ‖y‖) ^ p) * ‖auxDens P G₀ Ψ t y‖ₑ ≤ ENNReal.ofReal C := by
    intro p
    obtain ⟨C, hC⟩ := zetaAux_density_polyWeight_unif (P := P) hW' hψ hξ hζ ha hb hbpos
      hE.toIsLipSpaceField hEM ν hgm (M₀ := a₀) (fun y => by simpa [Real.norm_eq_abs] using h₀ y)
      hR0 hRsupp hT.le p
    exact ⟨C, fun t ht => hC ht (Ψ t) (hΨ t ht.1) (hjm t ht.1)⟩
  have hB2 : ∀ (B : ℝ) (p : ℕ), ∃ c₀ c₁ c₂ : ℝ, ∀ t ∈ Icc 0 T, ∀ {w : Phase1 → ℝ}, Measurable w →
      (∀ z, |w z| ≤ B) →
        (∫⁻ Zk, ENNReal.ofReal ((1 + ‖Zk‖) ^ p) *
            ‖markedMarginal k m (auxDens P G₀ Ψ t) w Zk‖ₑ ≤ ENNReal.ofReal c₀) ∧
        (∫⁻ Zk, ENNReal.ofReal ((1 + ‖Zk‖) ^ p) *
            ‖fderiv ℝ (markedMarginal k m (auxDens P G₀ Ψ t) w) Zk‖ₑ ≤ ENNReal.ofReal c₁) ∧
        (∫⁻ Zk, ENNReal.ofReal ((1 + ‖Zk‖) ^ p) *
            ‖fderiv ℝ (fderiv ℝ (markedMarginal k m (auxDens P G₀ Ψ t) w)) Zk‖ₑ ≤
              ENNReal.ofReal c₂) := by
    intro B p
    obtain ⟨c₀, c₁, c₂, hc⟩ := zetaAux_markedMarginal_polyWeight_unif (P := P) k m hW' hψ hξ hζ ha hb
      hbpos hE hE2 hD2Ec hBE₁ hBE₂ hEM ν hG₀ hG₀s hT.le B p
    exact ⟨c₀, c₁, c₂, fun t ht w hw hwB => hc ht (Ψ t) (hΨ t ht.1) (hjm t ht.1) hw hwB⟩
  have hC : ∀ {T₁ : ℝ}, 0 ≤ T₁ → ∀ {f : ℝ → PS (k + m) → ℝ}, HRS.IsC12On T₁ univ f → ∀ {C : ℝ},
      (∀ t ∈ Icc 0 T₁, ∀ y, |f t y| ≤ C) → (∀ t ∈ Icc 0 T₁, ∀ y, ‖fderiv ℝ (f t) y‖ ≤ C) →
      (∀ t ∈ Icc 0 T₁, ∀ y,
        |genDrift T₁ f (zetaAuxDrift ψ ξ ζ a b E (k + m)) (noiseVec (k + m) ν) t y| ≤ C) →
      ∀ {t : ℝ}, t ∈ Icc 0 T₁ →
        ∫ z, auxDens P G₀ Ψ t z * f t z = (∫ z, auxDens P G₀ Ψ 0 z * f 0 z) +
          ∫ s in Icc 0 t, ∫ z, auxDens P G₀ Ψ s z *
            genDrift T₁ f (zetaAuxDrift ψ ξ ζ a b E (k + m)) (noiseVec (k + m) ν) s z := by
    intro T₁ hT₁ f hf C hfC hDf hgen t ht
    have key := hfw hT₁ hf hfC hDf hgen ht
    simp only [hcongr t ht.1, hcongr 0 le_rfl] at key
    rw [key]
    congr 1
    refine setIntegral_congr_fun measurableSet_Icc fun s hs => ?_
    simp only [hcongr s hs.1]
  refine ⟨Ψ, hΨ, hjm, h0, hmass, hdens, hGcont, hreg, hB1, hB2, hC, ?_, ?_⟩
  · intro T₁ hT₁ φ hφ ρ hφρ w hw hbw B hwB hDwB t ht
    exact cmp_marked_eq hW' hae hψ hξ hζ ha hb hbpos hE.toIsLipSpaceField hEM hν hY₀ hY hgm hlaw
      hG₀σ hT₁ (auxDens P G₀ Ψ) (fun s hs => hdens s hs.1) (fun s hs => hGi s hs.1) hφ hφρ hw hbw
      hwB hDwB ht
  · intro w hw hbw hw0 B hwB hDwB Gp hGp hGp0 BG hGB q hq χ hχ hχc hχ0 hχ1 hχt hia hKa hKb
    exact lq_integrated_identity_cast k m rfl hW' hae hψ hξ hζ ha hb hbpos hE hEM hν hE2 hD2Ec hBE₁
      hBE₂ hY₀ hY hG₀ hG₀s hG₀0 hlaw hG₀σ hT Ψ hΨ hjm h0 hmass hdens hGcont hreg hw hbw hw0 hwB
      hDwB hGp hGp0 hGB hq hχ hχc hχ0 hχ1 hχt hia hKa hKb

end TerminalFieldCoulomb.Hierarchy
