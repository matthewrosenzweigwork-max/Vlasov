import Mathlib
import TerminalFieldCoulomb.Hierarchy.FixedChiInt

/-!
# Assembly of `hier_smooth_regularity` (the corresponding source passage): `ExhaustionData` and the integrated `L^q`
identity at a level `k` of an `N`-particle system (level-cast, weight `P_k = retWeight`)

* `lqUCast`, `lqACast`, `lqBdCast`: the concrete `u`, `a = lqA'`, `bd = lqBd'` of
  `fixedChiIdentity_marked_cast_logWeight`.
* `exhaustionData_lqCast`: `ExhaustionData` for them; the ONLY residual hypotheses are the
  integrability bound `int_a`, `bound_a` (uniform `L^1` bound of `a`) and `bound_bd`
  (`‖bd_n‖_{L^1} <= c_n -> 0`), labelled `hia`, `hKa`, `hKb`.
* `lq_integrated_identity_cast`: the time-integrated `L^q` identity (conclusion of
  `ExhaustionData.limit`) from the fixed-cutoff identity.
-/

namespace TerminalFieldCoulomb.Hierarchy

open Set Function Filter Topology MeasureTheory
open scoped NNReal ENNReal
open TerminalFieldCoulomb.Potential TerminalFieldCoulomb.Existence TerminalFieldCoulomb.Glassey

section Defs

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

/-- The `L^q` integrand `u(t) = (P_k H_k(t))^q` (time-clamped at `T`). -/
noncomputable def lqUCast {N : ℕ} (k m : ℕ) (hkm : k + m = N) (P : Measure Ω) (G₀ : PS N → ℝ)
    (Ψ : ℝ → Ω → PS N ≃ₜ PS N) (T : ℝ) (w : ℝ → Phase1 → ℝ) (Gp : Space → ℝ) (q : ℝ)
    (t : ℝ) (z : Fin k → Phase1) : ℝ :=
  (retWeight N Gp z * markedMarginalCast k m hkm (auxDens P G₀ Ψ (tclamp T t))
    (w (tclamp T t)) z) ^ q

/-- The bulk integrand `a = lqA'` of the fixed-cutoff identity at `φ = logWeight N Gp`. -/
noncomputable def lqACast {N : ℕ} (k m : ℕ) (hkm : k + m = N) (P : Measure Ω) (G₀ : PS N → ℝ)
    (Ψ : ℝ → Ω → PS N ≃ₜ PS N) (T : ℝ) (w : ℝ → Phase1 → ℝ) (Gp : Space → ℝ) (q ν : ℝ)
    (ψ : Space → ℝ) (ξ : ℝ → ℝ) (ζ a : ℝ) (b : ℝ → ℝ) (E : ℝ → Space → Space)
    (r : ℝ) (z : Fin k → Phase1) : ℝ :=
  lqA' ν (logWeight N Gp) (markedMarginalCast k m hkm (auxDens P G₀ Ψ (tclamp T r)) (w (tclamp T r)))
    (retField ψ ζ a N E r)
    (fluxJ ψ ζ a k m (fun z => auxDens P G₀ Ψ (tclamp T r) (castPS hkm z)) (w (tclamp T r)))
    (fluxC ψ ξ a b E (tclamp T r) (fun z => auxDens P G₀ Ψ (tclamp T r) (castPS hkm z)) (w (tclamp T r)))
    (fun Z => srcS1 ψ ζ a k m (fun z => auxDens P G₀ Ψ (tclamp T r) (castPS hkm z)) (w (tclamp T r)) Z +
      srcS2 ψ ζ a k m (fun z => auxDens P G₀ Ψ (tclamp T r) (castPS hkm z)) (w (tclamp T r)) Z +
      omSource (fun z => auxDens P G₀ Ψ (tclamp T r) (castPS hkm z)) (w (tclamp T r))
        (fun j y => clipTerm ψ ξ a b E (k + m) (tclamp T r) y.1 (Fin.natAdd k j)) Z)
    (fun x => q * x ^ (q - 1)) (fun x => q * (q - 1) * x ^ (q - 2))
    (fun x => (q - 2) * x ^ q) z

/-- The boundary integrand `bd n = lqBd' (χ n)`. -/
noncomputable def lqBdCast {N : ℕ} (k m : ℕ) (hkm : k + m = N) (P : Measure Ω) (G₀ : PS N → ℝ)
    (Ψ : ℝ → Ω → PS N ≃ₜ PS N) (T : ℝ) (w : ℝ → Phase1 → ℝ) (Gp : Space → ℝ) (q ν : ℝ)
    (ψ : Space → ℝ) (ξ : ℝ → ℝ) (ζ a : ℝ) (b : ℝ → ℝ) (E : ℝ → Space → Space)
    (χ : ℕ → (Fin k → Phase1) → ℝ) (n : ℕ) (r : ℝ) (z : Fin k → Phase1) : ℝ :=
  lqBd' ν (logWeight N Gp) (markedMarginalCast k m hkm (auxDens P G₀ Ψ (tclamp T r)) (w (tclamp T r)))
    (χ n) (retField ψ ζ a N E r)
    (fluxJ ψ ζ a k m (fun z => auxDens P G₀ Ψ (tclamp T r) (castPS hkm z)) (w (tclamp T r)))
    (fluxC ψ ξ a b E (tclamp T r) (fun z => auxDens P G₀ Ψ (tclamp T r) (castPS hkm z)) (w (tclamp T r)))
    (fun x => q * x ^ (q - 1)) (fun x => (q - 2) * x ^ q) (fun x => (q - 1) * x ^ q) z

end Defs

section Assembly

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ mΩ}
  {ψ : Space → ℝ} {ξ : ℝ → ℝ} {ζ a : ℝ} {b : ℝ → ℝ} {E : ℝ → Space → Space} {ν : ℝ}

/-- **`ExhaustionData` for the concrete level-cast data** (node `hier_smooth_regularity`).
Residual hypotheses (the uniform `L^1` bounds assumed by this lemma): `hia`
(`int_a`), `hKa` (`bound_a`), `hKb` (`bound_bd`). Everything else is derived: `meas_a`/`meas_bd`
(`fixedChi_marked_measurable_cast`), `int_bd` (`fixedChi_marked_integrable_bd_cast`), `int_u`
(`fixedChi_marked_integrable_u`). `hGB` is the boundedness of the pair weight `Gp`. -/
theorem exhaustionData_lqCast [IsProbabilityMeasure P] {N : ℕ} (k m : ℕ) (hkm : k + m = N)
    {W W' : ℝ≥0 → Ω → Fin N × Fin 3 → ℝ}
    (hW' : HRS.IsBrownianFiltration P ℱ W') (hae : ∀ᵐ ω ∂P, ∀ t, W' t ω = W t ω)
    (hψ : IsRadialMollifier ψ) (hξ : IsClipProfile ξ) (hζ : 0 < ζ) (ha : 0 < a)
    (hb : Continuous b) (hbpos : ∀ s, 0 < b s) {DE : ℝ → Space → Space →L[ℝ] Space}
    (hE : IsC1SpaceField E DE) {ME : ℝ} (hEM : ∀ s x, ‖E s x‖ ≤ ME) (hν : 0 ≤ ν)
    {D2E : ℝ → Space → Space →L[ℝ] (Space →L[ℝ] Space)}
    (hE2 : ∀ t x, HasFDerivAt (DE t) (D2E t x) x)
    (hD2Ec : Continuous (uncurry D2E)) {BE₁ BE₂ : ℝ} (hBE₁ : ∀ t x, ‖DE t x‖ ≤ BE₁)
    (hBE₂ : ∀ t x, ‖D2E t x‖ ≤ BE₂)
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
    {Gp : Space → ℝ} (hGp : ContDiff ℝ 2 Gp) (hGp0 : ∀ x, 0 ≤ Gp x) {BG : ℝ} (hGB : ∀ x, Gp x ≤ BG) {q : ℝ} (hq : 2 ≤ q)
    {χ : ℕ → (Fin k → Phase1) → ℝ} (hχ : ∀ n, ContDiff ℝ 2 (χ n))
    (hχc : ∀ n, HasCompactSupport (χ n)) (hχ0 : ∀ n z, 0 ≤ χ n z)
    (hχ1 : ∀ n z, χ n z ≤ 1) (hχt : ∀ z, Tendsto (fun n => χ n z) atTop (𝓝 1))
    (hia : ∀ r ∈ Icc 0 T, Integrable (lqACast k m hkm P G₀ Ψ T w Gp q ν ψ ξ ζ a b E r)
      (volume : Measure (Fin k → Phase1)))
    (hKa : ∃ K : ℝ, ∀ r ∈ Icc 0 T,
      ∫ x, |lqACast k m hkm P G₀ Ψ T w Gp q ν ψ ξ ζ a b E r x| ≤ K)
    (hKb : ∃ c : ℕ → ℝ, Tendsto c atTop (𝓝 0) ∧ ∀ n, ∀ r ∈ Icc 0 T,
      ∫ x, |lqBdCast k m hkm P G₀ Ψ T w Gp q ν ψ ξ ζ a b E χ n r x| ≤ c n) :
    ExhaustionData (volume : Measure (Fin k → Phase1)) T χ
      (lqUCast k m hkm P G₀ Ψ T w Gp q) (lqACast k m hkm P G₀ Ψ T w Gp q ν ψ ξ ζ a b E)
      (lqBdCast k m hkm P G₀ Ψ T w Gp q ν ψ ξ ζ a b E χ) := by
  have hφ := contDiff_logWeight (N := N) (k := k) hGp hGp0
  obtain ⟨hma, hmbd⟩ := fixedChi_marked_measurable_cast k m hkm hW' hae hψ hξ hζ ha hb hbpos hE hEM hν
    hY₀ hY hG₀ hG₀s hG₀0 hlaw hG₀σ hT Ψ hΨ hjm h0 hmass hdens hGcont hreg hw hbw hw0 hwB hDwB hφ hq
    hχ hχc hχ0
  have hbi := fixedChi_marked_integrable_bd_cast k m hkm hW' hae hψ hξ hζ ha hb hbpos hE hEM hν
    hY₀ hY hG₀ hG₀s hG₀0 hlaw hG₀σ hT Ψ hΨ hjm h0 hmass hdens hGcont hreg hw hbw hw0 hwB hDwB hφ hq
    hχ hχc hχ0
  have hiu := fixedChi_marked_integrable_u k m hkm hW' hψ hξ hζ ha hb hbpos hE hE2 hD2Ec hBE₁ hBE₂
    hEM ν hG₀ hG₀s hT Ψ hΨ hjm h0 hw hw0 hwB hGp hGp0 hGB hq
  exact ⟨hχ0, hχ1, hχt, fun n => (hχ n).continuous.measurable, hiu, hma, hmbd, hia, hKa, hbi, hKb⟩

/-- **Integrated `L^q` identity at level `k`** (`hier_smooth_regularity`, the corresponding source passage):
`N(t) = ∫ u(t)` is continuous on `[0, T]`, `g = ∫ a` is interval integrable and
`N(t) = N(0) + ∫₀ᵗ g`, for `u = (P_k H_k)^q`, `a = lqA'`. Same residuals as `exhaustionData_lqCast`. -/
theorem lq_integrated_identity_cast [IsProbabilityMeasure P] {N : ℕ} (k m : ℕ) (hkm : k + m = N)
    {W W' : ℝ≥0 → Ω → Fin N × Fin 3 → ℝ}
    (hW' : HRS.IsBrownianFiltration P ℱ W') (hae : ∀ᵐ ω ∂P, ∀ t, W' t ω = W t ω)
    (hψ : IsRadialMollifier ψ) (hξ : IsClipProfile ξ) (hζ : 0 < ζ) (ha : 0 < a)
    (hb : Continuous b) (hbpos : ∀ s, 0 < b s) {DE : ℝ → Space → Space →L[ℝ] Space}
    (hE : IsC1SpaceField E DE) {ME : ℝ} (hEM : ∀ s x, ‖E s x‖ ≤ ME) (hν : 0 ≤ ν)
    {D2E : ℝ → Space → Space →L[ℝ] (Space →L[ℝ] Space)}
    (hE2 : ∀ t x, HasFDerivAt (DE t) (D2E t x) x)
    (hD2Ec : Continuous (uncurry D2E)) {BE₁ BE₂ : ℝ} (hBE₁ : ∀ t x, ‖DE t x‖ ≤ BE₁)
    (hBE₂ : ∀ t x, ‖D2E t x‖ ≤ BE₂)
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
    {Gp : Space → ℝ} (hGp : ContDiff ℝ 2 Gp) (hGp0 : ∀ x, 0 ≤ Gp x) {BG : ℝ} (hGB : ∀ x, Gp x ≤ BG) {q : ℝ} (hq : 2 ≤ q)
    {χ : ℕ → (Fin k → Phase1) → ℝ} (hχ : ∀ n, ContDiff ℝ 2 (χ n))
    (hχc : ∀ n, HasCompactSupport (χ n)) (hχ0 : ∀ n z, 0 ≤ χ n z)
    (hχ1 : ∀ n z, χ n z ≤ 1) (hχt : ∀ z, Tendsto (fun n => χ n z) atTop (𝓝 1))
    (hia : ∀ r ∈ Icc 0 T, Integrable (lqACast k m hkm P G₀ Ψ T w Gp q ν ψ ξ ζ a b E r)
      (volume : Measure (Fin k → Phase1)))
    (hKa : ∃ K : ℝ, ∀ r ∈ Icc 0 T,
      ∫ x, |lqACast k m hkm P G₀ Ψ T w Gp q ν ψ ξ ζ a b E r x| ≤ K)
    (hKb : ∃ c : ℕ → ℝ, Tendsto c atTop (𝓝 0) ∧ ∀ n, ∀ r ∈ Icc 0 T,
      ∫ x, |lqBdCast k m hkm P G₀ Ψ T w Gp q ν ψ ξ ζ a b E χ n r x| ≤ c n) :
    IntervalIntegrable (fun r => ∫ x, lqACast k m hkm P G₀ Ψ T w Gp q ν ψ ξ ζ a b E r x) volume 0 T ∧
      ContinuousOn (fun t => ∫ x, lqUCast k m hkm P G₀ Ψ T w Gp q t x) (Icc 0 T) ∧
      ∀ t ∈ Icc 0 T, ∫ x, lqUCast k m hkm P G₀ Ψ T w Gp q t x =
        (∫ x, lqUCast k m hkm P G₀ Ψ T w Gp q 0 x) +
          ∫ r in (0 : ℝ)..t, ∫ x, lqACast k m hkm P G₀ Ψ T w Gp q ν ψ ξ ζ a b E r x := by
  have := isAddHaar_volume_markCarrier k
  have hED := exhaustionData_lqCast k m hkm hW' hae hψ hξ hζ ha hb hbpos hE hEM hν hE2 hD2Ec hBE₁ hBE₂
    hY₀ hY hG₀ hG₀s hG₀0 hlaw hG₀σ hT Ψ hΨ hjm h0 hmass hdens hGcont hreg hw hbw hw0 hwB hDwB hGp hGp0
    hGB hq hχ hχc hχ0 hχ1 hχt hia hKa hKb
  have hid := fixedChiIdentity_marked_cast_logWeight k m hkm hW' hae hψ hξ hζ ha hb hbpos hE hEM hν
    hY₀ hY hG₀ hG₀s hG₀0 hlaw hG₀σ hT Ψ hΨ hjm h0 hmass hdens hGcont hreg hw hbw hw0 hwB hDwB hGp hGp0
    hq hχ hχc hχ0
  exact hED.limit hT.le hid


end Assembly
end TerminalFieldCoulomb.Hierarchy
