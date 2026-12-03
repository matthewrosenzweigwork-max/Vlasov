import Mathlib
import TerminalFieldCoulomb.Hierarchy.MarkedLevels
import TerminalFieldCoulomb.Hierarchy.NormWeight
import TerminalFieldCoulomb.Hierarchy.FixedChiMeas

set_option linter.unusedSectionVars false

namespace TerminalFieldCoulomb.Hierarchy

open Set Function Filter Topology MeasureTheory
open scoped NNReal ENNReal
open TerminalFieldCoulomb.Potential TerminalFieldCoulomb.Existence TerminalFieldCoulomb.Glassey

section Cast

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ mΩ}
  {ψ : Space → ℝ} {ξ : ℝ → ℝ} {ζ a : ℝ} {b : ℝ → ℝ} {E : ℝ → Space → Space} {ν : ℝ}

/-- `φ = log P_k` is globally `C²` on the marked carrier for `C²` pair potentials `G ≥ 0`. -/
theorem contDiff_logWeight {N k : ℕ} {G : Space → ℝ} (hG : ContDiff ℝ 2 G) (hG0 : ∀ x, 0 ≤ G x) :
    ContDiff ℝ 2 (logWeight N G (k := k)) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · have : (logWeight N G (k := 0)) = fun _ => 0 := by
      funext Z; simp [logWeight]
    rw [this]; exact contDiff_const
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have he := contDiff_retEnergy (N := N) (k := k) hG
  have hpos : ∀ Z : Fin k → Phase1, 1 + retEnergy N G Z / k ≠ 0 := fun Z => by
    have := retEnergy_nonneg (N := N) hG0 Z
    positivity
  have : ContDiff ℝ 2 fun Z : Fin k → Phase1 => Real.log (1 + retEnergy N G Z / k) :=
    ContDiff.log (contDiff_const.add (he.div_const _)) hpos
  exact contDiff_const.mul this

/-- **Level-cast `fixedChiIdentity_marked`**: one `N`-particle system, the identity at the level `k`
with `m` omitted labels, `k + m = N`, the density transported by `castPS`. -/
theorem fixedChiIdentity_marked_cast [IsProbabilityMeasure P] {N : ℕ} (k m : ℕ) (hkm : k + m = N)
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
    FixedChiIdentity (volume : Measure (Fin k → Phase1)) T χ
      (fun t z => (Real.exp (φ z) * markedMarginalCast k m hkm (auxDens P G₀ Ψ (tclamp T t))
        (w (tclamp T t)) z) ^ q)
      (fun r => lqA' ν φ (markedMarginalCast k m hkm (auxDens P G₀ Ψ (tclamp T r)) (w (tclamp T r)))
        (retField ψ ζ a N E r)
        (fluxJ ψ ζ a k m (fun z => auxDens P G₀ Ψ (tclamp T r) (castPS hkm z)) (w (tclamp T r)))
        (fluxC ψ ξ a b E (tclamp T r) (fun z => auxDens P G₀ Ψ (tclamp T r) (castPS hkm z)) (w (tclamp T r)))
        (fun Z => srcS1 ψ ζ a k m (fun z => auxDens P G₀ Ψ (tclamp T r) (castPS hkm z)) (w (tclamp T r)) Z +
          srcS2 ψ ζ a k m (fun z => auxDens P G₀ Ψ (tclamp T r) (castPS hkm z)) (w (tclamp T r)) Z +
          omSource (fun z => auxDens P G₀ Ψ (tclamp T r) (castPS hkm z)) (w (tclamp T r))
            (fun j y => clipTerm ψ ξ a b E (k + m) (tclamp T r) y.1 (Fin.natAdd k j)) Z)
        (fun x => q * x ^ (q - 1)) (fun x => q * (q - 1) * x ^ (q - 2))
        (fun x => (q - 2) * x ^ q))
      (fun n r => lqBd' ν φ (markedMarginalCast k m hkm (auxDens P G₀ Ψ (tclamp T r)) (w (tclamp T r)))
        (χ n) (retField ψ ζ a N E r)
        (fluxJ ψ ζ a k m (fun z => auxDens P G₀ Ψ (tclamp T r) (castPS hkm z)) (w (tclamp T r)))
        (fluxC ψ ξ a b E (tclamp T r) (fun z => auxDens P G₀ Ψ (tclamp T r) (castPS hkm z)) (w (tclamp T r)))
        (fun x => q * x ^ (q - 1)) (fun x => (q - 2) * x ^ q) (fun x => (q - 1) * x ^ q)) := by
  subst hkm
  exact fixedChiIdentity_marked hW' hae hψ hξ hζ ha hb hbpos hE hEM hν hY₀ hY hG₀ hG₀s hG₀0 hlaw hG₀σ hT Ψ hΨ hjm h0 hmass hdens hGcont hreg hw hbw hw0 hwB hDwB hφ hq hχ hχc hχ0

/-- **Level-cast `fixedChiIdentity_marked` at `φ = logWeight N Gp`** (`e^φ = retWeight N Gp`): one `N`-particle system, the identity at the level `k`
with `m` omitted labels, `k + m = N`, the density transported by `castPS`. -/
theorem fixedChiIdentity_marked_cast_logWeight [IsProbabilityMeasure P] {N : ℕ} (k m : ℕ) (hkm : k + m = N)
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
    {Gp : Space → ℝ} (hGp : ContDiff ℝ 2 Gp) (hGp0 : ∀ x, 0 ≤ Gp x) {q : ℝ} (hq : 2 ≤ q)
    {χ : ℕ → (Fin k → Phase1) → ℝ} (hχ : ∀ n, ContDiff ℝ 2 (χ n))
    (hχc : ∀ n, HasCompactSupport (χ n)) (hχ0 : ∀ n z, 0 ≤ χ n z) :
    FixedChiIdentity (volume : Measure (Fin k → Phase1)) T χ
      (fun t z => (retWeight N Gp z * markedMarginalCast k m hkm (auxDens P G₀ Ψ (tclamp T t))
        (w (tclamp T t)) z) ^ q)
      (fun r => lqA' ν (logWeight N Gp) (markedMarginalCast k m hkm (auxDens P G₀ Ψ (tclamp T r)) (w (tclamp T r)))
        (retField ψ ζ a N E r)
        (fluxJ ψ ζ a k m (fun z => auxDens P G₀ Ψ (tclamp T r) (castPS hkm z)) (w (tclamp T r)))
        (fluxC ψ ξ a b E (tclamp T r) (fun z => auxDens P G₀ Ψ (tclamp T r) (castPS hkm z)) (w (tclamp T r)))
        (fun Z => srcS1 ψ ζ a k m (fun z => auxDens P G₀ Ψ (tclamp T r) (castPS hkm z)) (w (tclamp T r)) Z +
          srcS2 ψ ζ a k m (fun z => auxDens P G₀ Ψ (tclamp T r) (castPS hkm z)) (w (tclamp T r)) Z +
          omSource (fun z => auxDens P G₀ Ψ (tclamp T r) (castPS hkm z)) (w (tclamp T r))
            (fun j y => clipTerm ψ ξ a b E (k + m) (tclamp T r) y.1 (Fin.natAdd k j)) Z)
        (fun x => q * x ^ (q - 1)) (fun x => q * (q - 1) * x ^ (q - 2))
        (fun x => (q - 2) * x ^ q))
      (fun n r => lqBd' ν (logWeight N Gp) (markedMarginalCast k m hkm (auxDens P G₀ Ψ (tclamp T r)) (w (tclamp T r)))
        (χ n) (retField ψ ζ a N E r)
        (fluxJ ψ ζ a k m (fun z => auxDens P G₀ Ψ (tclamp T r) (castPS hkm z)) (w (tclamp T r)))
        (fluxC ψ ξ a b E (tclamp T r) (fun z => auxDens P G₀ Ψ (tclamp T r) (castPS hkm z)) (w (tclamp T r)))
        (fun x => q * x ^ (q - 1)) (fun x => (q - 2) * x ^ q) (fun x => (q - 1) * x ^ q)) := by
  have h := fixedChiIdentity_marked_cast k m hkm hW' hae hψ hξ hζ ha hb hbpos hE hEM hν hY₀ hY hG₀ hG₀s
    hG₀0 hlaw hG₀σ hT Ψ hΨ hjm h0 hmass hdens hGcont hreg hw hbw hw0 hwB hDwB
    (contDiff_logWeight (N := N) hGp hGp0) hq hχ hχc hχ0
  have hu : (fun t (z : Fin k → Phase1) => (Real.exp (logWeight N Gp z) *
      markedMarginalCast k m hkm (auxDens P G₀ Ψ (tclamp T t)) (w (tclamp T t)) z) ^ q) =
      fun t z => (retWeight N Gp z *
      markedMarginalCast k m hkm (auxDens P G₀ Ψ (tclamp T t)) (w (tclamp T t)) z) ^ q := by
    funext t z; rw [exp_logWeight hGp0]
  rw [hu] at h
  exact h

/-- **Level-cast joint measurability** (`meas_a`, `meas_bd` of `ExhaustionData`). -/
theorem fixedChi_marked_measurable_cast [IsProbabilityMeasure P] {N : ℕ} (k m : ℕ) (hkm : k + m = N)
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
    (Measurable (uncurry fun r => lqA' ν φ
        (markedMarginalCast k m hkm (auxDens P G₀ Ψ (tclamp T r)) (w (tclamp T r)))
        (retField ψ ζ a N E r)
        (fluxJ ψ ζ a k m (fun z => auxDens P G₀ Ψ (tclamp T r) (castPS hkm z)) (w (tclamp T r)))
        (fluxC ψ ξ a b E (tclamp T r) (fun z => auxDens P G₀ Ψ (tclamp T r) (castPS hkm z)) (w (tclamp T r)))
        (fun Z => srcS1 ψ ζ a k m (fun z => auxDens P G₀ Ψ (tclamp T r) (castPS hkm z)) (w (tclamp T r)) Z +
          srcS2 ψ ζ a k m (fun z => auxDens P G₀ Ψ (tclamp T r) (castPS hkm z)) (w (tclamp T r)) Z +
          omSource (fun z => auxDens P G₀ Ψ (tclamp T r) (castPS hkm z)) (w (tclamp T r))
            (fun j y => clipTerm ψ ξ a b E (k + m) (tclamp T r) y.1 (Fin.natAdd k j)) Z)
        (fun x => q * x ^ (q - 1)) (fun x => q * (q - 1) * x ^ (q - 2))
        (fun x => (q - 2) * x ^ q))) ∧
    (∀ n, Measurable (uncurry fun r => lqBd' ν φ
        (markedMarginalCast k m hkm (auxDens P G₀ Ψ (tclamp T r)) (w (tclamp T r)))
        (χ n) (retField ψ ζ a N E r)
        (fluxJ ψ ζ a k m (fun z => auxDens P G₀ Ψ (tclamp T r) (castPS hkm z)) (w (tclamp T r)))
        (fluxC ψ ξ a b E (tclamp T r) (fun z => auxDens P G₀ Ψ (tclamp T r) (castPS hkm z)) (w (tclamp T r)))
        (fun x => q * x ^ (q - 1)) (fun x => (q - 2) * x ^ q) (fun x => (q - 1) * x ^ q))) := by
  subst hkm
  exact fixedChi_marked_measurable hW' hae hψ hξ hζ ha hb hbpos hE hEM hν hY₀ hY hG₀ hG₀s hG₀0 hlaw hG₀σ hT Ψ hΨ hjm h0 hmass hdens hGcont hreg hw hbw hw0 hwB hDwB hφ hq hχ hχc hχ0

end Cast
end TerminalFieldCoulomb.Hierarchy
