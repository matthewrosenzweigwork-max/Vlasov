import Mathlib
import TerminalFieldCoulomb.Hierarchy.ZetaForceC2
import TerminalFieldCoulomb.Hierarchy.AuxSupportBox

/-!
# Bridge: the inverse path map `Ψ_ω` of the ζ/j-regularized system is `C²` with bounds uniform in
the noise (`hier_smooth_regularity`, 6c; the corresponding source passage)

Source (the corresponding source passage): "Its derivatives and inverse derivatives of orders one and two are bounded at each
fixed approximation by the variational equations. The density given the noise history is the
transported initial density."

* `phiL`, `noiseShiftD2`, `hasFDerivAt_noiseShiftDeriv`, `continuous_noiseShiftD2`,
  `norm_noiseShiftDeriv_le`, `norm_noiseShiftD2_le`: the second derivative of the noise-shifted
  field `u ↦ (u.2 + w t, F t u.1)` (it does not depend on the noise `w`) and its bounds;
* `exists_zetaFlow_C2_bounds`: with the registered `isC1Field_zetaNoiseShift` and the new
  `exists_zetaAuxForce_C2`, the flow `u ↦ flow t₀ u s` (`t₀, s ∈ [0, T]`) is `C²` with
  `‖Dφ‖ ≤ e^{B₁|s−t₀|}`, `‖D²φ‖ ≤ B₂|s−t₀|e^{3B₁|s−t₀|}`, uniformly in `u` and in the noise;
* `zetaAux_Psi_eq_flow`: the inverse `Ψ` of the time-`t` path map (`HRS.picardLim`) is the backward
  flow `z ↦ flow t (z − noise(t)) 0`;
* `exists_zetaAux_Psi_C2`: hence `Ψ` is `C²` with `‖DΨ‖ ≤ e^{B₁ t}`, `‖D²Ψ‖ ≤ B₂ t e^{3B₁ t}`,
  `B₁, B₂` depending only on `ψ, ξ, ζ, a, b, E, N, T`.
-/

namespace TerminalFieldCoulomb.Hierarchy

open Set Function Filter Topology Metric MeasureTheory
open scoped NNReal ContDiff
open TerminalFieldCoulomb.Potential TerminalFieldCoulomb.Existence TerminalFieldCoulomb.Glassey

variable {N : ℕ} {ψ : Space → ℝ} {ξ : ℝ → ℝ}

/-- `A ↦ (h ↦ (0, A h.1))`. -/
noncomputable def phiL (N : ℕ) : (Cfg N →L[ℝ] Cfg N) →L[ℝ] (PS N →L[ℝ] PS N) :=
  ((ContinuousLinearMap.compL ℝ (PS N) (Cfg N) (PS N)) (ContinuousLinearMap.inr ℝ (Cfg N) (Cfg N))).comp
    ((ContinuousLinearMap.compL ℝ (PS N) (Cfg N) (Cfg N)).flip (ContinuousLinearMap.fst ℝ (Cfg N) (Cfg N)))

theorem phiL_apply (A : Cfg N →L[ℝ] Cfg N) (q : PS N) : phiL N A q = (0, A q.1) := by
  simp [phiL]

theorem norm_phiL_le (A : Cfg N →L[ℝ] Cfg N) : ‖phiL N A‖ ≤ ‖A‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun q => ?_
  rw [phiL_apply, Prod.norm_def, norm_zero]
  refine max_le (by positivity) ?_
  exact (A.le_opNorm q.1).trans (mul_le_mul_of_nonneg_left (norm_fst_le q) (norm_nonneg _))

theorem noiseShiftDeriv_eq (DF : ℝ → Cfg N → Cfg N →L[ℝ] Cfg N) (t : ℝ) (u : PS N) :
    noiseShiftDeriv DF t u = (ContinuousLinearMap.inl ℝ (Cfg N) (Cfg N)).comp
      (ContinuousLinearMap.snd ℝ (Cfg N) (Cfg N)) + phiL N (DF t u.1) := by
  ext q <;> simp [noiseShiftDeriv, phiL_apply]

/-- The second derivative of the noise-shifted field. -/
noncomputable def noiseShiftD2 (D2F : ℝ → Cfg N → Cfg N →L[ℝ] (Cfg N →L[ℝ] Cfg N)) :
    ℝ → PS N → PS N →L[ℝ] (PS N →L[ℝ] PS N) :=
  fun t u => (phiL N).comp ((D2F t u.1).comp (ContinuousLinearMap.fst ℝ (Cfg N) (Cfg N)))

theorem hasFDerivAt_noiseShiftDeriv {DF : ℝ → Cfg N → Cfg N →L[ℝ] Cfg N}
    {D2F : ℝ → Cfg N → Cfg N →L[ℝ] (Cfg N →L[ℝ] Cfg N)}
    (h : ∀ t x, HasFDerivAt (DF t) (D2F t x) x) (t : ℝ) (u : PS N) :
    HasFDerivAt (noiseShiftDeriv DF t) (noiseShiftD2 D2F t u) u := by
  have h1 : HasFDerivAt (fun u : PS N => DF t u.1)
      ((D2F t u.1).comp (ContinuousLinearMap.fst ℝ (Cfg N) (Cfg N))) u :=
    (h t u.1).comp u hasFDerivAt_fst
  have h2 := (phiL N).hasFDerivAt.comp u h1
  have h3 := h2.const_add ((ContinuousLinearMap.inl ℝ (Cfg N) (Cfg N)).comp
      (ContinuousLinearMap.snd ℝ (Cfg N) (Cfg N)))
  have e : noiseShiftDeriv DF t = fun u => (ContinuousLinearMap.inl ℝ (Cfg N) (Cfg N)).comp
      (ContinuousLinearMap.snd ℝ (Cfg N) (Cfg N)) + phiL N (DF t u.1) :=
    funext fun u => noiseShiftDeriv_eq DF t u
  rw [e]
  exact h3

theorem continuous_noiseShiftD2 {D2F : ℝ → Cfg N → Cfg N →L[ℝ] (Cfg N →L[ℝ] Cfg N)}
    (h : Continuous (uncurry D2F)) : Continuous (uncurry (noiseShiftD2 D2F)) := by
  have h1 : Continuous fun p : ℝ × PS N => D2F p.1 p.2.1 :=
    h.comp (continuous_fst.prodMk (continuous_fst.comp continuous_snd))
  exact (continuous_const (y := phiL N)).clm_comp (h1.clm_comp continuous_const)

theorem norm_noiseShiftDeriv_le {DF : ℝ → Cfg N → Cfg N →L[ℝ] Cfg N} {B : ℝ} {t : ℝ}
    (hB : ∀ x, ‖DF t x‖ ≤ B) (u : PS N) : ‖noiseShiftDeriv DF t u‖ ≤ max 1 B := by
  refine ContinuousLinearMap.opNorm_le_bound _ ((zero_le_one).trans (le_max_left _ _)) fun q => ?_
  have hq : ‖noiseShiftDeriv DF t u q‖ = max ‖q.2‖ ‖DF t u.1 q.1‖ := by
    simp [noiseShiftDeriv, Prod.norm_def]
  rw [hq]
  refine max_le ?_ ?_
  · exact (norm_snd_le q).trans (le_mul_of_one_le_left (norm_nonneg _) (le_max_left _ _))
  · refine ((DF t u.1).le_opNorm q.1).trans ?_
    have := hB u.1
    have h0 : 0 ≤ B := (norm_nonneg (DF t u.1)).trans this
    calc ‖DF t u.1‖ * ‖q.1‖ ≤ B * ‖q‖ :=
          mul_le_mul this (norm_fst_le q) (norm_nonneg _) h0
      _ ≤ max 1 B * ‖q‖ := mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _)

theorem norm_noiseShiftD2_le {D2F : ℝ → Cfg N → Cfg N →L[ℝ] (Cfg N →L[ℝ] Cfg N)} {B : ℝ} {t : ℝ}
    (hB : ∀ x, ‖D2F t x‖ ≤ B) (u : PS N) : ‖noiseShiftD2 D2F t u‖ ≤ B := by
  have h0 : 0 ≤ B := (norm_nonneg (D2F t u.1)).trans (hB u.1)
  refine ContinuousLinearMap.opNorm_le_bound _ h0 fun k => ?_
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun q => ?_
  simp only [noiseShiftD2, ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst']
  rw [phiL_apply, Prod.norm_def, norm_zero]
  refine max_le (by positivity) ?_
  have h1 := ContinuousLinearMap.le_opNorm₂ (D2F t u.1) k.1 q.1
  have h2 : ‖D2F t u.1‖ * ‖k.1‖ * ‖q.1‖ ≤ B * ‖k‖ * ‖q‖ :=
    mul_le_mul (mul_le_mul (hB u.1) (norm_fst_le k) (norm_nonneg _) h0) (norm_fst_le q)
      (norm_nonneg _) (by positivity)
  exact h1.trans h2


/-- **Flow of the noise-shifted ζ/j-regularized field: second-order regularity and bounds,
uniform in the noise path** (the corresponding source passage). The constants depend only on `ψ, ξ, ζ, a, b, E, N, T`. -/
theorem exists_zetaFlow_C2_bounds (hψ : IsRadialMollifier ψ) (hξ : IsClipProfile ξ) {ζ a : ℝ}
    (hζ : 0 < ζ) (ha : 0 < a) {b : ℝ → ℝ} (hb : Continuous b) (hbpos : ∀ s, 0 < b s)
    {E : ℝ → Space → Space} {DE : ℝ → Space → Space →L[ℝ] Space}
    {D2E : ℝ → Space → Space →L[ℝ] (Space →L[ℝ] Space)} (hE : IsC1SpaceField E DE)
    (hE2 : ∀ t x, HasFDerivAt (DE t) (D2E t x) x) (hD2Ec : Continuous (uncurry D2E))
    {BE₁ BE₂ : ℝ} (hBE₁ : ∀ t x, ‖DE t x‖ ≤ BE₁) (hBE₂ : ∀ t x, ‖D2E t x‖ ≤ BE₂) (N : ℕ)
    (T : ℝ) :
    ∃ B₁ B₂ : ℝ, ∀ (w : ℝ → Cfg N)
      (hC : IsC1Field (noiseShiftField (zetaAuxForceVec ψ ξ ζ a b E N) w)
        (noiseShiftDeriv (zetaAuxForceDeriv ψ ξ ζ a b E DE N))),
      ∀ t₀ ∈ Icc 0 T, ∀ s ∈ Icc 0 T,
        ContDiff ℝ 2 (fun u => hC.lip.flow t₀ u s) ∧
        (∀ u, ‖fderiv ℝ (fun u => hC.lip.flow t₀ u s) u‖ ≤ Real.exp (B₁ * |s - t₀|)) ∧
        ∀ u, ‖fderiv ℝ (fderiv ℝ (fun u => hC.lip.flow t₀ u s)) u‖ ≤
          B₂ * |s - t₀| * Real.exp (3 * B₁ * |s - t₀|) := by
  obtain ⟨D2F, C₁, C₂, hd, hc, hb1, hb2⟩ :=
    exists_zetaAuxForce_C2 hψ hξ hζ ha hb hbpos hE hE2 hD2Ec hBE₁ hBE₂ N T
  refine ⟨max 1 C₁, C₂, fun w hC t₀ ht₀ s hs => ?_⟩
  exact flow_contDiff_two_of_bounds_on_Icc hC (hasFDerivAt_noiseShiftDeriv hd)
    (continuous_noiseShiftD2 hc) (fun t ht u => norm_noiseShiftDeriv_le (hb1 t ht) u)
    (fun t ht u => norm_noiseShiftD2_le (hb2 t ht) u) ht₀ hs

/-- **The inverse path map is the backward flow** (the corresponding source passage): for a continuous noise path with
`w 0 = 0` and `Ψ` inverse to the time-`t` path map, `Ψ z = flow_{t → 0}(z − noise(t))`. -/
theorem zetaAux_Psi_eq_flow (hψ : IsRadialMollifier ψ) (hξ : IsClipProfile ξ) {ζ a : ℝ}
    (hζ : 0 < ζ) (ha : 0 < a) {b : ℝ → ℝ} (hb : Continuous b) (hbpos : ∀ s, 0 < b s)
    {E : ℝ → Space → Space} {DE : ℝ → Space → Space →L[ℝ] Space} (hE : IsC1SpaceField E DE)
    {ν : ℝ} {w : ℝ≥0 → Fin N × Fin 3 → ℝ} (hw : Continuous w) (hw0 : w 0 = 0) {t : ℝ}
    (ht : 0 ≤ t) (Ψ : PS N ≃ₜ PS N)
    (hΨ : ∀ y, Ψ (HRS.picardLim (zetaAuxDrift ψ ξ ζ a b E N) (noiseVec N ν) w y t) = y)
    (hC : IsC1Field (noiseShiftField (zetaAuxForceVec ψ ξ ζ a b E N) (noiseVel ν w))
      (noiseShiftDeriv (zetaAuxForceDeriv ψ ξ ζ a b E DE N))) (z : PS N) :
    Ψ z = hC.lip.flow t (z - HRS.addNoise (noiseVec N ν) w t) 0 := by
  have hbL := isLipschitzDrift_zetaAuxDrift hψ hξ hζ ha hb hbpos hE.toIsLipSpaceField N
  have hy := HRS.isPathSolution_picardLim _ hbL (noiseVec N ν) hw hw0 (Ψ z)
  have hz' : HRS.picardLim (zetaAuxDrift ψ ξ ζ a b E N) (noiseVec N ν) w (Ψ z) t = z :=
    Ψ.injective (by rw [hΨ])
  have hFc : Continuous (uncurry (zetaAuxForceVec ψ ξ ζ a b E N)) := by
    have := hC.lip.continuous
    exact continuous_snd.comp (this.comp (continuous_fst.prodMk
      (continuous_snd.prodMk continuous_const)) :
        Continuous fun p : ℝ × Cfg N => noiseShiftField (zetaAuxForceVec ψ ξ ζ a b E N)
          (noiseVel ν w) p.1 (p.2, 0))
  have h1 := pathSolution_eq_flow_add_noise hFc hw hC hy ht (WithTop.coe_lt_top t)
  rw [hz'] at h1
  have h2 : hC.lip.flow 0 (Ψ z) t = z - HRS.addNoise (noiseVec N ν) w t := by
    exact eq_sub_of_add_eq h1.symm
  have := hC.lip.flow_flow_self 0 (Ψ z) t
  rw [h2] at this
  exact this.symm

/-- **Second-order regularity of the inverse path map `Ψ_ω`, uniform in the noise** (the corresponding source passage, the corresponding source passage):
`Ψ` is `C²`, `‖DΨ‖ ≤ e^{B₁ t}` and `‖D²Ψ‖ ≤ B₂ t e^{3B₁ t}` for `t ∈ [0, T]`, with `B₁, B₂`
depending only on `ψ, ξ, ζ, a, b, E, N, T`. -/
theorem exists_zetaAux_Psi_C2 (hψ : IsRadialMollifier ψ) (hξ : IsClipProfile ξ) {ζ a : ℝ}
    (hζ : 0 < ζ) (ha : 0 < a) {b : ℝ → ℝ} (hb : Continuous b) (hbpos : ∀ s, 0 < b s)
    {E : ℝ → Space → Space} {DE : ℝ → Space → Space →L[ℝ] Space}
    {D2E : ℝ → Space → Space →L[ℝ] (Space →L[ℝ] Space)} (hE : IsC1SpaceField E DE)
    (hE2 : ∀ t x, HasFDerivAt (DE t) (D2E t x) x) (hD2Ec : Continuous (uncurry D2E))
    {BE₁ BE₂ : ℝ} (hBE₁ : ∀ t x, ‖DE t x‖ ≤ BE₁) (hBE₂ : ∀ t x, ‖D2E t x‖ ≤ BE₂) (N : ℕ)
    (T : ℝ) :
    ∃ B₁ B₂ : ℝ, ∀ {ν : ℝ} {w : ℝ≥0 → Fin N × Fin 3 → ℝ}, Continuous w → w 0 = 0 →
      ∀ {t : ℝ}, t ∈ Icc 0 T → ∀ (Ψ : PS N ≃ₜ PS N),
      (∀ y, Ψ (HRS.picardLim (zetaAuxDrift ψ ξ ζ a b E N) (noiseVec N ν) w y t) = y) →
        ContDiff ℝ 2 (fun z => Ψ z) ∧ (∀ z, ‖fderiv ℝ (fun z => Ψ z) z‖ ≤ Real.exp (B₁ * t)) ∧
        ∀ z, ‖fderiv ℝ (fderiv ℝ (fun z => Ψ z)) z‖ ≤ B₂ * t * Real.exp (3 * B₁ * t) := by
  obtain ⟨B₁, B₂, hB⟩ := exists_zetaFlow_C2_bounds hψ hξ hζ ha hb hbpos hE hE2 hD2Ec hBE₁ hBE₂ N T
  refine ⟨B₁, B₂, fun {ν w} hw hw0 {t} ht Ψ hΨ => ?_⟩
  have hC := isC1Field_zetaNoiseShift hψ hξ hζ ha hb hbpos hE N (continuous_noiseVel ν hw)
  set n := HRS.addNoise (noiseVec N ν) w t with hn
  obtain ⟨h1, h2, h3⟩ := hB (noiseVel ν w) hC t ht 0 ⟨le_rfl, ht.1.trans ht.2⟩
  have habs : |(0 : ℝ) - t| = t := by rw [zero_sub, abs_neg, abs_of_nonneg ht.1]
  rw [habs] at h2 h3
  have hΨe : (fun z => Ψ z) = fun z => hC.lip.flow t (z - n) 0 :=
    funext fun z => zetaAux_Psi_eq_flow hψ hξ hζ ha hb hbpos hE hw hw0 ht.1 Ψ hΨ hC z
  have hd1 : fderiv ℝ (fun z => Ψ z) = fun z =>
      fderiv ℝ (fun u => hC.lip.flow t u 0) (z - n) := by
    rw [hΨe]; funext z; exact fderiv_comp_sub (f := fun u => hC.lip.flow t u 0) n
  refine ⟨?_, fun z => ?_, fun z => ?_⟩
  · rw [hΨe]; exact h1.comp (contDiff_id.sub contDiff_const)
  · rw [hd1]; exact h2 _
  · rw [hd1]
    rw [fderiv_comp_sub (f := fderiv ℝ (fun u => hC.lip.flow t u 0)) n]
    exact h3 _

end TerminalFieldCoulomb.Hierarchy
