import Mathlib
import TerminalFieldCoulomb.Hierarchy.LqCastResidualFree
import TerminalFieldCoulomb.Hierarchy.LevelNormCast

/-!
# One-system level identities for the barrier composition (nodes `cmp_norm_ineq`, `cmp_barrier`;
the corresponding source passage; A55(b), A52(3))

* `auxDens_eq_of_inv`: `auxDens` does not depend on the choice of inverse path-map family.
* `hreg_cast_of_inv`: the cast-form regularity `hreg` at EVERY split `k + m = N` for ONE `Ψ`
  (A55(b)), via `aux_density_regular` at the split and `auxDens_eq_of_inv`.
* `lqLevelRate`, `lq_level_identity_GL`: with `N_k(s) = levelNormQ N G_L q (G(s)) (w(s)) k`, the
  continuity, rate integrability and integrated `L^q` identity `N_k(s) = N_k(0) + ∫₀ˢ g_k` at every
  `k ≤ N` (`hNc`, `hgi`, `hrep` of `eq_barrier_of_absorbed`), from `lq_integrated_identity_cast_GL`.
-/

namespace TerminalFieldCoulomb.Hierarchy

open Set Function Filter Topology MeasureTheory
open scoped NNReal ENNReal
open TerminalFieldCoulomb.Potential TerminalFieldCoulomb.Existence TerminalFieldCoulomb.Glassey

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ mΩ}
  {ψ : Space → ℝ} {ξ : ℝ → ℝ} {ζ a : ℝ} {b : ℝ → ℝ} {E : ℝ → Space → Space} {ν : ℝ}

/-- Two inverse path-map families of the same flow give the same `auxDens` at `t ≥ 0`. -/
theorem auxDens_eq_of_inv {N : ℕ} {W' : ℝ≥0 → Ω → Fin N × Fin 3 → ℝ} {G₀ : PS N → ℝ}
    {Ψ₁ Ψ₂ : ℝ → Ω → PS N ≃ₜ PS N}
    (h₁ : ∀ t, 0 ≤ t → ∀ ω y, Ψ₁ t ω (HRS.picardLim (zetaAuxDrift ψ ξ ζ a b E N)
        (noiseVec N ν) (fun s => W' s ω) y t) = y)
    (h₂ : ∀ t, 0 ≤ t → ∀ ω y, Ψ₂ t ω (HRS.picardLim (zetaAuxDrift ψ ξ ζ a b E N)
        (noiseVec N ν) (fun s => W' s ω) y t) = y) {t : ℝ} (ht : 0 ≤ t) :
    auxDens P G₀ Ψ₁ t = auxDens P G₀ Ψ₂ t := by
  funext z
  unfold auxDens
  refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
  set Φ := fun y => HRS.picardLim (zetaAuxDrift ψ ξ ζ a b E N) (noiseVec N ν)
    (fun s => W' s ω) y t
  have hz : Φ (Ψ₁ t ω z) = z := (Ψ₁ t ω).injective (by rw [h₁ t ht ω])
  show G₀ (Ψ₁ t ω z) = G₀ (Ψ₂ t ω z)
  conv_rhs => rw [← hz]
  exact congrArg G₀ (h₂ t ht ω _).symm

/-- **Cast-form `hreg` at every level for ONE `Ψ`** (A55(b)): for one `N`-particle system and any
inverse path-map family `Ψ` of its flow, the regularity conjunct of `aux_density_regular` holds
for `H_k = markedMarginalCast k m hkm (auxDens P G₀ Ψ s) (w s)` at every split `k + m = N`. -/
theorem hreg_cast_of_inv [IsProbabilityMeasure P] {N : ℕ}
    {W W' : ℝ≥0 → Ω → Fin N × Fin 3 → ℝ}
    (hW' : HRS.IsBrownianFiltration P ℱ W') (hae : ∀ᵐ ω ∂P, ∀ t, W' t ω = W t ω)
    (hψ : IsRadialMollifier ψ) (hξ : IsClipProfile ξ) (hζ : 0 < ζ) (ha : 0 < a)
    (hb : Continuous b) (hbpos : ∀ s, 0 < b s) {DE : ℝ → Space → Space →L[ℝ] Space}
    {D2E : ℝ → Space → Space →L[ℝ] (Space →L[ℝ] Space)}
    (hE : IsC1SpaceField E DE) (hE2 : ∀ t x, HasFDerivAt (DE t) (D2E t x) x)
    (hD2Ec : Continuous (uncurry D2E)) {BE₁ BE₂ : ℝ} (hBE₁ : ∀ t x, ‖DE t x‖ ≤ BE₁)
    (hBE₂ : ∀ t x, ‖D2E t x‖ ≤ BE₂) {ME : ℝ} (hEM : ∀ s x, ‖E s x‖ ≤ ME)
    {Y₀ : Ω → PS N} (hY₀ : ∀ t : ℝ, Measurable[ℱ t] Y₀) {Y : ℝ → Ω → PS N}
    (hY : HRS.IsAdditiveSDESolution P ℱ W (zetaAuxDrift ψ ξ ζ a b E N)
      (noiseVec N ν) Y₀ (fun _ => ⊤) Y)
    {G₀ : PS N → ℝ} (hG₀ : ContDiff ℝ 2 G₀) (hG₀s : HasCompactSupport G₀)
    (hG₀0 : ∀ y, 0 ≤ G₀ y)
    (hlaw : P.map Y₀ = volume.withDensity fun y => ENNReal.ofReal (G₀ y)) {T : ℝ} (hT : 0 < T)
    {Ψ : ℝ → Ω → PS N ≃ₜ PS N}
    (hΨ : ∀ t, 0 ≤ t → ∀ ω y, Ψ t ω (HRS.picardLim (zetaAuxDrift ψ ξ ζ a b E N)
        (noiseVec N ν) (fun s => W' s ω) y t) = y) :
    ∀ (k m : ℕ) (hkm : k + m = N) (B : ℝ) {w : ℝ → Phase1 → ℝ}, (∀ s, Measurable (w s)) →
        (∀ s ∈ Icc 0 T, ∀ z, |w s z| ≤ B) → ContinuousOn (uncurry w) (Icc 0 T ×ˢ univ) →
        (∀ s ∈ Icc (0 : ℝ) T, ContDiff ℝ 2 (markedMarginalCast k m hkm (auxDens P G₀ Ψ s) (w s))) ∧
        ContinuousOn (uncurry fun s => markedMarginalCast k m hkm (auxDens P G₀ Ψ s) (w s))
          (Icc 0 T ×ˢ univ) ∧
        ContinuousOn (fun p : ℝ × (Fin k → Phase1) =>
          fderiv ℝ (markedMarginalCast k m hkm (auxDens P G₀ Ψ p.1) (w p.1)) p.2)
          (Icc 0 T ×ˢ univ) := by
  intro k m hkm B w hwm hwB hwc
  subst hkm
  obtain ⟨Ψ', hΨ', -, -, -, -, -, hreg'⟩ := aux_density_regular hW' hae hψ hξ hζ ha hb hbpos hE
    hE2 hD2Ec hBE₁ hBE₂ hEM hY₀ hY hG₀ hG₀s hG₀0 hlaw hT
  obtain ⟨h1, h2, h3⟩ := hreg' B hwm hwB hwc
  have he : ∀ s ∈ Icc (0 : ℝ) T, auxDens P G₀ Ψ s = auxDens P G₀ Ψ' s :=
    fun s hs => auxDens_eq_of_inv hΨ hΨ' hs.1
  refine ⟨fun s hs => ?_, ?_, ?_⟩
  · show ContDiff ℝ 2 (markedMarginal k m (auxDens P G₀ Ψ s) (w s))
    rw [he s hs]
    exact h1 s hs
  · refine h2.congr fun p hp => ?_
    show markedMarginal k m (auxDens P G₀ Ψ p.1) (w p.1) p.2 =
      markedMarginal k m (auxDens P G₀ Ψ' p.1) (w p.1) p.2
    rw [he p.1 hp.1]
  · refine h3.congr fun p hp => ?_
    show fderiv ℝ (markedMarginal k m (auxDens P G₀ Ψ p.1) (w p.1)) p.2 =
      fderiv ℝ (markedMarginal k m (auxDens P G₀ Ψ' p.1) (w p.1)) p.2
    rw [he p.1 hp.1]

/-- The level-`k` bulk rate `g_k(r) = ∫ a′_k(r)` of the integrated `L^q` identity for `k ≤ N`
(`m = N − k`), and `0` above `N`; weight `P_k = retWeight N G_L`. -/
noncomputable def lqLevelRate {N : ℕ} (P : Measure Ω) (G₀ : PS N → ℝ) (Ψ : ℝ → Ω → PS N ≃ₜ PS N)
    (T : ℝ) (w : ℝ → Phase1 → ℝ) (q ν : ℝ) (ψ : Space → ℝ) (ξ : ℝ → ℝ) (ζ a : ℝ) (b : ℝ → ℝ)
    (E : ℝ → Space → Space) (k : ℕ) (r : ℝ) : ℝ :=
  if hk : k ≤ N then
    ∫ x, lqACast k (N - k) (Nat.add_sub_cancel' hk) P G₀ Ψ T w
      (fun x => potentialSmooth ψ ζ x - potentialSmooth ψ a x) q ν ψ ξ ζ a b E r x
  else 0

/-- **The integrated `L^q` identity at every level of one system** (`hNc`, `hgi`, `hrep` of
`eq_barrier_of_absorbed`; the corresponding source passage): with `N_k(s) = levelNormQ N G_L q (G(s)) (w(s)) k` and
`g_k = lqLevelRate`, on `[0, t] ⊆ [0, T]`, for every `k ≤ N`. -/
theorem lq_level_identity_GL [IsProbabilityMeasure P] {N : ℕ}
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
    {w : ℝ → Phase1 → ℝ} (hw : HRS.IsC12On T univ w) (hbw : IsBackwardSol T ν E w)
    (hw0 : ∀ s ∈ Icc 0 T, ∀ z, 0 ≤ w s z) {B : ℝ} (hwB : ∀ s ∈ Icc 0 T, ∀ z, |w s z| ≤ B)
    (hDwB : ∀ s ∈ Icc 0 T, ∀ z, ‖fderiv ℝ (w s) z‖ ≤ B)
    (hζa : ζ < a) {q : ℝ} (hq : 2 ≤ q) {t : ℝ} (ht : 0 ≤ t) (htT : t ≤ T) :
    (∀ k ≤ N, ContinuousOn (fun s => levelNormQ N
        (fun x => potentialSmooth ψ ζ x - potentialSmooth ψ a x) q (auxDens P G₀ Ψ s) (w s) k)
        (Icc 0 t)) ∧
    (∀ k ≤ N, IntervalIntegrable (lqLevelRate P G₀ Ψ T w q ν ψ ξ ζ a b E k) volume 0 t) ∧
    (∀ k ≤ N, ∀ s ∈ Icc 0 t,
      levelNormQ N (fun x => potentialSmooth ψ ζ x - potentialSmooth ψ a x) q
          (auxDens P G₀ Ψ s) (w s) k =
        levelNormQ N (fun x => potentialSmooth ψ ζ x - potentialSmooth ψ a x) q
          (auxDens P G₀ Ψ 0) (w 0) k +
        ∫ u in (0 : ℝ)..s, lqLevelRate P G₀ Ψ T w q ν ψ ξ ζ a b E k u) := by
  obtain ⟨-, -, hGp0, -⟩ := zetaPotential_weight_hyp hψ hζ hζa
  set Gp := fun x => potentialSmooth ψ ζ x - potentialSmooth ψ a x with hGpdef
  have key : ∀ k (hk : k ≤ N),
      IntervalIntegrable (fun r => ∫ x, lqACast k (N - k) (Nat.add_sub_cancel' hk) P G₀ Ψ T w Gp q
        ν ψ ξ ζ a b E r x) volume 0 T ∧
      ContinuousOn (fun t => ∫ x, lqUCast k (N - k) (Nat.add_sub_cancel' hk) P G₀ Ψ T w Gp q t x)
        (Icc 0 T) ∧
      ∀ t ∈ Icc 0 T, ∫ x, lqUCast k (N - k) (Nat.add_sub_cancel' hk) P G₀ Ψ T w Gp q t x =
        (∫ x, lqUCast k (N - k) (Nat.add_sub_cancel' hk) P G₀ Ψ T w Gp q 0 x) +
          ∫ r in (0 : ℝ)..t, ∫ x, lqACast k (N - k) (Nat.add_sub_cancel' hk) P G₀ Ψ T w Gp q ν ψ ξ
            ζ a b E r x := fun k hk => lq_integrated_identity_cast_GL k (N - k)
    (Nat.add_sub_cancel' hk) hW' hae hψ hξ hζ ha hb hbpos hE hEM hν hE2 hD2Ec hBE₁ hBE₂ hY₀ hY hG₀
    hG₀s hG₀0 hlaw hG₀σ hT Ψ hΨ hjm h0 hmass hdens hGcont
    (fun B' {_} hwm' hwB' hwc' => hreg_cast_of_inv hW' hae hψ hξ hζ ha hb hbpos hE hE2 hD2Ec hBE₁
      hBE₂ hEM hY₀ hY hG₀ hG₀s hG₀0 hlaw hT hΨ k (N - k) (Nat.add_sub_cancel' hk) B' hwm' hwB' hwc')
    hw hbw hw0 hwB hDwB hζa hq
  have hNf : ∀ k (hk : k ≤ N), ∀ s ∈ Icc 0 T,
      levelNormQ N (fun x => potentialSmooth ψ ζ x - potentialSmooth ψ a x) q
          (auxDens P G₀ Ψ s) (w s) k =
        ∫ x, lqUCast k (N - k) (Nat.add_sub_cancel' hk) P G₀ Ψ T w
          (fun x => potentialSmooth ψ ζ x - potentialSmooth ψ a x) q s x :=
    fun k hk s hs => levelNormQ_eq_integral_cast_clamped hGp0 le_rfl
      (fun s _ z => h0 s z) hw0 hk s hs
  have hg : ∀ k (hk : k ≤ N), lqLevelRate P G₀ Ψ T w q ν ψ ξ ζ a b E k = fun r =>
      ∫ x, lqACast k (N - k) (Nat.add_sub_cancel' hk) P G₀ Ψ T w
        (fun x => potentialSmooth ψ ζ x - potentialSmooth ψ a x) q ν ψ ξ ζ a b E r x := by
    intro k hk; funext r; simp only [lqLevelRate, hk, ↓reduceDIte]
  have hsub : Icc (0 : ℝ) t ⊆ Icc 0 T := Icc_subset_Icc le_rfl htT
  refine ⟨fun k hk => ?_, fun k hk => ?_, fun k hk s hs => ?_⟩
  · refine ((key k hk).2.1.mono hsub).congr fun s hs => hNf k hk s (hsub hs)
  · rw [hg k hk]
    exact (key k hk).1.mono_set (by
      rw [uIcc_of_le ht, uIcc_of_le (ht.trans htT)]; exact hsub)
  · have hsT := hsub hs
    rw [hNf k hk s hsT, hNf k hk 0 ⟨le_rfl, hs.1.trans hsT.2⟩, (key k hk).2.2 s hsT, hg k hk]

end TerminalFieldCoulomb.Hierarchy
