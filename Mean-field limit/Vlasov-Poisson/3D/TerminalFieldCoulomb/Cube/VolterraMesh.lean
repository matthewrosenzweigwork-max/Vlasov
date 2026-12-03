import Mathlib
import TerminalFieldCoulomb.Cube.VolterraBridge
import TerminalFieldCoulomb.Cube.VolterraCore
import TerminalFieldCoulomb.Cube.SignedDUniform
import TerminalFieldCoulomb.Cube.SignedDMeas
import TerminalFieldCoulomb.Cube.OperatorNode

/-!
# Pathwise instantiation of `cube_volterra` at a fixed time (the corresponding source passage)

`cube_volterra_mesh_path` composes `volterra_core` and `lintegral_volterra_toReal` (VolterraCore)
at the cube data: `D_s = cubeSignedD φ a N X(s) ρ_s`, `T_{s,t}c = rieszTVec` with the prescribed
field `E = clampField 1 f T` in the flow and the clip, `ψ = selfConv φ` in the clip, constant
`b > 0`, and `a ≤ 1`.

* `hnon` and `hexc` come from `cube_operator` (clauses 1 and 2), with `C_T` chosen after
  `(f₀, f, φ, ξ, T, C₁)` and before the probability space, the path and `t`;
  the exceptional bound `C_T p (t-s) a⁻³ b ≤ C_T p t a⁻³ b`;
* the uniform bound `M` comes from `exists_uniform_bound_eLpNorm_cubeSignedD`;
* the time measurability from `aemeasurable_eLpNorm_cubeSignedD`, the joint measurability from
  `aestronglyMeasurable_rieszTVec_Ioc`, and the vector residual from the bridge
  `norm_cubeSignedD_sub_intervalIntegral_le` with `intervalIntegrable_rieszTVec`.

Both path premises (continuity on `[0, T]` and measurability on `ℝ`) are discharged from a single
sample path `Y : ℝ → PS N` continuous on `[0, T]`, through its clamp `Y ∘ projIcc 0 T`, which
agrees with `Y` on `[0, T]`.

Helper hypotheses in the source's shape (assumed in this helper): the residual `hres` on the ball
`B_{R_b}` at time `t` (componentwise, the form of `cube_residual_uniform`), and the measure `δ`
of the exceptional times in `(0, t]` (the predicate of `cube_occupation`).  The far-field tail
`‖1_{B_{R_b}ᶜ} D_t‖_p` is kept as a separate term (its bound `C R_N^{-2+3/p}` is owed).
-/

namespace TerminalFieldCoulomb.Cube

open MeasureTheory Set Function Metric
open scoped ENNReal NNReal
open TerminalFieldCoulomb TerminalFieldCoulomb.Potential TerminalFieldCoulomb.Prescribed
  TerminalFieldCoulomb.Glassey TerminalFieldCoulomb.Hierarchy

universe u

/-- **Pathwise `cube:volterra` at a fixed time** (the corresponding source passage).  With `C_T` from `cube_operator`
(chosen after `f₀, f, φ, ξ, T, C₁`), for every probability space with a 3D Brownian motion, `ν`,
`0 < a ≤ 1`, `b > 0`, `N`, a sample path `Y` continuous on `[0, T]`, `p ≥ 2`, `t ∈ [0, T]`,
a ball radius `Rb`, the componentwise residual `≤ ρ` on `B_{Rb}` at time `t`, and the measure
`≤ δ` of the occupation-exceptional times in `(0, t]`:

`‖D_t‖_p ≤ |B_{Rb}|^{1/p} √3 ρ + ‖1_{B_{Rb}ᶜ} D_t‖_p + C_T p t a⁻³ b δ
   + C_T p ∫₀ᵗ (t-s)(‖D_s‖_p + a²) ds`. -/
theorem cube_volterra_mesh_path {f₀ : Phase → ℝ} {f : ℝ → Phase → ℝ}
    (hf : IsC1VlasovPoissonSolution 1 f₀ f) (hfs : HasLocallyBoundedSupport f)
    {φ : Space → ℝ} (hφ : IsRadialMollifier φ)
    (hφs : tsupport φ ⊆ closedBall (0 : Space) (1 / 2)) {ξ : ℝ → ℝ} (hξ : IsClipProfile ξ)
    (T C₁ : ℝ) :
    ∃ CT : ℝ, 0 ≤ CT ∧
    ∀ {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (Bm : ℝ≥0 → Ω → Space), IsBrownian3 P Bm → ∀ ν : ℝ,
      ∀ a : ℝ, 0 < a → a ≤ 1 → ∀ b : ℝ, 0 < b → ∀ (N : ℕ) (Y : ℝ → Existence.PS N),
      ContinuousOn Y (Icc 0 T) → ∀ p : ℝ, 2 ≤ p → ∀ t : ℝ, 0 ≤ t → t ≤ T →
      ∀ Rb ρ δ : ℝ,
      (∀ x ∈ closedBall (0 : Space) Rb, ∀ ℓ : Fin 3,
        |((N : ℝ)⁻¹ * ∑ j, kernelComponent φ a x ℓ ((Y t).1 j) -
            ∫ z, f t z * testH φ a x ℓ z) -
          ∫ s in (0 : ℝ)..t, rieszT P Bm ν (clampField 1 f T) φ a s t N
            (fun i => toPhaseL ((Y s).1 i, (Y s).2 i))
            (fun i => clipTerm (selfConv φ) ξ a (fun _ => b) (clampField 1 f T) N s
              (Y s).1 i) x ℓ| ≤ ρ) →
      volume.restrict (Ioc 0 t) {s | ∃ x : Space,
          2 * C₁ < (1 / (N : ℝ)) * ∑ i : Fin N,
            occU P Bm ν (clampField 1 f T) s t φ a x ((Y s).1 i, (Y s).2 i) ∨
          2 * C₁ < (1 / (N : ℝ)) * ∑ i : Fin N,
            occU P Bm ν (clampField 1 f T) s s φ a x ((Y s).1 i, (Y s).2 i)} ≤
        ENNReal.ofReal δ →
      eLpNorm (cubeSignedD φ a N (Y t).1 (spatialDensity f t)) (ENNReal.ofReal p) volume ≤
        volume (closedBall (0 : Space) Rb) ^ p⁻¹ * ENNReal.ofReal (√3 * ρ) +
          eLpNorm ((closedBall (0 : Space) Rb)ᶜ.indicator
            (cubeSignedD φ a N (Y t).1 (spatialDensity f t))) (ENNReal.ofReal p) volume +
          ENNReal.ofReal (CT * p * t * (a ^ 3)⁻¹ * b) * ENNReal.ofReal δ +
          ENNReal.ofReal (CT * p * ∫ s in (0 : ℝ)..t, (t - s) *
            ((eLpNorm (cubeSignedD φ a N (Y s).1 (spatialDensity f s))
              (ENNReal.ofReal p) volume).toReal + a ^ 2)) := by
  obtain ⟨CT, hCT, hop⟩ := cube_operator.{u} hf hfs hφ hφs hξ T C₁
  refine ⟨CT, hCT, ?_⟩
  intro Ω _ P _ Bm hBr ν a ha ha1 b hb N Y hY p hp t ht0 htT Rb ρ δ hres hδ
  have hT : 0 ≤ T := ht0.trans htT
  have hp0 : 0 ≤ p := by linarith
  obtain ⟨DE, hE, ⟨B, hB0, hDE⟩, -, -⟩ := vpField_isC1SpaceField hT hf hfs
  have hψ : IsRadialMollifier (selfConv φ) :=
    isRadialMollifier_selfConv hφ.smooth hφ.radial hφ.nonneg hφ.integral_eq_one hφs
  -- the clamped path: continuous on `ℝ`, equal to `Y` on `[0, T]`
  set Yc : ℝ → Existence.PS N := fun s => Y (projIcc 0 T hT s) with hYcdef
  have hYc : Continuous Yc :=
    hY.comp_continuous (continuous_subtype_val.comp continuous_projIcc)
      fun s => (projIcc 0 T hT s).2
  have hYeq : ∀ s ∈ Icc 0 T, Yc s = Y s := fun s hs => by
    simp only [hYcdef, projIcc_of_mem hT hs]
  have hX1 : Continuous fun s => (Yc s).1 := continuous_fst.comp hYc
  have hX2 : Continuous fun s => (Yc s).2 := continuous_snd.comp hYc
  set Z : ℝ → Fin N → Phase := fun s i => WithLp.toLp 2 ((Yc s).1 i, (Yc s).2 i) with hZdef
  have hZ : Measurable Z := by
    refine measurable_pi_iff.2 fun i => ?_
    exact (toPhaseL.continuous.comp
      (((continuous_apply i).comp hX1).prodMk ((continuous_apply i).comp hX2))).measurable
  set c : ℝ → Fin N → Space := fun s i =>
    clipTerm (selfConv φ) ξ a (fun _ => b) (clampField 1 f T) N s (Yc s).1 i with hcdef
  have hc : Measurable c :=
    measurable_clipTerm_path hψ hξ ha (b := fun _ => b) measurable_const hE.continuous N
      hX1.measurable
  set F : ℝ → Space → Space := fun s =>
    rieszTVec P Bm ν (clampField 1 f T) φ a s t N (Z s) (c s)
  set D : ℝ → Space → Space := fun s => cubeSignedD φ a N (Yc s).1 (spatialDensity f s)
    with hDdef
  have hF : AEStronglyMeasurable (uncurry F) ((volume.restrict (Ioc 0 t)).prod volume) :=
    aestronglyMeasurable_rieszTVec_Ioc hE hB0 hDE hBr.1 hBr.ae_continuous hφ ha t N hZ hc
  have hDt : AEStronglyMeasurable (D t) volume :=
    (continuous_cubeSignedD hφ ha N _
      (integrable_spatialDensity_of_vp hf hfs (T := T) ⟨ht0, htT⟩)).aestronglyMeasurable
  -- the vector residual on the ball
  have hres' : ∀ x ∈ closedBall (0 : Space) Rb, ‖D t x - ∫ s in (0 : ℝ)..t, F s x‖ ≤ √3 * ρ := by
    intro x hx
    have hI := intervalIntegrable_rieszTVec (P := P) (Bm := Bm) (ν := ν) hE hB0 hDE hBr.1
      hBr.ae_continuous hφ ha ht0 N hZ hc (Bc := 2 * b)
      (fun s _ i => norm_clipTerm_le hξ (b := fun _ => b) hb (clampField 1 f T) a N _ i) x
    refine norm_cubeSignedD_sub_intervalIntegral_le hf hfs hφ ha ht0 N (Yc t).1 x hI
      fun ℓ => ?_
    have hint : ∫ s in (0 : ℝ)..t, rieszT P Bm ν (clampField 1 f T) φ a s t N (Z s) (c s) x ℓ =
        ∫ s in (0 : ℝ)..t, rieszT P Bm ν (clampField 1 f T) φ a s t N
          (fun i => toPhaseL ((Y s).1 i, (Y s).2 i))
          (fun i => clipTerm (selfConv φ) ξ a (fun _ => b) (clampField 1 f T) N s
            (Y s).1 i) x ℓ := by
      refine intervalIntegral.integral_congr fun s hs => ?_
      rw [uIcc_of_le ht0] at hs
      have e := hYeq s ⟨hs.1, hs.2.trans htT⟩
      simp only [hZdef, hcdef]
      rw [e]
      rfl
    rw [hint, hYeq t ⟨ht0, htT⟩]
    exact hres x hx ℓ
  -- the exceptional set (the occupation predicate along `Y`)
  set Exc : Set ℝ := {s | ∃ x : Space,
      2 * C₁ < (1 / (N : ℝ)) * ∑ i : Fin N,
        occU P Bm ν (clampField 1 f T) s t φ a x ((Y s).1 i, (Y s).2 i) ∨
      2 * C₁ < (1 / (N : ℝ)) * ∑ i : Fin N,
        occU P Bm ν (clampField 1 f T) s s φ a x ((Y s).1 i, (Y s).2 i)}
  have hnon : ∀ s ∈ Ioc 0 t, s ∉ Exc → eLpNorm (F s) (ENNReal.ofReal p) volume ≤
      ENNReal.ofReal (CT * p * (t - s)) *
        (eLpNorm (D s) (ENNReal.ofReal p) volume + ENNReal.ofReal (a ^ 2)) := by
    intro s hs hne
    have e := hYeq s ⟨hs.1.le, hs.2.trans htT⟩
    have h := (hop P Bm hBr ν a ha s t hs.1.le hs.2 htT (fun _ => b) N (Yc s).1 (Yc s).2 p
      hp).1 (by rw [e]; exact hne)
    exact h
  have hexc : ∀ s ∈ Ioc 0 t, s ∈ Exc → eLpNorm (F s) (ENNReal.ofReal p) volume ≤
      ENNReal.ofReal (CT * p * t * (a ^ 3)⁻¹ * b) := by
    intro s hs _
    have h := (hop P Bm hBr ν a ha s t hs.1.le hs.2 htT (fun _ => b) N (Yc s).1 (Yc s).2 p
      hp).2 ha1 hb
    refine h.trans (ENNReal.ofReal_le_ofReal ?_)
    have h1 : 0 ≤ CT * p := mul_nonneg hCT hp0
    have h2 : 0 ≤ (a ^ 3)⁻¹ * b := by positivity
    have h3 : t - s ≤ t := by linarith [hs.1]
    calc CT * p * (t - s) * (a ^ 3)⁻¹ * b = CT * p * (t - s) * ((a ^ 3)⁻¹ * b) := by ring
      _ ≤ CT * p * t * ((a ^ 3)⁻¹ * b) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h3 h1) h2
      _ = CT * p * t * (a ^ 3)⁻¹ * b := by ring
  have hcore := volterra_core (D := D) (F := F) ht0 hF hDt hres' (by linarith : (1 : ℝ) ≤ p)
    (K := CT) (a := a) Exc hnon hexc hδ
  -- the time integral as a real integral
  obtain ⟨M, hM⟩ := exists_uniform_bound_eLpNorm_cubeSignedD hf hfs hφ ha T
    (X := fun s => (Yc s).1) hX1.continuousOn hp
  have hm : AEMeasurable (fun s => eLpNorm (D s) (ENNReal.ofReal p) volume)
      (volume.restrict (Ioc 0 t)) :=
    (aemeasurable_eLpNorm_cubeSignedD hf hfs hφ ha (X := fun s => (Yc s).1) hX1.measurable
      (by linarith : (0 : ℝ) < p)).mono_measure
      (Measure.restrict_mono (fun s hs => (mem_Ici.2 hs.1.le)) le_rfl)
  have hMb : ∀ s ∈ Ioc 0 t, eLpNorm (D s) (ENNReal.ofReal p) volume ≤ ENNReal.ofReal M :=
    fun s hs => hM s ⟨hs.1.le, hs.2.trans htT⟩
  rw [lintegral_volterra_toReal ht0 hCT hp0 hm hMb] at hcore
  -- back to the path `Y`
  have hDeq : ∀ s ∈ Icc 0 T, D s = cubeSignedD φ a N (Y s).1 (spatialDensity f s) :=
    fun s hs => by simp only [hDdef, hYeq s hs]
  have hint : ∫ s in (0 : ℝ)..t, (t - s) *
        ((eLpNorm (D s) (ENNReal.ofReal p) volume).toReal + a ^ 2) =
      ∫ s in (0 : ℝ)..t, (t - s) *
        ((eLpNorm (cubeSignedD φ a N (Y s).1 (spatialDensity f s))
          (ENNReal.ofReal p) volume).toReal + a ^ 2) := by
    refine intervalIntegral.integral_congr fun s hs => ?_
    rw [uIcc_of_le ht0] at hs
    simp only [hDeq s ⟨hs.1, hs.2.trans htT⟩]
  rw [hint, hDeq t ⟨ht0, htT⟩] at hcore
  exact hcore

end TerminalFieldCoulomb.Cube
