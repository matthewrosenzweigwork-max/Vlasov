import Mathlib
import TerminalFieldCoulomb.Cube.VolterraMesh
import TerminalFieldCoulomb.Cube.SignedDTimeLip

/-!
# `cube:volterra` from a mesh time to a real time (the corresponding source passage)

Source (the corresponding source passage): "The left side extends to continuous times with a mesh error `O(N^{-10})`.
… For each real `t` use the largest mesh time `t₀ ≤ t`, its left-side estimate and the increase
of `s ↦ (t - s)_+` in the terminal time.  Thus (cube:volterra) holds for every `t`, with an added
`O(N^{-10})`."

`cube_volterra_path_all_t` is pathwise and deterministic.  With `C_T` from `cube_operator` (via
`cube_volterra_mesh_path`) and `C_L` from `eLpNorm_cubeSignedD_sub_le` (both chosen after
`(f₀, f, φ, ξ, T, C₁)` and before the path), for `0 ≤ t₀ ≤ t ≤ T`:

`‖D_t‖_p ≤ |B_{Rb}|^{1/p} √3 ρ + ‖1_{B_{Rb}ᶜ} D_{t₀}‖_p + C_T p t a⁻³ b δ
   + C_L a⁻³ (δx + (t - t₀)) + C_T p ∫₀ᵗ (t - s)(‖D_s‖_p + a²) ds`,

where the residual at the mesh time `t₀` is in the vector form of `cube_mesh_residual`
(`‖(R^ℓ(x))_ℓ‖ ≤ ρ` for `‖x‖ ≤ Rb`), `δ` bounds the occupation-exceptional times in `(0, t₀]`, and
`δx` bounds the particle displacements `‖X_j(t) - X_j(t₀)‖`.  On `𝓔_N` with the left-covering
mesh (`t - t₀ ≤ N^{-20}`) and velocities `≤ C_T √N`, `δx ≤ C_T √N N^{-20}`, so the added term is
`C a⁻³ √N N^{-20} = O(N^{-10})` when `a⁻³ ≤ N`; these instantiations are made at assembly.
-/

namespace TerminalFieldCoulomb.Cube

open MeasureTheory Set Function Metric
open scoped ENNReal NNReal
open TerminalFieldCoulomb TerminalFieldCoulomb.Potential TerminalFieldCoulomb.Prescribed
  TerminalFieldCoulomb.Glassey TerminalFieldCoulomb.Hierarchy

universe u

/-- **Pathwise `cube:volterra` at every real time** (the corresponding source passage): the mesh-time estimate at
`t₀ ≤ t`, the time regularity of `D` and the increase of the Volterra integral. -/
theorem cube_volterra_path_all_t {f₀ : Phase → ℝ} {f : ℝ → Phase → ℝ}
    (hf : IsC1VlasovPoissonSolution 1 f₀ f) (hfs : HasLocallyBoundedSupport f)
    {φ : Space → ℝ} (hφ : IsRadialMollifier φ)
    (hφs : tsupport φ ⊆ closedBall (0 : Space) (1 / 2)) {ξ : ℝ → ℝ} (hξ : IsClipProfile ξ)
    (T C₁ : ℝ) :
    ∃ CT : ℝ, 0 ≤ CT ∧ ∃ CL : ℝ, 0 ≤ CL ∧
    ∀ {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (Bm : ℝ≥0 → Ω → Space), IsBrownian3 P Bm → ∀ ν : ℝ,
      ∀ a : ℝ, 0 < a → a ≤ 1 → ∀ b : ℝ, 0 < b → ∀ (N : ℕ) (Y : ℝ → Existence.PS N),
      ContinuousOn Y (Icc 0 T) → ∀ p : ℝ, 2 ≤ p → ∀ t₀ t : ℝ, 0 ≤ t₀ → t₀ ≤ t → t ≤ T →
      ∀ δx : ℝ, 0 ≤ δx → (∀ j, ‖(Y t).1 j - (Y t₀).1 j‖ ≤ δx) →
      ∀ Rb ρ δ : ℝ,
      (∀ x : Space, ‖x‖ ≤ Rb →
        ‖(WithLp.toLp 2 fun ℓ : Fin 3 =>
          ((N : ℝ)⁻¹ * ∑ j, kernelComponent φ a x ℓ ((Y t₀).1 j) -
              ∫ z, f t₀ z * testH φ a x ℓ z) -
            ∫ s in (0 : ℝ)..t₀, rieszT P Bm ν (clampField 1 f T) φ a s t₀ N
              (fun i => toPhaseL ((Y s).1 i, (Y s).2 i))
              (fun i => clipTerm (selfConv φ) ξ a (fun _ => b) (clampField 1 f T) N s
                (Y s).1 i) x ℓ : EuclideanSpace ℝ (Fin 3))‖ ≤ ρ) →
      volume.restrict (Ioc 0 t₀) {s | ∃ x : Space,
          2 * C₁ < (1 / (N : ℝ)) * ∑ i : Fin N,
            occU P Bm ν (clampField 1 f T) s t₀ φ a x ((Y s).1 i, (Y s).2 i) ∨
          2 * C₁ < (1 / (N : ℝ)) * ∑ i : Fin N,
            occU P Bm ν (clampField 1 f T) s s φ a x ((Y s).1 i, (Y s).2 i)} ≤
        ENNReal.ofReal δ →
      eLpNorm (cubeSignedD φ a N (Y t).1 (spatialDensity f t)) (ENNReal.ofReal p) volume ≤
        volume (closedBall (0 : Space) Rb) ^ p⁻¹ * ENNReal.ofReal (√3 * ρ) +
          eLpNorm ((closedBall (0 : Space) Rb)ᶜ.indicator
            (cubeSignedD φ a N (Y t₀).1 (spatialDensity f t₀))) (ENNReal.ofReal p) volume +
          ENNReal.ofReal (CT * p * t * (a ^ 3)⁻¹ * b) * ENNReal.ofReal δ +
          ENNReal.ofReal (CL * (a ^ 3)⁻¹ * (δx + (t - t₀))) +
          ENNReal.ofReal (CT * p * ∫ s in (0 : ℝ)..t, (t - s) *
            ((eLpNorm (cubeSignedD φ a N (Y s).1 (spatialDensity f s))
              (ENNReal.ofReal p) volume).toReal + a ^ 2)) := by
  obtain ⟨CT, hCT, hmesh⟩ := cube_volterra_mesh_path.{u} hf hfs hφ hφs hξ T C₁
  obtain ⟨CL, hCL, hlip⟩ := eLpNorm_cubeSignedD_sub_le hf hfs hφ T
  refine ⟨CT, hCT, CL, hCL, ?_⟩
  intro Ω _ P _ Bm hBr ν a ha ha1 b hb N Y hY p hp t₀ t ht₀ h htT δx hδx0 hδx Rb ρ δ hres hδ
  have hT : 0 ≤ T := (ht₀.trans h).trans htT
  have ht : 0 ≤ t := ht₀.trans h
  have hp0 : 0 ≤ p := by linarith
  set D : ℝ → Space → Space := fun s => cubeSignedD φ a N (Y s).1 (spatialDensity f s) with hD
  -- the mesh-time estimate (componentwise residual from the vector one)
  have hres' : ∀ x ∈ closedBall (0 : Space) Rb, ∀ ℓ : Fin 3,
      |((N : ℝ)⁻¹ * ∑ j, kernelComponent φ a x ℓ ((Y t₀).1 j) -
          ∫ z, f t₀ z * testH φ a x ℓ z) -
        ∫ s in (0 : ℝ)..t₀, rieszT P Bm ν (clampField 1 f T) φ a s t₀ N
          (fun i => toPhaseL ((Y s).1 i, (Y s).2 i))
          (fun i => clipTerm (selfConv φ) ξ a (fun _ => b) (clampField 1 f T) N s
            (Y s).1 i) x ℓ| ≤ ρ := fun x hx ℓ => by
    have hv := hres x (mem_closedBall_zero_iff.1 hx)
    refine le_trans ?_ ((PiLp.norm_apply_le _ ℓ).trans hv)
    simp [Real.norm_eq_abs]
  have hm0 := hmesh P Bm hBr ν a ha ha1 b hb N Y hY p hp t₀ ht₀ (h.trans htT) Rb ρ δ hres' hδ
  -- time regularity of `D`
  have hl := hlip a ha ha1 p hp N (Y t).1 (Y t₀).1 δx hδx0 hδx t ⟨ht, htT⟩ t₀
    ⟨ht₀, h.trans htT⟩
  rw [abs_of_nonneg (by linarith)] at hl
  have hDt : eLpNorm (D t) (ENNReal.ofReal p) volume ≤
      eLpNorm (D t₀) (ENNReal.ofReal p) volume +
        ENNReal.ofReal (CL * (a ^ 3)⁻¹ * (δx + (t - t₀))) := by
    have e : D t = D t₀ + (D t - D t₀) := by abel
    rw [e]
    refine (eLpNorm_add_le (ENNReal.one_le_ofReal.2 (by linarith))).trans ?_
    gcongr
  -- the Volterra integral increases in the terminal time
  set g : ℝ → ℝ := fun s => (eLpNorm (D s) (ENNReal.ofReal p) volume).toReal + a ^ 2 with hg
  have hg0 : ∀ s ∈ Icc 0 t, 0 ≤ g s := fun s _ => by positivity
  have hgi : IntervalIntegrable g volume 0 t := by
    obtain ⟨M, hM⟩ := exists_uniform_bound_eLpNorm_cubeSignedD hf hfs hφ ha T
      (X := fun s => (Y s).1) (continuous_fst.comp_continuousOn hY) hp
    set Yc : ℝ → Existence.PS N := fun s => Y (projIcc 0 T hT s) with hYcdef
    have hYc : Continuous Yc :=
      hY.comp_continuous (continuous_subtype_val.comp continuous_projIcc)
        fun s => (projIcc 0 T hT s).2
    have hYeq : ∀ s ∈ Icc 0 T, Yc s = Y s := fun s hs => by
      simp only [hYcdef, projIcc_of_mem hT hs]
    have hm := aemeasurable_eLpNorm_cubeSignedD hf hfs hφ ha (X := fun s => (Yc s).1)
      (continuous_fst.comp hYc).measurable (by linarith : (0 : ℝ) < p)
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ht]
    have hmeas : AEStronglyMeasurable g (volume.restrict (Ioc 0 t)) := by
      refine (((hm.mono_measure (Measure.restrict_mono (fun s hs => mem_Ici.2 hs.1.le)
        le_rfl)).ennreal_toReal.add (aemeasurable_const (b := a ^ 2))).aestronglyMeasurable).congr
        ?_
      refine ae_restrict_of_forall_mem measurableSet_Ioc fun s hs => ?_
      simp only [Pi.add_apply, hg, hD, hYeq s ⟨hs.1.le, hs.2.trans htT⟩]
    refine Integrable.mono' (integrable_const (max M 0 + a ^ 2)) hmeas
      (ae_restrict_of_forall_mem measurableSet_Ioc fun s hs => ?_)
    rw [Real.norm_of_nonneg (by positivity)]
    have := ENNReal.toReal_le_of_le_ofReal (le_max_right M 0)
      ((hM s ⟨hs.1.le, hs.2.trans htT⟩).trans (ENNReal.ofReal_le_ofReal (le_max_left M 0)))
    simp only [hg, hD]
    linarith
  have hmono := intervalIntegral_mul_sub_le_of_le ht₀ h hg0 hgi
  have hKexc : ENNReal.ofReal (CT * p * t₀ * (a ^ 3)⁻¹ * b) ≤
      ENNReal.ofReal (CT * p * t * (a ^ 3)⁻¹ * b) := by
    refine ENNReal.ofReal_le_ofReal ?_
    have : 0 ≤ (a ^ 3)⁻¹ * b := by positivity
    have h2 : CT * p * t₀ ≤ CT * p * t := mul_le_mul_of_nonneg_left h (mul_nonneg hCT hp0)
    nlinarith
  have hint : ENNReal.ofReal (CT * p * ∫ s in (0 : ℝ)..t₀, (t₀ - s) * g s) ≤
      ENNReal.ofReal (CT * p * ∫ s in (0 : ℝ)..t, (t - s) * g s) :=
    ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hmono (mul_nonneg hCT hp0))
  calc eLpNorm (D t) (ENNReal.ofReal p) volume
      ≤ eLpNorm (D t₀) (ENNReal.ofReal p) volume +
          ENNReal.ofReal (CL * (a ^ 3)⁻¹ * (δx + (t - t₀))) := hDt
    _ ≤ (volume (closedBall (0 : Space) Rb) ^ p⁻¹ * ENNReal.ofReal (√3 * ρ) +
          eLpNorm ((closedBall (0 : Space) Rb)ᶜ.indicator (D t₀)) (ENNReal.ofReal p) volume +
          ENNReal.ofReal (CT * p * t₀ * (a ^ 3)⁻¹ * b) * ENNReal.ofReal δ +
          ENNReal.ofReal (CT * p * ∫ s in (0 : ℝ)..t₀, (t₀ - s) * g s)) +
          ENNReal.ofReal (CL * (a ^ 3)⁻¹ * (δx + (t - t₀))) := by
        gcongr
    _ ≤ _ := by
        rw [add_right_comm _ (ENNReal.ofReal (CT * p * ∫ s in (0 : ℝ)..t₀, (t₀ - s) * g s))]
        gcongr

end TerminalFieldCoulomb.Cube
