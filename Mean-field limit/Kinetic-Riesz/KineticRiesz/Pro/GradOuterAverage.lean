module
public import KineticRiesz.Pro.GradOuterBase

/-! # Exterior integration of a fixed-time estimate
Apply Cauchy–Schwarz in time, then Fubini, on the complement of the
measurable envelope of the exceptional event. This is compatible with an
arbitrary good-event set in the fixed-time upper integral.
-/

set_option autoImplicit false
@[expose] public section
noncomputable section
namespace KineticRiesz.Impl.LaneC.PropGradientAux
open MeasureTheory Set Filter Topology KineticRiesz KineticRiesz.LaneC.Sec2 KineticRiesz.Exponents
open KineticRiesz.Impl.LaneC.ShiftsAux KineticRiesz.Impl.LaneB.Vacuum
open scoped ENNReal NNReal InnerProductSpace

variable {d : ℕ} {K : Pos d → Pos d} {s CK : ℝ} {w f₀ : Phase d → ℝ} {T : ℝ≥0} {f : ℝ → Phase d → ℝ}
  {Φ : ℝ → Phase d → Phase d} {Zf : Icc (0 : ℝ) T → Icc (0 : ℝ) T → Phase d → Phase d}
  {a₀ : Phase d → ℝ} {C₀ : ℝ} {ψ : ℝ → ℝ} {χ : Pos d → ℝ}
variable {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω} [IsFiniteMeasure ν]
variable {a h C B D : ℝ}

theorem qasm_indicator_bound {F : Ω → ℝ} (hF : Measurable F) (hb : ∀ x, |F x| ≤ B)
    {S E : Set Ω} (hS : MeasurableSet S) (hSE : S ⊆ E)
    (hc : ∫⁻ x, E.indicator (fun y => ‖F y‖ₑ ^ 2) x ∂ν ≤ ENNReal.ofReal (C^2)) :
    ∫ x, S.indicator (fun y => F y ^ 2) x ∂ν ≤ C^2 := by
  have hi : Integrable (fun x => F x ^ 2) ν :=
    Integrable.of_bound (hF.pow_const _).aestronglyMeasurable (B^2)
      (ae_of_all _ fun x => by
        rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _),← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (hb x) 2)
  apply (ENNReal.ofReal_le_ofReal_iff (sq_nonneg C)).mp
  rw [ofReal_integral_eq_lintegral_ofReal (hi.indicator hS)
    (ae_of_all _ (indicator_nonneg fun _ _ => sq_nonneg _))]
  refine le_trans (lintegral_mono ?_) hc
  intro x
  dsimp only
  by_cases hx : x ∈ S
  · rw [indicator_of_mem hx,indicator_of_mem (hSE hx),← ofReal_norm,
      ← ENNReal.ofReal_pow (norm_nonneg _), Real.norm_eq_abs, sq_abs]
  · rw [indicator_of_notMem hx,ENNReal.ofReal_zero]; exact bot_le

theorem qasm_exterior_integral {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsFiniteMeasure μ] {F : X → Ω → ℝ} {E : Set Ω} (hf : Measurable (Function.uncurry F))
    (hb : ∀ u x, |F u x| ≤ B) (hh : 0 < h) (hμ : μ.real univ ≤ h)
    (hc : ∀ᵐ u ∂μ, ∫⁻ x, E.indicator (fun y => ‖F u y‖ₑ ^ 2) x ∂ν ≤ ENNReal.ofReal (C^2))
    {G : Ω → ℝ} (hG : ∀ x, G x = a * ∫ u, F u x ∂μ) (hD : ∀ x, |G x| ≤ D) :
    ∫ x, G x ^ 2 ∂ν ≤ (a*h*C)^2 + D^2 * (ν Eᶜ).toReal := by
  let S := toMeasurable ν Eᶜ
  have hS : MeasurableSet S := measurableSet_toMeasurable _ _
  have hSE : Sᶜ ⊆ E := fun _ hx => Classical.byContradiction fun hn => hx (subset_toMeasurable ν Eᶜ hn)
  let H := fun u x => Sᶜ.indicator (fun y => F u y ^ 2) x
  have hHm : Measurable (Function.uncurry H) := by
    have he : Function.uncurry H = (Prod.snd ⁻¹' Sᶜ).indicator
        (fun p : X × Ω => (Function.uncurry F p)^2) := by
      funext p
      by_cases hp : p.2 ∈ Sᶜ
      · rw [indicator_of_mem (show p ∈ Prod.snd ⁻¹' Sᶜ from hp)]
        exact indicator_of_mem hp (fun y => F p.1 y ^ 2)
      · rw [indicator_of_notMem (show p ∉ Prod.snd ⁻¹' Sᶜ from hp)]
        exact indicator_of_notMem hp (fun y => F p.1 y ^ 2)
    rw [he]
    exact (hf.pow_const _).indicator (measurable_snd hS.compl)
  have hHb : ∀ u x, ‖H u x‖ ≤ B^2 := by
    intro u x
    unfold H
    by_cases hx : x ∈ Sᶜ
    · rw [indicator_of_mem hx,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _),← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (hb u x) 2
    · rw [indicator_of_notMem hx,norm_zero]
      exact sq_nonneg _
  have hHi : Integrable (Function.uncurry H) (μ.prod ν) :=
    Integrable.of_bound hHm.aestronglyMeasurable _ (ae_of_all _ fun p => hHb p.1 p.2)
  have hH : ∫ x, ∫ u, H u x ∂μ ∂ν ≤ h*C^2 := by
    rw [← integral_integral_swap hHi]
    refine (integral_mono_ae hHi.integral_prod_left (integrable_const (C^2)) ?_).trans ?_
    · filter_upwards [hc] with u hu
      exact qasm_indicator_bound (hf.comp (measurable_const.prodMk measurable_id)) (hb u)
        hS.compl hSE hu
    · rw [integral_const,smul_eq_mul]
      exact mul_le_mul_of_nonneg_right hμ (sq_nonneg C)
  let W := fun x => S.indicator (fun _ => (1 : ℝ)) x
  have hiW : Integrable W ν := (integrable_const _).indicator hS
  have hiH : Integrable (fun x => ∫ u, H u x ∂μ) ν := hHi.integral_prod_right
  have hpt : ∀ x, G x ^ 2 ≤ (a^2*h) * (∫ u, H u x ∂μ) + D^2 * W x := by
    intro x
    by_cases hx : x ∈ S
    · have hW : W x = 1 := indicator_of_mem hx _
      have hn : ∀ u, H u x = 0 := fun _ => indicator_of_notMem (show x ∉ Sᶜ from fun hnx => hnx hx) _
      simp only [hn,integral_zero,mul_zero,zero_add,hW,mul_one]
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (hD x) 2
    · have hW : W x = 0 := indicator_of_notMem hx _
      have he : ∀ u, H u x = F u x ^ 2 := fun _ => indicator_of_mem (show x ∈ Sᶜ from hx) _
      simp only [he,hW,mul_zero,add_zero,hG x,mul_pow,mul_assoc]
      have hfm : Measurable (fun u => F u x) := hf.comp (measurable_id.prodMk measurable_const)
      have hfi : Integrable (fun u => F u x) μ :=
        Integrable.of_bound hfm.aestronglyMeasurable B
          (ae_of_all _ fun u => by simpa [Real.norm_eq_abs] using hb u x)
      have hfi2 : Integrable (fun u => F u x ^ 2) μ :=
        Integrable.of_bound (hfm.pow_const _).aestronglyMeasurable (B^2)
          (ae_of_all _ fun u => by rw [← he]; exact hHb u x)
      exact mul_le_mul_of_nonneg_left (qasm_sq_integral hfi hfi2 hh hμ) (sq_nonneg a)
  refine (integral_mono_of_nonneg (ae_of_all _ fun x => sq_nonneg _)
    ((hiH.const_mul _).add (hiW.const_mul _)) (ae_of_all _ hpt)).trans ?_
  simp only [Pi.add_apply]
  rw [integral_add (hiH.const_mul _) (hiW.const_mul _), integral_const_mul, integral_const_mul]
  apply add_le_add
  · exact (mul_le_mul_of_nonneg_left hH (by positivity : 0 ≤ a^2*h)).trans_eq (by ring)
  · unfold W
    rw [integral_indicator_const _ hS, smul_eq_mul, mul_one, measureReal_def]
    simp only [S,measure_toMeasurable,le_rfl]

#print axioms qasm_exterior_integral

theorem qasm_cmean_measurable {N : ℕ} (μ : Measure (Phase d)) [IsProbabilityMeasure μ]
    {G : ℝ → Config d N → ℝ} (hm : Measurable (Function.uncurry G)) (p : Fin N × Fin N) :
    Measurable (Function.uncurry fun u => cmean (fun _ : Fin N => μ) (pairSet p) (G u)) := by
  have h : Measurable (fun q : (ℝ × Config d N) × Config d N =>
      G q.1.1 (resample (pairSet p) q.1.2 q.2)) :=
    hm.comp ((measurable_fst.comp measurable_fst).prodMk
      ((measurable_resample _).comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd)))
  change Measurable (fun q : ℝ × Config d N => cmean (fun _ : Fin N => μ) (pairSet p) (G q.1) q.2)
  simp_rw [cmean_eq]
  exact h.stronglyMeasurable.integral_prod_right'.measurable

theorem qasm_cmean_exterior {N : ℕ} (μ : Measure (Phase d)) [IsProbabilityMeasure μ]
    {p : Fin N × Fin N} (hp : p.1 ≠ p.2)
    {u₀ t : ℝ} (hu₀t : u₀ ≤ t) (hh : 0 < h) (hwin : t - u₀ ≤ h)
    {G : ℝ → Config d N → ℝ} (hm : Measurable (Function.uncurry G)) (hB : ∀ u Z, |G u Z| ≤ B)
    {F : Config d N → ℝ} (hD : ∀ Z, |F Z| ≤ D)
    (he : ∀ Z, cmean (fun _ : Fin N => μ) (pairSet p) F Z =
      a * ∫ u in Ioc u₀ t, cmean (fun _ : Fin N => μ) (pairSet p) (G u) Z)
    {E : Set (Config d N)} (hc : ∀ u ∈ Ioc u₀ t,
      ∫⁻ Z, E.indicator (fun W =>
        ‖∫ x, ∫ y, G u (Function.update (Function.update W p.1 x) p.2 y) ∂μ ∂μ‖ₑ ^ 2) Z
          ∂Measure.pi (fun _ : Fin N => μ) ≤ ENNReal.ofReal (C^2)) :
    ∫ Z, cmean (fun _ : Fin N => μ) (pairSet p) F Z ^ 2 ∂Measure.pi (fun _ : Fin N => μ) ≤
      (a*h*C)^2 + D^2 * (Measure.pi (fun _ : Fin N => μ) Eᶜ).toReal := by
  refine qasm_exterior_integral (E := E) (μ := volume.restrict (Ioc u₀ t))
    (qasm_cmean_measurable μ hm p) (fun u => abs_cmean_le _ _ (hB u))
    hh ?_ ?_ he (abs_cmean_le _ _ hD)
  · rw [measureReal_def, Measure.restrict_apply_univ,Real.volume_Ioc,
      ENNReal.toReal_ofReal (sub_nonneg.mpr hu₀t)]
    exact hwin
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
  have hu' : Measurable (G u) := hm.comp (measurable_const.prodMk measurable_id)
  have hp' : pairSet p = {p.1,p.2} := Finset.ext fun i => by simp [mem_pairSet]
  rw [hp']
  simp_rw [cmean_pair _ hp hu' (hB u)]
  exact hc u hu
#print axioms qasm_cmean_exterior
end KineticRiesz.Impl.LaneC.PropGradientAux
