module
public import KineticRiesz.Pro.MainCOmitCore
public import KineticRiesz.Impl.LaneC.LemFieldderMeanZeroD
set_option autoImplicit false
@[expose] public section
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal
namespace KineticRiesz.Pro.MainC
open KineticRiesz.LaneC.Sec2 KineticRiesz.Impl.LaneC.LemFieldderAux
open KineticRiesz.Exponents KineticRiesz.Impl.LaneC.ShiftsAux
variable {d N : ℕ} {K : Pos d → Pos d} {w f₀ a₀ : Phase d → ℝ}
    {f : ℝ → Phase d → ℝ} {Φ : ℝ → Phase d → Phase d}
    {χ : Pos d → ℝ} {ψ : ℝ → ℝ} {r₀ M δ H α r b h u₀ t ζ : ℝ}
    {T : ℝ≥0} {Zf : Icc (0 : ℝ) T → Icc (0 : ℝ) T → Phase d → Phase d}

theorem diff_mean (hd : 2 ≤ d) {s CK e : ℝ}
    (hs : 0 ≤ s) (hKreg : ContDiffOn ℝ 2 K {0}ᶜ) (hK : KernelBounds s CK K)
    (hr : EqRange d s) (hχ : IsRadialCutoff χ) (hαs : 1 + s ≤ alpha d e)
    (hw : IsAdmissibleWeight w) (hf₀ : IsLengthAdmissible w f₀)
    (hf : IsWeightedCharSol K w f₀ T f Φ)
    (hZ : IsVlasovTwoTimeFlowOn K T (fun t : Icc (0 : ℝ) T => f t) Zf)
    (n₀ : ℕ) {κ : ℝ} (hκ : 0 < κ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ K₀ δ N H M : ℝ, let r₀ := (2 : ℝ) ^ (-(n₀ : ℝ))
      ShiftRegime d e κ K₀ r₀ δ N H M → ∀ t ∈ Icc (0 : ℝ) T, ∀ z : Phase d,
      ∫⁻ y, ‖K (z.1-y.1) - vlasovForce K (f t) z.1 -
        Lsharp K χ r₀ M N δ H (alpha d e) (f t) z y‖ₑ ∂densAt f t ≤
        ENNReal.ofReal (C * M ^ rho d e) := by
  obtain ⟨A,hA,hg⟩ := Kdiff_lintegral_le hd hs hKreg hK hχ e hαs hw n₀ hκ.le
  obtain ⟨F,hF,hf'⟩ := f_le_shear hw hf
  refine ⟨F*A + F*A, by positivity,?_⟩
  intro K₀ δ N H M r₀ hR t ht z
  have hN0 : 0 < N := by linarith [hR.1]
  have hM : 0 < M := (Real.rpow_pos_of_pos hN0 _).trans_le hR.2.2.2.2.2.1
  have hr₀ : 0 < r₀ := by unfold r₀; positivity
  let Y := Ksharp K χ r₀ M N δ H (alpha d e) z
  let G := fun y : Phase d => K (z.1-y.1) - Y y
  haveI := isProbabilityMeasure_densAt hf₀ hf ht
  have hfm := (hf.regular t ht).1.continuous.measurable
  have hc : Continuous Y := (Ksharp_contDiff hχ hKreg hr₀ hM N δ H (alpha d e)).continuous.comp
    (continuous_const.prodMk continuous_id)
  have hgm : Measurable G :=
    ((measurable_of_continuousOn_compl_singleton 0 hKreg.continuousOn).comp
      (measurable_const.sub measurable_fst)).sub hc.measurable
  have hgmom : (∫⁻ y, ‖G y‖ₑ ∂densAt f t) ≤ ENNReal.ofReal (F*A*M^rho d e) := by
    have h0 := lintegral_densAt_le hfm (g := fun y => ‖G y‖ₑ) (S := fun _ => 1)
      (sw := fun x => ENNReal.ofReal (shearWeight w t x)) (Cs := F)
      (fun x => by rw [one_mul];exact hf' t ht x)
    simp only [mul_one] at h0
    rw [mul_assoc, ENNReal.ofReal_mul hF]
    exact h0.trans (mul_le_mul_right (hg K₀ δ N H M hR t z) _)
  have hGi : Integrable G (densAt f t) :=
    ⟨hgm.aestronglyMeasurable,hgmom.trans_lt ENNReal.ofReal_lt_top⟩
  have hYi : Integrable Y (densAt f t) := by
    obtain ⟨B,_,hB⟩ := Ksharp_bdd_lip hd hs hKreg hK hχ hr₀ hM N δ H (alpha d e)
    exact Integrable.of_bound hc.aestronglyMeasurable B (Eventually.of_forall fun y =>
      (hB (z,y) (z,y)).1)
  have hKi : Integrable (fun y : Phase d => K (z.1-y.1)) (densAt f t) := by
    refine (hGi.add hYi).congr (Eventually.of_forall fun y => ?_)
    simp [G]
  have he : (∫ y, G y ∂densAt f t) =
      vlasovForce K (f t) z.1 - ∫ y, f t y • Y y := by
    rw [show G = fun y => K (z.1-y.1) - Y y from rfl,integral_sub hKi hYi]
    simp only [densAt,integral_withDensity_eq_integral_toReal_smul hfm.ennreal_ofReal
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top), ENNReal.toReal_ofReal (hf.nonneg t ht _)]
    rfl
  have hid (y) : K (z.1-y.1) - vlasovForce K (f t) z.1 -
      Lsharp K χ r₀ M N δ H (alpha d e) (f t) z y = G y - ∫ z, G z ∂densAt f t := by
    rw [he]; exact sub_sub_sub_comm _ _ _ _
  simp_rw [hid]
  refine (lintegral_mono fun y => enorm_sub_le).trans ?_
  rw [lintegral_add_left hgm.enorm,lintegral_const,measure_univ,mul_one,
    add_mul,ENNReal.ofReal_add (by positivity) (by positivity)]
  exact add_le_add hgmom ((enorm_integral_le_lintegral_enorm _).trans hgmom)

#print axioms diff_mean
end KineticRiesz.Pro.MainC
