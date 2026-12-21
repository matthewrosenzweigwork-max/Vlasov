module
public import KineticRiesz.Pro.MainCCorrect
public import KineticRiesz.Pro.MainCCenter
public import KineticRiesz.Impl.LaneE.CriterionChain

/-! The product-law chain rule for a.e. time, including the derivative
of every retained clipping term. -/
set_option autoImplicit false
@[expose] public section
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal
namespace KineticRiesz.Pro.MainC
open KineticRiesz.Impl.LaneE.Criterion

variable {d N : ℕ} {K : Pos d → Pos d} {w f₀ : Phase d → ℝ}
    {f : ℝ → Phase d → ℝ} {Φ : ℝ → Phase d → Phase d}

theorem ae_diff_time {T : ℝ} {g : ℝ × Config d N → ℝ}
    (hg : LocallyLipschitzOn (Icc (0 : ℝ) T ×ˢ univ) g) :
    ∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) T), ∀ᵐ Z, DifferentiableAt ℝ g (t,Z) := by
  have hU : IsOpen (Ioo (0 : ℝ) T ×ˢ (univ : Set (Config d N))) := isOpen_Ioo.prod isOpen_univ
  have h := ae_differentiableAt_of_locallyLipschitzOn hg hU
    (prod_mono Ioo_subset_Icc_self subset_rfl)
  rw [Measure.volume_eq_prod] at h
  have hσ : SigmaFinite (volume : Measure (Config d N)) :=
    Measure.pi.sigmaFinite (fun _ : Fin N => (volume : Measure (Phase d)))
  have hne (x : ℝ) : ∀ᵐ t ∂(volume : Measure ℝ), t ≠ x := by rw [ae_iff]; simp
  filter_upwards [ae_restrict_mem measurableSet_Icc, ae_restrict_of_ae (hne 0),
    ae_restrict_of_ae (hne T), ae_restrict_of_ae (Measure.ae_ae_of_ae_prod h)]
    with t ht ht0 htT h'
  filter_upwards [h'] with Z hZ
  exact hZ ⟨⟨lt_of_le_of_ne ht.1 (Ne.symm ht0), lt_of_le_of_ne ht.2 htT⟩, mem_univ _⟩

theorem log_corrected_ae (hd : 2 ≤ d) (hK2 : ContDiffOn ℝ 2 K {0}ᶜ)
    {s CK : ℝ} (hs : 0 ≤ s) (hKb : KernelBounds s CK K) (hr : EqRange d s)
    (hw : IsAdmissibleWeight w) (hf₀ : IsLengthAdmissible w f₀) {T : ℝ≥0} (hT : 0 < (T : ℝ))
    (hsol : IsWeightedCharSol K w f₀ T f Φ)
    (hN : 2 ≤ N) {D : Finset ℕ} (l : ℕ → ℝ)
    {S : ℕ → ℝ × Config d N → ℝ}
    (hS : ∀ j ∈ D, LocallyLipschitzOn (Icc (0 : ℝ) T ×ˢ univ) (S j)) :
    ∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) T), ∀ᵐ Z ∂prodLaw (f t) N,
      logDerivAlong (newtonField K) (corrected f D l S) t Z = ustat (fluct K (f t)) Z -
        ∑ j ∈ D, clipSlope (l j) (S j (t,Z)) * material K (S j) t Z := by
  obtain ⟨hP, htr, hsur⟩ := product_regular hd hK2 hs hKb hr hw hf₀ hsol
  have hDS : ∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) T), ∀ j ∈ D, ∀ᵐ Z,
      DifferentiableAt ℝ (S j) (t,Z) :=
    (ae_ball_iff D.countable_toSet).mpr (fun j hj => ae_diff_time (hS j hj))
  filter_upwards [ae_restrict_mem measurableSet_Icc, ae_diff_time (hP N), hDS] with t ht htP htS
  have hp := isProbDensity_of_continuous (hsol.regular t ht).1.continuous (hsol.nonneg t ht)
    (isProbabilityMeasure_densMeas_sol hf₀ hsol ht)
  have hm : Measurable (fun Z : Config d N => ENNReal.ofReal (prodDensity (f t) Z)) :=
    (continuous_finsetProd _ fun i _ =>
      (hsol.regular t ht).1.continuous.comp (continuous_apply i)).measurable.ennreal_ofReal
  rw [prodLaw_eq_withDensity hp, ae_withDensity_iff hm]
  filter_upwards [htP, (ae_ball_iff D.countable_toSet).mpr htS] with Z hZ hSZ
  intro hn
  exact log_corrected_eq hsol hT htr ht (hsur t ht) hN Z hZ
    (fun he => hn (by rw [he, ENNReal.ofReal_zero])) l hSZ

#print axioms log_corrected_ae
end KineticRiesz.Pro.MainC
