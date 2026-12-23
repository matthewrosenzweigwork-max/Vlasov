module
public import KineticRiesz.Impl.Holtsmark.FlowGronwall
public import KineticRiesz.Pro.ClassLambdaFinish
public import KineticRiesz.Pro.ClassLaw

set_option autoImplicit false
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
namespace KineticRiesz.Pro.Class
open KineticRiesz.LaneF KineticRiesz.Impl.LaneA.ThClass KineticRiesz.Impl.LaneF

/-- Integral forcing suffices; in particular no time continuity of the
centered singular fluctuation and no uniform bound on its time supremum
are needed. -/
lemma displacement_bound {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [CompleteSpace E] [SecondCountableTopology E]
    {T L : ℝ} (hT : 0 ≤ T) (hL : 0 ≤ L) {g : ℝ → ℝ} (hm : Measurable g)
    (hnn : ∀ u, 0 ≤ g u) {z v : ℝ → E} (hz0 : z 0 = 0)
    (hd : ∀ u ∈ Icc (0 : ℝ) T, HasDerivWithinAt z (v u) (Icc 0 T) u)
    (hb : ∀ u ∈ Icc (0 : ℝ) T, ‖v u‖ ≤ g u + L * ‖z u‖) :
    (⨆ t : Icc (0 : ℝ) T, ‖z t‖ₑ) ≤
      (∫⁻ u in Ioc (0 : ℝ) T, ENNReal.ofReal (g u)) * ENNReal.ofReal (Real.exp (L * T)) := by
  by_cases hf : (∫⁻ u in Ioc (0 : ℝ) T, ENNReal.ofReal (g u)) = ⊤
  · rw [hf, ENNReal.top_mul (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne']; exact le_top
  have hgi : IntegrableOn g (Ioc (0 : ℝ) T) := by
    refine ⟨hm.aestronglyMeasurable, ?_⟩
    change (∫⁻ u in Ioc (0 : ℝ) T, ‖g u‖ₑ) < ⊤
    simp only [← ofReal_norm, Real.norm_of_nonneg (hnn _)]
    exact lt_top_iff_ne_top.mpr hf
  have hi : IntervalIntegrable g volume 0 T :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hT).mpr hgi
  have hgc : 0 ≤ᵐ[volume.restrict (Ioc (0 : ℝ) T)] g := Eventually.of_forall hnn
  have hc : ContinuousOn z (Icc 0 T) := fun u hu => (hd u hu).continuousWithinAt
  let A := ∫ u in (0 : ℝ)..T, g u
  have hA : 0 ≤ A := intervalIntegral.integral_nonneg hT fun t _ => hnn t
  have hs : ∀ t ∈ Icc (0 : ℝ) T, ‖z t‖ ≤ A + L * ∫ u in (0 : ℝ)..t, ‖z u‖ := by
    intro t ht
    have hsub : Icc (0 : ℝ) t ⊆ Icc 0 T := Icc_subset_Icc_right ht.2
    have hgi' := hi.mono_set (show uIcc 0 t ⊆ uIcc 0 T by rw [uIcc_of_le ht.1, uIcc_of_le hT]; exact hsub)
    have hzi : IntervalIntegrable (fun u => L * ‖z u‖) volume 0 t :=
      ((hc.norm.mono hsub).intervalIntegrable_of_Icc ht.1).const_mul L
    have hder : ∀ u ∈ Ioo (0 : ℝ) t, HasDerivAt z (v u) u := fun u hu =>
      (hd u (hsub (Ioo_subset_Icc_self hu))).hasDerivAt (Icc_mem_nhds hu.1 (hu.2.trans_le ht.2))
    have hvi : IntervalIntegrable v volume 0 t := by
      have hmajor := (intervalIntegrable_iff_integrableOn_Ioc_of_le ht.1).mp (hgi'.add hzi)
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ht.1]
      have hne : ∀ᵐ u ∂(volume : Measure ℝ), u ≠ t := by rw [ae_iff]; simp
      refine Integrable.mono' hmajor ((measurable_deriv z).aestronglyMeasurable.congr ?_) ?_
      · filter_upwards [ae_restrict_mem measurableSet_Ioc, ae_restrict_of_ae hne] with u hu hne'
        exact (hder u ⟨hu.1, lt_of_le_of_ne hu.2 hne'⟩).deriv
      · filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
        exact hb u (hsub (Ioc_subset_Icc_self hu))
    have hft := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1 (hc.mono hsub) hder hvi
    rw [hz0, sub_zero] at hft
    rw [← hft]
    refine (intervalIntegral.norm_integral_le_integral_norm ht.1).trans
      ((intervalIntegral.integral_mono_on ht.1 hvi.norm (hgi'.add hzi) (fun u hu => hb u (hsub hu))).trans ?_)
    rw [intervalIntegral.integral_add hgi' hzi, intervalIntegral.integral_const_mul]
    exact add_le_add (intervalIntegral.integral_mono_interval le_rfl ht.1 ht.2 hgc hi) le_rfl
  have hG := Impl.Holtsmark.gronwall_integral hL hc.norm hs
  refine iSup_le fun t => ?_
  rw [← ofReal_norm, ← ofReal_integral_eq_lintegral_ofReal hgi hgc, ← intervalIntegral.integral_of_le hT,
      ← ENNReal.ofReal_mul hA]
  exact ENNReal.ofReal_le_ofReal ((hG _ t.property).trans (mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left t.property.2 hL)) hA))


variable {d : ℕ}

/-- The differential inequalities supplied by the velocity equation and
the spatial Lipschitz bound are enough in the product (max) norm. -/
lemma compare_path {T L e : ℝ} (hT : 0 ≤ T) (hL : 1 ≤ L) (he : 0 ≤ e)
    {g : ℝ → ℝ} (hm : Measurable g) (hnn : ∀ u, 0 ≤ g u)
    {Z Φ : ℝ → Phase d} {F : ℝ → Pos d → Pos d} {A : ℝ → Pos d} (h0 : Z 0 = Φ 0)
    (hZ : ∀ t ∈ Icc (0 : ℝ) T, HasDerivWithinAt Z ((Z t).2, A t) (Icc 0 T) t)
    (hΦ : ∀ t ∈ Icc (0 : ℝ) T, HasDerivWithinAt Φ ((Φ t).2, F t (Φ t).1) (Icc 0 T) t)
    (hF : ∀ t ∈ Icc (0 : ℝ) T, ∀ x y, ‖F t x - F t y‖ ≤ L * ‖x - y‖)
    (hA : ∀ t ∈ Icc (0 : ℝ) T, ‖A t - F t (Z t).1‖ ≤ e + g t) :
    (⨆ t : Icc (0 : ℝ) T, edist (Z t) (Φ t)) ≤
      (ENNReal.ofReal (e * T) + ∫⁻ u in Ioc (0 : ℝ) T, ENNReal.ofReal (g u)) *
        ENNReal.ofReal (Real.exp (L * T)) := by
  have hL' : 0 ≤ L := le_trans zero_le_one hL
  have hd : ∀ t ∈ Icc (0 : ℝ) T, HasDerivWithinAt (fun t => Z t - Φ t)
      (((Z t).2, A t) - ((Φ t).2, F t (Φ t).1)) (Icc 0 T) t :=
    fun t ht => (hZ t ht).sub (hΦ t ht)
  have h := displacement_bound (z := fun t => Z t - Φ t) (v := fun t => ((Z t).2, A t) - ((Φ t).2, F t (Φ t).1)) hT hL' (g := fun u => e + g u) (measurable_const.add hm)
    (fun u => add_nonneg he (hnn u)) (sub_eq_zero.mpr h0) hd (by
      intro t ht
      simp only [Prod.norm_def, Prod.fst_sub, Prod.snd_sub]
      apply max_le
      · exact (le_max_right _ _).trans ((le_mul_of_one_le_left
          (by positivity) hL).trans (le_add_of_nonneg_left (add_nonneg he (hnn t))))
      · exact (norm_sub_le_norm_sub_add_norm_sub _ (F t (Z t).1) _).trans
          (add_le_add (hA t ht) ((hF t ht _ _).trans
            (mul_le_mul_of_nonneg_left (le_max_left _ _) hL'))))
  simp only [edist_dist, dist_eq_norm, ofReal_norm] at *
  simp_rw [ENNReal.ofReal_add he (hnn _)] at h
  rw [lintegral_add_left measurable_const, setLIntegral_const, Real.volume_Ioc, sub_zero,
    ← ENNReal.ofReal_mul he] at h
  exact h

end KineticRiesz.Pro.Class
