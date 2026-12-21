module

public import KineticRiesz.Pro.MainCCenter
public import KineticRiesz.Impl.LaneE.CriterionIntervalSeq
public import KineticRiesz.Impl.LaneB.LemStatsC
public import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence

/-!
# Passage to the time integral in the product-density case

Apply lem:stats (a) to dominate the excess in time and (c) to take the
pointwise limsup. The kernel in this step is independent of the sample size.
-/
set_option autoImplicit false

@[expose] public section
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal

namespace KineticRiesz.Pro.MainC

open KineticRiesz.Impl.LaneE.Criterion

variable {d : ℕ} {K : Pos d → Pos d} {w f₀ : Phase d → ℝ}
    {f : ℝ → Phase d → ℝ} {Φ : ℝ → Phase d → Phase d}

/-- Use the projected time only outside the interval to give a Borel extension
of the expectation of the excess. -/
theorem excess_measurable_extension (hK2 : ContDiffOn ℝ 2 K {0}ᶜ)
    (hf₀ : IsLengthAdmissible w f₀) {T : ℝ≥0} (hsol : IsWeightedCharSol K w f₀ T f Φ)
    (hreg : ∀ N, LocallyLipschitzOn (Icc (0 : ℝ) T ×ˢ univ)
      (fun p : ℝ × Config d N => prodDensity (f p.1) p.2)) (a : ℝ) :
    ∃ F : ℕ → ℝ → ℝ≥0∞, (∀ N, Measurable (F N)) ∧
      (∀ N, N < 2 → ∀ t, F N t = 0) ∧
      ∀ N, 2 ≤ N → ∀ t ∈ Icc (0 : ℝ) T, F N t =
        ∫⁻ Z, ENNReal.ofReal
          (|logDerivAlong (newtonField K) (fun u => prodDensity (f u)) t Z| - a)
          ∂(prodLaw (f t) N) := by
  let Q : (N : ℕ) → ℝ → Config d N → ℝ := fun _ u => prodDensity (f u)
  let G : (N : ℕ) → ℝ × Config d N → ℝ≥0∞ := fun N p =>
    excessE ((N : ℝ) - 1)⁻¹ K T.2 (Q N) a p *
      ENNReal.ofReal (Q N (projIcc 0 (T : ℝ) T.2 p.1) p.2)
  have hm : ∀ N, Measurable (G N) := by
    intro N
    have hr : LocallyLipschitzOn (Icc (0 : ℝ) T ×ˢ univ)
        (fun p : ℝ × Config d N => Q N p.1 p.2) := hreg N
    exact (measurable_excessE _ hK2 T.2 hr a).mul (continuous_projQ T.2 hr).measurable.ennreal_ofReal
  refine ⟨fun N t => if 2 ≤ N then ∫⁻ Z, G N (t,Z) else 0, ?_, ?_, ?_⟩
  · intro N
    by_cases hN : 2 ≤ N
    · simp only [ite_eq_left hN]
      have hs : SigmaFinite (volume : Measure (Config d N)) :=
        Measure.pi.sigmaFinite (fun _ : Fin N => (volume : Measure (Phase d)))
      exact (hm N).lintegral_prod_right'
    · simp only [ite_eq_right hN]
      exact measurable_const
  · intro N hN t
    simp only [ite_eq_right (not_le.mpr hN)]
  · intro N hN t ht
    have hc := (hsol.regular t ht).1.continuous
    have hp := isProbDensity_of_continuous hc (hsol.nonneg t ht)
      (isProbabilityMeasure_densMeas_sol hf₀ hsol ht)
    simp only [ite_eq_left hN]
    rw [← lintegral_mul_prodDensity hp hc]
    exact lintegral_congr fun Z => by
      have hpi : (projIcc 0 (T : ℝ) T.2 t : ℝ) = t := by simpa using congrArg Subtype.val (projIcc_of_mem T.2 ht)
      simp only [G, excessE_eq _ K T.2 (Q N) a ht, hpi]
      rfl

theorem fluct_limsup (hd : 2 ≤ d) (hK2 : ContDiffOn ℝ 2 K {0}ᶜ) {s CK : ℝ}
    (hs : 0 ≤ s) (hKb : KernelBounds s CK K) (hr : EqRange d s) (hw : IsAdmissibleWeight w)
    (hf₀ : IsLengthAdmissible w f₀) {T : ℝ≥0} (hT0 : 0 < (T : ℝ))
    (hsol : IsWeightedCharSol K w f₀ T f Φ) {L : ℝ} (hL : 0 ≤ L)
    (hb : ∀ t ∈ Icc (0 : ℝ) T,
      IsCentered (densMeas (f t)) (densMeas (f t)) (fluct K (f t)) ∧
      eLpNorm (Function.uncurry (fluct K (f t))) 2
        ((densMeas (f t)).prod (densMeas (f t))) ≤ ENNReal.ofReal L) :
    ∃ A B : ℝ, 1 ≤ A ∧ 1 ≤ B ∧ ∀ m : ℕ, 1 ≤ m →
      limsup (fun N => ∫⁻ t in Icc (0 : ℝ) T, ∫⁻ Z,
        ENNReal.ofReal (|logDerivAlong (newtonField K) (fun u => prodDensity (f u)) t Z| - A * m)
          ∂(prodLaw (f t) N)) atTop ≤ ENNReal.ofReal (B * Real.exp (-6 * (m : ℝ))) := by
  obtain ⟨hreg, htr, hsur⟩ := product_regular hd hK2 hs hKb hr hw hf₀ hsol
  obtain ⟨C, hC, htail⟩ := (lem_stats (d := d)).2.2.1
  let A := max 1 (C * L * 6)
  let B := max 1 (C * L * (T : ℝ))
  refine ⟨A, B, le_max_left _ _, le_max_left _ _, ?_⟩
  intro m hm
  have hm' : 1 ≤ (m : ℝ) := by exact_mod_cast hm
  let q := 6 * (m : ℝ)
  have hq : 1 ≤ q := by unfold q; linarith
  have hq0 : 0 ≤ C * L * q := mul_nonneg (mul_nonneg hC.le hL) (zero_le_one.trans hq)
  have hscale : C * L * q ≤ A * m := by
    rw [show C * L * q = C * L * 6 * m by unfold q; ring]
    exact mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
  obtain ⟨F, hFm, hF0, hF⟩ := excess_measurable_extension hK2 hf₀ hsol hreg (A * m)
  let U : ℕ → ℝ → ℝ≥0∞ := fun N t => ∫⁻ Z,
    ENNReal.ofReal (|ustat (fluct K (f t)) Z| - C * L * q) ∂(prodLaw (f t) N)
  have hFU : ∀ N, ∀ t ∈ Icc (0 : ℝ) T, F N t ≤ U N t := by
    intro N t ht
    rcases lt_or_ge N 2 with hN | hN
    · rw [hF0 N hN]
      exact zero_le
    rw [hF N hN t ht]
    exact lintegral_mono fun Z => ENNReal.ofReal_le_ofReal
      (sub_le_sub (abs_log_product_le hsol hT0 htr ht (hsur t ht) hN Z) hscale)
  have hbound : ∀ N, F N ≤ᵐ[volume.restrict (Icc (0 : ℝ) (T : ℝ))]
      (fun _ => 2 * ENNReal.ofReal L) := by
    intro N
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    have := isProbabilityMeasure_densMeas_sol hf₀ hsol ht
    apply (hFU N t ht).trans
    calc
      _ ≤ ∫⁻ Z, ENNReal.ofReal |ustat (fluct K (f t)) Z| ∂(prodLaw (f t) N) :=
        lintegral_mono fun _ => ENNReal.ofReal_le_ofReal (sub_le_self _ hq0)
      _ ≤ _ := (KineticRiesz.Impl.LaneB.LemStats.lintegral_abs_ustat_le
        (N := N) (densMeas (f t)) (hb t ht).1).trans (mul_le_mul_right (hb t ht).2 _)
  have hlim : ∀ t ∈ Icc (0 : ℝ) T, limsup (fun N => F N t) atTop ≤
      ENNReal.ofReal (C * L * Real.exp (-q)) := by
    intro t ht
    have := isProbabilityMeasure_densMeas_sol hf₀ hsol ht
    refine le_trans (b := limsup (fun N => U N t) atTop)
      (limsup_le_limsup (Eventually.of_forall fun N => hFU N t ht)) ?_
    exact htail (densMeas (f t)) (fun _ => fluct K (f t)) (fluct K (f t)) L q
      (fun _ => (hb t ht).1) (hb t ht).1.1.aestronglyMeasurable
      (by simp) hL (hb t ht).2 hq
  calc
    _ ≤ limsup (fun N => ∫⁻ t in Icc (0 : ℝ) T, F N t) atTop := by
      refine limsup_le_limsup ?_
      filter_upwards [eventually_ge_atTop 2] with N hN
      exact le_of_eq (setLIntegral_congr_fun measurableSet_Icc (hF N hN)).symm
    _ ≤ ∫⁻ t in Icc (0 : ℝ) T, limsup (fun N => F N t) atTop := by
      refine limsup_lintegral_le _ hFm hbound ?_
      rw [setLIntegral_const, Real.volume_Icc]
      finiteness
    _ ≤ ∫⁻ _t in Icc (0 : ℝ) T, ENNReal.ofReal (C * L * Real.exp (-q)) := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
      exact hlim t ht
    _ ≤ _ := by
      rw [setLIntegral_const, Real.volume_Icc, sub_zero, ← ENNReal.ofReal_mul (by positivity)]
      apply ENNReal.ofReal_le_ofReal
      rw [show C * L * Real.exp (-q) * (T : ℝ) =
        C * L * (T : ℝ) * Real.exp (-6 * (m : ℝ)) by unfold q; rw [neg_mul]; ring]
      exact mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le

#print axioms fluct_limsup
end KineticRiesz.Pro.MainC
