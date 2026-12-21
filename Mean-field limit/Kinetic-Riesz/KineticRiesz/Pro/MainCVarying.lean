module

public import KineticRiesz.Pro.MainCLimsup
public import KineticRiesz.Impl.LaneE.ProdLawIsProbabilityMeasure

/-!
# Time-integrated exponential excess for varying centered pair kernels

Source lines 3109–3118. Pull back the time-dependent product law by the
characteristic flow. This gives a measurable time integrand without any
continuity requirement on the kernels.
-/
set_option autoImplicit false

@[expose] public section
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal

namespace KineticRiesz.Pro.MainC

open KineticRiesz.Impl.LaneE.Criterion

variable {d : ℕ} {K : Pos d → Pos d} {w f₀ : Phase d → ℝ}
    {f : ℝ → Phase d → ℝ} {Φ : ℝ → Phase d → Phase d}

theorem ustat_time_extension {T : ℝ≥0} (hsol : IsWeightedCharSol K w f₀ T f Φ)
    (hf₀ : IsLengthAdmissible w f₀) (N : ℕ) (b : ℝ → Phase d → Phase d → ℝ)
    (hm : Measurable (fun z : ℝ × Phase d × Phase d => b z.1 z.2.1 z.2.2)) (a : ℝ) :
    ∃ F : ℝ → ℝ≥0∞, Measurable F ∧ ∀ t ∈ Icc (0 : ℝ) T,
      F t = ∫⁻ Z, ENNReal.ofReal (|ustat (b t) Z| - a) ∂(prodLaw (f t) N) := by
  let Ψ := fun (t : ℝ) z => Φ (projIcc 0 (T : ℝ) T.2 t) z
  have hΨ : Measurable (Function.uncurry Ψ) := by
    apply measurable_uncurry_of_continuous_of_measurable
    · intro z
      have hc : ContinuousOn (fun t => Φ t z) (Icc 0 (T : ℝ)) :=
        fun t ht => (hsol.flow_ode z t ht).continuousWithinAt
      exact hc.comp_continuous (continuous_subtype_val.comp continuous_projIcc)
        (fun t => (projIcc 0 (T : ℝ) T.2 t).2)
    · intro t
      exact (hsol.flow_continuous _ (projIcc 0 (T : ℝ) T.2 t).2).measurable
  let X := fun (t : ℝ) (Z : Config d N) (i : Fin N) => Ψ t (Z i)
  have hX : ∀ i, Measurable (fun p : ℝ × Config d N => X p.1 p.2 i) :=
    fun i => hΨ.comp (measurable_fst.prodMk ((measurable_pi_apply i).comp measurable_snd))
  have hu : Measurable fun p : ℝ × Config d N => ustat (b p.1) (X p.1 p.2) := by
    unfold ustat
    exact measurable_const.mul (Finset.measurable_sum _ fun r _ =>
      hm.comp (measurable_fst.prodMk ((hX r.1).prodMk (hX r.2))))
  have hm' : Measurable fun p : ℝ × Config d N =>
      ENNReal.ofReal (|ustat (b p.1) (X p.1 p.2)| - a) :=
    ((continuous_abs.measurable.comp hu).sub_const _).ennreal_ofReal
  have := KineticRiesz.Impl.LaneE.prodLaw_isProbabilityMeasure hf₀.1 N
  refine ⟨fun t => ∫⁻ Z, ENNReal.ofReal (|ustat (b t) (X t Z)| - a) ∂(prodLaw f₀ N),
    hm'.lintegral_prod_right', ?_⟩
  intro t ht
  have hπ : (projIcc 0 (T : ℝ) T.2 t : ℝ) = t := by
    simpa using congrArg Subtype.val (projIcc_of_mem T.2 ht)
  have hc := (hsol.flow_continuous t ht).measurable
  have hx : X t = fun Z : Config d N => fun i => Φ t (Z i) := by
    funext Z i
    simp only [X, Ψ, hπ]
  have hmap : (prodLaw f₀ N).map (X t) = prodLaw (f t) N := by
    have hp : (densMeas f₀).map (Φ t) = densMeas (f t) := hsol.pushforward t ht
    have := isProbabilityMeasure_densMeas_sol hf₀ hsol ht
    have hs : SigmaFinite ((densMeas f₀).map (Φ t)) := by rw [hp]; infer_instance
    rw [hx, prodLaw, Measure.pi_map_pi (fun _ => hc.aemeasurable)]
    simp only [hp, prodLaw]
  have hu' : Measurable (fun Z : Config d N => ustat (b t) Z) := by
    unfold ustat
    have hcoord : ∀ i, Measurable (fun Z : Config d N => Z i) := fun i => measurable_pi_apply i
    have ht' : Measurable (fun _ : Config d N => t) := measurable_const
    exact measurable_const.mul (Finset.measurable_sum _ fun r _ =>
      hm.comp (ht'.prodMk ((hcoord r.1).prodMk (hcoord r.2))))
  have ha : Measurable (fun Z : Config d N => ENNReal.ofReal (|ustat (b t) Z| - a)) :=
    ((continuous_abs.measurable.comp hu').sub_const a).ennreal_ofReal
  have hx' : Measurable (X t) := by
    rw [hx]
    exact measurable_pi_iff.2 fun i => hc.comp (measurable_pi_apply i)
  rw [← hmap, lintegral_map ha hx']

theorem varying_limsup {T : ℝ≥0} (_hT : 0 < (T : ℝ)) (hsol : IsWeightedCharSol K w f₀ T f Φ)
    (hf₀ : IsLengthAdmissible w f₀) (bN : ℕ → ℝ → Phase d → Phase d → ℝ)
    (b : ℝ → Phase d → Phase d → ℝ) {L : ℝ} (hL : 0 ≤ L)
    (hm : ∀ N, Measurable (fun z : ℝ × Phase d × Phase d => bN N z.1 z.2.1 z.2.2))
    (hb : ∀ t ∈ Icc (0 : ℝ) T,
      (∀ N, IsCentered (densMeas (f t)) (densMeas (f t)) (bN N t) ∧
        eLpNorm (Function.uncurry (bN N t)) 2
          ((densMeas (f t)).prod (densMeas (f t))) ≤ ENNReal.ofReal L) ∧
      AEStronglyMeasurable (Function.uncurry (b t)) ((densMeas (f t)).prod (densMeas (f t))) ∧
      Tendsto (fun N => eLpNorm (Function.uncurry (bN N t) - Function.uncurry (b t)) 2
          ((densMeas (f t)).prod (densMeas (f t)))) atTop (𝓝 0) ∧
      eLpNorm (Function.uncurry (b t)) 2
        ((densMeas (f t)).prod (densMeas (f t))) ≤ ENNReal.ofReal L) :
    ∃ A B : ℝ, 1 ≤ A ∧ 1 ≤ B ∧ ∀ m : ℕ, 1 ≤ m →
      limsup (fun N => ∫⁻ t in Icc (0 : ℝ) T, ∫⁻ Z,
        ENNReal.ofReal (|ustat (bN N t) Z| - A * m) ∂(prodLaw (f t) N)) atTop ≤
          ENNReal.ofReal (B * Real.exp (-6 * (m : ℝ))) := by
  obtain ⟨C, hC, htail⟩ := (lem_stats (d := d)).2.2.1
  let A := max 1 (C * L * 6)
  let B := max 1 (C * L * (T : ℝ))
  refine ⟨A, B, le_max_left _ _, le_max_left _ _, ?_⟩
  intro m hm1
  have hm' : 1 ≤ (m : ℝ) := by exact_mod_cast hm1
  let q := 6 * (m : ℝ)
  have hq : 1 ≤ q := by unfold q; linarith
  have hq0 : 0 ≤ C * L * q := mul_nonneg (mul_nonneg hC.le hL) (zero_le_one.trans hq)
  have hscale : C * L * q ≤ A * m := by
    rw [show C * L * q = C * L * 6 * m by unfold q; ring]
    exact mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
  choose F hFm hF using fun N => ustat_time_extension hsol hf₀ N (bN N) (hm N) (A * m)
  have hbound : ∀ N, F N ≤ᵐ[volume.restrict (Icc (0 : ℝ) (T : ℝ))]
      (fun _ => 2 * ENNReal.ofReal L) := by
    intro N
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    have := isProbabilityMeasure_densMeas_sol hf₀ hsol ht
    rw [hF N t ht]
    calc
      _ ≤ ∫⁻ Z, ENNReal.ofReal |ustat (bN N t) Z| ∂(prodLaw (f t) N) :=
        lintegral_mono fun _ => ENNReal.ofReal_le_ofReal (sub_le_self _ (hq0.trans hscale))
      _ ≤ _ := (KineticRiesz.Impl.LaneB.LemStats.lintegral_abs_ustat_le
        (N := N) (densMeas (f t)) ((hb t ht).1 N).1).trans
          (mul_le_mul_right ((hb t ht).1 N).2 _)
  have hlim : ∀ t ∈ Icc (0 : ℝ) T, limsup (fun N => F N t) atTop ≤
      ENNReal.ofReal (C * L * Real.exp (-q)) := by
    intro t ht
    have := isProbabilityMeasure_densMeas_sol hf₀ hsol ht
    obtain ⟨hbN, hbmeas, hbconv, hbL⟩ := hb t ht
    refine le_trans (limsup_le_limsup ?_)
      (htail (densMeas (f t)) (fun N => bN N t) (b t) L q (fun N => (hbN N).1)
        hbmeas hbconv hL hbL hq)
    apply Eventually.of_forall
    intro N
    rw [hF N t ht]
    exact lintegral_mono fun _ => ENNReal.ofReal_le_ofReal (sub_le_sub_left hscale _)
  calc
    _ ≤ limsup (fun N => ∫⁻ t in Icc (0 : ℝ) T, F N t) atTop := by
      refine limsup_le_limsup (Eventually.of_forall fun N => ?_)
      exact le_of_eq (setLIntegral_congr_fun measurableSet_Icc (hF N)).symm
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

#print axioms varying_limsup
end KineticRiesz.Pro.MainC
