module
public import KineticRiesz.Pro.CovPositive
public import KineticRiesz.Frozen.LaneG.ThFailure

set_option autoImplicit false
@[expose] public section
noncomputable section
namespace KineticRiesz.Pro.Cov
open MeasureTheory Filter Topology Set KineticRiesz.LaneG KineticRiesz.LaneF
open KineticRiesz.Pro.ThMain KineticRiesz.Impl.LaneG.Failure KineticRiesz.Impl.LaneE.X5b
open KineticRiesz.Impl.LaneA.ThClassPathMeas
open scoped ENNReal NNReal BoundedContinuousFunction

theorem mix_init {d : ℕ} {μ : Phase d → ℝ} (hμ : IsProbDensity μ)
    {P Q : (n : ℕ) → Measure (Config d n)} [∀ N, IsProbabilityMeasure (P N)]
    [∀ N, IsProbabilityMeasure (Q N)] (hp : InitCond μ P) (hq : InitCond μ Q) :
    InitCond μ (fun N => mixLaw (P N) (Q N)) := by
  have he (k n : ℕ) (A B : Measure (Config d (k+n))) :
      marg k n (mixLaw A B) = mixLaw (marg k n A) (marg k n B) := by
    have hm : Measurable (fun Z : Config d (k+n) => fun i : Fin k => Z (Fin.castAdd n i)) :=
      measurable_pi_iff.mpr fun _ => measurable_pi_apply _
    unfold marg mixLaw
    rw [Measure.map_smul _ hm.aemeasurable, Measure.map_add _ _ hm]
  refine ⟨fun n => ?_, fun k hk => ?_⟩
  · rw [he, hp.1 n, hq.1 n, mixLaw, ← two_smul ℝ≥0∞ (prodLaw μ 1), smul_smul]
    rw [ENNReal.inv_mul_cancel (by norm_num : (2:ℝ≥0∞) ≠ 0)
      (by norm_num : (2:ℝ≥0∞) ≠ ⊤), one_smul]
  have hm (N : ℕ) : IsProbabilityMeasure (marg k N (P (k+N))) := by
    unfold marg
    exact (Measure.isProbabilityMeasure_map_iff
      (Measurable.of_eval fun _ => measurable_pi_apply _).aemeasurable).2 inferInstance
  have hn (N : ℕ) : IsProbabilityMeasure (marg k N (Q (k+N))) := by
    unfold marg
    exact (Measure.isProbabilityMeasure_map_iff
      (Measurable.of_eval fun _ => measurable_pi_apply _).aemeasurable).2 inferInstance
  have := KineticRiesz.Impl.LaneE.prodLaw_isProbabilityMeasure hμ k
  have hle (n : ℕ) := KineticRiesz.Impl.LaneH.klDiv_mix_le
    (μ₁ := marg k n (P (k+n))) (μ₂ := marg k n (Q (k+n))) (ν := prodLaw μ k)
    (1/2 : ℝ≥0) (by norm_num)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (show Tendsto (fun n => (2:ℝ≥0∞)⁻¹ * InformationTheory.klDiv (marg k n (P (k+n))) (prodLaw μ k) +
      (2:ℝ≥0∞)⁻¹ * InformationTheory.klDiv (marg k n (Q (k+n))) (prodLaw μ k)) atTop (𝓝 0) from ?_)
    (fun _ => zero_le) (fun n => ?_)
  · simpa using (ENNReal.Tendsto.const_mul (a := (2:ℝ≥0∞)⁻¹) (hp.2 k hk) (Or.inr (by norm_num))).add
      (ENNReal.Tendsto.const_mul (a := (2:ℝ≥0∞)⁻¹) (hq.2 k hk) (Or.inr (by norm_num)))
  · rw [he, mixLaw]
    have hc : (((1/2 : ℝ≥0)) : ℝ≥0∞) = (2:ℝ≥0∞)⁻¹ := by norm_num
    have h₂ : (1:ℝ≥0) - (1/2:ℝ≥0) = (1/2:ℝ≥0) :=
      tsub_eq_of_eq_add (add_halves (1 : ℝ≥0)).symm
    have hconv := hle n
    rw [h₂, ← smul_add] at hconv
    change InformationTheory.klDiv
      ((((1/2:ℝ≥0) : ℝ≥0∞)) • (marg k n (P (k+n)) + marg k n (Q (k+n)))) (prodLaw μ k) ≤ _ at hconv
    simpa only [hc] using hconv

private theorem integrable_cc_density {d N : ℕ} {Q : Config d N → ℝ} (hQ : IsCcProbDensity Q) :
    Integrable Q := by
  by_contra h
  have hOne := hQ.2.2.2
  rw [integral_undef h] at hOne
  exact zero_ne_one hOne

theorem densLaw_cc_prob {d N : ℕ} {Q : Config d N → ℝ} (hQ : IsCcProbDensity Q) :
    IsProbabilityMeasure (densLaw Q) := by
  constructor
  rw [densLaw, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal (integrable_cc_density hQ)
      (ae_of_all _ hQ.2.2.1), hQ.2.2.2, ENNReal.ofReal_one]

variable {d : ℕ} {s : ℝ} {μ : Phase d → ℝ} {f : ℝ → Phase d → ℝ}
variable {Φ : ℝ → Phase d → Phase d} {φ : Pos d → ℝ}

theorem smooth_obs_mean (hd : 2 ≤ d) (hs0 : 0 ≤ s) (hs : s < (d:ℝ)-1)
    (hμ : IsProbDensity μ) (hμc : HasCompactSupport μ)
    (hf : IsSmoothRieszSol s 1 μ 0 1 f) (hΦ : IsSmoothCharFlow s 1 f 0 1 Φ)
    (hφ : Continuous φ) (hb : ∀ x, 0 ≤ φ x ∧ φ x ≤ 1) :
    (∫ z : Config d 1, φ (Φ 1 (z 0)).1 ∂(prodLaw μ 1)) = ∫ x, φ x * spatialDensity (f 1) x := by
  have hs1 : s+1 < d := by linarith
  have hr := lemRange_of hs0 hs1
  have ht : (1 : ℝ) ∈ Icc 0 1 := ⟨zero_le_one,le_rfl⟩
  have hΦr := isRieszCharSol_of_smooth hs0 hs1 hμ.1 hμc one_pos hf hΦ
  have hΦc := LaneA.rieszCharSol_continuous_slice hΦr ht
  have hgm : Measurable (fun z : Phase d => φ z.1) := hφ.measurable.comp measurable_fst
  have hm := KineticRiesz.Impl.LaneF.restore_densMeas_isProb hμ
  have hmp : MeasurePreserving (fun z : Config d 1 => z 0) (prodLaw μ 1) (densMeas μ) :=
    measurePreserving_eval (μ := fun _ : Fin 1 => densMeas μ) (0 : Fin 1)
  let obs : Phase d → ℝ := fun z => φ z.1
  have hpush : (∫ z : Config d 1, φ (Φ 1 (z 0)).1 ∂(prodLaw μ 1)) =
      ∫ z, φ z.1 ∂(pushDensity μ Φ 1) := by
    calc
      _ = ∫ x, obs (Φ 1 x) ∂((prodLaw μ 1).map (fun z : Config d 1 => z 0)) :=
        (integral_map hmp.measurable.aemeasurable
          (hgm.comp hΦc.measurable).aestronglyMeasurable).symm
      _ = ∫ x, obs (Φ 1 x) ∂(densMeas μ) :=
        congrArg (fun ν : Measure (Phase d) => ∫ x, obs (Φ 1 x) ∂ν) hmp.map_eq
      _ = _ := (integral_map hΦc.measurable.aemeasurable hgm.aestronglyMeasurable).symm
  rw [hpush]
  rw [pushDensity_eq_withDensity_sol hr one_pos hf hΦ ht]
  obtain ⟨R,hR⟩ := sol_nonneg_and_support hr hμ.1 hμc one_pos hf hΦ
  have hf' : IsSmoothRieszSolExt s 1 (fun _ _ => 0) μ 0 1 f := hf
  have hfc := (Impl.LaneD.SpatialDecay.contDiff_slice ht hf'.smooth).continuous
  have hcs : HasCompactSupport (f 1) :=
    HasCompactSupport.intro (isCompact_closedBall (0 : Phase d) R) (fun z hz => by
      by_contra h
      exact hz (mem_closedBall_zero_iff.2 ((hR 1 ht).2 z h)))
  have hi : Integrable (f 1) (volume : Measure (Phase d)) :=
    hfc.integrable_of_hasCompactSupport hcs
  rw [integral_withDensity_eq_integral_toReal_smul₀
    (ENNReal.measurable_ofReal.comp_aemeasurable hfc.measurable.aemeasurable)
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  have hweight :
      (∫ z : Phase d, ((ENNReal.ofReal (f 1 z)).toReal) • φ z.1) =
        ∫ z : Phase d, φ z.1 * f 1 z := by
    apply integral_congr_ae (ae_of_all _ fun z => ?_)
    rw [ENNReal.toReal_ofReal ((hR 1 ht).1 z), smul_eq_mul, mul_comm]
  change (∫ z : Phase d, ((ENNReal.ofReal (f 1 z)).toReal) • φ z.1) = _
  rw [hweight, Measure.volume_eq_prod, integral_prod]
  · apply integral_congr_ae (ae_of_all _ fun x => ?_)
    simp only [integral_const_mul, spatialDensity]
  · refine hi.mono' (hgm.mul hfc.measurable).aestronglyMeasurable (ae_of_all _ fun z => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hb z.1).1 ((hR 1 ht).1 z))]
    exact mul_le_of_le_one_left ((hR 1 ht).1 z) (hb z.1).2

theorem positive_expect {Q : (N : ℕ) → Measure (Config d N)} (hd : 2 ≤ d) (hs0 : 0 ≤ s)
    (hs : s < (d:ℝ)-1) (hμ : IsProbDensity μ) (hμc : HasCompactSupport μ)
    (hf : IsSmoothRieszSol s 1 μ 0 1 f) (hΦ : IsSmoothCharFlow s 1 f 0 1 Φ)
    (hφ : Continuous φ) (hb : ∀ x, 0 ≤ φ x ∧ φ x ≤ 1)
    (hmean : (∫ x, φ x * spatialDensity (f 1) x) = 1)
    (h : ∃ Ψ : Config d 1 → C(Icc (0:ℝ) 1, Config d 1), (∀ z (t : Icc (0:ℝ) 1) i, Ψ z t i = Φ t (z i)) ∧
      ∀ F : C(Icc (0:ℝ) 1, Config d 1) →ᵇ ℝ,
        Tendsto (fun n : ℕ => ∫ Z, F ((firstK 1 n).comp (particlePathC (odeField s 1) 1 Z)) ∂(Q (1+n)))
          atTop (𝓝 (∫ z, F (Ψ z) ∂(prodLaw μ 1)))) :
    Tendsto (fun n : ℕ => expectFirstAtOne s φ (Q (n+1))) atTop (𝓝 1) := by
  obtain ⟨Ψ,hΨ,hlim⟩ := h
  let X := fun a : C(Icc (0:ℝ) 1, Config d 1) => φ (a timeOne 0).1
  let F : C(Icc (0:ℝ) 1, Config d 1) →ᵇ ℝ :=
    ⟨⟨X, hφ.comp (continuous_fst.comp ((continuous_apply 0).comp (continuous_eval_const timeOne)))⟩,
      ⟨1,fun a b => by
        rw [Real.dist_eq]
        exact abs_le.2 ⟨by linarith [(hb (a timeOne 0).1).1,(hb (b timeOne 0).1).2],
          by linarith [(hb (a timeOne 0).1).2,(hb (b timeOne 0).1).1]⟩⟩⟩
  have he : (∫ z, F (Ψ z) ∂(prodLaw μ 1)) = 1 := by
    calc
      _ = ∫ z : Config d 1, φ (Φ 1 (z 0)).1 ∂(prodLaw μ 1) := by
        refine integral_congr_ae (ae_of_all _ fun z => ?_)
        change φ (Ψ z timeOne 0).1 = φ (Φ 1 (z 0)).1
        exact congrArg (fun w : Phase d => φ w.1) (hΨ z timeOne 0)
      _ = ∫ x, φ x * spatialDensity (f 1) x :=
        smooth_obs_mean hd hs0 hs hμ hμc hf hΦ hφ hb
      _ = 1 := hmean
  let obs (M : ℕ) (hm : 0 < M) : ℝ :=
    ∫ Z, φ ((particlePath (odeField s 1) 1 Z timeOne) ⟨0, hm⟩).1 ∂(Q M)
  have hleft : (fun n : ℕ => ∫ Z, F ((firstK 1 n).comp
      (particlePathC (odeField s 1) 1 Z)) ∂(Q (1+n))) =
      (fun n => obs (1+n) (by omega)) := by
    funext n
    refine integral_congr_ae (ae_of_all _ fun Z => ?_)
    change φ ((particlePath (odeField s 1) 1 Z timeOne) (Fin.castAdd n (0 : Fin 1))).1 =
      φ ((particlePath (odeField s 1) 1 Z timeOne) ⟨0, _⟩).1
    rfl
  have hright : (fun n : ℕ => expectFirstAtOne s φ (Q (n+1))) =
      (fun n => obs (n+1) (by omega)) := rfl
  have hl := hlim F
  rw [hleft, he] at hl
  rw [hright]
  simpa only [Nat.add_comm 1] using hl

end KineticRiesz.Pro.Cov
