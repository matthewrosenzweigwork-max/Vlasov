module
public import KineticRiesz.Pro.ThMainLength
public import KineticRiesz.Impl.LaneE.CriterionR0
public import KineticRiesz.Impl.LaneA.LemEstCloseField
public import KineticRiesz.Impl.LaneF.FieldUnif
public import KineticRiesz.Frozen.LaneF.BumpForm

/-! The smooth compact solution through a bump belongs to the weighted class. -/
set_option autoImplicit false
@[expose] public section
noncomputable section
namespace KineticRiesz.Pro.ThMain
open KineticRiesz KineticRiesz.LaneF MeasureTheory Set Metric
open scoped ENNReal NNReal
open KineticRiesz.Impl.LaneE.X5b KineticRiesz.Impl.LaneF
variable {d q : ℕ} {hq : 2*q ≤ d} {s T : ℝ} {μ w : Phase d → ℝ}
  {f : ℝ → Phase d → ℝ} {Φ : ℝ → Phase d → Phase d}

theorem compact_shear (hw : IsAdmissibleWeight w) (hT : 0 < T)
    {R : ℝ} (hR : ∀ t ∈ Icc (0:ℝ) T, ∀ z, f t z ≠ 0 → ‖z‖ ≤ R)
    {B : ℝ} (hB : ∀ t ∈ Icc (0:ℝ) T, ∀ z, ∀ k ≤ 2, ‖iteratedFDeriv ℝ k (f t) z‖ ≤ B) :
    ∃ C : ℝ, ∀ t ∈ Icc (0:ℝ) T, ∀ k ≤ 2, ∀ z,
      ‖iteratedFDeriv ℝ k (f t) z‖ ≤ C * shearWeight w t z := by
  let W := fun p : ℝ × Phase d => shearWeight w p.1 p.2
  have hc : Continuous W := hw.2.1.continuous.comp
    (show Continuous (fun p : ℝ × Phase d => (p.2.1 - p.1 • p.2.2,p.2.2)) by fun_prop)
  have hp : ∀ p, 0 < W p := fun _ => hw.1 _
  have hS := (isCompact_Icc (a := (0:ℝ)) (b := T)).prod (isCompact_closedBall (0:Phase d) |R|)
  obtain ⟨p,-,hmin⟩ := hS.exists_isMinOn
    ⟨(0,0),⟨le_rfl,hT.le⟩,mem_closedBall_self (abs_nonneg _)⟩ hc.continuousOn
  have hB0 := (norm_nonneg _).trans (hB 0 ⟨le_rfl,hT.le⟩ 0 0 (by decide))
  refine ⟨B / W p,fun t ht k hk z => ?_⟩
  by_cases hz : iteratedFDeriv ℝ k (f t) z = 0
  · rw [hz,norm_zero]
    exact mul_nonneg (div_nonneg hB0 (hp p).le) (hw.1 _).le
  have hsub : tsupport (f t) ⊆ closedBall (0:Phase d) |R| :=
    closure_minimal (fun x hx => mem_closedBall_zero_iff.2 ((hR t ht x hx).trans (le_abs_self R)))
      isClosed_closedBall
  have hz' : (t,z) ∈ Icc (0:ℝ) T ×ˢ closedBall (0:Phase d) |R| :=
    ⟨ht,hsub (support_iteratedFDeriv_subset k (Function.mem_support.2 hz))⟩
  have hle : W p ≤ shearWeight w t z := hmin hz'
  refine (hB t ht z k hk).trans ?_
  exact (div_mul_cancel₀ B (hp p).ne').symm.le.trans
    (mul_le_mul_of_nonneg_left hle (div_nonneg hB0 (hp p).le))

theorem weighted_of_smooth (hd : 2 ≤ d) (hs0 : 0 ≤ s) (hs1 : s+1 < d)
    (hw : IsAdmissibleWeight w) (hf0 : ∀ z, 0 ≤ μ z) (hc : HasCompactSupport μ)
    (hT : 0 < T) (hf : IsSmoothRieszSol s 1 μ 0 T f) (hΦ : IsSmoothCharFlow s 1 f 0 T Φ) :
    IsWeightedCharSol (rieszForce s) w μ T f Φ := by
  have hs := lemRange_of hs0 hs1
  have hΦr := isRieszCharSol_of_smooth hs0 hs1 hf0 hc hT hf hΦ
  obtain ⟨R,hR⟩ := sol_nonneg_and_support hs hf0 hc hT hf hΦ
  have hf' : IsSmoothRieszSolExt s 1 (fun _ _ => 0) μ 0 T f := hf
  have hΦ' : IsSmoothCharFlowExt s 1 (fun _ _ => 0) f 0 T Φ := hΦ
  have hreg (t) (ht : t ∈ Icc (0:ℝ) T) : ContDiff ℝ 2 (f t) := by
    exact_mod_cast contDiff_infty.1 (Impl.LaneD.SpatialDecay.contDiff_slice ht hf'.smooth) 2
  obtain ⟨B,hB⟩ := hf'.decay 2 0
  have hB' : ∀ t ∈ Icc (0:ℝ) T, ∀ z, ∀ k ≤ 2, ‖iteratedFDeriv ℝ k (f t) z‖ ≤ B :=
    fun t ht z k hk => by simpa using hB t ht z k hk
  have hp := fun t (ht : t ∈ Icc (0:ℝ) T) => pushDensity_eq_withDensity_sol hs hT hf hΦ ht
  refine ⟨?_, hΦ'.1, fun t ht => LaneA.rieszCharSol_continuous_slice hΦr ht,
    ?_, fun t ht => (hR t ht).1, hp, ?_, ?_⟩
  · intro t ht x
    refine integrable_phase_kernel (by omega : 1 ≤ d) hs0 hs1
      (hreg t ht).continuous.measurable (A := B) ?_ (hR t ht).2 x
    intro y
    simpa only [norm_iteratedFDeriv_zero, Real.norm_eq_abs] using hB' t ht y 0 (by decide)
  · intro z t ht
    have heq (x : Pos d) : rieszFieldSmooth s (f t) x = vlasovForce (rieszForce s) (f t) x := by
      rw [← rieszField_marginal_eq hs0 hs1 hT hf hΦ hR ht,
        Impl.LaneA.LemEstCloseField.rieszField_pushDensity_eq (hp t ht),
        integral_densMeas_kernel (hreg t ht).continuous.measurable]
      simp only [vlasovForce, max_eq_left ((hR t ht).1 _)]
    simpa only [one_smul, add_zero, heq] using hΦ'.2 z t ht
  · intro t ht
    exact ⟨(hreg t ht).of_le (by norm_num),
      (ContDiff.fderiv_right (m := 1) (hreg t ht) (by norm_num)).locallyLipschitz⟩
  · obtain ⟨C,hC⟩ := compact_shear hw hT (fun t ht => (hR t ht).2) hB'
    refine ⟨C,fun t ht => ⟨fun z => ?_,fun z => ?_,ae_of_all _ fun z => ?_⟩⟩
    · simpa only [norm_iteratedFDeriv_zero, Real.norm_eq_abs, abs_of_nonneg ((hR t ht).1 z)]
        using hC t ht 0 (by decide) z
    · simpa only [norm_iteratedFDeriv_one] using hC t ht 1 (by decide) z
    · rw [← norm_iteratedFDeriv_one (𝕜 := ℝ) (fderiv ℝ (f t)), norm_iteratedFDeriv_fderiv]
      exact hC t ht 2 le_rfl z

theorem weighted_bump (hd : 2 ≤ d) (hs0 : 0 ≤ s) (hs : s < (d:ℝ)-1)
    (hμ : BumpForm q hq μ) (hT : 0 < T) (hΦ : IsRieszCharSol s μ T Φ) :
    ∃ w f, IsAdmissibleWeight w ∧ IsLengthAdmissible w μ ∧
      ENNReal.ofReal T < vlasovTStar (rieszForce s) w μ ∧
      IsWeightedCharSol (rieszForce s) w μ T f Φ ∧
      ∀ t ∈ Icc (0:ℝ) T, densMeas (f t) = pushDensity μ Φ t := by
  obtain ⟨c,h,hb⟩ := hμ
  have hb' : BumpWith q hq c h μ := hb
  have hf0 := LaneA.bumpWith_nonneg hb'
  have hc := LaneA.bumpWith_hasCompactSupport hb'
  have hint := LaneA.bumpWith_integrable hb'
  have hp : IsProbDensity μ := ⟨hf0, hint, by
    rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hf0) hint.aestronglyMeasurable,
      hb'.2.2.2.2.2.2, ENNReal.toReal_one]⟩
  obtain ⟨w,hw,hl⟩ := compact_length hp (LaneA.bumpWith_contDiff hb') hc
  have hL := Impl.LaneA.LemEst.ofReal_lt_smoothLifespanFwd hd hs0 hs hb' hΦ
  obtain ⟨b, hb⟩ := lt_iSup_iff.1 hL
  obtain ⟨⟨f,hf⟩,hb'₀⟩ := lt_iSup_iff.1 hb
  have hTb : T < (b : ℝ) := by
    rw [← ENNReal.ofReal_coe_nnreal] at hb'₀
    exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg hT.le).1 hb'₀
  have hb0 := hT.trans hTb
  have hs1 : s+1 < d := by linarith
  obtain ⟨Ψ,hΨ⟩ := exists_charFlow (lemRange_of hs0 hs1) hb0 hf
  have hΨr := isRieszCharSol_of_smooth hs0 hs1 hf0 hc hb0 hf hΨ
  have he := LaneA.rieszCharSol_eqOn_of_bump hd hs0 hs hb' hΦ (LaneA.rieszCharSol_mono hΨr hTb.le)
  have hsol := weighted_of_smooth hd hs0 hs1 hw hf0 hc hb0 hf hΨ
  have hw' := Impl.LaneE.Criterion.isWeightedCharSol_mono hTb.le hsol
  have hnew : IsWeightedCharSol (rieszForce s) w μ T f Φ := by
    refine ⟨hw'.force_integrable,?_,?_,?_,hw'.nonneg,?_,hw'.regular,hw'.weighted⟩
    · rw [he 0 ⟨le_rfl,hT.le⟩]; exact hw'.flow_zero
    · intro t ht; rw [he t ht]; exact hw'.flow_continuous t ht
    · intro z t ht
      rw [he t ht]
      exact (hw'.flow_ode z t ht).congr (fun u hu => congrFun (he u hu) z) (congrFun (he t ht) z)
    · intro t ht; rw [he t ht]; exact hw'.pushforward t ht
  refine ⟨w,f,hw,hl,?_,hnew,fun t ht => (hnew.pushforward t ht).symm⟩
  exact hb'₀.trans_le (le_iSup_of_le b (le_iSup_of_le ⟨f,Ψ,hsol⟩ le_rfl))

#print axioms weighted_of_smooth
#print axioms weighted_bump
