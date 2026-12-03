import Mathlib
import TerminalFieldCoulomb.Prescribed.FieldRegularity
import TerminalFieldCoulomb.Prescribed.PresBackwardEq
import TerminalFieldCoulomb.Prescribed.PresMoments

/-!
# Time derivative of `∫ f_r P^j_{r,t} φ` (manuscript the corresponding source passage, `pres_duhamel`)

`duhamel_hasDerivAt`: for the `C¹` Vlasov–Poisson solution `f`, a mollified prescribed field `E'`
(`C²`, as in `pres_backward_equation`) and `u_r = P^j_{r,t} φ`, the map
`F(r) = ∫ f_r u_r` is continuous on `[0, t]` and, for `0 < r < t`, has derivative
`∫ f_r (E_r - E'_r)·∇_v u_r + ν Σᵢ ∫ ∂_{vᵢ} f_r ∂_{vᵢ} u_r` (the integrand of (reference:duhamel)
after one integration by parts in velocity). Ingredients: the weak form of the Vlasov equation
(`Analytic.weak_form`), the backward equation, and differentiation under the integral sign.
-/

namespace TerminalFieldCoulomb.Prescribed

open Set Filter Topology Metric MeasureTheory Function
open scoped NNReal
open TerminalFieldCoulomb.Glassey

/-- Time differentiability of the solution at interior times, pointwise in `z`. -/
theorem hasDerivAt_time_of_contDiffOn {f : ℝ → Phase → ℝ}
    (hu : ContDiffOn ℝ 1 (fun p : ℝ × Phase => f p.1 p.2) (Ici 0 ×ˢ univ)) {x : ℝ} (hx : 0 < x)
    (z : Phase) : HasDerivAt (fun τ => f τ z) (Analytic.tderiv f x z) x := by
  have hmem : (x, z) ∈ Analytic.halfSpace := ⟨hx.le, mem_univ _⟩
  have hdiff : DifferentiableWithinAt ℝ (Analytic.jointOf f) Analytic.halfSpace (x, z) :=
    (hu.differentiableOn one_ne_zero) _ hmem
  have h1 := hdiff.hasFDerivWithinAt
  have hnhds : Analytic.halfSpace ∈ 𝓝 (x, z) :=
    prod_mem_nhds (Ici_mem_nhds hx) univ_mem
  have h1' : HasFDerivAt (Analytic.jointOf f) (Analytic.jointDeriv f (x, z)) (x, z) :=
    h1.hasFDerivAt hnhds
  have h2 : HasDerivAt (fun τ' : ℝ => (τ', z)) ((1 : ℝ), (0 : Phase)) x :=
    (hasDerivAt_id x).prodMk (hasDerivAt_const x z)
  exact h1'.comp_hasDerivAt x h2

/-- Integration by parts on phase space in a constant direction. -/
theorem integral_mul_fderiv_eq_neg {f g : Phase → ℝ} (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g)
    (hfc : HasCompactSupport f) (v : Phase) :
    ∫ z, f z * fderiv ℝ g z v = -∫ z, fderiv ℝ f z v * g z := by
  have hf' : Continuous fun z => fderiv ℝ f z v :=
    (hf.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hg' : Continuous fun z => fderiv ℝ g z v :=
    (hg.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hfcs : HasCompactSupport fun z => fderiv ℝ f z v := by
    have := hfc.fderiv (𝕜 := ℝ)
    exact this.comp_left (g := fun L : Phase →L[ℝ] ℝ => L v) (by simp)
  exact integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := (volume : Measure Phase))
    ((hf'.mul hg.continuous).integrable_of_hasCompactSupport hfcs.mul_right)
    ((hf.continuous.mul hg').integrable_of_hasCompactSupport hfc.mul_right)
    ((hf.continuous.mul hg.continuous).integrable_of_hasCompactSupport hfc.mul_right)
    (fun x _ => (hf.differentiable one_ne_zero) x) (fun x _ => (hg.differentiable one_ne_zero) x)


universe u

set_option maxHeartbeats 1600000 in
/-- **Time derivative of `F(r) = ∫ f_r P^j_{r,t} φ`** (the corresponding source passage): at interior times `r ∈ (0, t)`,
`F'(r) = ∫ f_r (E - E_j) · ∇_v u_r + ν Σᵢ ∫ ∂_{vᵢ} f_r ∂_{vᵢ} u_r`, with `u_r = P^j_{r,t} φ`
(weak form of the Vlasov equation for `u_r`, the backward equation for `u`, and one integration by
parts in velocity). `F` is continuous on `[0, t]`. -/
theorem duhamel_hasDerivAt {T : ℝ} (hT : 0 ≤ T) {f₀ : Phase → ℝ} {f : ℝ → Phase → ℝ}
    (hf : IsC1VlasovPoissonSolution 1 f₀ f) (hfs : HasLocallyBoundedSupport f)
    {B B₂ A₀ A₁ A₂ M : ℝ} (hB : 0 ≤ B) :
    ∀ {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (Bm : ℝ≥0 → Ω → Space), IsBrownian3 P Bm → ∀ ν : ℝ, 0 ≤ ν →
      ∀ {E' : ℝ → Space → Space} {DE' : ℝ → Space → Space →L[ℝ] Space}
        {D2E' : ℝ → Space → Space →L[ℝ] (Space →L[ℝ] Space)}, IsC1SpaceField E' DE' →
        (∀ r x, HasFDerivAt (DE' r) (D2E' r x) x) → Continuous (uncurry D2E') →
        (∀ r x, ‖E' r x‖ ≤ M) → (∀ r x, ‖DE' r x‖ ≤ B) → (∀ r x, ‖D2E' r x‖ ≤ B₂) →
      ∀ φ : Phase → ℝ, ContDiff ℝ 2 φ → (∀ z, |φ z| ≤ A₀) → (∀ z, ‖fderiv ℝ φ z‖ ≤ A₁) →
        (∀ z, ‖fderiv ℝ (fderiv ℝ φ) z‖ ≤ A₂) → ∀ t : ℝ, 0 < t → t ≤ T →
      ∃ (Du : ℝ → Phase → Phase →L[ℝ] ℝ) (D2u : ℝ → Phase → Phase →L[ℝ] (Phase →L[ℝ] ℝ)),
        (∀ s ∈ Icc 0 t, ∀ z, HasFDerivAt (presTransition P Bm ν E' s t φ) (Du s z) z ∧
          HasFDerivAt (Du s) (D2u s z) z) ∧
        ContinuousOn (fun r => ∫ z, f r z * presTransition P Bm ν E' r t φ z) (Icc 0 t) ∧
        ∀ r ∈ Ioo 0 t, HasDerivAt (fun r => ∫ z, f r z * presTransition P Bm ν E' r t φ z)
          ((∫ z, f r z * Du r z (phase 0 (coulombField f r z.pos - E' r z.pos))) +
            ν * ∑ i, ∫ z, fderiv ℝ (f r) z (velE i) * Du r z (velE i)) r := by
  obtain ⟨R, -, hBd⟩ := exists_isC1Bounded hf hfs T
  have hb : Analytic.IsC1Bounded f T R := hBd.toAnalytic
  have hpde : Analytic.VlasovEqOn 1 f T := vlasovEqOn hf T
  obtain ⟨C₁, C₂, hbe⟩ := pres_backward_equation.{u} (B := B) (B₂ := B₂) (T := T) (A₀ := A₀)
    (A₁ := A₁) (A₂ := A₂) (M := M) hB
  intro Ω _ P _ Bm hBm ν hν E' DE' D2E' hE hD2 hD2c hM hDE hD2E φ hφ hφ0 hφ1 hφ2 t ht0 htT
  obtain ⟨Du, D2u, hucont, hDuc, hD2uc, hprops, hpdeu⟩ :=
    hbe P Bm hBm ν hν hE hD2 hD2c hM hDE hD2E φ hφ hφ0 hφ1 hφ2 t htT
  obtain ⟨Ctd, hCtd⟩ := Analytic.exists_tderiv_bound hb hpde
  obtain ⟨-, Mu, -, hMu0, -, hMu⟩ := Analytic.exists_bounds hb
  have hmemS : ∀ s ∈ Icc 0 t, s ∈ Icc (t - T) t := fun s hs =>
    ⟨by linarith [hs.1, htT], hs.2⟩
  have hmemT : ∀ s ∈ Icc 0 t, s ∈ Icc 0 T := fun s hs => ⟨hs.1, hs.2.trans htT⟩
  -- shared facts
  have hfc : ∀ r ∈ Icc 0 T, Continuous (f r) := fun r hr => Analytic.continuous_slice hb hr
  have hf0 : ∀ r ∈ Icc 0 T, ∀ z : Phase, 2 * R < ‖z‖ → f r z = 0 := fun r hr z hz =>
    Analytic.eq_zero_of_norm_gt hb hr hz
  have hu_c : ∀ s ∈ Icc 0 t, Continuous (presTransition P Bm ν E' s t φ) := fun s hs =>
    continuous_iff_continuousAt.2 fun z => (hprops s (hmemS s hs) z).1.continuousAt
  have hDu_c : ∀ s ∈ Icc 0 t, Continuous (Du s) := fun s hs =>
    continuous_iff_continuousAt.2 fun z => (hprops s (hmemS s hs) z).2.1.continuousAt
  have hD2u_c : ∀ s ∈ Icc 0 t, Continuous (D2u s) := fun s hs =>
    hD2uc.comp_continuous (continuous_const.prodMk continuous_id)
      (fun z => ⟨hmemS s hs, mem_univ _⟩)
  have hfT : ContinuousOn (fun p : ℝ × Phase => f p.1 p.2) (Ici 0 ×ˢ univ) := hf.1.continuousOn
  refine ⟨Du, D2u, fun s hs z => ⟨(hprops s (hmemS s hs) z).1, (hprops s (hmemS s hs) z).2.1⟩,
    ?_, ?_⟩
  · refine continuousOn_of_dominated
      (bound := fun z => Mu * A₀ * (closedBall (0 : Phase) (2 * R)).indicator (fun _ => (1 : ℝ)) z)
      (fun r hr => ?_) (fun r hr => Eventually.of_forall fun z => ?_) ?_
      (Eventually.of_forall fun z => ?_)
    · exact ((hfc r (hmemT r hr)).mul
        ((hu_c r hr))).aestronglyMeasurable
    · by_cases hz : ‖z‖ ≤ 2 * R
      · rw [indicator_of_mem (by simpa using hz), mul_one, norm_mul, Real.norm_eq_abs,
          Real.norm_eq_abs]
        exact mul_le_mul (hMu r (hmemT r hr) z) (hprops r (hmemS r hr) z).2.2.1 (abs_nonneg _)
          hMu0
      · rw [hf0 r (hmemT r hr) z (not_le.1 hz), indicator_of_notMem (by simpa using hz)]
        simp
    · exact ((integrable_indicator_iff measurableSet_closedBall).2
        (integrableOn_const (isCompact_closedBall _ _).measure_lt_top.ne)).const_mul _
    · have h1 : ContinuousOn (fun r => f r z) (Icc 0 t) :=
        hfT.comp (continuous_id.prodMk continuous_const).continuousOn
          (fun r hr => ⟨hr.1, mem_univ _⟩)
      have h2 : ContinuousOn (fun r => presTransition P Bm ν E' r t φ z) (Icc 0 t) :=
        (hucont.comp (continuous_id.prodMk continuous_const)).continuousOn
      exact h1.mul h2
  · intro r hr
    have hr0 : 0 < r := hr.1
    have hrt : r < t := hr.2
    have hrI : r ∈ Icc 0 t := ⟨hr0.le, hrt.le⟩
    set u : ℝ → Phase → ℝ := fun s z => presTransition P Bm ν E' s t φ z with hu
    set ε := min r (t - r) with hε
    have hε0 : 0 < ε := lt_min hr0 (by linarith)
    have hball : ∀ x ∈ ball r ε, x ∈ Ioo 0 t := fun x hx => by
      rw [mem_ball, Real.dist_eq, abs_lt] at hx
      have h1 : ε ≤ r := min_le_left _ _
      have h2 : ε ≤ t - r := min_le_right _ _
      exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
    have hballI : ∀ x ∈ ball r ε, x ∈ Icc 0 t := fun x hx => Ioo_subset_Icc_self (hball x hx)
    set F' : ℝ → Phase → ℝ := fun x z => Analytic.tderiv f x z * u x z +
      f x z * (-(Du x z (phase z.vel (E' x z.pos)) + ν * ∑ i, D2u x z (velE i) (velE i)))
      with hF'
    have hC₁0 : 0 ≤ C₁ := (norm_nonneg _).trans (hprops t ⟨by linarith, le_rfl⟩ 0).2.2.2.1
    have hC₂0 : 0 ≤ C₂ :=
      (ContinuousLinearMap.opNorm_nonneg _).trans (hprops t ⟨by linarith, le_rfl⟩ 0).2.2.2.2
    have hA₀ : 0 ≤ A₀ := (abs_nonneg _).trans (hφ0 0)
    have hCtd0 : 0 ≤ Ctd := (abs_nonneg _).trans (hCtd 0 ⟨le_rfl, hT⟩ 0)
    have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0 0)
    have hvelE : ∀ i, ‖velE i‖ ≤ 1 := fun i =>
      (norm_phase_zero_le _).trans (by rw [PiLp.norm_single, norm_one])
    set Kb : ℝ := Ctd * A₀ + Mu * (C₁ * (2 * R + M) + ν * (3 * C₂)) with hKb
    have hbd : ∀ x ∈ ball r ε, ∀ z : Phase, ‖F' x z‖ ≤
        Kb * (closedBall (0 : Phase) (2 * R)).indicator (fun _ => (1 : ℝ)) z := by
      intro x hx z
      have hxI := hballI x hx
      by_cases hz : ‖z‖ ≤ 2 * R
      · rw [indicator_of_mem (by simpa using hz), mul_one]
        obtain ⟨-, -, hu0, hDu0, hD20⟩ := hprops x (hmemS x hxI) z
        have hV : ‖phase z.vel (E' x z.pos)‖ ≤ 2 * R + M :=
          (norm_phase_le _ _).trans (by linarith [norm_vel_le z, hM x z.pos])
        have hs1 : |Du x z (phase z.vel (E' x z.pos))| ≤ C₁ * (2 * R + M) :=
          (Real.norm_eq_abs _ ▸ ((Du x z).le_opNorm _)).trans
            (mul_le_mul hDu0 hV (norm_nonneg _) hC₁0)
        have hs2 : |∑ i, D2u x z (velE i) (velE i)| ≤ 3 * C₂ := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
          have : ∀ i : Fin 3, |D2u x z (velE i) (velE i)| ≤ C₂ := fun i => by
            rw [← Real.norm_eq_abs]
            refine ((D2u x z).le_opNorm₂ _ _).trans ?_
            calc ‖D2u x z‖ * ‖velE i‖ * ‖velE i‖ ≤ C₂ * 1 * 1 :=
                  mul_le_mul (mul_le_mul hD20 (hvelE i) (norm_nonneg _) hC₂0) (hvelE i)
                    (norm_nonneg _) (by positivity)
              _ = C₂ := by ring
          calc ∑ i : Fin 3, |D2u x z (velE i) (velE i)| ≤ ∑ _i : Fin 3, C₂ :=
                Finset.sum_le_sum fun i _ => this i
            _ = 3 * C₂ := by simp
        have hxT := hmemT x hxI
        rw [Real.norm_eq_abs]
        calc |F' x z| ≤ |Analytic.tderiv f x z * u x z| +
              |f x z * (-(Du x z (phase z.vel (E' x z.pos)) +
                ν * ∑ i, D2u x z (velE i) (velE i)))| := abs_add_le _ _
          _ ≤ Ctd * A₀ + Mu * (C₁ * (2 * R + M) + ν * (3 * C₂)) := by
              refine add_le_add ?_ ?_
              · rw [abs_mul]
                exact mul_le_mul (hCtd x hxT z) hu0 (abs_nonneg _) hCtd0
              · rw [abs_mul, abs_neg]
                refine mul_le_mul (hMu x hxT z) ?_ (abs_nonneg _) hMu0
                refine (abs_add_le _ _).trans (add_le_add hs1 ?_)
                rw [abs_mul, abs_of_nonneg hν]
                exact mul_le_mul_of_nonneg_left hs2 hν
      · rw [indicator_of_notMem (by simpa using hz), mul_zero]
        have hxT := hmemT x (hballI x hx)
        have := Analytic.tderiv_eq_zero_of_norm_gt hb hpde hxT (not_le.1 hz)
        simp [hF', this, hf0 x hxT z (not_le.1 hz)]
    have hrT := hmemT r hrI
    have hcF' : Continuous (F' r) := by
      have hV : Continuous fun z : Phase => phase z.vel (E' r z.pos) :=
        Analytic.continuous_phase_of Analytic.continuous_vel
          ((hE.continuous.comp (continuous_const.prodMk Analytic.continuous_pos)))
      have h1 := continuous_tderiv_slice hf.1 hr0.le
      refine (h1.mul (hu_c r hrI)).add ((hfc r hrT).mul ?_)
      refine Continuous.neg (((hDu_c r hrI).clm_apply hV).add (continuous_const.mul ?_))
      exact continuous_finsetSum _ fun i _ =>
        (((hD2u_c r hrI).clm_apply continuous_const).clm_apply continuous_const)
    obtain ⟨hint', hderiv⟩ := hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (μ := (volume : Measure Phase)) (F := fun x z => f x z * u x z) (F' := F') (x₀ := r)
      (bound := fun z => Kb * (closedBall (0 : Phase) (2 * R)).indicator (fun _ => (1 : ℝ)) z)
      (ball_mem_nhds r hε0)
      (eventually_of_mem (ball_mem_nhds r hε0) fun x hx =>
        ((hfc x (hmemT x (hballI x hx))).mul (hu_c x (hballI x hx))).aestronglyMeasurable)
      (((hfc r hrT).mul (hu_c r hrI)).integrable_of_hasCompactSupport
        (Analytic.hasCompactSupport_slice hb hrT).mul_right)
      hcF'.aestronglyMeasurable
      (Eventually.of_forall fun z x hx => hbd x hx z)
      (((integrable_indicator_iff measurableSet_closedBall).2
        (integrableOn_const (isCompact_closedBall _ _).measure_lt_top.ne)).const_mul _)
      (Eventually.of_forall fun z x hx => by
        have hx' := hball x hx
        exact (hasDerivAt_time_of_contDiffOn hf.1 hx'.1 z).mul (hpdeu x hx' z))
    refine hderiv.congr_deriv ?_
    -- compact supports and integrability
    have hcsf : HasCompactSupport (f r) := Analytic.hasCompactSupport_slice hb hrT
    have hcst : HasCompactSupport (Analytic.tderiv f r) :=
      HasCompactSupport.intro (isCompact_closedBall (0 : Phase) (2 * R)) (fun z hz =>
        Analytic.tderiv_eq_zero_of_norm_gt hb hpde hrT (by simpa using hz))
    have hct := continuous_tderiv_slice hf.1 hr0.le
    have hV : Continuous fun z : Phase => phase z.vel (E' r z.pos) :=
      Analytic.continuous_phase_of Analytic.continuous_vel
        ((hE.continuous.comp (continuous_const.prodMk Analytic.continuous_pos)))
    have hVE : Continuous fun z : Phase => phase z.vel (coulombField f r z.pos) :=
      Analytic.continuous_phase_of Analytic.continuous_vel
        ((Analytic.continuous_field hb hT hrT).comp Analytic.continuous_pos)
    -- the `u r` is `C¹`
    have hDif : ∀ z, HasFDerivAt (u r) (Du r z) z := fun z => (hprops r (hmemS r hrI) z).1
    have hDif2 : ∀ z, HasFDerivAt (Du r) (D2u r z) z := fun z => (hprops r (hmemS r hrI) z).2.1
    have huC1 : ContDiff ℝ 1 (u r) := by
      rw [contDiff_one_iff_fderiv]
      refine ⟨fun z => (hDif z).differentiableAt, ?_⟩
      have : fderiv ℝ (u r) = Du r := funext fun z => (hDif z).fderiv
      rw [this]; exact hDu_c r hrI
    have hgC1 : ∀ i, ContDiff ℝ 1 (fun z => Du r z (velE i)) := fun i => by
      have h1 : ContDiff ℝ 1 (Du r) := by
        rw [contDiff_one_iff_fderiv]
        refine ⟨fun z => (hDif2 z).differentiableAt, ?_⟩
        have : fderiv ℝ (Du r) = D2u r := funext fun z => (hDif2 z).fderiv
        rw [this]; exact hD2u_c r hrI
      exact (ContinuousLinearMap.apply ℝ ℝ (velE i)).contDiff.comp h1
    have hfC1 : ContDiff ℝ 1 (f r) := Analytic.contDiff_slice hb.contDiffOn hr0.le
    -- the weak form
    have hweak := Analytic.weak_form hb hT hpde (ψ := u r) huC1 hrT
    have hg1 : ∫ z, Analytic.tderiv f r z * u r z =
        ∫ z, Du r z (phase z.vel (coulombField f r z.pos)) * f r z := by
      have := hweak
      simp only [one_smul, (hDif _).fderiv] at this
      rw [← this]
      exact integral_congr_ae (Eventually.of_forall fun z => mul_comm _ _)
    -- integration by parts in the velocity directions
    have hibp : ∀ i : Fin 3, ∫ z, f r z * D2u r z (velE i) (velE i) =
        -∫ z, fderiv ℝ (f r) z (velE i) * Du r z (velE i) := fun i => by
      have h := integral_mul_fderiv_eq_neg hfC1 (hgC1 i) hcsf (velE i)
      have hd : ∀ z, fderiv ℝ (fun z => Du r z (velE i)) z (velE i) = D2u r z (velE i) (velE i) :=
        fun z => by
          have := (ContinuousLinearMap.apply ℝ ℝ (velE i)).hasFDerivAt.comp z (hDif2 z)
          exact congrArg (fun L => L (velE i)) this.fderiv
      simp only [hd] at h
      exact h
    -- integrability of the pieces
    have hi1 : Integrable (fun z => Du r z (phase z.vel (coulombField f r z.pos)) * f r z) := by
      refine (((hDu_c r hrI).clm_apply hVE).mul (hfc r hrT)).integrable_of_hasCompactSupport ?_
      exact hcsf.mul_left
    have hi2 : Integrable (fun z => f r z * Du r z (phase z.vel (E' r z.pos))) :=
      ((hfc r hrT).mul ((hDu_c r hrI).clm_apply hV)).integrable_of_hasCompactSupport hcsf.mul_right
    have hi3 : ∀ i : Fin 3, Integrable (fun z => f r z * D2u r z (velE i) (velE i)) := fun i =>
      ((hfc r hrT).mul (((hD2u_c r hrI).clm_apply continuous_const).clm_apply
        continuous_const)).integrable_of_hasCompactSupport hcsf.mul_right
    have hi4 : ∀ i : Fin 3, Integrable (fun z => fderiv ℝ (f r) z (velE i) * Du r z (velE i)) :=
      fun i => by
        have hc1 : Continuous fun z => fderiv ℝ (f r) z (velE i) :=
          (hfC1.continuous_fderiv one_ne_zero).clm_apply continuous_const
        have hcs : HasCompactSupport fun z => fderiv ℝ (f r) z (velE i) :=
          (hcsf.fderiv (𝕜 := ℝ)).comp_left (g := fun L : Phase →L[ℝ] ℝ => L (velE i)) (by simp)
        exact (hc1.mul ((hDu_c r hrI).clm_apply continuous_const)).integrable_of_hasCompactSupport
          hcs.mul_right
    have hi5 : Integrable (fun z => f r z * (ν * ∑ i, D2u r z (velE i) (velE i))) :=
      ((hfc r hrT).mul (continuous_const.mul (continuous_finsetSum _ fun i _ =>
        ((hD2u_c r hrI).clm_apply continuous_const).clm_apply continuous_const))
        ).integrable_of_hasCompactSupport hcsf.mul_right
    have hsplit : ∫ z, F' r z = (∫ z, Analytic.tderiv f r z * u r z) -
        (∫ z, f r z * Du r z (phase z.vel (E' r z.pos))) -
        ν * ∑ i, ∫ z, f r z * D2u r z (velE i) (velE i) := by
      have hA : Integrable (fun z => Analytic.tderiv f r z * u r z) :=
        (hct.mul (hu_c r hrI)).integrable_of_hasCompactSupport hcst.mul_right
      have e : ∀ z, F' r z = Analytic.tderiv f r z * u r z -
          (f r z * Du r z (phase z.vel (E' r z.pos)) +
            ν * ∑ i, f r z * D2u r z (velE i) (velE i)) := fun z => by
        simp only [hF']
        rw [← Finset.mul_sum]
        ring
      have hsum : Integrable (fun z => ∑ i : Fin 3, f r z * D2u r z (velE i) (velE i)) :=
        integrable_finsetSum _ fun i _ => hi3 i
      simp_rw [e]
      have h2 : Integrable (fun z => ν * ∑ i : Fin 3, f r z * D2u r z (velE i) (velE i)) :=
        hsum.const_mul ν
      have h1 : Integrable (fun z => f r z * Du r z (phase z.vel (E' r z.pos)) +
          ν * ∑ i : Fin 3, f r z * D2u r z (velE i) (velE i)) := hi2.add h2
      rw [integral_sub hA h1, integral_add hi2 h2,
        integral_const_mul, integral_finsetSum _ fun i _ => hi3 i]
      ring
    rw [hsplit, hg1]
    simp_rw [hibp]
    have hmain : ∫ z, f r z * Du r z (phase 0 (coulombField f r z.pos - E' r z.pos)) =
        (∫ z, Du r z (phase z.vel (coulombField f r z.pos)) * f r z) -
          ∫ z, f r z * Du r z (phase z.vel (E' r z.pos)) := by
      rw [← integral_sub hi1 hi2]
      refine integral_congr_ae (Eventually.of_forall fun z => ?_)
      have : phase 0 (coulombField f r z.pos - E' r z.pos) =
          phase z.vel (coulombField f r z.pos) - phase z.vel (E' r z.pos) := by
        rw [phase_sub, sub_self]
      simp only [this, map_sub]
      ring
    rw [hmain]
    simp only [Finset.sum_neg_distrib]
    ring

end TerminalFieldCoulomb.Prescribed
