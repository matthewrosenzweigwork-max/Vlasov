module

public import KineticRiesz.Impl.LaneC.LemPairPath
public import KineticRiesz.Impl.LaneB.ScoreBounds
public import KineticRiesz.Impl.LaneA.CharFlow
public import KineticRiesz.Impl.LaneA.KernelGradBound
public import KineticRiesz.Impl.LaneA.ForceC1
public import Mathlib.Topology.UnitInterval
public import Mathlib.Analysis.Calculus.FDeriv.Measurable
public import KineticRiesz.Impl.LaneB.Glaeser
public import KineticRiesz.Impl.LaneC.LemPairMeas
public import KineticRiesz.Impl.LaneC.LemPairB2
public import Mathlib.MeasureTheory.Function.SpecialFunctions.Inner

/-!
# lem:pair: joint regularity in time of the flow, the density and the score

`(u, z) ↦ Z_{0,u} z` is jointly continuous, `f_u = f₀ ∘ Z_{0,u}` on `[0,T]`, so
`(u, z) ↦ f_u(z)` is jointly continuous and `(u, z) ↦ ℓ_u(z)` is Borel.
-/

set_option autoImplicit false

public section

open Set Filter Topology MeasureTheory Metric
open scoped NNReal ENNReal ContDiff

namespace KineticRiesz.Impl.LaneC.LemPairAux

open KineticRiesz KineticRiesz.LaneC.Sec2

variable {d : ℕ}

theorem norm_sub_le_of_deriv_Icc {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {γ γ' : ℝ → E} {T C : ℝ}
    (hd : ∀ r ∈ Icc (0 : ℝ) T, HasDerivWithinAt γ (γ' r) (Icc 0 T) r)
    (hb : ∀ r ∈ Icc (0 : ℝ) T, ‖γ' r‖ ≤ C) {a b : ℝ} (ha : a ∈ Icc (0 : ℝ) T)
    (hb' : b ∈ Icc (0 : ℝ) T) : ‖γ b - γ a‖ ≤ C * |b - a| := by
  rcases le_total a b with hab | hab
  · have := norm_image_sub_le_of_norm_deriv_le_segment' (f := γ) (a := a) (b := b)
      (fun x hx => (hd x ⟨ha.1.trans hx.1, hx.2.trans hb'.2⟩).mono
        (Icc_subset_Icc ha.1 hb'.2))
      (fun x hx => hb x ⟨ha.1.trans hx.1, hx.2.le.trans hb'.2⟩) b ⟨hab, le_rfl⟩
    rwa [abs_of_nonneg (by linarith)]
  · have := norm_image_sub_le_of_norm_deriv_le_segment' (f := γ) (a := b) (b := a)
      (fun x hx => (hd x ⟨hb'.1.trans hx.1, hx.2.trans ha.2⟩).mono
        (Icc_subset_Icc hb'.1 ha.2))
      (fun x hx => hb x ⟨hb'.1.trans hx.1, hx.2.le.trans ha.2⟩) a ⟨hab, le_rfl⟩
    rw [norm_sub_rev] at this
    rwa [abs_of_nonpos (by linarith), neg_sub]

/-- A characteristic started at time `t'` from `z` moves at most `(|v| + C_F(T+1)) |r - t'|`. -/
theorem flow_disp_le {K : Pos d → Pos d} {T : ℝ≥0} {f : ℝ → Phase d → ℝ}
    {Z : Icc (0 : ℝ) T → Icc (0 : ℝ) T → Phase d → Phase d}
    (hZ : IsVlasovTwoTimeFlowOn K T (fun t : Icc (0 : ℝ) T => f t) Z) {CF : ℝ≥0}
    (hFB : ∀ r ∈ Icc (0 : ℝ) T, ∀ x, ‖vlasovForce K (f r) x‖ ≤ CF) (t' : Icc (0 : ℝ) T)
    (z : Phase d) (r₀ : Icc (0 : ℝ) T) :
    ‖Z r₀ t' z - z‖ ≤ (‖z.2‖ + CF * (T + 1)) * |(r₀ : ℝ) - t'| := by
  set γ : ℝ → Phase d := fun r => Z (projIcc 0 (T : ℝ) T.2 r) t' z with hγdef
  have hγ : ∀ r (hr : r ∈ Icc (0 : ℝ) T), γ r = Z ⟨r, hr⟩ t' z := by
    intro r hr
    show Z (projIcc 0 (T : ℝ) T.2 r) t' z = Z ⟨r, hr⟩ t' z
    congr 1
    apply Subtype.ext
    exact congrArg Subtype.val (projIcc_of_mem T.2 hr)
  have hder : ∀ r ∈ Icc (0 : ℝ) T,
      HasDerivWithinAt γ ((γ r).2, vlasovForce K (f r) (γ r).1) (Icc 0 T) r := by
    intro r hr; rw [hγ r hr]; exact (hZ t' z).2 ⟨r, hr⟩
  have hγt : γ t' = z := by
    rw [hγ t' t'.2]; exact (hZ t' z).1
  have hv : ∀ r ∈ Icc (0 : ℝ) T, ‖(γ r).2 - z.2‖ ≤ CF * |r - t'| := by
    intro r hr
    have := norm_sub_le_of_deriv_Icc (γ := fun r => (γ r).2)
      (γ' := fun r => vlasovForce K (f r) (γ r).1)
      (fun r hr => by
        have h := (hasFDerivAt_snd (𝕜 := ℝ) (p := γ r)).comp_hasDerivWithinAt r (hder r hr)
        exact h)
      (fun r hr => hFB r hr _) t'.2 hr
    simpa [hγt] using this
  have hT0 : (0 : ℝ) ≤ T := T.2
  have hfull := norm_sub_le_of_deriv_Icc (C := ‖z.2‖ + CF * (T + 1)) hder (fun r hr => by
    refine norm_prod_le_iff.2 ⟨?_, ?_⟩
    · have h1 := hv r hr
      have h2 : |r - t'| ≤ T := abs_sub_le_iff.2 ⟨by linarith [hr.2, t'.2.1],
        by linarith [hr.1, t'.2.2]⟩
      have h3 : ‖(γ r).2‖ ≤ ‖z.2‖ + ‖(γ r).2 - z.2‖ := by
        have := norm_add_le z.2 ((γ r).2 - z.2); simpa using this
      have h4 : (CF : ℝ) * |r - t'| ≤ CF * T := mul_le_mul_of_nonneg_left h2 CF.2
      have h5 : (CF : ℝ) * (T + 1) = CF * T + CF := by ring
      have h6 : (0 : ℝ) ≤ CF := CF.2
      linarith
    · have h1 := hFB r hr (γ r).1
      have h0 : (0 : ℝ) ≤ ‖z.2‖ := norm_nonneg _
      have h5 : (CF : ℝ) * (T + 1) = CF * T + CF := by ring
      have h6 : (0 : ℝ) ≤ CF * T := mul_nonneg CF.2 hT0
      linarith) t'.2 r₀.2
  rw [hγt, hγ r₀ r₀.2] at hfull
  exact hfull

/-- `(u, z) ↦ Z_{0,u} z` is jointly continuous (`u` clamped to `[0,T]`). -/
theorem flowZero_continuous {K : Pos d → Pos d} {T : ℝ≥0} {f : ℝ → Phase d → ℝ} {L CF : ℝ≥0}
    {Z : Icc (0 : ℝ) T → Icc (0 : ℝ) T → Phase d → Phase d}
    (hZ : IsVlasovTwoTimeFlowOn K T (fun t : Icc (0 : ℝ) T => f t) Z)
    (hL : ∀ r ∈ Icc (0 : ℝ) T, LipschitzWith L (vlasovForce K (f r)))
    (hFB : ∀ r ∈ Icc (0 : ℝ) T, ∀ x, ‖vlasovForce K (f r) x‖ ≤ CF) :
    Continuous fun p : ℝ × Phase d =>
      Z ⟨0, left_mem_Icc.2 T.2⟩ (projIcc 0 (T : ℝ) T.2 p.1) p.2 := by
  set W : ℝ × Phase d → Phase d := fun p =>
    Z ⟨0, left_mem_Icc.2 T.2⟩ (projIcc 0 (T : ℝ) T.2 p.1) p.2 with hW
  set c : ℝ := Real.exp (max 1 (L : ℝ) * T) with hc
  refine continuous_iff_continuousAt.2 fun x => ?_
  have hbound : ∀ q : ℝ × Phase d, dist (W q) (W x) ≤
      c * dist q.2 x.2 + c * ((‖x.2.2‖ + CF * (T + 1)) * |q.1 - x.1|) := by
    intro q
    set u' := projIcc 0 (T : ℝ) T.2 q.1
    set u := projIcc 0 (T : ℝ) T.2 x.1
    have h1 : dist (W q) (W (q.1, x.2)) ≤ c * dist q.2 x.2 := by
      have := flow_zero_lip hZ hL u' q.2 x.2
      rw [mul_comm] at this; exact this
    have h2 : dist (W (q.1, x.2)) (W x) ≤ c * ((‖x.2.2‖ + CF * (T + 1)) * |q.1 - x.1|) := by
      show dist (Z ⟨0, left_mem_Icc.2 T.2⟩ u' x.2) (Z ⟨0, left_mem_Icc.2 T.2⟩ u x.2) ≤ _
      rw [← flow_cocycle_zero hZ hL u' u x.2]
      refine (flow_zero_lip hZ hL u' _ _).trans ?_
      rw [mul_comm]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      rw [dist_comm, dist_eq_norm]
      have hd := flow_disp_le hZ hFB u x.2 u'
      refine hd.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
      exact Set.abs_projIcc_sub_projIcc T.2
    exact (dist_triangle _ _ _).trans (add_le_add h1 h2)
  rw [ContinuousAt, tendsto_iff_dist_tendsto_zero]
  refine squeeze_zero (fun _ => dist_nonneg) hbound ?_
  have hcont : Continuous fun q : ℝ × Phase d =>
      c * dist q.2 x.2 + c * ((‖x.2.2‖ + CF * (T + 1)) * |q.1 - x.1|) := by fun_prop
  have := hcont.tendsto x
  simpa using this

/-- Transport: `f_u = f₀ ∘ Z_{0,u}` for `u ∈ [0,T]`. -/
theorem f_eq_transport {K : Pos d → Pos d} {w f₀ : Phase d → ℝ} {T : ℝ≥0}
    {f : ℝ → Phase d → ℝ} {Φ : ℝ → Phase d → Phase d}
    (hf₀ : IsLengthAdmissible w f₀) (hsol : IsWeightedCharSol K w f₀ T f Φ)
    {Z : Icc (0 : ℝ) T → Icc (0 : ℝ) T → Phase d → Phase d}
    (hZ : IsVlasovTwoTimeFlowOn K T (fun t : Icc (0 : ℝ) T => f t) Z) {L B : ℝ≥0}
    (hL : ∀ r ∈ Icc (0 : ℝ) T, LipschitzWith L (vlasovForce K (f r)))
    (hB : ∀ r ∈ Icc (0 : ℝ) T, ∀ x, ‖vlasovForce K (f r) x‖ ≤ B) (hKm : Measurable K)
    (u : Icc (0 : ℝ) T) (z : Phase d) :
    f u z = f₀ (Z ⟨0, left_mem_Icc.2 T.2⟩ u z) := by
  have hmeas := KineticRiesz.LaneA.weightedCharSol_force_meas hKm hsol hL
  have hinv := KineticRiesz.Impl.LaneB.Vacuum.Glaeser.twoTime_inverse
    (F := fun r => vlasovForce K (f r)) hL hsol.flow_zero hsol.flow_ode hZ u z
  have hf0 := KineticRiesz.Impl.LaneB.Vacuum.Glaeser.f_zero_eq hf₀ hsol T.2
  have h1 := KineticRiesz.LaneA.charFlow_transport_eq hL hB hmeas hsol.flow_zero hsol.flow_ode
    (fun t ht => (hsol.regular t ht).1.continuous) hsol.nonneg hsol.pushforward u u.2
    (Z ⟨0, left_mem_Icc.2 T.2⟩ u z)
  rw [hinv.2, hf0] at h1
  exact h1

/-- `(u, z) ↦ f_{π(u)}(z)` is jointly continuous, `π` the projection onto `[0,T]`. -/
theorem f_proj_continuous {K : Pos d → Pos d} {w f₀ : Phase d → ℝ} {T : ℝ≥0}
    {f : ℝ → Phase d → ℝ} {Φ : ℝ → Phase d → Phase d}
    (hf₀ : IsLengthAdmissible w f₀) (hsol : IsWeightedCharSol K w f₀ T f Φ)
    {Z : Icc (0 : ℝ) T → Icc (0 : ℝ) T → Phase d → Phase d}
    (hZ : IsVlasovTwoTimeFlowOn K T (fun t : Icc (0 : ℝ) T => f t) Z) {L B : ℝ≥0}
    (hL : ∀ r ∈ Icc (0 : ℝ) T, LipschitzWith L (vlasovForce K (f r)))
    (hB : ∀ r ∈ Icc (0 : ℝ) T, ∀ x, ‖vlasovForce K (f r) x‖ ≤ B) (hKm : Measurable K) :
    Continuous fun p : ℝ × Phase d => f (projIcc 0 (T : ℝ) T.2 p.1) p.2 := by
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) T := left_mem_Icc.2 T.2
  have hf0c : Continuous f₀ := by
    rw [← KineticRiesz.Impl.LaneB.Vacuum.Glaeser.f_zero_eq hf₀ hsol T.2]
    exact (hsol.regular 0 h0).1.continuous
  have e : (fun p : ℝ × Phase d => f (projIcc 0 (T : ℝ) T.2 p.1) p.2) =
      fun p => f₀ (Z ⟨0, h0⟩ (projIcc 0 (T : ℝ) T.2 p.1) p.2) := by
    funext p; exact f_eq_transport hf₀ hsol hZ hL hB hKm _ _
  rw [e]
  exact hf0c.comp (flowZero_continuous hZ hL hB)

/-- `(u, z) ↦ ℓ_{π(u)}(z)` is Borel. -/
theorem velScore_proj_measurable {f : ℝ → Phase d → ℝ} {T : ℝ≥0}
    (hc : Continuous fun p : ℝ × Phase d => f (projIcc 0 (T : ℝ) T.2 p.1) p.2)
    (hreg : ∀ t ∈ Icc (0 : ℝ) T, Differentiable ℝ (f t)) :
    Measurable fun p : ℝ × Phase d => velScore (f (projIcc 0 (T : ℝ) T.2 p.1)) p.2 := by
  set F : ℝ → Phase d → ℝ := fun u => f (projIcc 0 (T : ℝ) T.2 u) with hF
  have hFd : ∀ u, Differentiable ℝ (F u) := fun u => hreg _ (projIcc 0 (T : ℝ) T.2 u).2
  have hD : Measurable fun p : ℝ × Phase d => fderiv ℝ (F p.1) p.2 :=
    measurable_fderiv_with_param ℝ (f := fun (u : ℝ) (z : Phase d) => F u z) hc
  have hg : (fun p : ℝ × Phase d => velScore (F p.1) p.2) = fun p =>
      if 0 < F p.1 p.2 then (F p.1 p.2)⁻¹ •
        KineticRiesz.Impl.LaneB.Vacuum.ScoreBounds.velGradCLM d (fderiv ℝ (F p.1) p.2) else 0 := by
    funext p
    unfold velScore
    rw [KineticRiesz.Impl.LaneB.Vacuum.ScoreBounds.gradient_eq_velGradCLM (hFd p.1) p.2]
  change Measurable fun p : ℝ × Phase d => velScore (F p.1) p.2
  rw [hg]
  refine Measurable.ite (measurableSet_lt measurable_const hc.measurable) ?_ measurable_const
  exact (hc.measurable.inv).smul ((KineticRiesz.Impl.LaneB.Vacuum.ScoreBounds.velGradCLM d).measurable.comp hD)

/-- `(u, z₁, z₂) ↦ G_u(z₁, z₂)` is Borel once `(u, z) ↦ ℓ_u(z)` is and `a` is jointly
continuous and nonnegative. -/
theorem pairG_joint_measurable {K : Pos d → Pos d} {χ : Pos d → ℝ} {ψ : ℝ → ℝ} {r b lam : ℝ}
    {c : Bool} {F a : ℝ → Phase d → ℝ} (hχ : IsRadialCutoff χ) (hKc : ContinuousOn K {0}ᶜ)
    (hr : 0 < r) (hb : 0 ≤ b) (hψ : ContinuousOn ψ (Ici 0))
    (ha : Continuous fun p : ℝ × Phase d => a p.1 p.2) (ha0 : ∀ u z, 0 ≤ a u z)
    (hS : Measurable fun p : ℝ × Phase d => velScore (F p.1) p.2) :
    Measurable fun q : ℝ × (Phase d × Phase d) =>
      pairG K χ ψ r b lam c (F q.1) (a q.1) q.2.1 q.2.2 := by
  have hKr := Kr_continuous hχ hKc hr
  have hχc : Continuous χ := hχ.1.continuous
  have hψ' : Continuous fun x : ℝ => ψ (max 0 x) :=
    hψ.comp_continuous (continuous_const.max continuous_id) fun x => le_max_left 0 x
  have ha1 : Continuous fun q : ℝ × (Phase d × Phase d) => a q.1 q.2.1 :=
    ha.comp (continuous_fst.prodMk (continuous_fst.comp continuous_snd))
  have hψa : Continuous fun q : ℝ × (Phase d × Phase d) => ψ (a q.1 q.2.1 / b) := by
    have e : (fun q : ℝ × (Phase d × Phase d) => ψ (a q.1 q.2.1 / b)) =
        fun q => ψ (max 0 (a q.1 q.2.1 / b)) := by
      funext q; rw [max_eq_right (div_nonneg (ha0 _ _) hb)]
    rw [e]; exact hψ'.comp (ha1.div_const b)
  have hS1 : Measurable fun q : ℝ × (Phase d × Phase d) => velScore (F q.1) q.2.1 :=
    hS.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd))
  unfold pairG
  refine Measurable.mul ?_ ?_
  · refine Measurable.inner ?_ (hψa.measurable.smul hS1)
    exact (hKr.comp ((continuous_fst.comp (continuous_fst.comp continuous_snd)).sub
      (continuous_fst.comp (continuous_snd.comp continuous_snd)))).measurable
  · cases c
    · exact measurable_const
    · simp only [if_true]
      refine (Continuous.measurable ?_)
      have e : (fun q : ℝ × (Phase d × Phase d) =>
          1 - χ ((lam * (a q.1 q.2.1 + b)⁻¹)⁻¹ • (q.2.1.2 - q.2.2.2))) =
          fun q => 1 - χ ((lam⁻¹ * (a q.1 q.2.1 + b)) • (q.2.1.2 - q.2.2.2)) := by
        funext q; rw [mul_inv, inv_inv]
      rw [e]
      exact continuous_const.sub (hχc.comp ((continuous_const.mul (ha1.add continuous_const)).smul
        ((continuous_snd.comp (continuous_fst.comp continuous_snd)).sub
          (continuous_snd.comp (continuous_snd.comp continuous_snd)))))

/-- `B_t` is continuous in the endpoint pair once the time integrand has a Borel version. -/
theorem pairB_continuous {K : Pos d → Pos d} {χ : Pos d → ℝ} {ψ : ℝ → ℝ}
    {f : ℝ → Phase d → ℝ} {a : ℝ → Phase d → ℝ} {N : ℕ} {R u₀ t r b lam h Bd : ℝ}
    {L LR : ℝ≥0} {cutoff : Bool} {P : Phase d × Phase d → ℝ → Phase d × Phase d}
    (hχ : IsRadialCutoff χ) (hKc : ContinuousOn K {0}ᶜ) (hr : 0 < r)
    (hP : IsPairPath K χ f N R u₀ t P)
    (hF : ∀ u ∈ Icc u₀ t, LipschitzWith L (vlasovForce K (f u)))
    (hKR : LipschitzWith LR (KR K χ R)) (hN : 2 ≤ N) (hut : u₀ ≤ t)
    (ha : ∀ u ∈ Icc u₀ t, Continuous (a u))
    (hRS : ∀ u ∈ Icc u₀ t, Continuous fun z => ψ (a u z / b) • velScore (f u) z)
    (hBd : ∀ u ∈ Icc u₀ t, ∀ z₁ z₂, |pairG K χ ψ r b lam cutoff (f u) (a u) z₁ z₂| ≤ Bd)
    (G : ℝ × (Phase d × Phase d) → ℝ) (hG : Measurable G)
    (hGe : ∀ u ∈ Icc u₀ t, ∀ z₁ z₂, pairG K χ ψ r b lam cutoff (f u) (a u) z₁ z₂ = G (u, (z₁, z₂)))
    (hh : 0 < h) (hth : t - u₀ ≤ h) :
    Continuous (pairB K χ ψ f a r b lam h u₀ t cutoff P) := by
  have hFm : ∀ u ∈ Ioc u₀ t, LipschitzWith L (vlasovForce K (f u)) := fun u hu =>
    hF u (Ioc_subset_Icc_self hu)
  have hPc := pairPath_continuousOn hFm hKR hN hP
  have hPu : ∀ u ∈ Icc u₀ t, Continuous fun zz => P zz u := fun u hu =>
    hPc.comp_continuous (f := fun zz : Phase d × Phase d => (zz, u))
      (continuous_id.prodMk continuous_const) fun zz => ⟨mem_univ _, hu⟩
  have hPt : ∀ zz, Continuous fun u => P zz (projIcc u₀ t hut u) := fun zz =>
    hPc.comp_continuous (f := fun u : ℝ => (zz, (projIcc u₀ t hut u : ℝ)))
      (continuous_const.prodMk (continuous_subtype_val.comp continuous_projIcc))
      fun u => ⟨mem_univ _, (projIcc u₀ t hut u).2⟩
  unfold pairB
  refine intervalIntegral.continuous_of_dominated_interval (bound := fun _ => Bd) ?_ ?_
    intervalIntegrable_const ?_
  · intro zz
    rw [uIoc_of_le hut]
    have hm : Measurable fun u => (1 - (t - u) / h) *
        G (u, ((P zz (projIcc u₀ t hut u)).1, (P zz (projIcc u₀ t hut u)).2)) :=
      (measurable_const.sub ((measurable_const.sub measurable_id).div_const h)).mul
        (hG.comp (measurable_id.prodMk (hPt zz).measurable))
    refine hm.aestronglyMeasurable.congr ?_
    refine (ae_restrict_mem measurableSet_Ioc).mono fun u hu => ?_
    have hu' : u ∈ Icc u₀ t := Ioc_subset_Icc_self hu
    simp only [projIcc_of_mem hut hu']
    rw [hGe u hu']
  · intro zz
    refine Eventually.of_forall fun u hu => ?_
    rw [uIoc_of_le hut] at hu
    have hw0 : 0 ≤ 1 - (t - u) / h := by
      rw [sub_nonneg, div_le_one hh]; linarith [hu.1]
    have hw1 : 1 - (t - u) / h ≤ 1 := by
      have : 0 ≤ (t - u) / h := div_nonneg (by linarith [hu.2]) hh.le
      linarith
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hw0]
    calc (1 - (t - u) / h) * |pairG K χ ψ r b lam cutoff (f u) (a u) (P zz u).1 (P zz u).2|
        ≤ 1 * Bd := mul_le_mul hw1 (hBd u (Ioc_subset_Icc_self hu) _ _) (abs_nonneg _)
          zero_le_one
      _ = Bd := one_mul _
  · refine Eventually.of_forall fun u hu => ?_
    rw [uIoc_of_le hut] at hu
    exact continuous_const.mul ((pairG_continuous hχ hKc hr (ha u (Ioc_subset_Icc_self hu))
      (hRS u (Ioc_subset_Icc_self hu))).comp (hPu u (Ioc_subset_Icc_self hu)))

end KineticRiesz.Impl.LaneC.LemPairAux
