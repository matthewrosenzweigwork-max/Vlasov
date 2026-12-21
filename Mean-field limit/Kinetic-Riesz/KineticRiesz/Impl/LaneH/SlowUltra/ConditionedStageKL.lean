module
public import KineticRiesz.Impl.LaneH.SlowUltra.ConditionedBudget
public import KineticRiesz.Impl.LaneH.SlowUltra.PositiveStageMixtureLimit

set_option autoImplicit false
@[expose] public section
noncomputable section
namespace KineticRiesz.Impl.LaneH.SlowUltra
open MeasureTheory Set Filter Topology InformationTheory ProbabilityTheory KineticRiesz KineticRiesz.LaneH
open KineticRiesz.Impl.LaneH KineticRiesz.Impl.LaneG.FailEnt
open scoped ENNReal ContDiff BoundedContinuousFunction
variable {d : ℕ}

theorem probability_eq_of_subsingleton {X : Type*} [MeasurableSpace X] [Subsingleton X]
    (P Q : Measure X) [IsProbabilityMeasure P] [IsProbabilityMeasure Q] : P = Q := by
  apply Measure.ext
  intro S _
  rcases Set.eq_empty_or_nonempty S with rfl | ⟨x,hx⟩
  · simp
  · have h : S = univ := eq_univ_of_forall fun y => (Subsingleton.elim x y ▸ hx)
    simp only [h,measure_univ]

theorem CompactStage.condEndLaw_kl_finite {hd : 2 ≤ d} {s : ℝ} {f G₀ : Phase d → ℝ}
    {k : ℕ} {ε : ℝ} (A : CompactStage hd s f G₀ k ε)
    (hs : 0 < s) (hsd : s < d) (hG : ContDiff ℝ ∞ G₀) (hGK : HasCompactSupport G₀)
    (hGP : IsProbDensity G₀) (hf : IsProbDensity f) (hfc : Continuous f)
    (w : PacketParams d A.L × Bool) (N : ℕ) :
    klDiv (A.condEndLaw hs hsd w N) (prodLaw f N) ≠ ⊤ := by
  have := LaneE.prodLaw_isProbabilityMeasure hf N
  have := conditionedTransformedLaw_probability (t:=branchTime A.h w.2) hs hsd (branchPhase hd w.2)
    (G4b.isProbDensity_gZero A.hL hGP A.hℓ w.1) hf A.jointEvent N
  change IsProbabilityMeasure (A.condEndLaw hs hsd w N) at this
  by_cases hp0 : A.successProb N w.1 = 0
  · have hp := hp0
    unfold CompactStage.successProb at hp
    rw [CompactStage.condEndLaw,conditionedTransformedLaw,ite_eq_left hp,klDiv_self]
    exact ENNReal.zero_ne_top
  · obtain ⟨m,hm,hfK⟩ := A.g_min_on_endpoint_support hfc
    obtain ⟨hc,hcK⟩ := g4b_gZero_reg ⟨hG,hGK⟩ A.hℓ w.1
    obtain ⟨B₀,hB₀⟩ := hcK.exists_bound_of_continuous hc.continuous
    let B := max 1 B₀
    have hB : 0 < B := zero_lt_one.trans_le (le_max_left _ _)
    have hBC (z : Phase d) : gZero G₀ A.ℓ w.1 z ≤ B :=
      (le_abs_self _).trans ((by simpa only [Real.norm_eq_abs] using hB₀ z : |gZero G₀ A.ℓ w.1 z| ≤ B₀).trans
        (le_max_right _ _))
    have hD := A.condEndLaw_dom_ref hs hsd hGP hf hfc.measurable hm hB hfK w N hp0 hBC
    have hp : 0 < (A.successProb N w.1).toReal := ENNReal.toReal_pos hp0 (ne_top_of_le_ne_top ENNReal.one_ne_top (A.successProb_le_one hGP N w.1))
    exact ((klDiv_le_of_le_smul_pos (div_pos (pow_pos (div_pos hB hm) _) hp) hD).trans_lt ENNReal.ofReal_lt_top).ne

/-- Weighted finite costs and the exact joint-conditioned block limit. The
conditioning is on the original shared central sample before the branch bit. -/
theorem CompactStage.conditioned_stage_entropy {hd : 2 ≤ d} {s : ℝ} {f G₀ : Phase d → ℝ}
    {k : ℕ} {ε : ℝ} (A : CompactStage hd s f G₀ k ε) (hA : A.CenterBounded) (hk : 0 < k)
    (hMain : ThmMainAt d) (hs : 0 < s) (hr : EqRange d s)
    (hG : ContDiff ℝ ∞ G₀) (hGK : HasCompactSupport G₀) (hGP : IsProbDensity G₀)
    (hf : IsProbDensity f) (hfc : Continuous f) :
    ∃ B : ℝ, 0 ≤ B ∧
      (∀ᶠ N in atTop, klDiv (A.particleJointLaw N) (prodLaw f N) ≤ ENNReal.ofReal ((N:ℝ)*B)) ∧
      ∀ δ : ℝ, 0 < δ → ∀ᶠ N in atTop, ∀ hN : k ≤ N,
        klDiv (margLE k hN (A.particleJointLaw N)) (prodLaw f k) ≤ ENNReal.ofReal (ε+δ) := by
  have hsd : s < d := by linarith [eqRange_subcritical hr]
  let W := PacketParams d A.L × Bool
  let π : Measure W := A.π.prod fairBool
  have hπ₀ := A.hπ
  have hb : IsProbabilityMeasure fairBool :=
    ProbabilityTheory.isProbabilityMeasure_uniformOn finite_univ univ_nonempty
  have hπ : IsProbabilityMeasure π := inferInstanceAs (IsProbabilityMeasure (A.π.prod fairBool))
  let p (N : ℕ) (w : W) := A.successProb N w.1
  let πn (N : ℕ) := weightNormed π (p N)
  have hpM (N : ℕ) : Measurable (p N) := (A.successProb_measurable hs hsd hG N).comp measurable_fst
  have hp1 (N : ℕ) (w : W) : p N w ≤ 1 := A.successProb_le_one hGP N w.1
  have hπn (N : ℕ) : IsProbabilityMeasure (πn N) := weightNormed_probability π (hpM N) (hp1 N)
  have hpT : ∀ᵐ w ∂π, Tendsto (fun N => p N w) atTop (𝓝 1) := by
    apply ae_prodBool
    filter_upwards [A.ae_jointEvent_survival hMain hs hr hG hGK hGP] with w hw b
    have hh (N : ℕ) : p N (w,b) = 1 - prodLaw (gZero G₀ A.ℓ w) N (A.jointEvent N)ᶜ := by
      have := LaneE.prodLaw_isProbabilityMeasure (G4b.isProbDensity_gZero A.hL hGP A.hℓ w) N
      have he := measure_compl (μ := prodLaw (gZero G₀ A.ℓ w) N)
        (A.jointEvent_measurable hs hsd N).compl (measure_ne_top _ _)
      change prodLaw (gZero G₀ A.ℓ w) N (A.jointEvent N) = _
      simpa only [compl_compl,measure_univ] using he
    simp_rw [hh]
    simpa only [tsub_zero] using ENNReal.Tendsto.sub
      (tendsto_const_nhds (x := (1:ℝ≥0∞))) hw (Or.inl ENNReal.one_ne_top)
  have hpI : Tendsto (fun N => ∫⁻ w, p N w ∂π) atTop (𝓝 1) :=
    by simpa only [lintegral_const,measure_univ,mul_one] using
      tendsto_lintegral_of_dominated_convergence (fun _ => 1) hpM
        (fun n => ae_of_all _ (hp1 n)) (by simp) hpT
  obtain ⟨hπac,hπL⟩ := weightNormed_l1_tendsto π hpM hp1 hpT
  let g := gBr hd A.sol A.h
  let P (N : ℕ) (w : W) := A.condEndLaw hs hsd w N
  have hPm (N : ℕ) : Measurable (P N) := A.condEndLaw_measurable hs hsd hG N
  have hP (N : ℕ) (w : W) : IsProbabilityMeasure (P N w) :=
    conditionedTransformedLaw_probability (t:=branchTime A.h w.2) hs hsd (branchPhase hd w.2)
      (G4b.isProbDensity_gZero A.hL hGP A.hℓ w.1) hf A.jointEvent N
  have hPs (N : ℕ) (w : W) : IsSymmetric (P N w) :=
    conditionedTransformedLaw_symmetric (t:=branchTime A.h w.2) hs hsd (branchPhase hd w.2)
      (G4b.isProbDensity_gZero A.hL hGP A.hℓ w.1) hf
      (A.jointEvent_measurable hs hsd) (fun _ => A.jointEvent_perm hs hsd) N
  have hP₀ (N : ℕ) (w : W) : klDiv (P N w) (prodLaw f N) ≠ ⊤ :=
    A.condEndLaw_kl_finite hs hsd hG hGK hGP hf hfc w N
  let K (N : ℕ) : Kernel W (Config d N) := probKernelOfFamily (P N) (hPm N) (hP N)
  have hK (N : ℕ) : IsMarkovKernel (K N) := probKernelOfFamily_markov (P N) (hPm N) (hP N)
  have hfN (N : ℕ) : IsProbabilityMeasure (prodLaw f N) := LaneE.prodLaw_isProbabilityMeasure hf N
  let E := fun N : ℕ => fun w : W => (N:ℝ≥0∞)⁻¹ * klDiv (P N w) (prodLaw f N)
  let ELimit := fun w : W => klDiv (densMeas (g w)) (densMeas f)
  have hmE (N : ℕ) : Measurable (E N) := measurable_const.mul
    (measurable_kl_kernel_of_ac (K N) (prodLaw f N) (fun w => (klDiv_ne_top_iff.1 (hP₀ N w)).1))
  obtain ⟨B,_R,_U,hB,_,_,hEnv⟩ := A.central_envelope hd hA hs hsd hG hGK hGP
  obtain ⟨m,hm,hfK⟩ := A.g_min_on_endpoint_support hfc
  let C := max 0 (Real.log (B/m)) + 1
  have hC : 0 ≤ C := add_nonneg (le_max_left _ _) one_pos.le
  have hBd (N : ℕ) : ∀ᵐ w ∂π, p N w * E N w ≤ ENNReal.ofReal C := by
    apply ae_prodBool
    filter_upwards [hEnv] with w hw b
    by_cases hn : 0 < N
    · by_cases hp0 : p N (w,b) = 0
      · simp only [hp0,zero_mul,zero_le]
      · have hpt : p N (w,b) ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (hp1 N (w,b))
        have hp : 0 < (p N (w,b)).toReal := ENNReal.toReal_pos hp0 hpt
        have hp' : (p N (w,b)).toReal ≤ 1 :=
          by simpa only [ENNReal.toReal_one] using ENNReal.toReal_mono ENNReal.one_ne_top (hp1 N (w,b))
        have hD := A.condEndLaw_dom_ref hs hsd hGP hf hfc.measurable hm hB hfK (w,b) N hp0 hw.2.2.2.1
        have ht := normalized_kl_of_condition_weights N hn hp hp' (div_pos hB hm) hD
        rw [ENNReal.ofReal_toReal hpt] at ht
        exact ht
    · have he : N = 0 := by omega
      subst N
      have hPzero := probability_eq_of_subsingleton (P 0 (w,b)) (prodLaw f 0)
      dsimp only [E]
      rw [hPzero,klDiv_self,mul_zero,mul_zero]
      exact zero_le
  have hLim : ∀ᵐ w ∂π, Tendsto (fun N => E N w) atTop (𝓝 (ELimit w)) :=
    A.ae_condEnd_entropy_limit hMain hs hr hG hGK hGP hf hfc
  have hEL : ∀ᵐ w ∂π, ELimit w ≤ ENNReal.ofReal C := by
    filter_upwards [hLim,hpT,ae_all_iff.2 hBd] with w hE hp hbound
    have hPr := ENNReal.Tendsto.mul hp (Or.inl one_ne_zero) hE (Or.inr ENNReal.one_ne_top)
    rw [one_mul] at hPr
    exact le_of_tendsto' hPr hbound
  have hEF : (∫⁻ w, ELimit w ∂π) ≠ ⊤ := by
    have h := lintegral_mono_ae hEL
    rw [lintegral_const,measure_univ,mul_one] at h
    exact (h.trans_lt ENNReal.ofReal_lt_top).ne
  have hAvg : Tendsto (fun N => ∫⁻ w, E N w ∂πn N) atTop (𝓝 (∫⁻ w, ELimit w ∂π)) :=
    weightNormed_entropy_average_tendsto π hpM hmE hp1 ENNReal.ofReal_ne_top hBd hpT
      (by filter_upwards [hEL,hLim] with w h1 h2; exact ⟨(h1.trans_lt ENNReal.ofReal_lt_top).ne,h2⟩)
  have hBranch : ∀ᵐ w ∂π, IsProbDensity (g w) :=
    endpoint_branch_probability hd hs hsd A.hpos A.π
      (ae_of_all _ fun w => G4b.isProbDensity_gZero A.hL hGP A.hℓ w) A.hsol
  let Q := prodLaw f k
  let R := fun w : W => prodLaw (g w) k
  have hRm : Measurable R := measurable_pi_densMeas (F:=g) (measurable_g_joint hd A.hpos.le A.hsolM) k
  let V := probFamilyFallback Q R
  have hV := probFamilyFallback_measurable hRm Q
  have hVp (w : W) : IsProbabilityMeasure (V w) := probFamilyFallback_prob Q R w
  let κ : Kernel W (Config d k) := probKernelOfFamily V hV hVp
  have hκ : IsMarkovKernel κ := probKernelOfFamily_markov V hV hVp
  have hκR : ∀ᵐ w ∂π, κ w = R w :=
    ae_fallback_of_probability π Q R (hBranch.mono (fun w hw => LaneE.prodLaw_isProbabilityMeasure hw k))
  let Vn := fun n (w : W) => fixedBlockLaw (k:=k) f (fun N => P N w) n
  have hVn (n : ℕ) : Measurable (Vn n) := measurable_fixedBlockLaw f hPm n
  have hVnp (n : ℕ) (w : W) : IsProbabilityMeasure (Vn n w) := fixedBlockLaw_probability hf (fun N => P N w) n
  let κn (n : ℕ) : Kernel W (Config d k) := probKernelOfFamily (Vn n) (hVn n) (hVnp n)
  have hκn (n : ℕ) : IsMarkovKernel (κn n) := probKernelOfFamily_markov (Vn n) (hVn n) (hVnp n)
  have hPoint := A.ae_condEnd_first_tendsto hMain hs hr hG hGK hGP
  have hPoint' : ∀ᵐ w ∂π, IsProbDensity (g w) ∧ ELimit w ≠ ⊤ ∧
      (∀ ψ : Phase d →ᵇ ℝ, Tendsto (fun N : ℕ => if hn : 0<N then
        ∫ z, ψ z ∂(P N w).map (Function.eval ⟨0,hn⟩) else 0) atTop (𝓝 (∫ z, ψ z ∂densMeas (g w)))) ∧
      Tendsto (fun N => E N w) atTop (𝓝 (ELimit w)) := by
    filter_upwards [hBranch,hEL,hPoint,hLim] with w h1 h2 h3 h4
    exact ⟨h1,(h2.trans_lt ENNReal.ofReal_lt_top).ne,h3,h4⟩
  have hBound := fixedBlock_mixture_entropy_limit hf hk π πn κ κn
    hπac hπL hPs (fun _ _ => rfl) hκR hPoint' hAvg hEF
  have hκEq : (π ⊗ₘ κ).snd = mixtureProduct π g k := by
    rw [Measure.snd_compProd]
    exact Measure.bind_congr_right hκR
  rw [hκEq] at hBound
  have hSurvive := A.jointEvent_probability_tendsto hMain hs hr hG hGK hGP
  have hS : ∀ᶠ N in atTop, A.centralLaw N (A.jointEvent N) ≠ 0 :=
    (hSurvive.eventually (eventually_gt_nhds (by norm_num : (0:ℝ≥0∞) < 1))).mono
      (fun _ h => h.ne')
  refine ⟨2*C,by positivity,?_,?_⟩
  · filter_upwards [hS,eventually_gt_atTop (0 : ℕ),hpI.eventually
      (eventually_gt_nhds (show (2:ℝ≥0∞)⁻¹ < 1 by norm_num))] with N hSur hn hMass
    have hNorm := weightNormed_lintegral π (hpM N) (lt_trans (by norm_num : (0:ℝ≥0∞) < (2:ℝ≥0∞)⁻¹) hMass).ne' (hmE N)
    have hbar := lintegral_mono_ae (hBd N)
    rw [lintegral_const,measure_univ,mul_one] at hbar
    have hInv : (∫⁻ w, p N w ∂π)⁻¹ ≤ 2 := by
      simpa only [inv_inv] using ENNReal.inv_le_inv.mpr hMass.le
    have hAvg' : (∫⁻ w, E N w ∂πn N) ≤ 2 * ENNReal.ofReal C := by
      rw [hNorm]
      exact mul_le_mul' hInv hbar
    have hM : (πn N ⊗ₘ K N).snd = A.particleJointLaw N := by
      rw [Measure.snd_compProd]; exact A.condEnd_bind_eq hs hsd hG hGP hf N hSur
    have ht := klDiv_joint_le_conditional_average (πn N) (K N) (prodLaw f N)
      (ae_of_all _ (fun w : W => le_rfl (a := klDiv (K N w) (prodLaw f N))))
    have hmarg := klDiv_map_le (πn N ⊗ₘ K N) ((πn N).prod (prodLaw f N)) measurable_snd
    rw [← Measure.snd,← Measure.snd,Measure.snd_prod,hM] at hmarg
    refine (hmarg.trans ht).trans ?_
    have hn0 : (N:ℝ≥0∞) ≠ 0 := by exact_mod_cast hn.ne'
    have he (w : W) : klDiv (K N w) (prodLaw f N) = (N:ℝ≥0∞)*E N w := by
      dsimp only [E]
      rw [← mul_assoc,ENNReal.mul_inv_cancel hn0 (ENNReal.natCast_ne_top _),one_mul]
      rfl
    simp_rw [he]
    rw [lintegral_const_mul _ (hmE N)]
    rw [ENNReal.ofReal_mul (Nat.cast_nonneg _),ENNReal.ofReal_natCast]
    refine mul_le_mul_right (hAvg'.trans_eq ?_) _
    rw [ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 2)]
    norm_num
  · intro δ hδ
    have hε' : 0 ≤ ε := (A.hpos.trans A.hsmall).le
    have he : ENNReal.ofReal ε < ENNReal.ofReal (ε+δ) :=
      (ENNReal.ofReal_lt_ofReal_iff (by linarith : 0 < ε+δ)).2 (by linarith)
    have heB := (hBound.trans A.hblock).trans_lt he
    filter_upwards [eventually_ge_atTop k,hS,eventually_lt_of_limsup_lt heB] with N hn hsur hN hkn
    have hEq : (πn N ⊗ₘ κn N).snd = margLE k hkn (A.particleJointLaw N) := by
      rw [Measure.snd_compProd,← A.condEnd_bind_eq hs hsd hG hGP hf N hsur]
      change (πn N).bind (fun w => fixedBlockLaw (k:=k) f (fun n => P n w) N) =
        margLE k hkn ((πn N).bind (P N))
      simp only [fixedBlockLaw,dite_eq_left hkn]
      exact fixedBlockLaw_bind_of_ge hkn (πn N) (hPm N)
    rw [← hEq]
    exact hN.le

end KineticRiesz.Impl.LaneH.SlowUltra
