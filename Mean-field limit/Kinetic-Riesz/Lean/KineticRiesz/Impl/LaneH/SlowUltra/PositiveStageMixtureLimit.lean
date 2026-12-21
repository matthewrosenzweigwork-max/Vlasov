module
public import KineticRiesz.Impl.LaneH.SlowUltra.PositiveStageKL
public import KineticRiesz.Impl.LaneH.SlowUltra.ActualMixtures

set_option autoImplicit false
@[expose] public section
noncomputable section
namespace KineticRiesz.Impl.LaneH.SlowUltra
open MeasureTheory Set Filter Topology InformationTheory ProbabilityTheory KineticRiesz KineticRiesz.LaneH
open KineticRiesz.Impl.LaneH
open scoped ENNReal ContDiff BoundedContinuousFunction
variable {d N : ℕ} {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X]

def probFamilyFallback (Q : Measure X) (P : Ω → Measure X) (w : Ω) : Measure X :=
  if P w univ = 1 then P w else Q

theorem probFamilyFallback_measurable {P : Ω → Measure X} (hP : Measurable P) (Q : Measure X) :
    Measurable (probFamilyFallback Q P) :=
  hP.ite (measurableSet_eq_fun ((Measure.measurable_coe .univ).comp hP) measurable_const) measurable_const

omit [MeasurableSpace Ω] in
theorem probFamilyFallback_prob (Q : Measure X) [IsProbabilityMeasure Q] (P : Ω → Measure X) (w : Ω) :
    IsProbabilityMeasure (probFamilyFallback Q P w) := by
  unfold probFamilyFallback
  split
  · exact ⟨‹P w univ = 1›⟩
  · infer_instance

theorem ae_fallback_of_probability (π : Measure Ω) (Q : Measure X) (P : Ω → Measure X)
    (hP : ∀ᵐ w ∂π, IsProbabilityMeasure (P w)) : probFamilyFallback Q P =ᵐ[π] P := by
  filter_upwards [hP] with w hw
  unfold probFamilyFallback
  rw [ite_eq_left (measure_univ : P w univ = 1)]

theorem fixedBlockLaw_bind_of_ge {k : ℕ} (hN : k ≤ N) (π : Measure Ω)
    {P : Ω → Measure (Config d N)} (hP : Measurable P) :
    π.bind (fun w => margLE k hN (P w)) = margLE k hN (π.bind P) := by
  unfold margLE
  have hm : Measurable (fun (Z : Config d N) (i : Fin k) => Z (Fin.castLE hN i)) :=
    measurable_pi_iff.2 (fun _ => measurable_pi_apply _)
  exact (Measure.map_bind hP.aemeasurable hm.aemeasurable).symm

/-- The original positive-target law has the requisite uniform full cost and
limiting k-block cost on a single sequence of samples. -/
theorem CompactStage.positiveEnd_stage_entropy {hd : 2 ≤ d} {s : ℝ} {f G₀ : Phase d → ℝ}
    {k : ℕ} {ε : ℝ} (A : CompactStage hd s f G₀ k ε) (hA : A.CenterBounded) (hk : 0 < k)
    (hs : 0 < s) (hsd : s < d) (hPOC : CompactPOC d s)
    (hG : ContDiff ℝ ∞ G₀) (hGK : HasCompactSupport G₀) (hGP : IsProbDensity G₀)
    (hf : IsProbDensity f) (hfc : Continuous f) (hfp : ∀ z, 0 < f z)
    {C : ℝ} (hC : 0 ≤ C) (hFlog : ∀ z, |Real.log (f z)| ≤ C*(1+‖z‖)) :
    ∃ B : ℝ, 0 ≤ B ∧ (∀ N : ℕ, klDiv (A.particlePositiveLaw N) (prodLaw f N) ≤ ENNReal.ofReal ((N:ℝ)*B)) ∧
      ∀ δ : ℝ, 0 < δ → ∀ᶠ N in atTop, ∀ hN : k ≤ N,
        klDiv (margLE k hN (A.particlePositiveLaw N)) (prodLaw f k) ≤ ENNReal.ofReal (ε+δ) := by
  let W := PacketParams d A.L × Bool
  let π : Measure W := A.π.prod fairBool
  have hπ₀ := A.hπ
  have hb : IsProbabilityMeasure fairBool :=
    ProbabilityTheory.isProbabilityMeasure_uniformOn finite_univ univ_nonempty
  have hπ : IsProbabilityMeasure π := inferInstanceAs (IsProbabilityMeasure (A.π.prod fairBool))
  let g := gBr hd A.sol A.h
  let P (N : ℕ) (w : W) := A.positiveEndLaw w N
  have hPm (N : ℕ) : Measurable (P N) := A.positiveEndLaw_measurable hs hsd hG N
  have hP (N : ℕ) (w : W) : IsProbabilityMeasure (P N w) := A.positiveEndLaw_prob hs hsd hGP N w
  have hPs (N : ℕ) (w : W) : IsSymmetric (P N w) := A.positiveEndLaw_symmetric hs hsd hGP N w
  have hP₀ (N : ℕ) (w : W) : klDiv (P N w) (prodLaw f N) ≠ ⊤ :=
    A.positiveEndLaw_kl_finite hs hsd hG hGK hGP hf hfc hfp hC hFlog w N
  let K (N : ℕ) : Kernel W (Config d N) := probKernelOfFamily (P N) (hPm N) (hP N)
  have hK (N : ℕ) : IsMarkovKernel (K N) := probKernelOfFamily_markov (P N) (hPm N) (hP N)
  have hfN (N : ℕ) : IsProbabilityMeasure (prodLaw f N) := LaneE.prodLaw_isProbabilityMeasure hf N
  let E := fun N : ℕ => fun w : W => (N:ℝ≥0∞)⁻¹ * klDiv (P N w) (prodLaw f N)
  let ELimit := fun w : W => klDiv (densMeas (g w)) (densMeas f)
  have hmE (N : ℕ) : Measurable (E N) := measurable_const.mul
    (measurable_kl_kernel_of_ac (K N) (prodLaw f N) (fun w => (klDiv_ne_top_iff.1 (hP₀ N w)).1))
  obtain ⟨B,hB,hBd⟩ := A.positiveEnd_specific_bound hA hs hsd hG hGK hGP hf hfc hfp hC hFlog
  have hLim : ∀ᵐ w ∂π, Tendsto (fun N => E N w) atTop (𝓝 (ELimit w)) :=
    A.ae_positiveEnd_entropy_limit hA hs hsd hPOC hG hGK hGP hf hfc hfp hC hFlog
  have hEL : ∀ᵐ w ∂π, ELimit w ≤ ENNReal.ofReal B := by
    filter_upwards [hLim,hBd] with w hw hB
    exact le_of_tendsto' hw hB
  have hEF : (∫⁻ w, ELimit w ∂π) ≠ ⊤ := by
    have h := lintegral_mono_ae hEL
    rw [lintegral_const,measure_univ,mul_one] at h
    exact (h.trans_lt ENNReal.ofReal_lt_top).ne
  have hAvg : Tendsto (fun N => ∫⁻ w, E N w ∂π) atTop (𝓝 (∫⁻ w, ELimit w ∂π)) :=
    tendsto_lintegral_of_dominated_convergence (fun _ => ENNReal.ofReal B) hmE
      (fun N => hBd.mono fun _ h => h N) (by simp) hLim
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
  have hπL : Tendsto (fun n : ℕ => ∫ w, |(π.rnDeriv π w).toReal-1| ∂π) atTop (𝓝 0) := by
    have he : (∫ w, |(π.rnDeriv π w).toReal-1| ∂π) = 0 := by
      rw [integral_congr_ae ((Measure.rnDeriv_self π).mono (fun w hw => by
        rw [hw,ENNReal.toReal_one,sub_self,abs_zero])),integral_zero]
    rw [he]
    exact tendsto_const_nhds
  have hPoint := A.ae_positiveEnd_first_tendsto hs hsd hPOC hG hGK hGP
  have hPoint' : ∀ᵐ w ∂π, IsProbDensity (g w) ∧ ELimit w ≠ ⊤ ∧
      (∀ ψ : Phase d →ᵇ ℝ, Tendsto (fun N : ℕ => if hn : 0<N then
        ∫ z, ψ z ∂(P N w).map (Function.eval ⟨0,hn⟩) else 0) atTop (𝓝 (∫ z, ψ z ∂densMeas (g w)))) ∧
      Tendsto (fun N => E N w) atTop (𝓝 (ELimit w)) := by
    filter_upwards [hBranch,hEL,hPoint,hLim] with w h1 h2 h3 h4
    exact ⟨h1,(h2.trans_lt ENNReal.ofReal_lt_top).ne,h3,h4⟩
  have hBound := fixedBlock_mixture_entropy_limit hf hk π (fun _ => π) κ κn
    (fun _ => Measure.AbsolutelyContinuous.rfl) hπL hPs (fun _ _ => rfl) hκR hPoint' hAvg hEF
  have hκEq : (π ⊗ₘ κ).snd = mixtureProduct π g k := by
    rw [Measure.snd_compProd]
    exact Measure.bind_congr_right hκR
  rw [hκEq] at hBound
  refine ⟨B,hB,?_,?_⟩
  · intro N
    have hQn : IsProbabilityMeasure (prodLaw f N) := hfN N
    have hKn : IsMarkovKernel (K N) := hK N
    have hEq : (π ⊗ₘ K N).snd = A.particlePositiveLaw N := by
      rw [Measure.snd_compProd]
      exact A.positiveEnd_bind_eq hs hsd hG hGP N
    rw [← hEq]
    have ht : ∀ᵐ w ∂π, klDiv (K N w) (prodLaw f N) ≤ ENNReal.ofReal ((N:ℝ)*B) := by
      filter_upwards [hBd] with w hw
      by_cases hN : 0 < N
      · have h0 : (N:ℝ≥0∞) ≠ 0 := by exact_mod_cast hN.ne'
        have hh := mul_le_mul_right (hw N) (N:ℝ≥0∞)
        change (N:ℝ≥0∞)*((N:ℝ≥0∞)⁻¹ * klDiv (P N w) (prodLaw f N)) ≤ _ at hh
        rw [← mul_assoc,ENNReal.mul_inv_cancel h0 (ENNReal.natCast_ne_top _),one_mul] at hh
        rw [ENNReal.ofReal_mul (Nat.cast_nonneg _),ENNReal.ofReal_natCast]
        exact hh
      · have hn : N = 0 := by omega
        subst N
        have hPhi : K 0 w = prodLaw f 0 := by
          have hsub : ∀ E : Config d 0 → Config d 0, E = id := fun E => funext fun _ => Subsingleton.elim _ _
          change A.positiveEndLaw w 0 = _
          unfold CompactStage.positiveEndLaw
          rw [hsub (branchConfig hd w.2 0),hsub (endFlow d 0 s (branchTime A.h w.2))]
          simp only [Measure.map_id]
          unfold prodLaw
          exact congrArg Measure.pi (funext fun j : Fin 0 => Fin.elim0 j)
        simp only [hPhi,klDiv_self,Nat.cast_zero,zero_mul,ENNReal.ofReal_zero,le_refl]
    have hKL := klDiv_joint_le_conditional_average π (K N) (prodLaw f N) ht
    rw [lintegral_const,measure_univ,mul_one] at hKL
    have hM := klDiv_map_le (π ⊗ₘ K N) (π.prod (prodLaw f N)) measurable_snd
    rw [← Measure.snd,← Measure.snd,Measure.snd_prod] at hM
    exact hM.trans hKL
  · intro δ hδ
    have hε' : 0 ≤ ε := (A.hpos.trans A.hsmall).le
    have he : ENNReal.ofReal ε < ENNReal.ofReal (ε+δ) :=
      (ENNReal.ofReal_lt_ofReal_iff (by linarith : 0 < ε+δ)).2 (by linarith)
    have heB := (hBound.trans A.hblock).trans_lt he
    have hEv := eventually_lt_of_limsup_lt heB
    filter_upwards [eventually_ge_atTop k,hEv] with N hn hN hkn
    have hEq : (π ⊗ₘ κn N).snd = margLE k hkn (A.particlePositiveLaw N) := by
      rw [Measure.snd_compProd,← A.positiveEnd_bind_eq hs hsd hG hGP N]
      change π.bind (fun w => fixedBlockLaw (k:=k) f (fun n => P n w) N) = margLE k hkn (π.bind (P N))
      simp only [fixedBlockLaw,dite_eq_left hkn]
      exact fixedBlockLaw_bind_of_ge hkn π (hPm N)
    rw [← hEq]
    exact hN.le

end KineticRiesz.Impl.LaneH.SlowUltra
