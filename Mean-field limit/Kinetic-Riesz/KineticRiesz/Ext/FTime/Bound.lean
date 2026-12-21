module
public import KineticRiesz.Ext.FTime.ModeIntegral
public import KineticRiesz.Ext.FTime.Transfer

/-! Uniform path modulus in probability from product-law Fourier estimates. -/
set_option autoImplicit false
@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set BesselPotentialSpace FourierTransform
open KineticRiesz.Impl.LaneE.Criterion
open scoped ENNReal NNReal
namespace KineticRiesz.Pro.Fluct
open KineticRiesz.Fluct

variable {d N k : ℕ} {q : ℝ} {K : Pos d → Pos d} {w f₀ : Phase d → ℝ}
  {T : ℝ≥0} {f : ℝ → Phase d → ℝ} {Φ : ℝ → Phase d → Phase d}

theorem fourier_tight (hd : 2 ≤ d) (hK2 : ContDiffOn ℝ 2 K {0}ᶜ)
    {s CK : ℝ} (hs : 0 ≤ s) (hKb : KernelBounds s CK K) (hr : EqRange d s)
    (hw : IsAdmissibleWeight w) (hf : IsLengthAdmissible w f₀)
    (hT0 : 0 < T) (hT : (T : ℝ≥0∞) < vlasovTStar K w f₀)
    {Q : (N : ℕ) → Measure (Config d N)} [∀ N, IsProbabilityMeasure (Q N)]
    (hQ : ContiguousTo Q (prodLaw f₀))
    (hsol : IsWeightedCharSol K w f₀ T f Φ)
    (hq : (d:ℝ) < q) (hk : 3 ≤ k) (hqk : (d:ℝ) < q - 3/(k:ℝ))
    (Y D : (N : ℕ) → ℝ → Config d N → PhaseE d → ℂ)
    (hy : ∀ N, Measurable (fun p : ℝ × Config d N × PhaseE d => Y N p.1 p.2.1 p.2.2))
    (hm : ∀ N, Measurable (fun p : ℝ × Config d N × PhaseE d => D N p.1 p.2.1 p.2.2))
    (hcost : ∃ M : ℝ, 0 ≤ M ∧ ∀ N, 2 ≤ N → ∀ t ∈ Icc (0:ℝ) T, ∀ ξ,
      (∫⁻ Z, ENNReal.ofReal (scalarCost k (1+‖ξ‖^2) (Y N t Z ξ) (D N t Z ξ))
         ∂prodLaw (f t) N) ≤ ENNReal.ofReal M)
    (hderiv : ∀ N, 2 ≤ N → ∀ Z : Config d N,
      SurvivesUniquelyOn (newtonField K) T Z → ∀ ξ, ∀ t : Icc (0:ℝ) T,
      HasDerivWithinAt (fun r => Y N r (particlePath (newtonField K) T Z (clampT T r)) ξ)
        (D N t (particlePath (newtonField K) T Z t) ξ) (Icc (0:ℝ) T) t)
    (hfourier : ∀ N, 2 ≤ N → ∀ Z : Config d N,
      SurvivesUniquelyOn (newtonField K) T Z → ∀ t : Icc (0:ℝ) T,
      𝓕 (zeta hq hf hsol N Z t).toLp =ᵐ[volume] fun ξ =>
        Y N t (particlePath (newtonField K) T Z t) ξ * (decay q ξ : ℂ))
    (ε : ℝ≥0∞) (hε : 0 < ε) :
    ∃ L : ℝ, ∀ᶠ N in atTop, Q N {Z | ¬ ∀ t s, dist (zeta hq hf hsol N Z t)
      (zeta hq hf hsol N Z s) ^ 2 ≤ L * |(t:ℝ)-s|^((2/7)/(k:ℝ))} ≤ ε := by
  obtain ⟨M,_,hcost⟩ := hcost
  let C := fun (N : ℕ) (p : ℝ × Config d N) => integratedCost q k
    (Y N p.1 p.2) (D N p.1 p.2)
  have hC (N : ℕ) : Measurable (C N) :=
    integratedCost_measurable (Y := fun p : ℝ × Config d N => Y N p.1 p.2)
      (D := fun p : ℝ × Config d N => D N p.1 p.2) q k
      ((hy N).comp ((measurable_fst.fst).prodMk (measurable_fst.snd.prodMk measurable_snd)))
      ((hm N).comp ((measurable_fst.fst).prodMk (measurable_fst.snd.prodMk measurable_snd)))
  let B := ENNReal.ofReal M * ∫⁻ ξ : PhaseE d, ENNReal.ofReal (decay (q-3/(k:ℝ)) ξ ^ 2)
  have hB : B ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top (shifted_cost_integrable hqk)
  have hct : ∀ᶠ N in atTop, (∫⁻ t in Icc (0:ℝ) T,
      ∫⁻ Z, C N (t,Z) ∂prodLaw (f t) N) ≤ B * volume (Icc (0:ℝ) T) := by
    filter_upwards [eventually_ge_atTop 2] with N hN
    rw [← setLIntegral_const]
    refine lintegral_mono_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    haveI : IsProbabilityMeasure (densMeas (f t)) :=
      KineticRiesz.Impl.LaneC.ShiftsAux.isProbabilityMeasure_densAt hf hsol ht
    haveI : IsProbabilityMeasure (prodLaw (f t) N) := by unfold prodLaw; infer_instance
    exact integratedCost_bound q k (Y := Y N t) (D := D N t)
      ((hy N).comp (measurable_const.prodMk measurable_id))
      ((hm N).comp (measurable_const.prodMk measurable_id)) (hcost N hN t ht)
  obtain ⟨A,hA,hbound⟩ := transfer_tight hd hK2 hs hKb hr hw hf hT0 hT hQ hsol C hC
    (ENNReal.mul_ne_top hB measure_Icc_lt_top.ne) hct ε hε
  refine ⟨4 * (1/(T:ℝ)+(k:ℝ)+1) * A, ?_⟩
  filter_upwards [eventually_ge_atTop 2,hbound] with N hN hb
  refine le_trans (measure_mono ?_) hb
  intro Z hZ
  simp only [mem_ofPred_eq] at hZ ⊢
  by_contra! h
  apply hZ
  classical
  by_cases hS : SurvivesUniquelyOn (newtonField K) T Z
  · let P := fun t => particlePath (newtonField K) T Z (clampT T t)
    let U := fun t => Y N t (P t)
    let V := fun t => D N t (P t)
    have hp : Measurable P := (particle_clamp_continuous K T Z).measurable
    have hproj (t : Icc (0:ℝ) T) :
        P t = particlePath (newtonField K) T Z t := by
      simp only [P,KineticRiesz.Fluct.clampT]
      rw [projIcc_of_mem (show (0:ℝ) ≤ T from T.2) t.2]
    have hU : Measurable (Function.uncurry U) :=
      (hy N).comp (measurable_fst.prodMk ((hp.comp measurable_fst).prodMk measurable_snd))
    have hV : Measurable (Function.uncurry V) :=
      (hm N).comp (measurable_fst.prodMk ((hp.comp measurable_fst).prodMk measurable_snd))
    have hD (ξ : PhaseE d) (t : ℝ) (ht : t ∈ Icc (0:ℝ) T) :
        HasDerivWithinAt (fun r => U r ξ) (V t ξ) (Icc (0:ℝ) T) t := by
      change HasDerivWithinAt (fun r => U r ξ) (D N t (P (⟨t,ht⟩ : Icc (0:ℝ) T)) ξ) _ t
      rw [hproj]
      exact hderiv N hN Z hS ξ ⟨t,ht⟩
    refine fourier_modulus (Y := U) (D := V) hk (show 0 < (T:ℝ) from hT0) hA
      (fun ξ t ht => (hD ξ t ht).continuousWithinAt)
      (fun ξ t ht => (hD ξ t (Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2))
      hU hV (fun t => zeta hq hf hsol N Z t) ?_ h
    intro t
    simp only [U,hproj]
    exact hfourier N hN Z hS t
  intro t s
  have hz (u : Icc (0:ℝ) T) : zeta hq hf hsol N Z u = 0 := by
    simp only [zeta,ContinuousMap.coe_mk,hS,if_false]
  rw [hz,hz,dist_self,zero_pow (by decide : 2 ≠ 0)]
  positivity

#print axioms fourier_tight
end KineticRiesz.Pro.Fluct
