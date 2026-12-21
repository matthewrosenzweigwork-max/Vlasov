module
public import KineticRiesz.Pro.MainCCommon
public import KineticRiesz.Pro.MainCFineSum
public import KineticRiesz.Pro.MainCClipped

/-! Measurability on the closed slab suffices for adding the costs under
the time-dependent product laws. For the material derivative the projection
to the slab is made after evaluating the Fréchet derivative. -/
set_option autoImplicit false
@[expose] public section
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal
namespace KineticRiesz.Pro.MainC
open KineticRiesz.LaneC.Sec2 KineticRiesz.Impl.LaneC.LemPairAux
open KineticRiesz.Impl.LaneB.Vacuum
variable {d N : ℕ} {K : Pos d → Pos d} {w f₀ : Phase d → ℝ}
    {f : ℝ → Phase d → ℝ} {Φ : ℝ → Phase d → Phase d}
    {χ : Pos d → ℝ}

variable {a : ℝ → Phase d → ℝ} {ψ : ℝ → ℝ} {r b R h t : ℝ} {c : Bool}
    {Q : ℝ → Phase d × Phase d → ℝ → Phase d × Phase d}
    {T L LR : ℝ≥0}

variable {M LG : ℝ≥0}


open KineticRiesz.Exponents KineticRiesz.Impl.LaneD.PairParams
open KineticRiesz.Impl.LaneE.Criterion KineticRiesz.Impl.LaneC.LemFieldderAux

open KineticRiesz.Impl.LaneC.ShiftsAux

open KineticRiesz.Impl.LaneB.LemStats

open KineticRiesz.Impl.LaneC.PropGradientAux KineticRiesz.Impl.LaneC.PairFlow
open Metric

variable {s CK e a' c₀ c₁ c₂ κ p ξ γ : ℝ}

variable {Q' : ℕ → ℕ → ℝ → Phase d × Phase d → ℝ → Phase d × Phase d}
    {h₀ C : ℝ} {Cp : ℝ → ℝ} {N₀ i : ℕ}

theorem fluct_meas_on_slab (hd : 2 ≤ d) (hK2 : ContDiffOn ℝ 2 K {0}ᶜ)
    (hs : 0 ≤ s) (hKb : KernelBounds s CK K) (hr : EqRange d s)
    (hw : IsAdmissibleWeight w) (hf₀ : IsLengthAdmissible w f₀)

    (hsol : IsWeightedCharSol K w f₀ T f Φ)
    {Z : Icc (0 : ℝ) T → Icc (0 : ℝ) T → Phase d → Phase d}
    (hZ : IsVlasovTwoTimeFlowOn K T (fun t : Icc (0 : ℝ) T => f t) Z)
    {k : Pos d → Pos d} (hk : Measurable k) :
    Measurable (fun p : ℝ × Phase d × Phase d =>
      fluct k (f (projIcc 0 (T:ℝ) T.2 p.1)) p.2.1 p.2.2) := by
  obtain ⟨L, B, hL, hB⟩ := KineticRiesz.LaneA.weightedCharSol_force_lip_bdd hd hK2 hKb
    (s_lt_of_eqRange hr) hw hsol
  have hc := f_proj_continuous hf₀ hsol hZ hL hB
    (measurable_of_continuousOn_compl_singleton 0 hK2.continuousOn)
  let F := fun t => f (projIcc 0 (T:ℝ) T.2 t)
  have hS : Measurable fun p : ℝ × Phase d => velScore (F p.1) p.2 :=
    velScore_proj_measurable hc fun t ht => (hsol.regular t ht).1.differentiable one_ne_zero
  have hF : Measurable fun p : ℝ × Pos d => vlasovForce k (F p.1) p.2 := by
    have h : Measurable fun p : (ℝ × Pos d) × Phase d =>
        F p.1.1 p.2 • k (p.1.2-p.2.1) :=
      (hc.measurable.comp (by fun_prop : Measurable fun p : (ℝ × Pos d) × Phase d =>
        (p.1.1,p.2))).smul (hk.comp (by fun_prop : Measurable fun p : (ℝ × Pos d) × Phase d => p.1.2-p.2.1))
    exact h.stronglyMeasurable.integral_prod_right'.measurable
  have hM : Measurable fun p : ℝ × Phase d × Phase d => fluct k (F p.1)
      p.2.1 p.2.2 := by
    have he (t : ℝ) := fluct_eq_scoreR (hsol.regular _ (projIcc 0 (T:ℝ) T.2 t).2).1
      (hsol.nonneg _ (projIcc 0 (T:ℝ) T.2 t).2) k
    have h1 : Measurable fun p : ℝ × Phase d × Phase d =>
        k (p.2.1.1-p.2.2.1) :=
      hk.comp (by fun_prop : Measurable fun p : ℝ × Phase d × Phase d => p.2.1.1-p.2.2.1)
    have h2 : Measurable fun p : ℝ × Phase d × Phase d =>
        vlasovForce k (F p.1) p.2.1.1 :=
      hF.comp (by fun_prop : Measurable fun p : ℝ × Phase d × Phase d => (p.1,p.2.1.1))
    have h3 : Measurable fun p : ℝ × Phase d × Phase d => velScore (F p.1) p.2.1 :=
      hS.comp (by fun_prop : Measurable fun p : ℝ × Phase d × Phase d => (p.1,p.2.1))
    have heq : (fun p : ℝ × Phase d × Phase d => fluct k (F p.1)
        p.2.1 p.2.2) = fun p => scoreR k (F p.1) (velScore (F p.1)) p.2.1 p.2.2 := by
      funext p
      exact congrFun (congrFun (he p.1) p.2.1) p.2.2
    rw [heq]
    exact (h1.sub h2).inner h3
  exact hM


theorem add_time_cost (hsol : IsWeightedCharSol K w f₀ T f Φ)
    (hf₀ : IsLengthAdmissible w f₀)
    {U : ℝ → Config d N → ℝ≥0∞}
    (hu : Measurable (fun p : ℝ × Config d N => U (projIcc 0 (T:ℝ) T.2 p.1) p.2))
    (V : ℝ → Config d N → ℝ≥0∞) :
    (∫⁻ t in Icc (0:ℝ) T, ∫⁻ z, U t z + V t z ∂prodLaw (f t) N) =
    (∫⁻ t in Icc (0:ℝ) T, ∫⁻ z, U t z ∂prodLaw (f t) N) +
    (∫⁻ t in Icc (0:ℝ) T, ∫⁻ z, V t z ∂prodLaw (f t) N) := by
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

  have := KineticRiesz.Impl.LaneE.prodLaw_isProbabilityMeasure hf₀.1 N
  let A (t : ℝ) := ∫⁻ z, U (projIcc 0 (T:ℝ) T.2 t) (X t z) ∂prodLaw f₀ N
  have hA : Measurable A := (hu.comp (measurable_fst.prodMk
    (measurable_pi_iff.2 hX))).lintegral_prod_right'
  have he (t : ℝ) (ht : t ∈ Icc (0:ℝ) T) :
      A t = ∫⁻ z, U t z ∂prodLaw (f t) N := by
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

    have hx' : Measurable (X t) := by
      rw [hx]
      exact measurable_pi_iff.2 fun i => hc.comp (measurable_pi_apply i)
    have hU : Measurable (U t) := by
      have h := hu.comp (show Measurable (fun z : Config d N => (t,z)) by fun_prop)
      simpa only [Function.comp_def,hπ] using h
    unfold A
    rw [hπ, ← hmap,lintegral_map hU hx']
  have ha : AEMeasurable (fun t => ∫⁻ z, U t z ∂prodLaw (f t) N)
      (volume.restrict (Icc (0:ℝ) T)) :=
    hA.aemeasurable.congr ((ae_restrict_mem measurableSet_Icc).mono he)
  rw [← lintegral_add_left' ha]
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
  have hπ : (projIcc 0 (T:ℝ) T.2 t : ℝ) = t := congrArg Subtype.val (projIcc_of_mem T.2 ht)
  have hU : Measurable (U t) := by
    have h := hu.comp (show Measurable (fun z : Config d N => (t,z)) by fun_prop)
    simpa only [Function.comp_def,hπ] using h
  exact lintegral_add_left hU _

#print axioms add_time_cost
#print axioms fluct_meas_on_slab
end KineticRiesz.Pro.MainC
