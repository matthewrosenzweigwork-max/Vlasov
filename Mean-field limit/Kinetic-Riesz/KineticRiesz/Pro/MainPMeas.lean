module
public import KineticRiesz.Frozen.LaneC.Sec2.DeltaK
public import KineticRiesz.Pro.MainPScore
set_option autoImplicit false
@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal
namespace KineticRiesz.Pro.MainC
open KineticRiesz.LaneC.Sec2 KineticRiesz.Impl.LaneC.LemPairAux
open KineticRiesz.Impl.LaneB.Vacuum KineticRiesz.Impl.LaneC.LemFieldderAux
open KineticRiesz.Exponents
variable {d N : ℕ} {K : Pos d → Pos d} {w f₀ : Phase d → ℝ}
    {f : ℝ → Phase d → ℝ} {Φ : ℝ → Phase d → Phase d}
    {χ : Pos d → ℝ} {a₀ : Phase d → ℝ} {ψ : ℝ → ℝ}
    {r₀ M δ α r b h t u : ℝ} {T : ℝ≥0}
    {Zf : Icc (0 : ℝ) T → Icc (0 : ℝ) T → Phase d → Phase d}

namespace Fine
open KineticRiesz.Impl.LaneC.PropGradientAux

theorem delta_meas (hd : 2 ≤ d) (hK2 : ContDiffOn ℝ 2 K {0}ᶜ)
    {s CK : ℝ} (hs : 0 ≤ s) (hKb : KernelBounds s CK K) (hr : EqRange d s)
    (hw : IsAdmissibleWeight w) (hsol : IsWeightedCharSol K w f₀ T f Φ)
    (ht : t ∈ Icc (0:ℝ) T) (i : Fin N) :
    Measurable fun z : Config d N => DeltaK K (f t) z i := by
  obtain ⟨_,hc⟩ := KineticRiesz.Impl.LaneA.ForceC1.forceC1 hd hK2 hs hKb hr hw hsol
  have hK := measurable_of_continuousOn_compl_singleton 0 hK2.continuousOn
  have hF := (hc t ht).1.continuous.measurable
  have hp (k : Fin N) : Measurable fun z : Config d N => (z k).1 := (measurable_pi_apply k).fst
  unfold DeltaK
  exact (show Measurable (fun _ : Config d N => ((N:ℝ)-1)⁻¹) from measurable_const).smul (Finset.measurable_sum (Finset.univ.filter (fun j : Fin N => j ≠ i)) fun j _ =>
    (hK.comp ((hp i).sub (hp j))).sub (hF.comp (hp i)))

variable {X : Type*} [MeasurableSpace X] {U : X → ℝ} {Z : X → Config d N}

theorem v_meas (hd : 2 ≤ d) (hK2 : ContDiffOn ℝ 2 K {0}ᶜ)
    {s CK : ℝ} (hs : 0 ≤ s) (hKb : KernelBounds s CK K) (hr : EqRange d s)
    (hw : IsAdmissibleWeight w) (hsol : IsWeightedCharSol K w f₀ T f Φ)
    (hZ : IsVlasovTwoTimeFlowOn K T (fun t : Icc (0 : ℝ) T => f t) Zf)
    (hf₀ : IsLengthAdmissible w f₀) (hχ : IsRadialCutoff χ) (hr₀ : 0 < r₀) (hM : 0 < M) (δ α h : ℝ) (ht : t ∈ Icc (0:ℝ) T) (i j k : Fin N)
    (hu : Measurable U) (hz : Measurable Z) (hU : ∀ x, U x ∈ Icc (0:ℝ) T) :
    Measurable fun x =>
      vDeriv (scaled K χ r₀ M δ α h f Zf i j t (U x)) (Z x) k := by
  obtain ⟨E,hE,hℰ⟩ := Eshift_eq_continuous hd hs hK2 hKb hr hχ hw hf₀ hsol hZ hr₀ hM
    δ h α Finset.univ i j ht
  let g (p : ℝ × ℝ × Config d N) (v : Pos d) :=
    p.1 • E (p.2.1, Function.update p.2.2 k ((p.2.2 k).1,v))
  have hg : Continuous (Function.uncurry g) := by
    unfold Function.uncurry g
    refine continuous_fst.fst.smul (hE.comp (continuous_fst.snd.fst.prodMk ?_))
    refine continuous_pi fun l => ?_
    by_cases h : l = k
    · subst l; simp only [Function.update_self]; fun_prop
    · simp only [Function.update_of_ne h]; fun_prop
  have hm := measurable_fderiv_with_param ℝ (f:=g) hg
  have hv := hm.comp ((((show Measurable (fun _ : X => t) from measurable_const).sub hu).inv.prodMk (hu.prodMk hz)).prodMk
    (((measurable_pi_apply k).comp hz).snd))
  convert hv using 1
  funext x
  simp only [Function.comp_apply,g,vDeriv,scaled,Pi.inv_apply,Pi.sub_apply,hℰ _ (hU x)]

#print axioms delta_meas
#print axioms v_meas
end Fine
end KineticRiesz.Pro.MainC
