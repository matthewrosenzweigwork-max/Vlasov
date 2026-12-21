module
public import KineticRiesz.Impl.LaneC.LemFieldderA2T2
public import KineticRiesz.Pro.MainPCombo
public import KineticRiesz.Pro.MainPMeas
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

variable {X : Type*} [MeasurableSpace X] {U : X → ℝ} {Z : X → Config d N}

theorem dir_meas (hd : 2 ≤ d) (hK2 : ContDiffOn ℝ 2 K {0}ᶜ)
    {s CK : ℝ} (hs : 0 ≤ s) (hKb : KernelBounds s CK K) (hr : EqRange d s)
    (hw : IsAdmissibleWeight w) (hsol : IsWeightedCharSol K w f₀ T f Φ)
    (hZ : IsVlasovTwoTimeFlowOn K T (fun t : Icc (0 : ℝ) T => f t) Zf)
    (hf₀ : IsLengthAdmissible w f₀) (hχ : IsRadialCutoff χ) (hr₀ : 0 < r₀) (hM : 0 < M) (δ α h : ℝ) (ht : t ∈ Icc (0:ℝ) T) (i j : Fin N)
    (hu : Measurable U) (hz : Measurable Z) (hU : ∀ x, U x ∈ Icc (0:ℝ) T) :
    Measurable fun x => forceDir K χ r₀ M δ α h f Zf i j t (U x) (Z x) (DeltaK K (f t) (Z x)) := by
  have hΔ := fun i : Fin N => (delta_meas hd hK2 hs hKb hr hw hsol ht i).comp hz
  have hJ := (jac_family hd hK2 hs hKb hr hw hsol hZ).cont.measurable.comp
    ((hu.prodMk (show Measurable fun _ : X => t from measurable_const)).prodMk
      ((measurable_pi_apply i).comp hz))
  have hD := Finset.measurable_sum Finset.univ fun k => fun _ =>
    measurable_clm_apply (v_meas hd hK2 hs hKb hr hw hsol hZ hf₀ hχ hr₀ hM δ α h ht i j k hu hz hU) (hΔ k)
  exact (measurable_clm_apply hJ (hΔ i)).add (((show Measurable fun _ : X => t from measurable_const).sub hu).smul hD)

theorem err_meas (hd : 2 ≤ d) (hK2 : ContDiffOn ℝ 2 K {0}ᶜ)
    {s CK : ℝ} (hs : 0 ≤ s) (hKb : KernelBounds s CK K) (hr : EqRange d s)
    (hw : IsAdmissibleWeight w) (hsol : IsWeightedCharSol K w f₀ T f Φ)
    (hZ : IsVlasovTwoTimeFlowOn K T (fun t : Icc (0 : ℝ) T => f t) Zf)
    (hf₀ : IsLengthAdmissible w f₀) (hχ : IsRadialCutoff χ) (hr₀ : 0 < r₀) (hM : 0 < M)
    {Ca : ℝ} (ha₀ : IsLengthWitness w f₀ a₀ Ca)
    (hT : ENNReal.ofReal T < vlasovTStar K w f₀)
    (hψ : IsScoreCutoff ψ) (hrpos : 0 < r) (hb : b ∈ Ioc (0:ℝ) 1) (δ α h : ℝ) (ht : t ∈ Icc (0:ℝ) T) (i j : Fin N)
    (hu : Measurable U) (hz : Measurable Z) (hU : ∀ x, U x ∈ Icc (0:ℝ) T) :
    Measurable fun x => err K χ ψ r₀ M δ α r b h f a₀ Zf i j t (U x) (Z x) := by
  unfold err spaceTerm
  have H := hu.prodMk hz
  have hX (i j : Fin N) : Measurable fun x =>
      shifted K χ r₀ M δ α h f Zf t i j (U x) (t,Z x) :=
    (shifted_fam hd hK2 hs hKb hr hw hsol hZ hf₀ hχ hr₀ hM δ α h t i j).cont.measurable.comp
      (hu.prodMk ((show Measurable fun _ : X => t from measurable_const).prodMk hz))
  have hG := (Kr_contDiff hχ hK2 hrpos).continuous.measurable.comp
    ((hX i j).sub (hX j i))
  have hG' := ((Kr_contDiff hχ hK2 hrpos).continuous_fderiv (by norm_num)).measurable.comp
    ((hX i j).sub (hX j i))
  have hσ := (st_fam hd hK2 hs hKb hr hw hsol hZ hf₀ ha₀ hT hψ hb i t).cont
  have hσ' := (measurable_fderiv_with_param ℝ (f:=st ψ b a₀ f Zf i t) hσ).comp H
  have hΔ : Measurable fun x => stepV (DeltaK K (f t) (Z x)) := Measurable.of_eval fun k =>
    measurable_const.prodMk ((delta_meas hd hK2 hs hKb hr hw hsol ht k).comp hz)
  have hscore : Measurable fun x => fderiv ℝ (st ψ b a₀ f Zf i t (U x)) (Z x) (stepV (DeltaK K (f t) (Z x))) :=
    (continuous_fst.clm_apply continuous_snd).measurable.comp (hσ'.prodMk hΔ)
  have hdir (i j : Fin N) := dir_meas (Z:=Z) (U:=U) (N:=N) hd hK2 hs hKb hr hw hsol hZ hf₀ hχ hr₀ hM δ α h ht i j
  have htmeas := (timeTerm_cont hd hK2 hs hKb hr hw hsol hZ hf₀ hχ hr₀ hM ha₀ hT hψ hrpos hb δ α h i j t).measurable.comp H
  have hL := (show Continuous fun p : Pos d × Pos d => inner ℝ p.1 p.2 from
    continuous_fst.inner continuous_snd).measurable
  refine Measurable.add htmeas (Measurable.add ?_ ?_)
  · have h1 := hL.comp ((hσ.measurable.comp H).prodMk
      (measurable_clm_apply hG' ((hdir i j hu hz hU).sub (hdir j i hu hz hU))))
    exact h1
  have h2 := hL.comp (hscore.prodMk hG)
  exact h2

#print axioms err_meas
end Fine
end KineticRiesz.Pro.MainC
