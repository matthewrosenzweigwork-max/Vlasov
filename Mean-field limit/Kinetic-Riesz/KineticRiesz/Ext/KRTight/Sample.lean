module
public import KineticRiesz.Ext.KRTight.CutUniform
public import KineticRiesz.Ext.KRTagged.PairLaw
public import KineticRiesz.Ext.KRTag.Label
public import KineticRiesz.Impl.LaneE.CriterionNormalizationTV
set_option autoImplicit false
@[expose] public section
noncomputable section
open MeasureTheory Filter Set Topology SchwartzMap
open scoped ENNReal NNReal
namespace KineticRiesz.Pro.Tagged
open KineticRiesz.Fluct KineticRiesz.Pro.Fluct
variable {d m N : ℕ} {q : ℝ} {T : ℝ≥0}
  {ψ : Phase d → ℝ} {K : Pos d → Pos d} {χ : Pos d → ℝ}
  {Kl : ℕ → Pos d → Pos d} {φ : ℕ → ℝ → Pos d → Fin d → 𝓢(PhaseE d, ℂ)}
  {f : ℝ → Phase d → ℝ}

open KineticRiesz.Impl.LaneE.Criterion
theorem sample_replacement (hd : 2 ≤ d) (hK2 : ContDiffOn ℝ 2 K {0}ᶜ)
    {s CK : ℝ} (hs : 0 ≤ s) (hKb : KernelBounds s CK K)
    (hr : EqRange d s) {w f₀ : Phase d → ℝ} (hw : IsAdmissibleWeight w)
    (hf : IsLengthAdmissible w f₀) (hT0 : 0 < T) (hT : (T : ℝ≥0∞) < vlasovTStar K w f₀)
    {Φ : ℝ → Phase d → Phase d} (hsol : IsWeightedCharSol K w f₀ T f Φ)
    {Zf : Icc (0:ℝ) T → Icc (0:ℝ) T → Phase d → Phase d}
    (hZ : IsVlasovTwoTimeFlowOn K T (fun t => f t) Zf)
    {k : ℕ} (i : Fin k) (tν : Fin m → ℝ)
    {ζN : (n : ℕ) → Config d (k+n) → C(Icc (0:ℝ) T,Hq d q)}
    (hζ : ∀ n Z t ξ, ((ζN n Z t : Hq d q) : 𝓢'(PhaseE d,ℂ)) ξ =
      empFluct K f T (k+n) Z t ξ)
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {W : Ω → Config d k × C(Icc (0:ℝ) T,Hq d q)}
    (hjoint : letI := fun n => LaneE.prodLaw_isProbabilityMeasure hf.1 (k+n)
      TendstoInDistribution (fun n Z => ((fun j => Z (Fin.castAdd n j)),ζN n Z))
        atTop W (fun n => prodLaw f₀ (k+n)) P)
    (hψ : IsPhaseCutoff ψ) (hl : IsSmoothTruncation K χ Kl)
    (hφ : IsTestFamily ψ Kl φ) (j : ℕ) {R : ℝ} (hR : 0 < R) :
    let hc := LaneE.linBackward_flow_continuous hd hK2 hs hKb hr hw hf hT hsol hZ
    ∀ ε > (0:ℝ), Tendsto (fun n => prodLaw f₀ (k+n)
      {Z | ε ≤ dist (taggedImpulse hc hψ hl hφ j hR tν (Z (Fin.castAdd n i),ζN n Z))
        (JCutN K (Kl j) ψ R f T tν Z (Fin.castAdd n i))}) atTop (𝓝 0) := by
  intro hc ε hε
  haveI := fun n => LaneE.prodLaw_isProbabilityMeasure hf.1 (k+n)
  have hf' (t : Icc (0:ℝ) T) : IsProbDensity (f t) :=
    isProbDensity_of_continuous (hsol.regular t t.2).1.continuous (hsol.nonneg t t.2)
      (isProbabilityMeasure_densMeas_sol hf hsol t.2)
  let X (n : ℕ) (Z : Config d (k+n)) := (Z (Fin.castAdd n i), ζN n Z)
  have hX := hjoint.continuous_comp
    (show Continuous (fun z : Config d k × C(Icc (0:ℝ) T,Hq d q) => (z.1 i,z.2)) from
      ((continuous_apply i).comp continuous_fst).prodMk continuous_snd)
  have ht : IsTightMeasureSet (range fun n => (prodLaw f₀ (k+n)).map (X n)) :=
    tight_of_weak hX
  apply ENNReal.tendsto_atTop_zero.mpr
  intro δ hδ
  have hδ2 : 0 < δ/2 := ENNReal.div_pos hδ.ne' (by norm_num)
  obtain ⟨A,hA,hA'⟩ := isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mp ht _ hδ2
  obtain ⟨b,hb,hb'⟩ := sample_estimate hc hψ hl hφ j hR tν hA hε hf'
  have hp := tagged_position_limit hd hK2 hs hKb hr hw hf hT0 hT hsol hZ i b hb
  have hsub : Tendsto (fun n => k+n) atTop atTop :=
    tendsto_atTop_mono (fun n => Nat.le_add_left n k) tendsto_id
  apply eventually_atTop.mp
  filter_upwards [hp.eventually (gt_mem_nhds hδ2),hsub.eventually hb'] with n hn hn'
  have hA₀ := hA' _ (mem_range_self n)
  have hm : AEMeasurable (X n) (prodLaw f₀ (k+n)) := hX.forall_aemeasurable n
  rw [Measure.map_apply_of_aemeasurable hm hA.isClosed.measurableSet.compl] at hA₀
  refine (measure_mono (t := (X n ⁻¹' Aᶜ) ∪
    {Z | ∃ t : Icc (0:ℝ) T, b ≤ dist (particlePath (newtonField K) T Z t (Fin.castAdd n i)).1
      (Zf t ⟨0,le_rfl,T.2⟩ (Z (Fin.castAdd n i))).1}) ?_).trans
    ((measure_union_le _ _).trans ((add_le_add hA₀ hn.le).trans (ENNReal.add_halves δ).le))
  intro Z hbad
  by_cases hz : X n Z ∈ A
  · right
    by_contra hh
    exact (not_lt.mpr hbad) (hn' Z (Fin.castAdd n i) (ζN n Z) (hζ n Z) hz
      (fun t => lt_of_not_ge (fun h => hh ⟨t,h⟩)))
  exact Or.inl hz

#print axioms sample_replacement
end KineticRiesz.Pro.Tagged
