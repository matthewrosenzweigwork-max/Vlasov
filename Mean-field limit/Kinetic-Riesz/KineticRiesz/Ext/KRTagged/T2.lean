module
public import KineticRiesz.Ext.KRTagged.Indep
public import KineticRiesz.Ext.KRTight.Permutation
public import KineticRiesz.Ext.KRTag.DevN
public import KineticRiesz.Frozen.LaneE.BorelSpaceTagSpace
public import KineticRiesz.Frozen.LaneE.SecondCountableTagSpace

/-! T2 of line 3472 for every joint weak limit, including subsequential limits. -/
set_option autoImplicit false
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Set SchwartzMap BesselPotentialSpace
open scoped NNReal ENNReal

namespace KineticRiesz.Pro.Tagged
open KineticRiesz.Fluct KineticRiesz.Pro.Fluct
variable {d k m : ℕ} {K : Pos d → Pos d} {s CK : ℝ}
  {w f₀ : Phase d → ℝ} {q : ℝ} {T : ℝ≥0}
  {f : ℝ → Phase d → ℝ} {Φ : ℝ → Phase d → Phase d}
  {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

theorem tagged_independence (hK2 : ContDiffOn ℝ 2 K {0}ᶜ)
    (hs : 0 ≤ s) (hKb : KernelBounds s CK K) (hf : IsLengthAdmissible w f₀)
    (hsol : IsWeightedCharSol K w f₀ T f Φ) (hq : (d:ℝ) < q)
    {ζN : (n : ℕ) → Config d (k+n) → C(Icc (0:ℝ) T, Hq d q)}
    (hζ : ∀ n Z t φ, ((ζN n Z t : Hq d q) : 𝓢'(PhaseE d, ℂ)) φ =
      empFluct K f T (k+n) Z t φ)
    {dev : (n : ℕ) → Config d (k+n) → Fin k → TagSpace d T m}
    {Z0 : Ω → Fin k → Phase d} {ζ : Ω → C(Icc (0:ℝ) T, Hq d q)}
    {ab : Ω → Fin k → TagSpace d T m}
    {l : Filter ℕ} [l.NeBot] (hl : l ≤ atTop)
    (hT1 : letI := fun n => LaneE.prodLaw_isProbabilityMeasure hf.1 (k+n)
      TendstoInDistribution (fun n Z => ((fun i => Z (Fin.castAdd n i)), ζN n Z, dev n Z)) l
        (fun ω => (Z0 ω, ζ ω, ab ω)) (fun n => prodLaw f₀ (k+n)) P) :
    IndepFun ζ Z0 P := by
  have he : ζN = fun n => zeta hq hf hsol (k+n) := by
    obtain ⟨ψ,hψ⟩ := exists_dense_schwartz d
    funext n Z
    refine ContinuousMap.ext fun t => hq_eq_of_pairing ψ hψ _ _ fun j => ?_
    rw [KineticRiesz.Fluct.pairing, KineticRiesz.Fluct.pairing, hζ, zeta_distr]
  subst ζN
  haveI := fun n => LaneE.prodLaw_isProbabilityMeasure hf.1 (k+n)
  refine indep_of_symmetric hf.1 (Y := fun n => zeta hq hf hsol (k+n))
    (fun n => zeta_measurable hq hf hsol hK2 hKb hs (k+n))
    (fun n => zeta_perm_of_pairing (zeta_distr hq hf hsol) (k+n)) hl ?_
  exact hT1.continuous_comp (continuous_fst.prodMk (continuous_fst.comp continuous_snd))

#print axioms tagged_independence
#check tagged_independence
end KineticRiesz.Pro.Tagged
