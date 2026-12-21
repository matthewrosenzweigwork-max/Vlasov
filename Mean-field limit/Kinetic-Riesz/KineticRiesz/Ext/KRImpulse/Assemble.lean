module
public import KineticRiesz.Ext.KRImpulse.Deviations
public import KineticRiesz.Ext.KRImpulse.Joint
public import KineticRiesz.Ext.KRT8.Assembly
public import KineticRiesz.Ext.KRTagged.Gaussian
set_option autoImplicit false
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Set SchwartzMap BesselPotentialSpace
open scoped ENNReal NNReal
namespace KineticRiesz.Pro.Tagged
open KineticRiesz.Fluct KineticRiesz.Pro.Fluct
variable {d k m : ℕ} {q : ℝ} {T : ℝ≥0}
  {K : Pos d → Pos d} {f : ℝ → Phase d → ℝ} {f₀ : Phase d → ℝ}
  {Zf : Icc (0:ℝ) T → Icc (0:ℝ) T → Phase d → Phase d}
  {s CK : ℝ} {tν : Fin m → ℝ}
variable {μ : Measure C(Icc (0:ℝ) T, Hq d q)} [IsProbabilityMeasure μ]
  {ζN : (n : ℕ) → Config d (k+n) → C(Icc (0:ℝ) T, Hq d q)}

variable {I : (Config d k × C(Icc (0:ℝ) T, Hq d q)) → (Fin k → VelSpace d T m)} {R : Phase d → VelSpace d T m →L[ℝ] TagSpace d T m} {C : ℝ}

theorem realize_tags (hf : IsProbDensity f₀)
    (hK2 : ContDiffOn ℝ 2 K {0}ᶜ) (hKb : KernelBounds s CK K) (hs : 0 ≤ s)
    (hc : Continuous fun p : Icc (0:ℝ) T × Icc (0:ℝ) T × Phase d => Zf p.1 p.2.1 p.2.2)
    (hX : letI := fun N => LaneE.prodLaw_isProbabilityMeasure hf N
      TendstoInDistribution (fun n Z => (obs k ζN n Z,impulses k K K f T tν n Z)) atTop
        (fun x => (x,I x)) (fun n => prodLaw f₀ (k+n)) ((prodLaw f₀ k).prod μ))
    (hi : KineticRiesz.Pro.T8.AllImpulses K hc tν ((prodLaw f₀ k).prod μ) I)
    (hg : IsGaussian μ) (hm : ∀ L : StrongDual ℝ C(Icc (0:ℝ) T, Hq d q), ∫ x, L x ∂μ = 0)
    (htν : ∀ j, tν j ∈ Icc (0:ℝ) T)
    (hC : 0 ≤ C) (hRm : Measurable (Function.uncurry fun z v => R z v))
    (hR : ∀ z J, (∀ K, ‖R z J - R z K‖ ≤ C * ‖J-K‖) ∧
        (∀ t : Icc (0:ℝ) T, (R z J).1 t = ∫ u in (0:ℝ)..t, ((R z J).2.1 : ℝ → Pos d) u) ∧
        IntervalIntegrable (fun u => tagCoeff K f Zf z u ((R z J).1 (clampT T u))) volume 0 T ∧
        ∀ W, starDist tν (fun t => ∫ u in (0:ℝ)..t,
          tagCoeff K f Zf z u ((R z J).1 (clampT T u))) ((R z J).2 - W) ≤
          (m+1:ℝ≥0∞) * ‖W-J‖ₑ) 
    (ha : ∀ i : Fin k, ∀ ε : ℝ, 0 < ε → Tendsto (fun n => prodLaw f₀ (k+n)
      {Z | ε ≤ ‖devN K hc k tν n Z i - R (Z (Fin.castAdd n i))
        (JN K K f T tν Z (Fin.castAdd n i))‖}) atTop (𝓝 0)) :
    letI := fun N => LaneE.prodLaw_isProbabilityMeasure hf N
    ∃ devN : (n : ℕ) → Config d (k + n) → Fin k → TagSpace d T m,
      (∀ n Z i (t : Icc (0 : ℝ) T), (devN n Z i).1 t =
        open Classical in if SurvivesUniquelyOn (newtonField K) T Z then
          Real.sqrt (k + n : ℕ) • ((particlePath (newtonField K) T Z t (Fin.castAdd n i)).1 -
            (Zf t ⟨0, le_rfl, T.2⟩ (Z (Fin.castAdd n i))).1) else 0) ∧
      (∀ n Z i, ((devN n Z i).2.1 : ℝ → Pos d) =ᵐ[volume.restrict (Icc (0 : ℝ) T)]
        fun t => open Classical in if SurvivesUniquelyOn (newtonField K) T Z then
          Real.sqrt (k + n : ℕ) •
            ((particlePath (newtonField K) T Z (clampT T t) (Fin.castAdd n i)).2 -
              (Zf (clampT T t) ⟨0, le_rfl, T.2⟩ (Z (Fin.castAdd n i))).2) else 0) ∧
      (∀ n Z i ν, (devN n Z i).2.2 ν =
        open Classical in if SurvivesUniquelyOn (newtonField K) T Z then
          Real.sqrt (k + n : ℕ) •
            ((particlePath (newtonField K) T Z (clampT T (tν ν)) (Fin.castAdd n i)).2 -
              (Zf (clampT T (tν ν)) ⟨0, le_rfl, T.2⟩ (Z (Fin.castAdd n i))).2) else 0) ∧
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (Z0 : Ω → Fin k → Phase d) (ζ : Ω → C(Icc (0 : ℝ) T, Hq d q))
      (ab : Ω → Fin k → TagSpace d T m),
      -- T1
      TendstoInDistribution (fun n Z => ((fun i => Z (Fin.castAdd n i)), ζN n Z, devN n Z)) atTop
        (fun ω => (Z0 ω, ζ ω, ab ω)) (fun n => prodLaw f₀ (k + n)) P ∧
      -- T2
      IndepFun ζ Z0 P ∧
      -- T4
      (∀ᵐ ω ∂P, IsGaussian (condDistrib ab Z0 P (Z0 ω)) ∧
        ∀ L : StrongDual ℝ (Fin k → TagSpace d T m), ∫ x, L x ∂(condDistrib ab Z0 P (Z0 ω)) = 0) ∧
      -- T5, first identity
      (∀ᵐ ω ∂P, ∀ i (t : Icc (0 : ℝ) T),
        (ab ω i).1 t = ∫ u in (0 : ℝ)..t, ((ab ω i).2.1 : ℝ → Pos d) u) ∧
      -- T3 + T5, second identity
      ∀ (χ : Pos d → ℝ) (_ : IsRadialCutoff χ) (ψ : Phase d → ℝ) (_ : IsPhaseCutoff ψ)
        (Kl : ℕ → Pos d → Pos d) (_ : IsSmoothTruncation K χ Kl)
        (φ : ℕ → ℝ → Pos d → Fin d → 𝓢(PhaseE d, ℂ)) (_ : IsTestFamily ψ Kl φ) (i : Fin k),
        (∀ n (R : ℝ), 0 < R → ∀ᵐ ω ∂P, IntervalIntegrable (fun u => (WithLp.toLp 2 (fun c =>
            pairing ((ζ ω (clampT T u) : Hq d q) : 𝓢'(PhaseE d, ℂ))
              (φ n R (Zf (clampT T u) ⟨0, le_rfl, T.2⟩ (Z0 ω i)).1 c)) : Pos d))
            volume 0 T) ∧
        (∀ᵐ ω ∂P, IntervalIntegrable (fun u =>
            fderiv ℝ (vlasovForce K (f (clampT T u)))
              (Zf (clampT T u) ⟨0, le_rfl, T.2⟩ (Z0 ω i)).1
              ((ab ω i).1 (clampT T u))) volume 0 T) ∧
        ∃ Y : ℕ → Ω → VelSpace d T m,
          (∀ n, ∀ ε > (0 : ℝ), Tendsto (fun R : ℝ => P {ω | ENNReal.ofReal ε ≤ starDist tν
              (fun t => ∫ u in (0 : ℝ)..t, (WithLp.toLp 2 (fun c =>
                pairing ((ζ ω (clampT T u) : Hq d q) : 𝓢'(PhaseE d, ℂ))
                  (φ n R (Zf (clampT T u) ⟨0, le_rfl, T.2⟩ (Z0 ω i)).1 c)) : Pos d))
              (Y n ω)}) atTop (𝓝 0)) ∧
          ∀ ε > (0 : ℝ), Tendsto (fun n => P {ω | ENNReal.ofReal ε ≤ starDist tν
              (fun t => ∫ u in (0 : ℝ)..t,
                fderiv ℝ (vlasovForce K (f (clampT T u)))
                  (Zf (clampT T u) ⟨0, le_rfl, T.2⟩ (Z0 ω i)).1
                  ((ab ω i).1 (clampT T u)))
              ((ab ω i).2 - Y n ω)}) atTop (𝓝 0) := by
  haveI := fun N => LaneE.prodLaw_isProbabilityMeasure hf N
  have ht := dev_limit hf hK2 hKb hs hc hX hC hRm (fun z v => (hR z v).1) ha
  have hh := KineticRiesz.Pro.T8.AllImpulses.assemble (f := f) (R := R) hi hK2 hKb hg hm htν hC hRm hR
  exact ⟨devN K hc k tν, devN_pos K hc tν, devN_vel K hc tν, devN_obs K hc tν,
    _, _, (prodLaw f₀ k).prod μ, inferInstance, Prod.fst, Prod.snd,
    fun x => predicted R x.1 (I x), ht, hh⟩

#print axioms realize_tags
end KineticRiesz.Pro.Tagged
