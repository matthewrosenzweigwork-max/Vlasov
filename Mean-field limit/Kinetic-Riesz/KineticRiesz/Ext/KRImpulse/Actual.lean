module
public import KineticRiesz.Ext.KRImpulse.Assemble
public import KineticRiesz.Ext.KRTag.ResponseLimit
public import KineticRiesz.Ext.KRTight.FarVec
public import KineticRiesz.Ext.KRFar.Limit

set_option autoImplicit false
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Set SchwartzMap BesselPotentialSpace
open scoped ENNReal NNReal
namespace KineticRiesz.Pro.Tagged
open KineticRiesz.Fluct KineticRiesz.Pro.Fluct
theorem from_impulse_bounds {d : ℕ} (hd : 2 ≤ d) (K : Pos d → Pos d) (hK2 : ContDiffOn ℝ 2 K {0}ᶜ)
    (s CK : ℝ) (hs : 0 ≤ s) (hKb : KernelBounds s CK K) (hr : EqRange d s)
    (w f₀ : Phase d → ℝ) (hw : IsAdmissibleWeight w) (hf : IsLengthAdmissible w f₀)
    (T : ℝ≥0) (hT0 : 0 < T) (hT : (T : ℝ≥0∞) < vlasovTStar K w f₀)
    (k m : ℕ) (tν : Fin m → ℝ) (htν : ∀ ν, tν ν ∈ Icc (0 : ℝ) T)
    (q : ℝ) (hq : (d : ℝ) < q)
    {f : ℝ → Phase d → ℝ} {Φ : ℝ → Phase d → Phase d}
    (hsol : IsWeightedCharSol K w f₀ T f Φ)
    {Zf : Icc (0:ℝ) T → Icc (0:ℝ) T → Phase d → Phase d}
    (hZ : IsVlasovTwoTimeFlowOn K T (fun t => f t) Zf)
    {ζN : (n : ℕ) → Config d (k+n) → C(Icc (0:ℝ) T,Hq d q)}
    (hζ : ∀ n Z t ξ, ((ζN n Z t : Hq d q) : 𝓢'(PhaseE d,ℂ)) ξ =
      empFluct K f T (k+n) Z t ξ)
    {μ : Measure C(Icc (0:ℝ) T,Hq d q)} [IsProbabilityMeasure μ]
    (hx : letI := fun N => LaneE.prodLaw_isProbabilityMeasure hf.1 N
      TendstoInDistribution (fun n Z => ((fun j => Z (Fin.castAdd n j)),ζN n Z))
        atTop id (fun n => prodLaw f₀ (k+n)) ((prodLaw f₀ k).prod μ))
    (hg : IsGaussian μ) (hm : ∀ L : StrongDual ℝ C(Icc (0:ℝ) T, Hq d q), ∫ x, L x ∂μ = 0)
    (hnear : ∀ (χ : Pos d → ℝ), IsRadialCutoff χ →
      ∀ Kl : ℕ → Pos d → Pos d, IsSmoothTruncation K χ Kl →
        Tail (fun n => prodLaw f₀ (k+n)) (impulses k K K f T tν)
          (fun j => impulses k K (Kl j) f T tν)) :
    letI := fun N => LaneE.prodLaw_isProbabilityMeasure hf.1 N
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
              ((ab ω i).2 - Y n ω)}) atTop (𝓝 0) :=
  by
  haveI := fun N => LaneE.prodLaw_isProbabilityMeasure hf.1 N
  have hc := LaneE.linBackward_flow_continuous hd hK2 hs hKb hr hw hf hT hsol hZ
  have hF := continuous_actual_force hd hK2 hs hKb hr hw hsol
  obtain ⟨I,hI,hi⟩ := joint_impulses (k := k) (ζN := ζN) (μ := μ)
    hf.1 hK2 hKb hs hF hc hx hnear
    (fun χ _ ψ hψ Kl hl φ hφ => far_vec hd hK2 hs hKb hr hw hf hT0 hT hsol hZ tν hζ
      hx hψ hl hφ (fun j => far_tail hd hK2 hs hKb hr hw hf hT0 hT hsol hψ hl j k tν))
  obtain ⟨R,C,hC,hRm,hR,ha⟩ := tagged_response_finite hd hK2 hs hKb hr hw hf hT hsol hZ tν htν k
    (impulse_bounded hf.1 hI)
  exact realize_tags (R := R) hf.1 hK2 hKb hs hc hI hi hg hm htν hC hRm hR ha

#print axioms from_impulse_bounds
end KineticRiesz.Pro.Tagged
