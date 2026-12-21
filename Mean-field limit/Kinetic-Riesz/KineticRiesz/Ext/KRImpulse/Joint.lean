module
public import KineticRiesz.Ext.KRImpulse.Concrete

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

theorem joint_impulses (hf : IsProbDensity f₀)
    (hK2 : ContDiffOn ℝ 2 K {0}ᶜ) (hKb : KernelBounds s CK K) (hs : 0 ≤ s)
    (hF : Continuous (fun p : ℝ × Pos d => vlasovForce K (f (clampT T p.1)) p.2))
    (hc : Continuous fun p : Icc (0:ℝ) T × Icc (0:ℝ) T × Phase d => Zf p.1 p.2.1 p.2.2)
    (hX : letI := fun N => LaneE.prodLaw_isProbabilityMeasure hf N
      TendstoInDistribution (obs k ζN) atTop id
        (fun n => prodLaw f₀ (k+n)) ((prodLaw f₀ k).prod μ))
    (hnear : ∀ (χ : Pos d → ℝ), IsRadialCutoff χ →
      ∀ Kl : ℕ → Pos d → Pos d, IsSmoothTruncation K χ Kl →
        Tail (fun n => prodLaw f₀ (k+n)) (impulses k K K f T tν)
          (fun j => impulses k K (Kl j) f T tν))
    (hfar : ∀ (χ : Pos d → ℝ), IsRadialCutoff χ →
      ∀ (ψ : Phase d → ℝ) (hψ : IsPhaseCutoff ψ) (Kl : ℕ → Pos d → Pos d)
        (hl : IsSmoothTruncation K χ Kl)
        (φ : ℕ → ℝ → Pos d → Fin d → 𝓢(PhaseE d,ℂ)) (hφ : IsTestFamily ψ Kl φ),
      Far (fun n => prodLaw f₀ (k+n)) (obs k ζN)
        (fun j => impulses k K (Kl j) f T tν) (cutVec k hc tν hψ hl hφ)) :
    letI := fun N => LaneE.prodLaw_isProbabilityMeasure hf N
    ∃ I : (Config d k × C(Icc (0:ℝ) T, Hq d q)) → (Fin k → VelSpace d T m), TendstoInDistribution
      (fun n Z => (obs k ζN n Z,impulses k K K f T tν n Z)) atTop (fun x => (x,I x))
        (fun n => prodLaw f₀ (k+n)) ((prodLaw f₀ k).prod μ) ∧
      KineticRiesz.Pro.T8.AllImpulses K hc tν ((prodLaw f₀ k).prod μ) I := by
  haveI := fun N => LaneE.prodLaw_isProbabilityMeasure hf N
  obtain ⟨χ,hχ⟩ := exists_isRadialCutoff d
  obtain ⟨ψ,hψ⟩ := exists_isPhaseCutoff d
  obtain ⟨Kl,hl⟩ := exists_smooth_truncation hK2 hKb hχ
  obtain ⟨φ,hφ⟩ := exists_isTestFamily hψ hl
  obtain ⟨Y,hm,_,ha⟩ := cutoff_inner hX (cutVec_cont hc tν hψ hl hφ)
    (hfar χ hχ ψ hψ Kl hl φ hφ) (hnear χ hχ Kl hl)
  obtain ⟨I,hI,_,hi⟩ := approx_exists hX (Eventually.of_forall hm) ha
  refine ⟨I,approx_joint hX hI
    (fun n => (impulses_meas hK2 hKb hs hF k n tν).aemeasurable) hi,?_⟩
  intro c h₁ p hp L hL u hu
  obtain ⟨W,hw,hw',h⟩ := cutoff_inner hX (cutVec_cont hc tν hp hL hu)
    (hfar c h₁ p hp L hL u hu) (hnear c h₁ L hL)
  exact ⟨W,hw,hw',cutoff_outer hX hi h⟩

#print axioms joint_impulses
end KineticRiesz.Pro.Tagged
