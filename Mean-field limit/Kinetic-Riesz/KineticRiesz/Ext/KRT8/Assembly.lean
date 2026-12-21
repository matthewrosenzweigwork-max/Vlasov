module
public import KineticRiesz.Ext.KRT8.Conds

set_option autoImplicit false
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal
namespace KineticRiesz.Pro.T8

open KineticRiesz.Fluct KineticRiesz.Pro.Fluct KineticRiesz.Pro.Tagged SchwartzMap
variable {d k m : ℕ} {q : ℝ} {T : ℝ≥0}
  {K : Pos d → Pos d} {f : ℝ → Phase d → ℝ}
  {Zf : Icc (0:ℝ) T → Icc (0:ℝ) T → Phase d → Phase d}

variable {hc : Continuous fun p : Icc (0:ℝ) T × Icc (0:ℝ) T × Phase d =>
    Zf p.1 p.2.1 p.2.2}
  {tν : Fin m → ℝ} {ν : Measure (Config d k)} [IsProbabilityMeasure ν]
  {μ : Measure C(Icc (0:ℝ) T, Hq d q)} [IsProbabilityMeasure μ]
  {J : (Config d k × C(Icc (0:ℝ) T, Hq d q)) → Fin k → VelSpace d T m}
  {R : Phase d → VelSpace d T m →L[ℝ] TagSpace d T m} {C : ℝ}

/-- All the remaining clauses after T1 on the product law, for the actual response
witness and the same universal limiting impulse. -/
theorem AllImpulses.assemble
    (hJ : AllImpulses K hc tν (ν.prod μ) J) (hK2 : ContDiffOn ℝ 2 K {0}ᶜ)
    {s CK : ℝ} (hKb : KernelBounds s CK K)
    (hg : IsGaussian μ) (hm : ∀ L : StrongDual ℝ C(Icc (0:ℝ) T, Hq d q), ∫ x, L x ∂μ = 0)
    (htν : ∀ j, tν j ∈ Icc (0:ℝ) T)
    (hC : 0 ≤ C) (hRm : Measurable (Function.uncurry fun z v => R z v))
    (hR : ∀ z J, (∀ K, ‖R z J - R z K‖ ≤ C * ‖J-K‖) ∧
        (∀ t : Icc (0:ℝ) T, (R z J).1 t = ∫ u in (0:ℝ)..t, ((R z J).2.1 : ℝ → Pos d) u) ∧
        IntervalIntegrable (fun u => tagCoeff K f Zf z u ((R z J).1 (clampT T u))) volume 0 T ∧
        ∀ W, starDist tν (fun t => ∫ u in (0:ℝ)..t,
          tagCoeff K f Zf z u ((R z J).1 (clampT T u))) ((R z J).2 - W) ≤
          (m+1:ℝ≥0∞) * ‖W-J‖ₑ) :
    let Ω := Config d k × C(Icc (0:ℝ) T, Hq d q)
    let P := ν.prod μ
    let Z0 := fun x : Ω => x.1
    let ζ := fun x : Ω => x.2
    let ab := fun x : Ω => fun i => R (Z0 x i) (J x i);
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
  intro Ω P Z0 ζ ab
  refine ⟨product_independent ν μ, hJ.conditional hK2 hKb hg hm hC hRm
    (fun z v => (hR z v).1), ae_of_all P fun ω i => (hR (Z0 ω i) (J ω i)).2.1, ?_⟩
  intro χ hχ ψ hψ Kl hKl φ hφ i
  obtain ⟨Y,_,hy,hj⟩ := hJ χ hχ ψ hψ Kl hKl φ hφ
  refine ⟨fun n r hr => ae_of_all P fun ω =>
      tag_cutoff_integrable hc hψ hKl hφ n hr (Z0 ω i) (ζ ω),
    ae_of_all P fun ω => (hR (Z0 ω i) (J ω i)).2.2.1,
    fun n ω => Y n ω i, ?_, ?_⟩
  · intro n ε hε
    refine star_tendsto (m := m) (coordinate_dist (hy n) i) _ ?_ hε
    filter_upwards [eventually_ge_atTop (1:ℝ)] with r hr ω
    have hr' : 0 < r := zero_lt_one.trans_le hr
    have he := (taggedImpulse_star hc hψ hKl hφ n hr' tν htν
      (Z0 ω i) (ζ ω) (Y n ω i)).2
    simpa only [max_eq_left hr] using he
  · intro ε hε
    refine star_tendsto (m := m) (coordinate_dist hj i) _ ?_ hε
    exact Eventually.of_forall fun n ω => (hR (Z0 ω i) (J ω i)).2.2.2 (Y n ω i)

#check AllImpulses.assemble
#print axioms AllImpulses.assemble
end KineticRiesz.Pro.T8
