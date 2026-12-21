module
public import KineticRiesz.Ext.KRT8.Data
public import KineticRiesz.Ext.KRT8.Star
public import KineticRiesz.Ext.KRImpulse.Truncate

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

/-- The product model has a centered Gaussian conditional tag law. For this assertion
one can choose a single cutoff family, since the limiting impulse is the same. -/
theorem AllImpulses.conditional
    (hJ : AllImpulses K hc tν (ν.prod μ) J) (hK2 : ContDiffOn ℝ 2 K {0}ᶜ)
    {s CK : ℝ} (hKb : KernelBounds s CK K)
    (hg : IsGaussian μ) (hm : ∀ L : StrongDual ℝ C(Icc (0:ℝ) T, Hq d q), ∫ x, L x ∂μ = 0)
    (hC : 0 ≤ C) (hR : Measurable (Function.uncurry fun z v => R z v))
    (hRL : ∀ z v u, ‖R z v - R z u‖ ≤ C * ‖v-u‖) :
    let ab := fun x : Config d k × C(Icc (0:ℝ) T, Hq d q) => fun i => R (x.1 i) (J x i)
    ∀ᵐ ω ∂(ν.prod μ), IsGaussian (condDistrib ab Prod.fst (ν.prod μ) ω.1) ∧
      ∀ L : StrongDual ℝ (Fin k → TagSpace d T m),
        ∫ x, L x ∂(condDistrib ab Prod.fst (ν.prod μ) ω.1) = 0 := by
  obtain ⟨χ,hχ⟩ := exists_isRadialCutoff d
  obtain ⟨ψ,hψ⟩ := exists_isPhaseCutoff d
  obtain ⟨Kl,hKl⟩ := exists_smooth_truncation hK2 hKb hχ
  obtain ⟨φ,hφ⟩ := exists_isTestFamily hψ hKl
  obtain ⟨Y,_,hy,hj⟩ := hJ χ hχ ψ hψ Kl hKl φ hφ
  let G (n j : ℕ) := taggedImpulseL (q := q) hc hψ hKl hφ n (R := max (j:ℝ) 1)
    (lt_of_lt_of_le zero_lt_one (le_max_right _ _)) tν
  have hG (n j) : Measurable (fun p : Phase d × C(Icc (0:ℝ) T, Hq d q) => G n j p.1 p.2) := by
    let F := taggedImpulse (q := q) hc hψ hKl hφ n (R := max (j:ℝ) 1)
      (lt_of_lt_of_le zero_lt_one (le_max_right _ _)) tν
    have hF : Continuous fun p => ((0,F p) : TagSpace d T m) :=
      continuous_const.prodMk F.continuous
    exact measurable_snd.comp hF.measurable
  have hμ : (ν.prod μ).map Prod.snd = μ := by simp
  refine tagged_of_impulses measurable_fst.aemeasurable measurable_snd.aemeasurable
    (product_independent ν μ) (hμ.symm ▸ hg) ?_ R hC hR hRL G hG Y J ?_ (coordinate_dist hj)
  · rw [hμ]
    exact hm
  intro n i
  exact (coordinate_dist (hy n) i).comp tendsto_natCast_atTop_atTop

#print axioms AllImpulses.conditional
end KineticRiesz.Pro.T8
