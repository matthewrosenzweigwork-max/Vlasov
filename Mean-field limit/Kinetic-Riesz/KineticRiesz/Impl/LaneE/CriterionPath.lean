module

public import KineticRiesz.Impl.LaneE.CriterionPathGronwall
public import KineticRiesz.Impl.LaneE.CriterionPathMoment
public import KineticRiesz.Frozen.Shared.SurvivesOn

/-!
# prop:criterion #path (lane B): eq:path, conclusion C2 for `κ = 1/(N-1)` (l.1051-1077)

`criterion_path`: from the time-integral assertion (C6), survival (C1) and the uniqueness
admission obligation for eq:newton (E's nodes, stated as premises in exactly the frozen shape),
the mean sup-distance `N⁻¹ ∑_i sup_{t ≤ T} |z_i(t) - Φ_t(z_i(0))|` tends to zero in
`Q_N`-probability. Route (l.1062-1077): apply C6 to `G_N = N⁻¹ ∑_i |Δ_i|`
(`tendsto_pathErr`), and bound the mean sup-distance by `e^{LT} ∫_0^T G_N` on surviving paths
(`path_gronwall`). Interface: Workers/B/shared/criterion_path.lean.txt. Consumer: lane E's
prop_criterion provider (C2 for `κ = 1/(N-1)`; the `1/N` case goes through F's N7).
-/

set_option autoImplicit false

public section

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal

namespace KineticRiesz.Impl.LaneE.Criterion

open KineticRiesz

theorem criterion_path {d : ℕ} (hd : 2 ≤ d) (K : Pos d → Pos d) (s : ℝ) (hs0 : 0 ≤ s)
    (hKreg : ContDiffOn ℝ 2 K {0}ᶜ) (CK : ℝ) (hK : KernelBounds s CK K) (hrange : EqRange d s)
    (w f₀ : Phase d → ℝ) (hw : IsAdmissibleWeight w) (hf₀ : IsLengthAdmissible w f₀)
    (T : ℝ) (hT0 : 0 < T)
    (f : ℝ → Phase d → ℝ) (Φ : ℝ → Phase d → Phase d) (hsol : IsWeightedCharSol K w f₀ T f Φ)
    (Q : (N : ℕ) → Measure (Config d N))
    (huniq : ∀ (N : ℕ) (Z : Config d N),
      SurvivesOn (newtonField K) T Z → SurvivesUniquelyOn (newtonField K) T Z)
    (hsurv : Tendsto (fun N => Q N {Z | ¬ SurvivesOn (newtonField K) T Z}) atTop (𝓝 0))
    (htime : ∀ G : (N : ℕ) → ℝ × Config d N → ℝ, (∀ N, Measurable (G N)) → (∀ N p, 0 ≤ G N p) →
        Tendsto (fun N => ∫⁻ t in Icc (0 : ℝ) T, ∫⁻ Z, ENNReal.ofReal (G N (t, Z))
          ∂(prodLaw (f t) N)) atTop (𝓝 0) →
        ∀ ε : ℝ≥0∞, 0 < ε → Tendsto (fun N => Q N {Z | ε ≤ ∫⁻ t in Icc (0 : ℝ) T,
            (if h : t ∈ Icc (0 : ℝ) T then
              ENNReal.ofReal (G N (t, particlePath (newtonField K) T Z ⟨t, h⟩))
            else 0)}) atTop (𝓝 0)) :
    ∀ ε : ℝ≥0∞, 0 < ε → Tendsto (fun N => Q N {Z | ε ≤ (N : ℝ≥0∞)⁻¹ * ∑ i : Fin N,
        ⨆ t : Icc (0 : ℝ) T, edist (particlePath (pairField (((N : ℝ) - 1)⁻¹) K) T Z t i)
          (Φ t (Z i))}) atTop (𝓝 0) := by
  intro ε hε
  have hT0' : 0 ≤ T := hT0.le
  obtain ⟨C, hC⟩ := force_bounds hd hs0 hKreg hK hrange hw hT0' hsol
  have hFc := continuous_force hd hs0 hKreg hK hrange hw hT0' hsol
  have hKc : ContinuousOn K {0}ᶜ := hKreg.continuousOn
  set E : ℝ := Real.exp (max 1 (C : ℝ) * T) with hE
  have hEpos : 0 < E := Real.exp_pos _
  set ε' : ℝ≥0∞ := ε / ENNReal.ofReal E with hε'
  have hε'pos : 0 < ε' := ENNReal.div_pos hε.ne' ENNReal.ofReal_ne_top
  have hG := htime (pathErr K f T)
    (fun N => measurable_pathErr hd hs0 hKreg hK hrange hw hT0' hsol N)
    (fun N p => pathErr_nonneg K f T N p)
    (tendsto_pathErr hd hs0 hKreg hK hrange hw hf₀ hT0' hsol) ε' hε'pos
  have hsub : ∀ N : ℕ, {Z : Config d N | ε ≤ (N : ℝ≥0∞)⁻¹ * ∑ i : Fin N,
      ⨆ t : Icc (0 : ℝ) T, edist (particlePath (pairField (((N : ℝ) - 1)⁻¹) K) T Z t i)
        (Φ t (Z i))} ⊆ {Z | ¬ SurvivesOn (newtonField K) T Z} ∪
      {Z | ε' ≤ ∫⁻ t in Icc (0 : ℝ) T,
        (if h : t ∈ Icc (0 : ℝ) T then
          ENNReal.ofReal (pathErr K f T N (t, particlePath (newtonField K) T Z ⟨t, h⟩))
        else 0)} := by
    intro N Z hZ
    by_cases hs : SurvivesOn (newtonField K) T Z
    · right
      have hb := path_gronwall hKc hT0' hsol.flow_zero hsol.flow_ode (fun u hu => (hC u hu).2)
        hFc Z (huniq N Z hs)
      refine (ENNReal.div_le_iff_le_mul (Or.inl (ENNReal.ofReal_pos.2 hEpos).ne')
        (Or.inl ENNReal.ofReal_ne_top)).2 ?_
      exact (le_trans hZ hb).trans_eq (mul_comm _ _)
    · left
      exact hs
  have hsum := hsurv.add hG
  rw [add_zero] at hsum
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum
    (fun N => zero_le) (fun N => (measure_mono (hsub N)).trans (measure_union_le _ _))

end KineticRiesz.Impl.LaneE.Criterion
