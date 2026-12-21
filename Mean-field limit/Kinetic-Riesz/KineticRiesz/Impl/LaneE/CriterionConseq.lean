module

public import KineticRiesz.Impl.LaneE.CriterionInduction

/-!
# prop:criterion, consequences of #induction: C1, C3 (contiguity) and C6 for the normalization `c N`

From `criterion_events`, for every `Q_N` contiguous to `P_0` and every field `pairField (c N) K` that satisfies
eq:criterion: survival (C1), contiguity of the time-`t_N` laws (C3) and the transfer of time integrals (C6).
Consumers: the provider `KineticRiesz.Impl.LaneB.prop_criterion` (κ = 1/(N-1) directly; hN1 of F's
`criterion_normalization` for κ = 1/N; `htime`/`hsurv` of B's `criterion_path`).
-/

set_option autoImplicit false

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal

namespace KineticRiesz.Impl.LaneE.Criterion

variable {d : ℕ}

section Conseq

variable (hd : 2 ≤ d) {K : Pos d → Pos d} {s CK : ℝ} (hK2 : ContDiffOn ℝ 2 K {0}ᶜ)
    (hKb : KernelBounds s CK K) (hs : 0 ≤ s) {w f₀ : Phase d → ℝ} (hw : IsAdmissibleWeight w)
    (hf₀ : IsLengthAdmissible w f₀) {T : ℝ} (hT : 0 ≤ T) {f : ℝ → Phase d → ℝ}
    {Φ : ℝ → Phase d → Phase d} (hsol : IsWeightedCharSol K w f₀ T f Φ) (c : ℕ → ℝ) {A B : ℝ}
    (hA1 : 1 ≤ A) (hB1 : 1 ≤ B)
    (hstats : ∀ m : ℕ, 1 ≤ m → ∃ Qm : (N : ℕ) → ℝ → Config d N → ℝ,
      (∀ N, ∀ t ∈ Icc (0 : ℝ) T, ∀ Z, 0 ≤ Qm N t Z) ∧
      (∀ N, LocallyLipschitzOn (Icc (0 : ℝ) T ×ˢ univ) (fun p : ℝ × Config d N => Qm N p.1 p.2)) ∧
      (∀ N, ∀ t ∈ Icc (0 : ℝ) T, ∀ Z, Real.exp (-(m : ℝ)) * prodDensity (f t) Z ≤ Qm N t Z ∧
        Qm N t Z ≤ Real.exp (m : ℝ) * prodDensity (f t) Z) ∧
      limsup (fun N => ∫⁻ t in Icc (0 : ℝ) T, ∫⁻ Z,
          ENNReal.ofReal (|logDerivAlong (pairField (c N) K) (Qm N) t Z| - A * m)
            ∂(prodLaw (f t) N)) atTop ≤ ENNReal.ofReal (B * Real.exp (-6 * (m : ℝ))))
    (Q : (N : ℕ) → Measure (Config d N)) (hQ : ContiguousTo Q (prodLaw f₀))

include hd hK2 hKb hs hw hf₀ hT hsol hA1 hB1 hstats hQ

/-- C1 for the normalization `c N`. -/
theorem criterion_C1 :
    Tendsto (fun N => Q N {Z | ¬ SurvivesOn (pairField (c N) K) T Z}) atTop (𝓝 0) := by
  have h := criterion_events hd hK2 hKb hs hw hf₀ hT hsol c hA1 hB1 hstats Q hQ (fun _ => T)
    (fun _ => ⟨hT, le_rfl⟩) (fun _ => ∅) (fun _ => MeasurableSet.empty) (by simp)
    (fun _ _ => 0) (fun _ => measurable_const) (by simp) one_ne_zero ENNReal.one_ne_top
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h (fun N => zero_le)
    (fun N => measure_mono fun Z hZ => Or.inl hZ)

/-- C3 (contiguity of the time-`t_N` laws) for the normalization `c N`. -/
theorem criterion_C3 (tN : ℕ → Icc (0 : ℝ) T) :
    ContiguousTo (fun N => lawAt (pairField (c N) K) T (Q N) (tN N))
      (fun N => prodLaw (f (tN N)) N) := by
  intro An hAn hAn0
  have h1 := criterion_C1 hd hK2 hKb hs hw hf₀ hT hsol c hA1 hB1 hstats Q hQ
  have h2 := criterion_events hd hK2 hKb hs hw hf₀ hT hsol c hA1 hB1 hstats Q hQ
    (fun N => (tN N : ℝ)) (fun N => (tN N).2) An hAn hAn0 (fun _ _ => 0)
    (fun _ => measurable_const) (by simp) one_ne_zero ENNReal.one_ne_top
  have hsum := h1.add h2
  rw [add_zero] at hsum
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum (fun N => zero_le)
    (fun N => ?_)
  simp only [lawAt]
  rw [Measure.map_apply ((measurable_particlePath (c N) hK2 hKb hs hT).2 (tN N)) (hAn N)]
  refine (measure_mono fun Z hZ => ?_).trans (measure_union_le _ _)
  by_cases hsT : SurvivesOn (pairField (c N) K) T Z
  · obtain ⟨z, hz⟩ := hsT
    right
    refine Or.inr ⟨z, isCFSolution_mono (tN N).2.2 hz, Or.inl ?_⟩
    have hZ' : particlePath (pairField (c N) K) T Z (tN N) ∈ An N := hZ
    rwa [particlePath_eq_of_isCFSolution (c N) hK2 hKb hs hz (tN N)] at hZ'
  · exact Or.inl hsT

/-- C6 (time integrals along the particle path) for the normalization `c N`. -/
theorem criterion_C6 (G : (N : ℕ) → ℝ × Config d N → ℝ) (hG : ∀ N, Measurable (G N))
    (hG0 : Tendsto (fun N => ∫⁻ t in Icc (0 : ℝ) T, ∫⁻ Z, ENNReal.ofReal (G N (t, Z))
      ∂(prodLaw (f t) N)) atTop (𝓝 0)) (ε : ℝ≥0∞) (hε : 0 < ε) :
    Tendsto (fun N => Q N {Z | ε ≤ ∫⁻ t in Icc (0 : ℝ) T,
      (if h : t ∈ Icc (0 : ℝ) T then
        ENNReal.ofReal (G N (t, particlePath (pairField (c N) K) T Z ⟨t, h⟩))
      else 0)}) atTop (𝓝 0) := by
  have hε0 : min ε 1 ≠ 0 := (lt_min hε one_pos).ne'
  have hεt : min ε 1 ≠ ∞ := ((min_le_right _ _).trans_lt ENNReal.one_lt_top).ne
  have h1 := criterion_C1 hd hK2 hKb hs hw hf₀ hT hsol c hA1 hB1 hstats Q hQ
  have h2 := criterion_events hd hK2 hKb hs hw hf₀ hT hsol c hA1 hB1 hstats Q hQ (fun _ => T)
    (fun _ => ⟨hT, le_rfl⟩) (fun _ => ∅) (fun _ => MeasurableSet.empty) (by simp) G hG hG0 hε0 hεt
  have hsum := h1.add h2
  rw [add_zero] at hsum
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum (fun N => zero_le)
    (fun N => (measure_mono fun Z hZ => ?_).trans (measure_union_le _ _))
  by_cases hsT : SurvivesOn (pairField (c N) K) T Z
  · obtain ⟨z, hz⟩ := hsT
    right
    refine Or.inr ⟨z, hz, Or.inr ((min_le_left _ _).trans (hZ.trans (le_of_eq ?_)))⟩
    refine setLIntegral_congr_fun measurableSet_Icc fun t ht => ?_
    rw [dif_pos ht, particlePath_eq_of_isCFSolution (c N) hK2 hKb hs hz ⟨t, ht⟩]
  · exact Or.inl hsT

end Conseq

end KineticRiesz.Impl.LaneE.Criterion
