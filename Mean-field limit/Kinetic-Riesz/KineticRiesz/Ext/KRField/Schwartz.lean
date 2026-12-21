module

public import KineticRiesz.Ext.KRField.Extension
public import KineticRiesz.Frozen.LaneE.EmpFluct
public import KineticRiesz.Frozen.Shared.lawAt

/-! Determine the real part of arbitrary Schwartz evaluations from compact tests.
This uses only fixed-time contiguity and the exact path identity, including breakdown. -/
set_option autoImplicit false
@[expose] public section
noncomputable section

open Filter ProbabilityTheory MeasureTheory Topology Set SchwartzMap BesselPotentialSpace
open scoped NNReal ENNReal

namespace KineticRiesz.Pro.Fluct
open KineticRiesz.Fluct

variable {d : ℕ} {q : ℝ} {T : ℝ≥0} {K : Pos d → Pos d}
  {w f₀ : Phase d → ℝ} {s CK : ℝ}
  {f : ℝ → Phase d → ℝ} {Φ : ℝ → Phase d → Phase d}
  {Zf : Icc (0 : ℝ) T → Icc (0 : ℝ) T → Phase d → Phase d}
  {Q : (N : ℕ) → Measure (Config d N)} [∀ N, IsProbabilityMeasure (Q N)]
  {ζN : (N : ℕ) → Config d N → C(Icc (0 : ℝ) T, Hq d q)}
  {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {ζ : Ω → C(Icc (0 : ℝ) T, Hq d q)}


def realPartTest (φ : 𝓢(PhaseE d, ℂ)) (z : Phase d) := (φ (toE d z)).re

theorem realPartTest_cont (φ : 𝓢(PhaseE d, ℂ)) : Continuous (realPartTest φ) :=
  Complex.continuous_re.comp (φ.continuous.comp (toE d).continuous)

theorem realPartTest_bound (φ : 𝓢(PhaseE d, ℂ)) (z : Phase d) :
    ‖realPartTest φ z‖ ≤ SchwartzMap.seminorm ℝ 0 0 φ :=
  (Complex.abs_re_le_norm _).trans (SchwartzMap.norm_le_seminorm ℝ _ _)

theorem realPartTest_realTest (g : Phase d → ℝ) (hg : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) g)
    (hgc : HasCompactSupport g) : realPartTest (realTest g hg hgc) = g := by
  ext z
  change (g ((toE d).symm (toE d z)) : ℂ).re = _
  rw [ContinuousLinearEquiv.symm_apply_apply, Complex.ofReal_re]

theorem emp_pair_actual (t : Icc (0:ℝ) T) (hf : IsProbDensity (f t))
    {N : ℕ} {Z : Config d N} (hs : SurvivesUniquelyOn (newtonField K) T Z)
    (φ : 𝓢(PhaseE d, ℂ)) :
    (empFluct K f T N Z t φ).re =
      initFluct (f t) N (realPartTest φ) (particlePath (newtonField K) T Z t) := by
  classical
  have hi : Integrable (fun y => φ (toE d y) * (f t y : ℂ)) := by
    refine (hf.2.1.norm.const_mul (SchwartzMap.seminorm ℝ 0 0 φ)).mono' ?_ ?_
    · exact (φ.continuous.comp (toE d).continuous).aestronglyMeasurable.mul
        (Complex.continuous_ofReal.comp_aestronglyMeasurable hf.2.1.aestronglyMeasurable)
    refine Eventually.of_forall fun z => ?_
    rw [norm_mul, Complex.norm_real]
    exact mul_le_mul_of_nonneg_right (SchwartzMap.norm_le_seminorm ℝ _ _) (norm_nonneg _)
  have hr : (∫ y, φ (toE d y) * (f t y : ℂ)).re =
      ∫ y, realPartTest φ y * f t y := by
    rw [← show Complex.reCLM (∫ y, φ (toE d y) * (f t y : ℂ)) =
      (∫ y, φ (toE d y) * (f t y : ℂ)).re from rfl, ← Complex.reCLM.integral_comp_comm hi]
    simp [realPartTest]
  rw [empFluct, ite_eq_left hs]
  rw [← Complex.ofReal_inv]
  simp only [initFluct, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
    Complex.re_sum, Complex.sub_re, hr, realPartTest]

theorem schwartz_approximation (t : Icc (0:ℝ) T) (φ : 𝓢(PhaseE d, ℂ))
    (hf : IsProbDensity (f t))
    (hζ : ∀ N Z t φ, ((ζN N Z t : Hq d q) : 𝓢'(PhaseE d, ℂ)) φ = empFluct K f T N Z t φ)
    (hm : ∀ N, AEMeasurable (fun Z => particlePath (newtonField K) T Z t) (Q N))
    (hc : ContiguousTo (fun N => lawAt (newtonField K) T (Q N) t) (fun N => prodLaw (f t) N)) :
    ∃ (u : ℕ → Phase d → ℝ)
      (hu : ∀ j, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (u j)) (huc : ∀ j, HasCompactSupport (u j)),
      ∀ {l : Filter ℕ} [l.NeBot], l ≤ atTop →
        ∀ (μ : Measure C(Icc (0 : ℝ) T, Hq d q)) [IsProbabilityMeasure μ],
        TendstoInDistribution ζN l id Q μ →
        TendstoInMeasure μ
          (fun j ξ => pairing ((ξ t : Hq d q) : 𝓢'(PhaseE d, ℂ)) (realTest (u j) (hu j) (huc j)))
          atTop (fun ξ => pairing ((ξ t : Hq d q) : 𝓢'(PhaseE d, ℂ)) φ) := by
  classical
  let v := realPartTest φ
  have hv := realPartTest_cont φ
  have hb := realPartTest_bound φ
  obtain ⟨u,hu,huc,happrox⟩ := exists_compact_smooth_approx hf hv hb
  refine ⟨u,hu,huc,?_⟩
  intro l _ hl μ _ hpath
  rw [tendstoInMeasure_iff_norm]
  intro ε hε
  have he : 0 < ε / 2 := by positivity
  let A (j N : ℕ) := {Z | ε / 2 ≤ |initFluct (f t) N (u j) Z - initFluct (f t) N v Z|}
  have hA (j N : ℕ) : MeasurableSet (A j N) := by
    apply measurableSet_le measurable_const
    have hu' := (hu j).continuous
    unfold initFluct
    dsimp only [v]
    fun_prop
  have hlim := ENNReal.Tendsto.div_const happrox (Or.inr (ENNReal.ofReal_pos.mpr he).ne')
  rw [ENNReal.zero_div] at hlim
  have hp (j : ℕ) : ∀ᶠ N in atTop, prodLaw (f t) N (A j N) ≤
      eLpNorm (fun z => u j z - v z) 2 (densMeas (f t)) / ENNReal.ofReal (ε / 2) := by
    obtain ⟨_,hbu⟩ := (huc j).exists_bound_of_continuous (hu j).continuous
    filter_upwards [eventually_gt_atTop 0] with N hN using
      initFluct_tail hf (hu j).continuous hbu hv hb hN he
  refine tendsto_order.2 ⟨fun a ha => (not_lt_of_ge bot_le ha).elim, fun a ha => ?_⟩
  obtain ⟨δ,hδ,hδa⟩ := exists_between ha
  filter_upwards [contiguous_transfer hc A hA hlim hp hδ] with j hj
  let ψ := realTest (u j) (hu j) (huc j)
  let F (φ : 𝓢(PhaseE d, ℂ)) (ξ : C(Icc (0 : ℝ) T, Hq d q)) :=
    pairing ((ξ t : Hq d q) : 𝓢'(PhaseE d, ℂ)) φ
  let O := {ξ | ε / 2 < |F ψ ξ - F φ ξ|}
  have ho : IsOpen O := isOpen_lt continuous_const
    ((continuous_eval_pair (q := q) t ψ).sub (continuous_eval_pair t φ)).abs
  have hh := ProbabilityMeasure.le_liminf_measure_open_of_tendsto hpath.tendsto ho
  change (μ.map id) O ≤ liminf (fun N => ((Q N).map (ζN N)) O) l at hh
  rw [Measure.map_id] at hh
  refine lt_of_le_of_lt ((measure_mono ?_).trans (hh.trans ?_)) hδa
  · intro ξ hξ
    change ε ≤ ‖F ψ ξ - F φ ξ‖ at hξ
    rw [Real.norm_eq_abs] at hξ
    exact lt_of_lt_of_le (half_lt_self hε) hξ
  refine le_trans (liminf_le_limsup) (limsup_le_of_le (h := ?_))
  apply Eventually.filter_mono hl
  filter_upwards [hj] with N hN
  rw [Measure.map_apply_of_aemeasurable (hpath.forall_aemeasurable N) ho.measurableSet]
  apply le_trans _ hN.le
  rw [lawAt, Measure.map_apply_of_aemeasurable (hm N) (hA j N)]
  apply measure_mono
  intro Z hZ
  change ε / 2 < |F ψ (ζN N Z) - F φ (ζN N Z)| at hZ
  simp only [F, KineticRiesz.Fluct.pairing, hζ] at hZ
  by_cases hs : SurvivesUniquelyOn (newtonField K) T Z
  · rw [emp_pair_actual t hf hs ψ, emp_pair_actual t hf hs φ, realPartTest_realTest] at hZ
    exact hZ.le
  · simp [empFluct, hs] at hZ
    exact (hZ.not_ge he.le).elim

#print axioms schwartz_approximation
end KineticRiesz.Pro.Fluct
