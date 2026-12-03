import Mathlib
import TerminalFieldCoulomb.Recovery.ThmSimpleInternal

/-!
# `cor_frozen_a_internal`, `cor_frozen_b_internal` (Corollary 1.2, cor:frozen, the corresponding source passage)

Internal proofs of the frozen `cor_frozen_a` / `cor_frozen_b` statements (copied verbatim) from
`thm_simple_internal`, following the source proof (the corresponding source passage): the hypotheses of thm:simple are
verified for the two parameter families. In case (a) the window numerator is
`log(N^{2/3} N^{-δ}) = (2/3 − δ) log N`, so the window quotient is `(2/3 − δ) √(log N) → ∞`. In
case (b) the numerator is `L_N`, and `L_N / log N → 0` gives `ν_N → 0`. The constant `C` of
thm:simple does not depend on `ν`, so it is uniform over both families.
-/

namespace TerminalFieldCoulomb.Recovery

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal

/-- `√(log N) → ∞` along `ℕ`. -/
theorem corFrozen_tendsto_sqrt_log_atTop :
    Tendsto (fun N : ℕ => Real.sqrt (Real.log N)) atTop atTop :=
  (Real.tendsto_sqrt_atTop.comp Real.tendsto_log_atTop).comp tendsto_natCast_atTop_atTop

/-- Case (a): `ν_N = N^{-δ}`; the window numerator is `(2/3 − δ) log N`. -/
theorem corFrozenA_window {δ : ℝ} (hδ' : δ < 2 / 3) :
    Tendsto (fun N : ℕ => Real.log ((N : ℝ) ^ (2 / 3 : ℝ) * (N : ℝ) ^ (-δ)) /
      Real.sqrt (Real.log N)) atTop atTop := by
  have h := (corFrozen_tendsto_sqrt_log_atTop).const_mul_atTop (show 0 < 2 / 3 - δ by linarith)
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop 2] with N hN
  have hN0 : (0 : ℝ) < N := by positivity
  have hlog : 0 < Real.log N := Real.log_pos (by exact_mod_cast hN)
  have hs : 0 < Real.sqrt (Real.log N) := Real.sqrt_pos.2 hlog
  rw [← Real.rpow_add hN0, Real.log_rpow hN0, eq_div_iff hs.ne', mul_assoc,
    Real.mul_self_sqrt hlog.le]
  ring

theorem corFrozenA_pos {δ : ℝ} (N : ℕ) (hN : 1 ≤ N) : 0 < (N : ℝ) ^ (-δ) :=
  Real.rpow_pos_of_pos (by exact_mod_cast hN) _

theorem corFrozenA_tendsto {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun N : ℕ => (N : ℝ) ^ (-δ)) atTop (𝓝 0) :=
  (tendsto_rpow_neg_atTop hδ).comp tendsto_natCast_atTop_atTop

/-- Case (b): `ν_N = N^{-2/3} e^{L_N}`; the window numerator is `L_N`. -/
theorem corFrozenB_log_eq {L : ℕ → ℝ} {N : ℕ} (hN : 1 ≤ N) :
    Real.log ((N : ℝ) ^ (2 / 3 : ℝ) * ((N : ℝ) ^ (-(2 / 3 : ℝ)) * Real.exp (L N))) = L N := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  rw [← mul_assoc, ← Real.rpow_add hN0, add_neg_cancel, Real.rpow_zero, one_mul, Real.log_exp]

theorem corFrozenB_pos (L : ℕ → ℝ) (N : ℕ) (hN : 1 ≤ N) :
    0 < (N : ℝ) ^ (-(2 / 3 : ℝ)) * Real.exp (L N) :=
  mul_pos (Real.rpow_pos_of_pos (by exact_mod_cast hN) _) (Real.exp_pos _)

theorem corFrozenB_window {L : ℕ → ℝ}
    (hL : Tendsto (fun N : ℕ => L N / Real.sqrt (Real.log N)) atTop atTop) :
    Tendsto (fun N : ℕ =>
      Real.log ((N : ℝ) ^ (2 / 3 : ℝ) * ((N : ℝ) ^ (-(2 / 3 : ℝ)) * Real.exp (L N))) /
        Real.sqrt (Real.log N)) atTop atTop := by
  refine hL.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with N hN
  rw [corFrozenB_log_eq hN]

/-- Case (b): the upper bound `L_N / log N → 0` gives `ν_N → 0` (the corresponding source passage). -/
theorem corFrozenB_tendsto {L : ℕ → ℝ}
    (hL : Tendsto (fun N : ℕ => L N / Real.log N) atTop (𝓝 0)) :
    Tendsto (fun N : ℕ => (N : ℝ) ^ (-(2 / 3 : ℝ)) * Real.exp (L N)) atTop (𝓝 0) := by
  have hlog : Tendsto (fun N : ℕ => Real.log N) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hc : Tendsto (fun N : ℕ => L N / Real.log N - 2 / 3) atTop (𝓝 (0 - 2 / 3)) :=
    hL.sub_const _
  have h := Real.tendsto_exp_atBot.comp (hlog.atTop_mul_neg (by norm_num) hc)
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop 2] with N hN
  have hN0 : (0 : ℝ) < N := by positivity
  have hl : 0 < Real.log N := Real.log_pos (by exact_mod_cast hN)
  simp only [Function.comp_apply]
  rw [Real.rpow_def_of_pos hN0, ← Real.exp_add, mul_sub, mul_div_cancel₀ _ hl.ne']
  congr 1
  ring

/-- If the window quotient tends to `∞`, the window hypothesis of thm:simple holds for any
`C_T`. -/
theorem corFrozen_window_of_tendsto {g : ℕ → ℝ} (hg : Tendsto g atTop atTop) (C_T : ℝ) :
    ∃ c, C_T < c ∧ ∀ᶠ N : ℕ in atTop, c < g N :=
  ⟨C_T + 1, by linarith, hg.eventually_gt_atTop _⟩

/-- Corollary 1.2 (cor:frozen), first case, the corresponding source passage: `ν_N = N^{-δ}`, `0 < δ < 2/3`. -/
theorem cor_frozen_a_internal (T : ℝ) (hT : 0 < T) (f₀ : Phase → ℝ) (hf₀ : IsAdmissibleDatum f₀)
    (f : ℝ → Phase → ℝ) (hf : IsC1VlasovPoissonSolution 1 f₀ f)
    (hfs : HasLocallyBoundedSupport f)
    (Φ : Phase → ℝ → Phase) (hΦ : IsCharacteristicFlow T f Φ) :
    ∃ C : ℝ, ∀ δ : ℝ, 0 < δ → δ < 2 / 3 →
      (∀ N, 1 ≤ N → ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
          (X₀ V₀ : Ω → Fin N → Space) (W : Fin N → ℝ≥0 → Ω → Space),
          IsStandardLaunch P N f₀ X₀ V₀ W →
            (∃ X V, IsGlobalCollisionFreeSolution P N ((N : ℝ) ^ (-δ)) X₀ V₀ W X V) ∧
              PathwiseUnique P N ((N : ℝ) ^ (-δ)) X₀ V₀ W) ∧
      (∀ (Ω : ℕ → Type) [∀ N, MeasurableSpace (Ω N)] (P : ∀ N, Measure (Ω N))
          [∀ N, IsProbabilityMeasure (P N)]
          (X₀ V₀ : ∀ N, Ω N → Fin N → Space) (W : ∀ N, Fin N → ℝ≥0 → Ω N → Space)
          (X V : ∀ N, ℝ≥0 → Ω N → Fin N → Space),
          (∀ N, IsStandardLaunch (P N) N f₀ (X₀ N) (V₀ N) (W N)) →
          ∀ hS : ∀ N, IsGlobalCollisionFreeSolution (P N) N ((N : ℝ) ^ (-δ)) (X₀ N) (V₀ N) (W N) (X N) (V N),
          Tendsto (fun N => ∫⁻ ω, ⨆ t ∈ Icc (0 : ℝ) T,
              wasserstein 1 (empiricalMeasure fun i => phase (X N t.toNNReal ω i) (V N t.toNNReal ω i))
                (densityLaw (f t)) ∂P N) atTop (𝓝 0) ∧
          Tendsto (fun N => ∫⁻ ω,
              wasserstein 2 (empiricalMeasure fun i => particlePath T (X N) (V N) (hS N).2.1 ω i)
                ((densityLaw f₀).map (characteristicPath T f Φ hΦ)) ^ 2 ∂P N) atTop (𝓝 0) ∧
          ∀ᶠ N : ℕ in atTop, ∀ hN : 0 < N,
            (∫⁻ ω, wasserstein 2
                (empiricalMeasure fun i => particlePath T (X N) (V N) (hS N).2.1 ω i)
                ((densityLaw f₀).map (characteristicPath T f Φ hΦ)) ^ 2 ∂P N ≤
              ENNReal.ofReal (C * Real.exp
                (-(min (Real.log (1 / ((N : ℝ) ^ (-δ)))) (Real.log ((N : ℝ) ^ (2 / 3 : ℝ) * ((N : ℝ) ^ (-δ))))) / 100))) ∧
            (∫⁻ ω, edist (particlePath T (X N) (V N) (hS N).2.1 ω ⟨0, hN⟩)
                (characteristicPath T f Φ hΦ (phase (X₀ N ω ⟨0, hN⟩) (V₀ N ω ⟨0, hN⟩))) ^ 2 ∂P N ≤
              ENNReal.ofReal (C * Real.exp
                (-(min (Real.log (1 / ((N : ℝ) ^ (-δ)))) (Real.log ((N : ℝ) ^ (2 / 3 : ℝ) * ((N : ℝ) ^ (-δ))))) / 100)))) :=
  by
  obtain ⟨C_T, C, H⟩ := thm_simple_internal T hT f₀ hf₀ f hf hfs Φ hΦ
  exact ⟨C, fun δ hδ hδ' => H (fun N : ℕ => (N : ℝ) ^ (-δ)) (fun N hN => corFrozenA_pos N hN)
    (corFrozenA_tendsto hδ) (corFrozen_window_of_tendsto (corFrozenA_window hδ') C_T)⟩

/-- Corollary 1.2 (cor:frozen), second case, the corresponding source passage: `ν_N = N^{-2/3} e^{L_N}`. -/
theorem cor_frozen_b_internal (T : ℝ) (hT : 0 < T) (f₀ : Phase → ℝ) (hf₀ : IsAdmissibleDatum f₀)
    (f : ℝ → Phase → ℝ) (hf : IsC1VlasovPoissonSolution 1 f₀ f)
    (hfs : HasLocallyBoundedSupport f)
    (Φ : Phase → ℝ → Phase) (hΦ : IsCharacteristicFlow T f Φ) :
    ∃ C : ℝ, ∀ L : ℕ → ℝ, Tendsto (fun N : ℕ => L N / Real.sqrt (Real.log N)) atTop atTop →
      Tendsto (fun N : ℕ => L N / Real.log N) atTop (𝓝 0) →
      (∀ N, 1 ≤ N → ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
          (X₀ V₀ : Ω → Fin N → Space) (W : Fin N → ℝ≥0 → Ω → Space),
          IsStandardLaunch P N f₀ X₀ V₀ W →
            (∃ X V, IsGlobalCollisionFreeSolution P N ((N : ℝ) ^ (-(2 / 3 : ℝ)) * Real.exp (L N)) X₀ V₀ W X V) ∧
              PathwiseUnique P N ((N : ℝ) ^ (-(2 / 3 : ℝ)) * Real.exp (L N)) X₀ V₀ W) ∧
      (∀ (Ω : ℕ → Type) [∀ N, MeasurableSpace (Ω N)] (P : ∀ N, Measure (Ω N))
          [∀ N, IsProbabilityMeasure (P N)]
          (X₀ V₀ : ∀ N, Ω N → Fin N → Space) (W : ∀ N, Fin N → ℝ≥0 → Ω N → Space)
          (X V : ∀ N, ℝ≥0 → Ω N → Fin N → Space),
          (∀ N, IsStandardLaunch (P N) N f₀ (X₀ N) (V₀ N) (W N)) →
          ∀ hS : ∀ N, IsGlobalCollisionFreeSolution (P N) N ((N : ℝ) ^ (-(2 / 3 : ℝ)) * Real.exp (L N)) (X₀ N) (V₀ N) (W N) (X N) (V N),
          Tendsto (fun N => ∫⁻ ω, ⨆ t ∈ Icc (0 : ℝ) T,
              wasserstein 1 (empiricalMeasure fun i => phase (X N t.toNNReal ω i) (V N t.toNNReal ω i))
                (densityLaw (f t)) ∂P N) atTop (𝓝 0) ∧
          Tendsto (fun N => ∫⁻ ω,
              wasserstein 2 (empiricalMeasure fun i => particlePath T (X N) (V N) (hS N).2.1 ω i)
                ((densityLaw f₀).map (characteristicPath T f Φ hΦ)) ^ 2 ∂P N) atTop (𝓝 0) ∧
          ∀ᶠ N : ℕ in atTop, ∀ hN : 0 < N,
            (∫⁻ ω, wasserstein 2
                (empiricalMeasure fun i => particlePath T (X N) (V N) (hS N).2.1 ω i)
                ((densityLaw f₀).map (characteristicPath T f Φ hΦ)) ^ 2 ∂P N ≤
              ENNReal.ofReal (C * Real.exp
                (-(min (Real.log (1 / ((N : ℝ) ^ (-(2 / 3 : ℝ)) * Real.exp (L N)))) (Real.log ((N : ℝ) ^ (2 / 3 : ℝ) * ((N : ℝ) ^ (-(2 / 3 : ℝ)) * Real.exp (L N))))) / 100))) ∧
            (∫⁻ ω, edist (particlePath T (X N) (V N) (hS N).2.1 ω ⟨0, hN⟩)
                (characteristicPath T f Φ hΦ (phase (X₀ N ω ⟨0, hN⟩) (V₀ N ω ⟨0, hN⟩))) ^ 2 ∂P N ≤
              ENNReal.ofReal (C * Real.exp
                (-(min (Real.log (1 / ((N : ℝ) ^ (-(2 / 3 : ℝ)) * Real.exp (L N)))) (Real.log ((N : ℝ) ^ (2 / 3 : ℝ) * ((N : ℝ) ^ (-(2 / 3 : ℝ)) * Real.exp (L N))))) / 100)))) :=
  by
  obtain ⟨C_T, C, H⟩ := thm_simple_internal T hT f₀ hf₀ f hf hfs Φ hΦ
  exact ⟨C, fun L hL hL' =>
    H (fun N : ℕ => (N : ℝ) ^ (-(2 / 3 : ℝ)) * Real.exp (L N)) (corFrozenB_pos L)
      (corFrozenB_tendsto hL') (corFrozen_window_of_tendsto (corFrozenB_window hL) C_T)⟩

end TerminalFieldCoulomb.Recovery
