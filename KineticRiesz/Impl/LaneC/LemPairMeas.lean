module

public import KineticRiesz.Impl.LaneC.LemPairCore

/-!
# lem:pair: measurability of `B_t`, `A_t` in the endpoint pair

`zz ↦ ∫_{u₀}^t g(u, zz) du` is Borel whenever each `g(u, ·)` is continuous and `g` is bounded:
the set where `g(·, zz)` is interval integrable is closed, the integral is continuous on it by
dominated convergence, and vanishes off it. No measurability in `u` is used.
-/

set_option autoImplicit false

public section

open Set Filter Topology MeasureTheory Metric
open scoped NNReal ENNReal ContDiff

namespace KineticRiesz.Impl.LaneC.LemPairAux

open KineticRiesz KineticRiesz.LaneC.Sec2 KineticRiesz.Impl.LaneC.PairFlow

variable {d : ℕ}

theorem measurable_intervalIntegral_of_continuous {X : Type*} [TopologicalSpace X]
    [FirstCountableTopology X] [MeasurableSpace X] [OpensMeasurableSpace X] {g : ℝ → X → ℝ}
    {u₀ t Bd : ℝ} (hut : u₀ ≤ t) (hb : ∀ u ∈ Ioc u₀ t, ∀ x, ‖g u x‖ ≤ Bd)
    (hc : ∀ u ∈ Ioc u₀ t, Continuous (g u)) :
    Measurable fun x => ∫ u in u₀..t, g u x := by
  classical
  haveI : IsFiniteMeasure (volume.restrict (Ioc u₀ t)) := ⟨by simp⟩
  set E : Set X := {x | IntervalIntegrable (fun u => g u x) volume u₀ t} with hEdef
  have hII : ∀ x, AEStronglyMeasurable (fun u => g u x) (volume.restrict (Ioc u₀ t)) →
      x ∈ E := by
    intro x hx
    refine (intervalIntegrable_iff_integrableOn_Ioc_of_le hut).2 ?_
    refine Integrable.of_bound hx Bd ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
    exact hb u hu x
  have hE : IsClosed E := by
    refine IsSeqClosed.isClosed fun xs x hxs hlim => hII x ?_
    refine aestronglyMeasurable_of_tendsto_ae atTop (f := fun n u => g u (xs n))
      (fun n => ((intervalIntegrable_iff_integrableOn_Ioc_of_le hut).1 (hxs n)).1) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
    exact ((hc u hu).tendsto x).comp hlim
  have hcont : ContinuousOn (fun x => ∫ u in u₀..t, g u x) E := by
    intro x _
    refine intervalIntegral.continuousWithinAt_of_dominated_interval (bound := fun _ => Bd)
      ?_ ?_ intervalIntegrable_const ?_
    · refine eventually_nhdsWithin_of_forall fun y hy => ?_
      rw [uIoc_of_le hut]
      exact ((intervalIntegrable_iff_integrableOn_Ioc_of_le hut).1 hy).1
    · refine eventually_nhdsWithin_of_forall fun y _ => ?_
      refine Eventually.of_forall fun u hu => ?_
      rw [uIoc_of_le hut] at hu
      exact hb u hu y
    · refine Eventually.of_forall fun u hu => ?_
      rw [uIoc_of_le hut] at hu
      exact (hc u hu).continuousWithinAt
  have heq : (fun x => ∫ u in u₀..t, g u x) = E.piecewise (fun x => ∫ u in u₀..t, g u x) 0 := by
    funext x
    by_cases hx : x ∈ E
    · simp [piecewise, hx]
    · simp only [piecewise, hx, if_false, Pi.zero_apply]
      exact intervalIntegral.integral_undef hx
  rw [heq]
  exact hcont.measurable_piecewise continuousOn_const hE.measurableSet

theorem Kr_continuous {K : Pos d → Pos d} {χ : Pos d → ℝ} {r : ℝ} (hχ : IsRadialCutoff χ)
    (hKc : ContinuousOn K {0}ᶜ) (hr : 0 < r) : Continuous (Kr K χ r) := by
  have hχc : Continuous χ := hχ.1.continuous
  refine continuous_iff_continuousAt.2 fun y => ?_
  by_cases hy : y = 0
  · subst hy
    have h0 : Kr K χ r =ᶠ[𝓝 0] fun _ => 0 := by
      filter_upwards [ball_mem_nhds (0 : Pos d) (half_pos hr)] with y hy'
      rw [mem_ball, dist_zero_right] at hy'
      unfold Kr
      split_ifs with h
      · rfl
      · have h1 : ‖r⁻¹ • y‖ < 1 := by
          rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hr, inv_mul_lt_iff₀ hr]; linarith
        have h2 : ‖(2 / r) • y‖ < 1 := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity), div_mul_eq_mul_div,
            div_lt_one hr]; linarith
        rw [hχ.2.2.2.1 _ h1, hχ.2.2.2.1 _ h2, sub_self, zero_smul]
    have : Kr K χ r 0 = 0 := by simp [Kr]
    exact continuousAt_const.congr h0.symm
  · have hev : Kr K χ r =ᶠ[𝓝 y] fun y => (χ (r⁻¹ • y) - χ ((2 / r) • y)) • K y := by
      filter_upwards [isOpen_compl_singleton.mem_nhds hy] with y' hy'
      simp [Kr, show y' ≠ 0 from hy']
    refine ContinuousAt.congr ?_ hev.symm
    refine ContinuousAt.smul ((hχc.comp (continuous_const_smul _)).sub
      (hχc.comp (continuous_const_smul _))).continuousAt ?_
    exact hKc.continuousAt (isOpen_compl_singleton.mem_nhds hy)

theorem pairG_continuous {K : Pos d → Pos d} {χ : Pos d → ℝ} {ψ : ℝ → ℝ} {r b lam : ℝ}
    {cutoff : Bool} {g a : Phase d → ℝ} (hχ : IsRadialCutoff χ) (hKc : ContinuousOn K {0}ᶜ)
    (hr : 0 < r) (ha : Continuous a) (hRS : Continuous fun z => ψ (a z / b) • velScore g z) :
    Continuous fun p : Phase d × Phase d => pairG K χ ψ r b lam cutoff g a p.1 p.2 := by
  have hKr := Kr_continuous hχ hKc hr
  have hχc : Continuous χ := hχ.1.continuous
  unfold pairG
  refine Continuous.mul ?_ ?_
  · exact (hKr.comp (by fun_prop)).inner (hRS.comp continuous_fst)
  · cases cutoff
    · exact continuous_const
    · simp only [if_true]
      have : (fun p : Phase d × Phase d => 1 - χ ((lam * (a p.1 + b)⁻¹)⁻¹ • (p.1.2 - p.2.2))) =
          fun p => 1 - χ ((lam⁻¹ * (a p.1 + b)) • (p.1.2 - p.2.2)) := by
        funext p; rw [mul_inv, inv_inv]
      rw [this]
      exact continuous_const.sub (hχc.comp (((continuous_const.mul
        ((ha.comp continuous_fst).add continuous_const))).smul
        ((continuous_snd.comp continuous_fst).sub (continuous_snd.comp continuous_snd))))

/-- `B_t` and `A_t` are Borel functions of the endpoint pair. -/
theorem pairB_pairA_measurable {K : Pos d → Pos d} {χ : Pos d → ℝ} {ψ : ℝ → ℝ}
    {f : ℝ → Phase d → ℝ} {a : ℝ → Phase d → ℝ} {N : ℕ} {R u₀ t r b lam h Bd : ℝ}
    {L LR : ℝ≥0} {cutoff : Bool} {P : Phase d × Phase d → ℝ → Phase d × Phase d}
    (hχ : IsRadialCutoff χ) (hKc : ContinuousOn K {0}ᶜ) (hr : 0 < r)
    (hP : IsPairPath K χ f N R u₀ t P)
    (hF : ∀ u ∈ Icc u₀ t, LipschitzWith L (vlasovForce K (f u)))
    (hKR : LipschitzWith LR (KR K χ R)) (hN : 2 ≤ N) (hh : 0 < h) (hut : u₀ ≤ t)
    (hth : t - u₀ ≤ h) (ha : ∀ u ∈ Icc u₀ t, Continuous (a u))
    (hRS : ∀ u ∈ Icc u₀ t, Continuous fun z => ψ (a u z / b) • velScore (f u) z)
    (hBd : ∀ u ∈ Icc u₀ t, ∀ z₁ z₂, |pairG K χ ψ r b lam cutoff (f u) (a u) z₁ z₂| ≤ Bd) :
    Measurable (pairB K χ ψ f a r b lam h u₀ t cutoff P) ∧
      Measurable (pairA K χ ψ f a r b lam h u₀ t cutoff P) := by
  have hFm : ∀ u ∈ Ioc u₀ t, LipschitzWith L (vlasovForce K (f u)) := fun u hu =>
    hF u (Ioc_subset_Icc_self hu)
  have hPc := pairPath_continuousOn hFm hKR hN hP
  have hPu : ∀ u ∈ Icc u₀ t, Continuous fun zz => P zz u := fun u hu =>
    hPc.comp_continuous (f := fun zz : Phase d × Phase d => (zz, u)) (continuous_id.prodMk continuous_const) fun zz => ⟨mem_univ _, hu⟩
  have hGc : ∀ u ∈ Icc u₀ t, Continuous fun zz =>
      pairG K χ ψ r b lam cutoff (f u) (a u) (P zz u).1 (P zz u).2 := fun u hu =>
    (pairG_continuous hχ hKc hr (ha u hu) (hRS u hu)).comp (hPu u hu)
  have hBd0 : 0 ≤ Bd := (abs_nonneg _).trans (hBd t ⟨hut, le_rfl⟩ 0 0)
  constructor
  · refine measurable_intervalIntegral_of_continuous (Bd := Bd) hut (fun u hu zz => ?_)
      (fun u hu => (continuous_const.mul (hGc u (Ioc_subset_Icc_self hu))))
    have hw0 : 0 ≤ 1 - (t - u) / h := by
      rw [sub_nonneg, div_le_one hh]; linarith [hu.1]
    have hw1 : 1 - (t - u) / h ≤ 1 := by
      have : 0 ≤ (t - u) / h := div_nonneg (by linarith [hu.2]) hh.le
      linarith
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hw0]
    calc (1 - (t - u) / h) * |pairG K χ ψ r b lam cutoff (f u) (a u) (P zz u).1 (P zz u).2|
        ≤ 1 * Bd := mul_le_mul hw1 (hBd u (Ioc_subset_Icc_self hu) _ _) (abs_nonneg _)
          zero_le_one
      _ = Bd := one_mul _
  · exact (measurable_intervalIntegral_of_continuous (Bd := Bd) hut
      (fun u hu zz => by rw [Real.norm_eq_abs]; exact hBd u (Ioc_subset_Icc_self hu) _ _)
      (fun u hu => hGc u (Ioc_subset_Icc_self hu))).const_mul _

end KineticRiesz.Impl.LaneC.LemPairAux
