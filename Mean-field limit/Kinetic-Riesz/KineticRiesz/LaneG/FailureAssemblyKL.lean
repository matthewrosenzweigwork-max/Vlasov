module

public import KineticRiesz.LaneG.FailureAssemblyCondA
public import KineticRiesz.LaneG.FailureAssemblyLim

/-!
# th:failure, F20-main (CondB-3): the full-KL limits (C11 for `s > 0`, C12 for `s = 0`)

For good `N`, the final law `ν` is within `δ_N` (in KL) of the restored rescaled law `R` of a
sampled law `P₀` whose KL against `fc^{⊗N}` obeys the I4-J± bounds at level `γ_N`. Through
`kl_full_chain` (eq:correctentropy after `D`):
* `jplus_bounds_at`, `jplus_limit`: `KL(ν_{mn}) / (mn log mn) → L` (I4-J+ squeeze);
* `jzero_bounds_at`, `jzero_limit`: `c' N² ≤ KL(ν_N) ≤ C' N²` along `N = mn` (I4-J0).

Proof-internal helpers for th:failure (F20-main); unconditional.
-/

set_option autoImplicit false

public section
noncomputable section

namespace KineticRiesz.Impl.LaneG.Failure

open MeasureTheory Set Filter Topology KineticRiesz KineticRiesz.LaneG KineticRiesz.LaneG.Scaling
  KineticRiesz.LaneF
open scoped ENNReal NNReal

variable {d : ℕ}

/-- I4-J+ at one `N`: real two-sided bounds for `KL(ν)`. -/
theorem jplus_bounds_at {fc : Phase d → ℝ} (hfc : IsCcProbDensity fc) {a : ℝ} (ha : 0 < a)
    {N : ℕ} (h1 : 1 ≤ N) (P₀ : Measure (Config d N)) [IsProbabilityMeasure P₀]
    {γ δ L : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1) (hδ0 : 0 ≤ δ) (hL : 0 ≤ L)
    (hdom : (ENNReal.ofReal (1 - γ) • P₀).map (fun Z => Z ⟨0, h1⟩) ≤ densMeas fc)
    (hlo : ENNReal.ofReal ((L - γ) * ((N : ℝ) * Real.log (N : ℝ))) ≤
      InformationTheory.klDiv P₀ (prodLaw fc N))
    (hhi : InformationTheory.klDiv P₀ (prodLaw fc N) ≤
      ENNReal.ofReal ((L + γ) * ((N : ℝ) * Real.log (N : ℝ))))
    {ν : Measure (Config d N)}
    (hq1 : InformationTheory.klDiv ν (prodLaw (pushDens (phaseScale d ha.ne' ha.ne') fc) N) ≤
      InformationTheory.klDiv (restoreQ h1 (pushDens (phaseScale d ha.ne' ha.ne') fc)
          (ENNReal.ofReal (1 - γ) • P₀.map (scaleMap a a)) γ)
        (prodLaw (pushDens (phaseScale d ha.ne' ha.ne') fc) N) + ENNReal.ofReal δ)
    (hq2 : InformationTheory.klDiv (restoreQ h1 (pushDens (phaseScale d ha.ne' ha.ne') fc)
          (ENNReal.ofReal (1 - γ) • P₀.map (scaleMap a a)) γ)
        (prodLaw (pushDens (phaseScale d ha.ne' ha.ne') fc) N) ≤
      InformationTheory.klDiv ν (prodLaw (pushDens (phaseScale d ha.ne' ha.ne') fc) N) +
        ENNReal.ofReal δ) :
    InformationTheory.klDiv ν (prodLaw (pushDens (phaseScale d ha.ne' ha.ne') fc) N) ≠ ⊤ ∧
    (1 - γ) * (L - γ) * ((N : ℝ) * Real.log (N : ℝ)) ≤
      (InformationTheory.klDiv ν (prodLaw (pushDens (phaseScale d ha.ne' ha.ne') fc) N)).toReal +
        (Real.binEntropy γ + δ) ∧
    (InformationTheory.klDiv ν (prodLaw (pushDens (phaseScale d ha.ne' ha.ne') fc) N)).toReal ≤
      (1 - γ) * (L + γ) * ((N : ℝ) * Real.log (N : ℝ)) + (N : ℝ) * (γ * Real.log (1 / γ)) + δ := by
  have hlog : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by exact_mod_cast h1)
  have hNl : 0 ≤ (N : ℝ) * Real.log (N : ℝ) := mul_nonneg (Nat.cast_nonneg _) hlog
  have hl := mul_log_one_div_nonneg hγ0 hγ1.le
  have hKP : InformationTheory.klDiv P₀ (prodLaw fc N) ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top hhi
  obtain ⟨hc1, hc2⟩ := kl_full_chain ha hfc h1 P₀ hγ0 hγ1 hdom hKP
  have h1γ : 0 ≤ 1 - γ := by linarith
  have hA : 0 ≤ (1 - γ) * ((L + γ) * ((N : ℝ) * Real.log (N : ℝ))) :=
    mul_nonneg h1γ (mul_nonneg (by linarith) hNl)
  have hB : 0 ≤ (N : ℝ) * γ * Real.log (1 / γ) := by
    rw [mul_assoc]; exact mul_nonneg (Nat.cast_nonneg _) hl
  have hU : InformationTheory.klDiv ν (prodLaw (pushDens (phaseScale d ha.ne' ha.ne') fc) N) ≤
      ENNReal.ofReal ((1 - γ) * (L + γ) * ((N : ℝ) * Real.log (N : ℝ)) +
        (N : ℝ) * (γ * Real.log (1 / γ)) + δ) := by
    refine hq1.trans ((add_le_add_left (hc1.trans (add_le_add_left
      (mul_le_mul_of_nonneg_left hhi zero_le) _)) _).trans (le_of_eq ?_))
    rw [← ENNReal.ofReal_mul h1γ, ← ENNReal.ofReal_add hA hB, ← ENNReal.ofReal_add (by positivity) hδ0]
    congr 1; ring
  have hne := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hU
  refine ⟨hne, ?_, ENNReal.toReal_le_of_le_ofReal (by
    have : 0 ≤ (N : ℝ) * (γ * Real.log (1 / γ)) := mul_nonneg (Nat.cast_nonneg _) hl
    nlinarith) hU⟩
  have hbe : 0 ≤ Real.binEntropy γ := Real.binEntropy_nonneg hγ0.le hγ1.le
  have hlow : ENNReal.ofReal ((1 - γ) * (L - γ) * ((N : ℝ) * Real.log (N : ℝ))) ≤
      ENNReal.ofReal ((InformationTheory.klDiv ν
        (prodLaw (pushDens (phaseScale d ha.ne' ha.ne') fc) N)).toReal + (Real.binEntropy γ + δ)) := by
    rw [mul_assoc, ENNReal.ofReal_mul h1γ]
    refine ((mul_le_mul_of_nonneg_left hlo zero_le).trans hc2).trans
      ((add_le_add_left hq2 _).trans (le_of_eq ?_))
    rw [ENNReal.ofReal_add ENNReal.toReal_nonneg (by positivity), ENNReal.ofReal_toReal hne,
      ENNReal.ofReal_add hbe hδ0]
    ring
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 hlow

/-- C11 (`s > 0`): `KL(ν_{mn}) / (mn log mn) → L`. -/
theorem jplus_limit {fc : Phase d → ℝ} (hfc : IsCcProbDensity fc) {a : ℝ} (ha : 0 < a)
    {m : ℕ} (hm : 0 < m) {μ : (N : ℕ) → Measure (Config d N)} {good : ℕ → Prop} {γN δN : ℕ → ℝ}
    (hγ : Tendsto γN atTop (𝓝 0)) (hγ0 : ∀ N, 0 < γN N) (hγ1 : ∀ N, γN N < 1)
    (hδ : Tendsto δN atTop (𝓝 0)) (hδ0 : ∀ N, 0 ≤ δN N) (L : ℝ) (hL : 0 ≤ L)
    (hev : ∀ᶠ n in atTop, good (m * n))
    (hgood : ∀ N, good N → ∃ (h1 : 1 ≤ N) (P₀ : Measure (Config d N)) (_ : IsProbabilityMeasure P₀),
      (ENNReal.ofReal (1 - γN N) • P₀).map (fun Z => Z ⟨0, h1⟩) ≤ densMeas fc ∧
      ENNReal.ofReal ((L - γN N) * ((N : ℝ) * Real.log (N : ℝ))) ≤
        InformationTheory.klDiv P₀ (prodLaw fc N) ∧
      InformationTheory.klDiv P₀ (prodLaw fc N) ≤
        ENNReal.ofReal ((L + γN N) * ((N : ℝ) * Real.log (N : ℝ))) ∧
      InformationTheory.klDiv (μ N) (prodLaw (pushDens (phaseScale d ha.ne' ha.ne') fc) N) ≤
        InformationTheory.klDiv (restoreQ h1 (pushDens (phaseScale d ha.ne' ha.ne') fc)
            (ENNReal.ofReal (1 - γN N) • P₀.map (scaleMap a a)) (γN N))
          (prodLaw (pushDens (phaseScale d ha.ne' ha.ne') fc) N) + ENNReal.ofReal (δN N) ∧
      InformationTheory.klDiv (restoreQ h1 (pushDens (phaseScale d ha.ne' ha.ne') fc)
            (ENNReal.ofReal (1 - γN N) • P₀.map (scaleMap a a)) (γN N))
          (prodLaw (pushDens (phaseScale d ha.ne' ha.ne') fc) N) ≤
        InformationTheory.klDiv (μ N) (prodLaw (pushDens (phaseScale d ha.ne' ha.ne') fc) N) +
          ENNReal.ofReal (δN N)) :
    Tendsto (fun n : ℕ =>
        InformationTheory.klDiv (μ (m * n)) (prodLaw (pushDens (phaseScale d ha.ne' ha.ne') fc) (m * n)) /
          ENNReal.ofReal (((m * n : ℕ) : ℝ) * Real.log ((m * n : ℕ) : ℝ)))
      atTop (𝓝 (ENNReal.ofReal L)) := by
  have hmn : Tendsto (fun n : ℕ => m * n) atTop atTop := tendsto_id.const_mul_atTop' hm
  have hNt : Tendsto (fun n : ℕ => ((m * n : ℕ) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hmn
  have hkey : ∀ᶠ n in atTop,
      InformationTheory.klDiv (μ (m * n))
        (prodLaw (pushDens (phaseScale d ha.ne' ha.ne') fc) (m * n)) ≠ ⊤ ∧
      (1 - γN (m * n)) * (L - γN (m * n)) * (((m * n : ℕ) : ℝ) * Real.log ((m * n : ℕ) : ℝ)) ≤
        (InformationTheory.klDiv (μ (m * n))
          (prodLaw (pushDens (phaseScale d ha.ne' ha.ne') fc) (m * n))).toReal +
          (Real.binEntropy (γN (m * n)) + δN (m * n)) ∧
      (InformationTheory.klDiv (μ (m * n))
          (prodLaw (pushDens (phaseScale d ha.ne' ha.ne') fc) (m * n))).toReal ≤
        (1 - γN (m * n)) * (L + γN (m * n)) * (((m * n : ℕ) : ℝ) * Real.log ((m * n : ℕ) : ℝ)) +
          ((m * n : ℕ) : ℝ) * (γN (m * n) * Real.log (1 / γN (m * n))) + δN (m * n) := by
    filter_upwards [hev] with n hg
    obtain ⟨h1, P₀, hP, hdom, hlo, hhi, hq1, hq2⟩ := hgood _ hg
    exact jplus_bounds_at hfc ha h1 P₀ (hγ0 _) (hγ1 _) (hδ0 _) hL hdom hlo hhi hq1 hq2
  have hreal := tendsto_div_mul_log_of_bounds (N := fun n : ℕ => ((m * n : ℕ) : ℝ)) hNt
    (γ := fun n => γN (m * n)) (δ := fun n => δN (m * n))
    (t := fun n => (InformationTheory.klDiv (μ (m * n))
      (prodLaw (pushDens (phaseScale d ha.ne' ha.ne') fc) (m * n))).toReal)
    (hγ.comp hmn) (hδ.comp hmn) L (hkey.mono fun n h => h.2.1) (hkey.mono fun n h => h.2.2)
  refine (ENNReal.tendsto_ofReal hreal).congr' ?_
  filter_upwards [hkey, (tendsto_mul_log_atTop hNt).eventually_gt_atTop 0] with n hk hp
  rw [ENNReal.ofReal_div_of_pos hp, ENNReal.ofReal_toReal hk.1]

/-- I4-J0 at one `N`: `(c/4) N² ≤ KL(ν) ≤ (C+2) N²` once `c N² ≥ 8`. -/
theorem jzero_bounds_at {fc : Phase d → ℝ} (hfc : IsCcProbDensity fc) {a : ℝ} (ha : 0 < a)
    {N : ℕ} (h1 : 1 ≤ N) (P₀ : Measure (Config d N)) [IsProbabilityMeasure P₀]
    {γ δ c C : ℝ} (hγ0 : 0 < γ) (hγ12 : γ ≤ 1 / 2) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) (hC : 0 < C)
    (hcN : 8 ≤ c * (N : ℝ) ^ 2)
    (hdom : (ENNReal.ofReal (1 - γ) • P₀).map (fun Z => Z ⟨0, h1⟩) ≤ densMeas fc)
    (hlo : ENNReal.ofReal (c * (N : ℝ) ^ 2) ≤ InformationTheory.klDiv P₀ (prodLaw fc N))
    (hhi : InformationTheory.klDiv P₀ (prodLaw fc N) ≤ ENNReal.ofReal (C * (N : ℝ) ^ 2))
    {ν : Measure (Config d N)}
    (hq1 : InformationTheory.klDiv ν (prodLaw (pushDens (phaseScale d ha.ne' ha.ne') fc) N) ≤
      InformationTheory.klDiv (restoreQ h1 (pushDens (phaseScale d ha.ne' ha.ne') fc)
          (ENNReal.ofReal (1 - γ) • P₀.map (scaleMap a a)) γ)
        (prodLaw (pushDens (phaseScale d ha.ne' ha.ne') fc) N) + ENNReal.ofReal δ)
    (hq2 : InformationTheory.klDiv (restoreQ h1 (pushDens (phaseScale d ha.ne' ha.ne') fc)
          (ENNReal.ofReal (1 - γ) • P₀.map (scaleMap a a)) γ)
        (prodLaw (pushDens (phaseScale d ha.ne' ha.ne') fc) N) ≤
      InformationTheory.klDiv ν (prodLaw (pushDens (phaseScale d ha.ne' ha.ne') fc) N) +
        ENNReal.ofReal δ) :
    ENNReal.ofReal (c / 4 * (N : ℝ) ^ 2) ≤
        InformationTheory.klDiv ν (prodLaw (pushDens (phaseScale d ha.ne' ha.ne') fc) N) ∧
      InformationTheory.klDiv ν (prodLaw (pushDens (phaseScale d ha.ne' ha.ne') fc) N) ≤
        ENNReal.ofReal ((C + 2) * (N : ℝ) ^ 2) := by
  have hγ1 : γ < 1 := by linarith
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast h1
  have hN2 : (N : ℝ) ≤ (N : ℝ) ^ 2 := by nlinarith
  have hKP : InformationTheory.klDiv P₀ (prodLaw fc N) ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top hhi
  obtain ⟨hc1, hc2⟩ := kl_full_chain ha hfc h1 P₀ hγ0 hγ1 hdom hKP
  have h1γ : 0 ≤ 1 - γ := by linarith
  have hl1 := mul_log_one_div_le_one hγ0
  have hl0 := mul_log_one_div_nonneg hγ0 hγ1.le
  constructor
  · by_cases hne : InformationTheory.klDiv ν
        (prodLaw (pushDens (phaseScale d ha.ne' ha.ne') fc) N) = ⊤
    · rw [hne]; exact le_top
    have hbe : 0 ≤ Real.binEntropy γ := Real.binEntropy_nonneg hγ0.le hγ1.le
    have hbe2 : Real.binEntropy γ ≤ 1 :=
      Real.binEntropy_le_log_two.trans ((Real.log_le_sub_one_of_pos two_pos).trans (by norm_num))
    have hlow : ENNReal.ofReal ((1 - γ) * (c * (N : ℝ) ^ 2)) ≤
        ENNReal.ofReal ((InformationTheory.klDiv ν
          (prodLaw (pushDens (phaseScale d ha.ne' ha.ne') fc) N)).toReal + (δ + Real.binEntropy γ)) := by
      rw [ENNReal.ofReal_mul h1γ]
      refine ((mul_le_mul_of_nonneg_left hlo zero_le).trans hc2).trans
        ((add_le_add_left hq2 _).trans (le_of_eq ?_))
      rw [ENNReal.ofReal_add ENNReal.toReal_nonneg (by positivity), ENNReal.ofReal_toReal hne,
        ENNReal.ofReal_add hδ0 hbe, add_assoc]
    have hr := (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 hlow
    rw [← ENNReal.ofReal_toReal hne]
    refine ENNReal.ofReal_le_ofReal ?_
    nlinarith
  · refine hq1.trans ((add_le_add_left (hc1.trans (add_le_add_left
      (mul_le_mul_of_nonneg_left hhi zero_le) _)) _).trans ?_)
    have hA0 : 0 ≤ (1 - γ) * (C * (N : ℝ) ^ 2) := mul_nonneg h1γ (by positivity)
    have hB0 : 0 ≤ (N : ℝ) * γ * Real.log (1 / γ) := by
      rw [mul_assoc]; exact mul_nonneg (Nat.cast_nonneg _) hl0
    rw [← ENNReal.ofReal_mul h1γ, ← ENNReal.ofReal_add hA0 hB0,
      ← ENNReal.ofReal_add (add_nonneg hA0 hB0) hδ0]
    refine ENNReal.ofReal_le_ofReal ?_
    have h3 : (N : ℝ) * γ * Real.log (1 / γ) ≤ N := by
      rw [mul_assoc]; exact mul_le_of_le_one_right (Nat.cast_nonneg _) hl1
    have h4 : (1 - γ) * (C * (N : ℝ) ^ 2) ≤ C * (N : ℝ) ^ 2 := by
      have : 0 ≤ C * (N : ℝ) ^ 2 := by positivity
      nlinarith
    nlinarith

/-- C12 (`s = 0`): two-sided `N²` bounds along `N = mn`. -/
theorem jzero_limit {fc : Phase d → ℝ} (hfc : IsCcProbDensity fc) {a : ℝ} (ha : 0 < a)
    {m : ℕ} (hm : 0 < m) {μ : (N : ℕ) → Measure (Config d N)} {good : ℕ → Prop} {γN δN : ℕ → ℝ}
    (hγ0 : ∀ N, 0 < γN N) (hγ12 : ∀ N, γN N ≤ 1 / 2) (hδ0 : ∀ N, 0 ≤ δN N)
    (hδ1 : ∀ N, δN N ≤ 1) {c C : ℝ} (hc : 0 < c) (hC : 0 < C)
    (hev : ∀ᶠ n in atTop, good (m * n))
    (hgood : ∀ N, good N → ∃ (h1 : 1 ≤ N) (P₀ : Measure (Config d N)) (_ : IsProbabilityMeasure P₀),
      (ENNReal.ofReal (1 - γN N) • P₀).map (fun Z => Z ⟨0, h1⟩) ≤ densMeas fc ∧
      ENNReal.ofReal (c * (N : ℝ) ^ 2) ≤ InformationTheory.klDiv P₀ (prodLaw fc N) ∧
      InformationTheory.klDiv P₀ (prodLaw fc N) ≤ ENNReal.ofReal (C * (N : ℝ) ^ 2) ∧
      InformationTheory.klDiv (μ N) (prodLaw (pushDens (phaseScale d ha.ne' ha.ne') fc) N) ≤
        InformationTheory.klDiv (restoreQ h1 (pushDens (phaseScale d ha.ne' ha.ne') fc)
            (ENNReal.ofReal (1 - γN N) • P₀.map (scaleMap a a)) (γN N))
          (prodLaw (pushDens (phaseScale d ha.ne' ha.ne') fc) N) + ENNReal.ofReal (δN N) ∧
      InformationTheory.klDiv (restoreQ h1 (pushDens (phaseScale d ha.ne' ha.ne') fc)
            (ENNReal.ofReal (1 - γN N) • P₀.map (scaleMap a a)) (γN N))
          (prodLaw (pushDens (phaseScale d ha.ne' ha.ne') fc) N) ≤
        InformationTheory.klDiv (μ N) (prodLaw (pushDens (phaseScale d ha.ne' ha.ne') fc) N) +
          ENNReal.ofReal (δN N)) :
    ∃ c' C' : ℝ, 0 < c' ∧ 0 < C' ∧ ∀ᶠ n : ℕ in atTop,
      ENNReal.ofReal (c' * ((m * n : ℕ) : ℝ) ^ 2) ≤
        InformationTheory.klDiv (μ (m * n))
          (prodLaw (pushDens (phaseScale d ha.ne' ha.ne') fc) (m * n)) ∧
      InformationTheory.klDiv (μ (m * n))
          (prodLaw (pushDens (phaseScale d ha.ne' ha.ne') fc) (m * n)) ≤
        ENNReal.ofReal (C' * ((m * n : ℕ) : ℝ) ^ 2) := by
  refine ⟨c / 4, C + 2, by positivity, by positivity, ?_⟩
  have hNt : Tendsto (fun n : ℕ => ((m * n : ℕ) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_id.const_mul_atTop' hm)
  filter_upwards [hev, hNt.eventually_ge_atTop (8 / c), hNt.eventually_ge_atTop 1] with n hg h8 h1'
  obtain ⟨h1, P₀, hP, hdom, hlo, hhi, hq1, hq2⟩ := hgood _ hg
  have hcN : 8 ≤ c * ((m * n : ℕ) : ℝ) ^ 2 := by
    have : 8 ≤ c * ((m * n : ℕ) : ℝ) := by rwa [div_le_iff₀' hc] at h8
    nlinarith
  exact jzero_bounds_at hfc ha h1 P₀ (hγ0 _) (hγ12 _) (hδ0 _) (hδ1 _) hC hcN hdom hlo hhi hq1 hq2

end KineticRiesz.Impl.LaneG.Failure
