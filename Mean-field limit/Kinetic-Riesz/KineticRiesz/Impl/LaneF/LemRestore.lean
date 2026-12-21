module

public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Topology.MetricSpace.Holder
public import Mathlib.Topology.Semicontinuity.Defs
public import Mathlib.Topology.Algebra.Support
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.Analysis.Normed.Lp.PiLp
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.TotalVariation.Defs
public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import Mathlib.Topology.ContinuousMap.Bounded.Basic
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Topology.EMetricSpace.Lipschitz
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.MeasureTheory.Function.LpSeminorm.Defs
public import Mathlib.Topology.Order.ProjIcc
public import KineticRiesz.Frozen.Shared.Config
public import KineticRiesz.Frozen.Shared.IsProbDensity
public import KineticRiesz.Frozen.Shared.IsSymmetric
public import KineticRiesz.Frozen.LaneF.ParticleEnergyTrunc
public import KineticRiesz.Frozen.LaneF.RestoreQ
public import KineticRiesz.Frozen.LaneF.RestoreR
public import KineticRiesz.Frozen.LaneF.VlasovEnergyTrunc
public import KineticRiesz.Frozen.Shared.Phase
public import KineticRiesz.Frozen.Shared.Pos
public import KineticRiesz.Frozen.Shared.VlasovEnergyFinite
public import KineticRiesz.Frozen.Shared.densMeas
public import KineticRiesz.Frozen.Shared.kineticPart
public import KineticRiesz.Frozen.Shared.margLE
public import KineticRiesz.Frozen.Shared.particleEnergy
public import KineticRiesz.Frozen.Shared.prodLaw
public import KineticRiesz.Frozen.Shared.spatialDensityL
public import KineticRiesz.Frozen.Shared.vlasovEnergy
public import KineticRiesz.Impl.LaneF.RestoreBasic
public import KineticRiesz.Impl.LaneF.RestoreEntropy
public import KineticRiesz.Impl.LaneF.RestoreEnergy
public import KineticRiesz.Impl.LaneF.RestorePotential

/-!
# Provider for `KineticRiesz.LaneF.lem_restore` (Lemma 4.4, l.4944-4959)

Exports `KineticRiesz.Impl.LaneF.lem_restore` at the exact frozen type. Clause 1 (first marginal)
is `restore_map_restoreQ` (R1); the entropy sandwich specializes `restore_klDiv_mix_upper/lower`
(R4/R5) to `A = P̄_k`, `B = r^{⊗k}` (R2, R3); the two energy clauses are
`restore_energy_small` (R6-R8) with `W = g_s` and `W = max(g_0, -L)` (R6 instances, R9).
-/

set_option autoImplicit false

public section

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal

namespace KineticRiesz.Impl.LaneF

open KineticRiesz KineticRiesz.LaneF

/-- R3: the entropy sandwich eq:correctentropy for one `k`. -/
theorem restore_entropy_clause {d N : ℕ} (h1 : 1 ≤ N) {f : Phase d → ℝ} (hf : IsProbDensity f)
    {P : Measure (Config d N)} {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (hP : P univ = ENNReal.ofReal (1 - γ)) (hle : P.map (fun Z => Z ⟨0, h1⟩) ≤ densMeas f)
    {k : ℕ} (hk : k ≤ N)
    (hKL : InformationTheory.klDiv (margLE k hk ((ENNReal.ofReal (1 - γ))⁻¹ • P)) (prodLaw f k) ≠ ⊤) :
    InformationTheory.klDiv (margLE k hk (restoreQ h1 f P γ)) (prodLaw f k) ≤
        ENNReal.ofReal (1 - γ) *
          InformationTheory.klDiv (margLE k hk ((ENNReal.ofReal (1 - γ))⁻¹ • P)) (prodLaw f k)
        + ENNReal.ofReal (k * γ * Real.log (1 / γ)) ∧
      ENNReal.ofReal (1 - γ) *
          InformationTheory.klDiv (margLE k hk ((ENNReal.ofReal (1 - γ))⁻¹ • P)) (prodLaw f k) ≤
        InformationTheory.klDiv (margLE k hk (restoreQ h1 f P γ)) (prodLaw f k)
          + ENNReal.ofReal (Real.binEntropy γ) := by
  set a : ℝ≥0∞ := ENNReal.ofReal (1 - γ) with ha
  have ha0 : a ≠ 0 := by rw [ha]; simpa using hγ1
  have hat : a ≠ ⊤ := ENNReal.ofReal_ne_top
  set r := restoreR h1 f P γ with hr
  have hrp : IsProbabilityMeasure r := restore_restoreR_isProb h1 hf hγ0 hγ1 hP hle
  have hμp : IsProbabilityMeasure (densMeas f) := restore_densMeas_isProb hf
  have hmeas : Measurable fun Z : Config d N => fun i : Fin k => Z (Fin.castLE hk i) :=
    by fun_prop
  have hPbar : IsProbabilityMeasure (a⁻¹ • P) := by
    constructor
    rw [Measure.smul_apply, hP, smul_eq_mul, ENNReal.inv_mul_cancel ha0 hat]
  have hA : IsProbabilityMeasure (margLE k hk (a⁻¹ • P)) := by
    unfold margLE; infer_instance
  have hπ : IsProbabilityMeasure (prodLaw f k) := by
    unfold prodLaw; infer_instance
  set c : ℝ≥0∞ := (ENNReal.ofReal γ)⁻¹ with hc
  have hc0 : c ≠ 0 := ENNReal.inv_ne_zero.2 ENNReal.ofReal_ne_top
  have hct : c ≠ ⊤ := ENNReal.inv_ne_top.2 (by simpa using hγ0)
  have hcμ : IsFiniteMeasure (c • densMeas f) := by
    constructor
    rw [Measure.smul_apply, smul_eq_mul]
    exact ENNReal.mul_lt_top hct.lt_top (measure_lt_top _ _)
  have hB : Measure.pi (fun _ : Fin k => r) ≤ c ^ k • prodLaw f k := by
    have h := restore_pi_mono (restore_restoreR_le h1 f P γ) k
    rw [restore_pi_smul (densMeas f) hct k] at h
    unfold prodLaw
    exact h
  have hQ : margLE k hk (restoreQ h1 f P γ) =
      a • margLE k hk (a⁻¹ • P) + ENNReal.ofReal γ • Measure.pi (fun _ : Fin k => r) := by
    rw [← restore_margLE_pi r hk]
    unfold margLE
    rw [← Measure.map_smul, ← Measure.map_smul, ← Measure.map_add _ _ hmeas, smul_smul,
      ENNReal.mul_inv_cancel ha0 hat, one_smul, restoreQ]
    all_goals exact hmeas.aemeasurable
  have hAac := (InformationTheory.klDiv_ne_top_iff.1 hKL).1
  have hlog : γ * Real.log (c ^ k).toReal = k * γ * Real.log (1 / γ) := by
    rw [ENNReal.toReal_pow, hc, ENNReal.toReal_inv, ENNReal.toReal_ofReal hγ0.le, Real.log_pow,
      one_div]
    ring
  rw [hQ]
  refine ⟨?_, ?_⟩
  · have := restore_klDiv_mix_upper (margLE k hk (a⁻¹ • P)) (Measure.pi fun _ : Fin k => r)
      (prodLaw f k) hAac (pow_ne_zero k hc0) (ENNReal.pow_ne_top hct) hB hγ0 hγ1
    rwa [hlog] at this
  · exact restore_klDiv_mix_lower (margLE k hk (a⁻¹ • P)) (Measure.pi fun _ : Fin k => r)
      (prodLaw f k) hAac (restore_ac_of_le_smul hB) hγ0 hγ1

/-- Lemma 4.4 (lem:restore), provider at the frozen type. -/
theorem lem_restore (d : ℕ) (s : ℝ) (hd : 2 ≤ d) (hs0 : 0 ≤ s) (hs : s < (d : ℝ) - 1)
    (f : Phase d → ℝ) (hf : IsProbDensity f)
    (hρ : ∃ Mρ : ℝ≥0∞, Mρ < ⊤ ∧ ∀ᵐ x : Pos d, spatialDensityL f x ≤ Mρ)
    (hkin : kineticPart f < ⊤) :
    (∀ N (h1 : 1 ≤ N) (P : Measure (Config d N)) (γ : ℝ),
      IsSymmetric P → 0 < γ → γ < 1 → P univ = ENNReal.ofReal (1 - γ) →
      P.map (fun Z => Z ⟨0, h1⟩) ≤ densMeas f →
      (restoreQ h1 f P γ).map (fun Z => Z ⟨0, h1⟩) = densMeas f ∧
      ∀ k (hk1 : 1 ≤ k) (hk : k ≤ N),
        InformationTheory.klDiv (margLE k hk ((ENNReal.ofReal (1 - γ))⁻¹ • P)) (prodLaw f k) ≠ ⊤ →
        InformationTheory.klDiv (margLE k hk (restoreQ h1 f P γ)) (prodLaw f k) ≤
            ENNReal.ofReal (1 - γ) *
              InformationTheory.klDiv (margLE k hk ((ENNReal.ofReal (1 - γ))⁻¹ • P)) (prodLaw f k)
            + ENNReal.ofReal (k * γ * Real.log (1 / γ)) ∧
        ENNReal.ofReal (1 - γ) *
            InformationTheory.klDiv (margLE k hk ((ENNReal.ofReal (1 - γ))⁻¹ • P)) (prodLaw f k) ≤
          InformationTheory.klDiv (margLE k hk (restoreQ h1 f P γ)) (prodLaw f k)
            + ENNReal.ofReal (Real.binEntropy γ)) ∧
    (VlasovEnergyFinite s f → ∀ ε : ℝ≥0∞, 0 < ε → ∃ γ₀ : ℝ, 0 < γ₀ ∧
      ∀ N (h1 : 1 ≤ N) (P : Measure (Config d N)) (γ : ℝ),
        IsSymmetric P → 0 < γ → γ < 1 → P univ = ENNReal.ofReal (1 - γ) →
        P.map (fun Z => Z ⟨0, h1⟩) ≤ densMeas f → γ < γ₀ →
        ENNReal.ofReal γ * ∫⁻ Z, ENNReal.ofReal |particleEnergy s Z - vlasovEnergy s f|
          ∂(Measure.pi fun _ : Fin N => restoreR h1 f P γ) ≤ ε) ∧
    (s = 0 → ∀ L : ℝ, ∀ ε : ℝ≥0∞, 0 < ε → ∃ γ₀ : ℝ, 0 < γ₀ ∧
      ∀ N (h1 : 1 ≤ N) (P : Measure (Config d N)) (γ : ℝ),
        IsSymmetric P → 0 < γ → γ < 1 → P univ = ENNReal.ofReal (1 - γ) →
        P.map (fun Z => Z ⟨0, h1⟩) ≤ densMeas f → γ < γ₀ →
        ENNReal.ofReal γ * ∫⁻ Z, ENNReal.ofReal |particleEnergyTrunc L Z - vlasovEnergyTrunc L f|
          ∂(Measure.pi fun _ : Fin N => restoreR h1 f P γ) ≤ ε) := by
  obtain ⟨Mρ, hMρ, hρ'⟩ := hρ
  have hd1 : 1 ≤ d := by omega
  have hkin' : ∫⁻ z, ENNReal.ofReal (‖z.2‖ ^ 2) ∂(densMeas f) ≠ ⊤ := by
    rw [restore_kinetic_eq hf]; exact hkin.ne
  refine ⟨?_, ?_, ?_⟩
  · intro N h1 P γ _ hγ0 hγ1 hP hle
    exact ⟨restore_map_restoreQ h1 hf hγ0 hγ1 hP hle,
      fun k _ hk hKL => restore_entropy_clause h1 hf hγ0 hγ1 hP hle hk hKL⟩
  · intro hVEF ε hε
    obtain ⟨G, hGm, hGi, hG⟩ : ∃ G : Phase d → ℝ≥0∞, Measurable G ∧
        ∫⁻ z, G z ∂(densMeas f) ≠ ⊤ ∧
        ∀ z w : Phase d, ENNReal.ofReal (-rieszPotential s (z.1 - w.1)) ≤ G z + G w := by
      by_cases hs' : s = 0
      · subst hs'
        exact ⟨fun z => ENNReal.ofReal (Real.log (1 + ‖z.1‖)),
          ENNReal.measurable_ofReal.comp (Real.measurable_log.comp
            (measurable_const.add measurable_fst.norm)),
          restore_log_moment hf hVEF.2.2, restore_rieszPotential_neg_zero⟩
      · exact ⟨fun _ => 0, measurable_const, by simp,
          restore_rieszPotential_neg_pos (lt_of_le_of_ne hs0 (Ne.symm hs'))⟩
    obtain ⟨γ₀, hγ₀, h⟩ := restore_energy_small hd1 hf hMρ.ne hρ' hkin'
      (restore_measurable_rieszPotential s) (restore_rieszPotential_ball hd hs0 hs)
      (fun R hR => restore_rieszPotential_far hs0 hR) hGm hGi hG (vlasovEnergy s f) hε
    refine ⟨γ₀, hγ₀, fun N h1 P γ _ hγ0 hγ1 hP hle hγ => ?_⟩
    have key := h γ hγ0 hγ N (restoreR h1 f P γ) (restore_restoreR_isProb h1 hf hγ0 hγ1 hP hle)
      (restore_smul_restoreR_le h1 f P hγ0)
    unfold particleEnergy
    exact key
  · intro _ L ε hε
    have hGi : ∫⁻ _z, ENNReal.ofReal L ∂(densMeas f) ≠ ⊤ := by
      have := restore_densMeas_isProb hf
      rw [lintegral_const, measure_univ, mul_one]; exact ENNReal.ofReal_ne_top
    obtain ⟨γ₀, hγ₀, h⟩ := restore_energy_small hd1 hf hMρ.ne hρ' hkin'
      (restore_measurable_logPotTrunc L) (restore_logPotTrunc_ball hd L)
      (fun R hR => restore_logPotTrunc_far L hR) measurable_const hGi
      (restore_logPotTrunc_neg L) (vlasovEnergyTrunc L f) hε
    refine ⟨γ₀, hγ₀, fun N h1 P γ _ hγ0 hγ1 hP hle hγ => ?_⟩
    exact h γ hγ0 hγ N (restoreR h1 f P γ) (restore_restoreR_isProb h1 hf hγ0 hγ1 hP hle)
      (restore_smul_restoreR_le h1 f P hγ0)

end KineticRiesz.Impl.LaneF
