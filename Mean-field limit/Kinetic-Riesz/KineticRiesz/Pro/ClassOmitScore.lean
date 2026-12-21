module
public import KineticRiesz.Pro.ClassOmitCont
public import KineticRiesz.Pro.EstMomentBase
public import KineticRiesz.Pro.ClassPairData
set_option autoImplicit false
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
namespace KineticRiesz.Pro.Class
open KineticRiesz KineticRiesz.LaneF KineticRiesz.Impl.LaneF
open KineticRiesz.Impl.LaneE.Criterion KineticRiesz.Impl.LaneA.ThClassStab
variable {d n q N : ℕ} {hq : 2*q ≤ d} {side : Fin n → Fin q → ℕ}

open KineticRiesz.Impl.LaneA.LemEstPicClass KineticRiesz.Impl.LaneA.ThClass
variable {T Tst s c₀ b r L : ℝ} {h f₀ : Phase d → ℝ} {ζ : Pos d → ℝ}
  {Ψ : Fin n → ℝ → ℝ → Phase d → Phase d} {Q : ℝ → Config d n → ℝ}

open KineticRiesz.Impl.LaneP.LemEst KineticRiesz.Impl.LaneA
variable {φ φf χ : ℝ → ℝ} {bst t H : ℝ}
variable {β η lam A A' A'' R θ : ℝ}
  {nG m : ℕ → ℕ} {sd : (N : ℕ) → Fin (nG N) → Fin q → ℕ}

theorem far_mass (hb : BumpWith q hq c₀ h f₀)
    (hΨ : IsCompFlow s q hq f₀ ζ N side Tst Ψ) (i : Fin n) (ht : t ∈ Icc (0:ℝ) Tst)
    {V : ℝ} (hV : ∀ x, compDens f₀ Ψ i t x ≠ 0 → ‖x‖ ≤ V) :
    ∫⁻ x, ENNReal.ofReal ((h (Ψ i t 0 x))⁻¹ ^ 4) ∂densMeas (compDens f₀ Ψ i t) ≤
      ENNReal.ofReal ((c₀ * (Nat.factorial 4:ℝ)) * volume.real (Metric.closedBall (0 : Phase d) V)) := by
  obtain ⟨_,_,hreg⟩ := hΨ.regular
  have hc := bump_c_pos hb
  let f := compDens f₀ Ψ i t
  let B := Metric.closedBall (0 : Phase d) V
  unfold densMeas
  refine (lintegral_withDensity_le_lintegral_mul _ (hreg i t ht).1.continuous.measurable.ennreal_ofReal _).trans ?_
  refine le_trans (lintegral_mono (g := B.indicator (fun _ => ENNReal.ofReal (c₀ * (Nat.factorial 4:ℝ)))) ?_) ?_
  · intro x
    by_cases hx : f x = 0
    · change ENNReal.ofReal (f x) * _ ≤ _
      rw [hx,ENNReal.ofReal_zero,zero_mul]
      exact bot_le
    rw [indicator_of_mem (show x ∈ B from mem_closedBall_zero_iff.mpr (hV x hx)),Pi.mul_apply,
      ← ENNReal.ofReal_mul (show 0 ≤ f x from LaneA.bumpWith_nonneg hb _)]
    exact ENNReal.ofReal_le_ofReal (Impl.LaneT.LemEst.Moments.bump_power hb _ 4)
  · rw [lintegral_indicator Metric.isClosed_closedBall.measurableSet,setLIntegral_const,
      ENNReal.ofReal_mul (by positivity : 0 ≤ c₀ * (Nat.factorial 4:ℝ)),Measure.real,ENNReal.ofReal_toReal
        (isCompact_closedBall _ _).measure_lt_top.ne]

theorem far_joint {E : Type*} [MeasurableSpace E] (μ ν : Measure E)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (f : E × E → ℝ) (g k : E → ℝ)
    (hf : Measurable f) (hg : Measurable g) (hk : Measurable k)
    {C M : ℝ} (hC : 0 ≤ C) (hM : 0 ≤ M)
    (hh : ∀ᵐ z ∂μ.prod ν, |f z| ≤ C * (g z.1 ^ 2 + k z.2 ^ 2))
    (h1 : ∫⁻ x, ENNReal.ofReal (g x ^ 4) ∂μ ≤ ENNReal.ofReal M)
    (h2 : ∫⁻ y, ENNReal.ofReal (k y ^ 4) ∂ν ≤ ENNReal.ofReal M) :
    eLpNorm f 2 (μ.prod ν) ≤ ENNReal.ofReal (Real.sqrt (2*C^2*(M+M))) := by
  rw [← ENNReal.pow_le_pow_left_iff (by decide : 2 ≠ 0),
    ← Impl.LemMom.lintegral_sq_eq_eLpNorm _ _ hf.aestronglyMeasurable,
    ← ENNReal.ofReal_pow (Real.sqrt_nonneg _),Real.sq_sqrt (by positivity)]
  let A := fun x => ENNReal.ofReal (g x ^ 4)
  let B := fun x => ENNReal.ofReal (k x ^ 4)
  have hA : Measurable A := (hg.pow_const _).ennreal_ofReal
  have hB : Measurable B := (hk.pow_const _).ennreal_ofReal
  refine le_trans (lintegral_mono_ae (g := fun z =>
    ENNReal.ofReal (2*C^2) * (A z.1 + B z.2)) ?_) ?_
  · filter_upwards [hh] with z hz
    unfold A B
    rw [Real.enorm_eq_ofReal_abs,← ENNReal.ofReal_pow (abs_nonneg _),
      ← ENNReal.ofReal_add (by positivity) (by positivity),← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ((pow_le_pow_left₀ (abs_nonneg _) hz 2).trans ?_)
    rw [mul_pow]
    nlinarith only [mul_nonneg (sq_nonneg C) (sq_nonneg (g z.1 ^ 2 - k z.2 ^ 2))]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,lintegral_add_left (show Measurable (fun x : E × E => A x.1) from hA.comp measurable_fst),
    ENNReal.ofReal_mul (by positivity : 0 ≤ 2*C^2),ENNReal.ofReal_add hM hM]
  exact mul_le_mul' le_rfl (add_le_add
    ((measurePreserving_fst.lintegral_comp hA).trans_le h1)
    ((measurePreserving_snd.lintegral_comp hB).trans_le h2))

#print axioms far_mass
#print axioms far_joint
end KineticRiesz.Pro.Class
