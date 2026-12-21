module

public import KineticRiesz.Pro.CovBound
public import KineticRiesz.Frozen.Shared.InitCond
public import KineticRiesz.Frozen.Shared.EnergyCond
public import KineticRiesz.Impl.LaneH.KLConv
public import KineticRiesz.LaneG.FailureSmoothN

set_option autoImplicit false
@[expose] public section
noncomputable section

namespace KineticRiesz.Pro.Cov
open MeasureTheory Filter Topology Set ProbabilityTheory
open KineticRiesz.LaneG InformationTheory
open scoped ENNReal NNReal BoundedContinuousFunction
variable {α : Type*} [MeasurableSpace α] {d M : ℕ} {s : ℝ} {φ : Pos d → ℝ}

theorem mix_prob (P Q : Measure α) [IsProbabilityMeasure P] [IsProbabilityMeasure Q] :
    IsProbabilityMeasure (mixLaw P Q) := by
  constructor
  rw [mixLaw, Measure.smul_apply, Measure.add_apply, measure_univ, measure_univ,
    smul_eq_mul, one_add_one_eq_two]
  exact ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top

theorem mix_integral {P Q : Measure α} {g : α → ℝ} (hp : Integrable g P) (hq : Integrable g Q) :
    (∫ x, g x ∂(mixLaw P Q)) = ((∫ x, g x ∂P)+(∫ x, g x ∂Q))/2 := by
  rw [mixLaw, integral_smul_measure, integral_add_measure hp hq]
  norm_num [smul_eq_mul]
  ring

theorem mix_symm {N : ℕ} {P Q : Measure (Config d N)}
    (hp : IsSymmetric P) (hq : IsSymmetric Q) : IsSymmetric (mixLaw P Q) := by
  intro σ
  have hm : Measurable (fun Z : Config d N => Z ∘ σ) := by fun_prop
  rw [mixLaw, Measure.map_smul _ hm.aemeasurable, Measure.map_add _ _ hm, hp σ, hq σ]

theorem cov_sub {P : Measure (Config d (M+2))} [IsProbabilityMeasure P] (hP : IsSymmetric P)
    (hs : 0 ≤ s) (hφ : Continuous φ) (hb : ∀ x, 0 ≤ φ x ∧ φ x ≤ 1) :
    covFirstTwoAtOne s φ P =
      (∫ Z, obs s φ (0 : Fin (M+2)) Z * obs s φ (1 : Fin (M+2)) Z ∂P) -
      (expectFirstAtOne (M := M+1) s φ P)^2 := by
  change covariance (obs s φ (0 : Fin (M+2))) (obs s φ (1 : Fin (M+2))) P = _
  rw [covariance_eq_sub (obs_memLp hs hφ hb _) (obs_memLp hs hφ hb _), obs_mean hP hs hφ (1 : Fin (M+2))]
  simp only [Pi.mul_apply]
  unfold expectFirstAtOne obs
  ring

theorem mix_cov {P Q : Measure (Config d (M+2))} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (hp : IsSymmetric P) (hq : IsSymmetric Q)
    (hs : 0 ≤ s) (hφ : Continuous φ) (hb : ∀ x, 0 ≤ φ x ∧ φ x ≤ 1) :
    (expectFirstAtOne (M := M+1) s φ P - expectFirstAtOne (M := M+1) s φ Q)^2/4 -
      1/((M:ℝ)+1) ≤ covFirstTwoAtOne s φ (mixLaw P Q) := by
  have := mix_prob P Q
  have he : expectFirstAtOne (M := M+1) s φ (mixLaw P Q) =
      (expectFirstAtOne (M := M+1) s φ P + expectFirstAtOne (M := M+1) s φ Q)/2 :=
    mix_integral ((obs_memLp hs hφ hb (0 : Fin (M+2))).integrable (by norm_num))
      ((obs_memLp hs hφ hb (0 : Fin (M+2))).integrable (by norm_num))
  have hmix := mix_integral (P := P) (Q := Q)
    (g := fun Z : Config d (M+2) => obs s φ 0 Z * obs s φ 1 Z)
    ((obs_memLp hs hφ hb 0).integrable_mul (obs_memLp hs hφ hb 1))
    ((obs_memLp hs hφ hb 0).integrable_mul (obs_memLp hs hφ hb 1))
  rw [cov_sub (mix_symm hp hq) hs hφ hb, he, hmix]
  have ha := cov_lower hp hs hφ hb
  have hq' := cov_lower hq hs hφ hb
  rw [cov_sub hp hs hφ hb] at ha
  rw [cov_sub hq hs hφ hb] at hq'
  nlinarith

theorem mix_energy {f : Phase d → ℝ} {P Q : (N : ℕ) → Measure (Config d N)}
    (hp : EnergyCond s f P) (hq : EnergyCond s f Q) :
    EnergyCond s f (fun N => mixLaw (P N) (Q N)) := by
  refine ⟨hp.1, fun N => ?_, ?_⟩
  · simp only [mixLaw, Measure.smul_apply, Measure.add_apply, hp.2.1 N, hq.2.1 N,
      add_zero, smul_eq_mul, mul_zero]
  · have ht := (hp.2.2).add hq.2.2
    have htmul := ENNReal.Tendsto.const_mul (a := (2 : ℝ≥0∞)⁻¹) ht
      (Or.inr (ENNReal.inv_ne_top.2 two_ne_zero))
    simpa only [mixLaw, lintegral_smul_measure, lintegral_add_measure, smul_eq_mul,
      Pi.add_apply, add_zero, mul_zero] using htmul

/-- Converts the independently verified first-marginal bounds into the exact frozen covariance
clause, with no convergence of the negative law's covariance assumed. -/
theorem covariance_even {P Q : (N : ℕ) → Measure (Config d N)}
    [∀ N, IsProbabilityMeasure (P N)] [∀ N, IsProbabilityMeasure (Q N)]
    (hp : ∀ N, IsSymmetric (P N)) (hq : ∀ N, IsSymmetric (Q N))
    (hs : 0 ≤ s) (hφ : Continuous φ) (hb : ∀ x, 0 ≤ φ x ∧ φ x ≤ 1)
    (hplus : Tendsto (fun n : ℕ => expectFirstAtOne s φ (P (n+1))) atTop (𝓝 1))
    (hminus : ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
      expectFirstAtOne s φ (Q (2*n+1+1)) ≤ 1/2+ε) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
      1/16-ε ≤ covFirstTwoAtOne s φ (mixLaw (P (2*n+2)) (Q (2*n+2))) := by
  intro ε hε
  let δ : ℝ := min (1/8) (ε/2)
  have hδ : 0 < δ := lt_min (by norm_num) (by positivity)
  have hδ₁ : δ ≤ 1/8 := min_le_left _ _
  have hδ₂ : δ ≤ ε/2 := min_le_right _ _
  have hseq : Tendsto (fun n : ℕ => 2*n+1) atTop atTop :=
    tendsto_atTop_mono (fun n => by change n ≤ 2*n+1; omega) tendsto_id
  have hP := (hplus.comp hseq).eventually (lt_mem_nhds (sub_lt_self (1:ℝ) hδ))
  have hD : Tendsto (fun n : ℕ => ((2*n : ℕ):ℝ)+1) atTop atTop := by
    have ht : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
    have he : ((fun n : ℕ => (n : ℝ)) ∘ (fun n : ℕ => 2*n+1)) =
        (fun n : ℕ => ((2*n : ℕ):ℝ)+1) := by
      funext n
      change ((2*n+1 : ℕ) : ℝ) = ((2*n : ℕ):ℝ)+1
      rw [Nat.cast_add, Nat.cast_one]
    rw [← he]
    exact ht.comp hseq
  have hW := hD.eventually_ge_atTop (1 / δ)
  filter_upwards [hP, hminus δ hδ, hW] with n hn hq₁ hw
  have hN : 0 < ((2*n : ℕ):ℝ)+1 := by positivity
  have hInv : 1/(((2*n : ℕ):ℝ)+1) ≤ δ :=
    (div_le_iff₀ hN).2 (by
      have := (div_le_iff₀ hδ).1 hw
      nlinarith)
  have hB := mix_cov (M := 2*n) (hp _) (hq _) hs hφ hb
  let a := expectFirstAtOne s φ (P (2*n+1+1))
  let b := expectFirstAtOne s φ (Q (2*n+1+1))
  have hd : 1/2-2*δ ≤ a-b := by
    change 1-δ < a at hn
    change b ≤ 1/2+δ at hq₁
    linarith
  have hd0 : 0 ≤ 1/2-2*δ := by linarith
  have hsum : 0 ≤ (a-b) + (1/2-2*δ) := add_nonneg (hd0.trans hd) hd0
  have hprod := mul_nonneg (sub_nonneg.mpr hd) hsum
  have hsq : (1/2-2*δ)^2 ≤ (a-b)^2 := by nlinarith only [hprod]
  have hS : 1/16 - ε ≤ (a-b)^2/4 - 1/(((2*n : ℕ):ℝ)+1) := by
    nlinarith [sq_nonneg δ]
  exact hS.trans hB

end KineticRiesz.Pro.Cov
