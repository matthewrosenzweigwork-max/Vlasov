module

public import KineticRiesz.Pro.ClassExitSlab
public import KineticRiesz.Pro.ClassExitPath

set_option autoImplicit false
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
namespace KineticRiesz.Pro.Class

open KineticRiesz.Impl.LaneA.ThClass
variable {X : Type*} [MeasurableSpace X]

/-- Markov after applying the deterministic comparison to the frozen
integral on each trajectory. -/
theorem exit_markov (ν : Measure X) [SFinite ν] {I D : ℝ → X → ℝ}
    {T c C L r : ℝ} (hT : 0 ≤ T) (hc : 0 < c) (hC : 0 ≤ C) (hL : 0 ≤ L)
    (hD : ∀ z, IntervalIntegrable (fun t => D t z) volume 0 T)
    (hI : ∀ z, ∀ t ∈ Icc (0 : ℝ) T, I t z = ∫ u in (0 : ℝ)..t, D u z)
    (hDm : Measurable (fun x : X × ℝ => D x.2 x.1))
    (hIm : Measurable (fun x : X × ℝ => I x.2 x.1))
    (hr : ((C + 3*L/c)*T + 1/c) * Real.exp ((2/c)*T) < r)
    {B : ℝ≥0∞} (hB : ∀ t ∈ Icc (0 : ℝ) T,
      ∫⁻ z, ENNReal.ofReal (residual c C L (I t z) (D t z)) ∂ν ≤ B) :
    ν {z | r ≤ I T z} ≤ ENNReal.ofReal T * B := by
  have hm : Measurable (fun x : X × ℝ => ENNReal.ofReal (residual c C L (I x.2 x.1) (D x.2 x.1))) :=
    ((measurable_const.mul (hDm.sub measurable_const) |>.sub
      (measurable_const.mul hIm) |>.sub measurable_const).max measurable_const).ennreal_ofReal
  have hme : Measurable (I T) := hIm.comp (by fun_prop : Measurable (fun z : X => (z,T)))
  rw [← lintegral_indicator_one (measurableSet_le measurable_const hme)]
  refine le_trans (b := ∫⁻ z, (∫⁻ t in Ioc (0 : ℝ) T, ENNReal.ofReal (residual c C L (I t z) (D t z))) ∂ν) ?_ ?_
  · apply lintegral_mono
    intro z
    by_cases h : z ∈ {z | r ≤ I T z}
    · rw [indicator_of_mem h, Pi.one_apply]
      exact integral_exit_residual hT hc hC hL (hD z) (hI z) hr h
    · rw [indicator_of_notMem h]; exact bot_le
  · rw [lintegral_lintegral_swap hm.aemeasurable]
    refine (setLIntegral_mono' measurableSet_Ioc (g := fun _ : ℝ => B)
      (fun t ht => hB t ⟨ht.1.le, ht.2⟩)).trans ?_
    rw [setLIntegral_const, Real.volume_Ioc, sub_zero, mul_comm]

/-- The integral exit estimate and the surviving law, with the change of
variables still expressed in terms of the representative phase volume. -/
theorem integral_exit (μ : Measure X) (Y : ℝ → X → X) (σ : X → ℝ)
    (G Q P E I D : ℝ → X → ℝ) [SFinite (weightLaw μ (G 0))]
    {n T c C ξ l γ : ℝ} (hn : 1 ≤ n) (hT : 0 ≤ T) (hc : 0 < c) (hC : 0 ≤ C)
    (hg : 0 ≤ γ) (hgξ : 3*l + γ ≤ ξ)
    (hr : ((C + 3*(γ * Real.log n)/c)*T + 1/c) * Real.exp ((2/c)*T) < l * Real.log n)
    (hD : ∀ z, IntervalIntegrable (fun t => D t z) volume 0 T)
    (hI : ∀ z, ∀ t ∈ Icc (0 : ℝ) T, I t z = ∫ u in (0 : ℝ)..t, D u z)
    (hDm : Measurable (fun x : X × ℝ => D x.2 x.1))
    (hIm : Measurable (fun x : X × ℝ => I x.2 x.1))
    (hσ : Measurable σ)
    (hG : ∀ t ∈ Icc (0 : ℝ) T, Measurable (G t))
    (hQ : ∀ t ∈ Icc (0 : ℝ) T, Measurable (Q t))
    (hP : ∀ t ∈ Icc (0 : ℝ) T, Measurable (P t))
    (hE : ∀ t ∈ Icc (0 : ℝ) T, Measurable (E t))
    (hY : ∀ t ∈ Icc (0 : ℝ) T, AEMeasurable (Y t) (μ.restrict {z | t < σ z}))
    (hvol : ∀ t ∈ Icc (0 : ℝ) T, (μ.restrict {z | t < σ z}).map (Y t) ≤ μ)
    (hzero : ∀ t ∈ Icc (0 : ℝ) T, ∀ z, σ z ≤ t → D t z = 0 ∧ 0 ≤ I t z)
    (hpre : ∀ t ∈ Icc (0 : ℝ) T, ∀ z, t < σ z →
      0 < G 0 z ∧ 0 < G t (Y t z) ∧
      0 ≤ E t (Y t z) ∧ D t z ≤ C + P t (Y t z) + E t (Y t z) ∧
      |Q 0 z| ≤ l * Real.log n ∧ |Q t (Y t z)| ≤ l * Real.log n ∧ I t z ≤ l * Real.log n ∧
      ∃ A, Real.log (G 0 z / G t (Y t z)) = Q t (Y t z) - Q 0 z - A ∧ |A| ≤ I t z)
    (hscore : ∀ t ∈ Icc (0 : ℝ) T,
      ∫⁻ z, scoreCost (l * Real.log n) (Q t) z ∂weightLaw μ (G t) ≤ ENNReal.ofReal C)
    (hpe : ∀ t ∈ Icc (0 : ℝ) T,
      ∫⁻ z, ENNReal.ofReal (Real.exp (c * P t z)) ∂weightLaw μ (G t) ≤ ENNReal.ofReal C)
    (hee : ∀ t ∈ Icc (0 : ℝ) T,
      ∫⁻ z, ENNReal.ofReal (E t z) ∂weightLaw μ (G t) ≤ ENNReal.ofReal (C * n ^ (-ξ))) :
    weightLaw μ (G 0) {z | l * Real.log n ≤ I T z} ≤ ENNReal.ofReal (T * (C+C+C+c*C) * n ^ (-γ)) ∧
    ∀ t ∈ Icc (0 : ℝ) T, ((weightLaw μ (G 0)).restrict {z | t < σ z}).map (Y t) ≤
      ENNReal.ofReal (n ^ (3*l)) • weightLaw μ (G t) := by
  have hn0 := zero_lt_one.trans_le hn
  have hL := mul_nonneg hg (Real.log_nonneg hn)
  have ht0 : (0 : ℝ) ∈ Icc (0 : ℝ) T := ⟨le_rfl, hT⟩
  have hratio : ∀ t ∈ Icc (0 : ℝ) T, ∀ z, t < σ z → G 0 z ≤ n ^ (3*l) * G t (Y t z) := by
    intro t ht z hz
    obtain ⟨h0, ht', _, _, hq₀, hq, hi, _, ha, hb⟩ := hpre t ht z hz
    exact ratio_le_of_change h0 ht' hn0 ha hb hq hq₀ hi
  refine ⟨?_, fun t ht => stopped_law_le μ (Y t) (measurableSet_lt measurable_const hσ)
    (hY t ht) (hvol t ht) (hG 0 ht0) (hG t ht) hn0 (hratio t ht)⟩
  refine le_trans ?_ (ENNReal.ofReal_le_ofReal (residual_scale hc hC hT hn hgξ))
  rw [ENNReal.ofReal_mul hT]
  refine exit_markov _ hT hc hC hL hD hI hDm hIm hr ?_
  intro t ht
  have hz : ∀ z ∉ {z | t < σ z}, residual c C (γ * Real.log n) (I t z) (D t z) = 0 := by
    intro z hz
    obtain ⟨he, hi⟩ := hzero t ht z (not_lt.mp hz)
    unfold residual
    rw [he, max_eq_right (by nlinarith [mul_nonneg hc.le hC])]
  refine (residual_lintegral μ (Y t) {z | t < σ z} (r := l * Real.log n)
    (measurableSet_lt measurable_const hσ) (hY t ht) (hvol t ht) (hG 0 ht0) (hG t ht)
    (hQ 0 ht0) (hQ t ht) (hP t ht) (hE t ht) hc (Real.rpow_nonneg hn0.le (3*l)) hz ?_).trans ?_
  · intro z hzt
    obtain ⟨h0, ht', he, hd, hq₀, hq, _, ha⟩ := hpre t ht z hzt
    exact ⟨h0, ht', hratio t ht z hzt, he, hd, hq₀, hq, ha⟩
  · rw [ENNReal.ofReal_add (by positivity) (by positivity),
      ENNReal.ofReal_mul (Real.exp_pos _).le, ENNReal.ofReal_add (by positivity) (by positivity),
      ENNReal.ofReal_mul (Real.exp_pos _).le, ENNReal.ofReal_add hC hC,
      ENNReal.ofReal_mul (by positivity : 0 ≤ c*n^(3*l))]
    exact add_le_add (mul_le_mul_right (hscore 0 ht0) _)
      (add_le_add (mul_le_mul_right (add_le_add (hpe t ht) (hscore t ht)) _) (mul_le_mul_right (hee t ht) _))

end KineticRiesz.Pro.Class
