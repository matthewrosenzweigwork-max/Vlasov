module

public import KineticRiesz.Frozen.Shared.densMeas
public import KineticRiesz.Frozen.Shared.Phase
public import KineticRiesz.Frozen.LaneF.GridDist
public import KineticRiesz.Impl.LaneF.TimeAvg
public import KineticRiesz.Impl.LaneF.GridJ
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# lem:est LE-20 (lane P, helper S3): generic measure-theoretic and arithmetic helpers of the assembly

Nothing here refers to the flows: Tonelli in the time variable, the reduction of `∫ F d(μ_i ⊗ μ_j)` to a Lebesgue
integral with the density weights moved into the integrand (no measurability of `F` is needed), the null set `D = 0`,
the exponential-weight absorption `c e^{-1/h} h^{-3} ≤ 6c`, and the real arithmetic of the final `u`-integration.
-/

set_option autoImplicit false

public section

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal

namespace KineticRiesz.Impl.LaneP.LemEst

open KineticRiesz KineticRiesz.LaneF KineticRiesz.Impl.LaneF

theorem lint2_comb {X : Type*} [MeasurableSpace X] (μ : Measure X) [SFinite μ] (P Q : X → X → ℝ≥0∞)
    (hP : Measurable (fun p : X × X => P p.1 p.2)) (hQ : Measurable (fun p : X × X => Q p.1 p.2))
    (c β : ℝ≥0∞) :
    ∫⁻ z', ∫⁻ z, c * (P z z' + β * Q z z') ∂μ ∂μ =
      c * ((∫⁻ z', ∫⁻ z, P z z' ∂μ ∂μ) + β * ∫⁻ z', ∫⁻ z, Q z z' ∂μ ∂μ) := by
  have hPz : ∀ z', Measurable (fun z => P z z') := fun z' => hP.comp (measurable_id.prodMk measurable_const)
  have hQz : ∀ z', Measurable (fun z => Q z z') := fun z' => hQ.comp (measurable_id.prodMk measurable_const)
  have hin : ∀ z', ∫⁻ z, c * (P z z' + β * Q z z') ∂μ =
      c * (∫⁻ z, P z z' ∂μ + β * ∫⁻ z, Q z z' ∂μ) := by
    intro z'
    have hm : Measurable (fun z => P z z' + β * Q z z') := (hPz z').add ((hQz z').const_mul β)
    rw [lintegral_const_mul _ hm, lintegral_add_left (hPz z'), lintegral_const_mul _ (hQz z')]
  simp_rw [hin]
  have ha : Measurable (fun z' => ∫⁻ z, P z z' ∂μ) := hP.lintegral_prod_left'
  have hb : Measurable (fun z' => ∫⁻ z, Q z z' ∂μ) := hQ.lintegral_prod_left'
  have hm : Measurable (fun z' => (∫⁻ z, P z z' ∂μ) + β * ∫⁻ z, Q z z' ∂μ) := ha.add (hb.const_mul β)
  rw [lintegral_const_mul _ hm, lintegral_add_left ha, lintegral_const_mul _ hb]

/-- Tonelli in the time variable: `∫∫ A · ∫_u cu(u) (I_u + β) = ∫_u cu(u) (∫∫ A I_u + β ∫∫ A)`. -/
theorem tonelli_assembly {X : Type*} [MeasurableSpace X] (μ : Measure X) [SFinite μ]
    (A : X → X → ℝ≥0∞) (I : ℝ → X → X → ℝ≥0∞) (cu : ℝ → ℝ≥0∞) (β : ℝ≥0∞) (L : ℝ)
    (hA : Measurable (fun p : X × X => A p.1 p.2))
    (hI : Measurable (fun p : ℝ × (X × X) => I p.1 p.2.1 p.2.2))
    (hcu : Measurable cu) :
    ∫⁻ z', ∫⁻ z, A z z' * (∫⁻ u in Ioc 0 L, cu u * (I u z z' + β)) ∂μ ∂μ =
      ∫⁻ u in Ioc 0 L, cu u * ((∫⁻ z', ∫⁻ z, A z z' * I u z z' ∂μ ∂μ) + β * ∫⁻ z', ∫⁻ z, A z z' ∂μ ∂μ) := by
  set Hf : X → X → ℝ → ℝ≥0∞ := fun z' z u => A z z' * (cu u * (I u z z' + β)) with hHf
  have hAm : Measurable (fun q : X × X × ℝ => A q.2.1 q.1) := by
    have : Measurable (fun q : X × X × ℝ => (q.2.1, q.1)) := by fun_prop
    exact hA.comp this
  have hIm : Measurable (fun q : X × X × ℝ => I q.2.2 q.2.1 q.1) := by
    have : Measurable (fun q : X × X × ℝ => (q.2.2, (q.2.1, q.1))) := by fun_prop
    exact hI.comp this
  have hHm : Measurable (fun q : X × X × ℝ => Hf q.1 q.2.1 q.2.2) := by
    simp only [hHf]
    have h1 : Measurable (fun q : X × X × ℝ => cu q.2.2) := hcu.comp (by fun_prop)
    exact hAm.mul (h1.mul (hIm.add measurable_const))
  have hin : ∀ z' z, A z z' * (∫⁻ u in Ioc 0 L, cu u * (I u z z' + β)) =
      ∫⁻ u in Ioc 0 L, Hf z' z u := by
    intro z' z
    have hm : Measurable (fun u : ℝ => cu u * (I u z z' + β)) :=
      hcu.mul ((hI.comp (by fun_prop : Measurable (fun u : ℝ => (u, (z, z'))))).add measurable_const)
    exact (lintegral_const_mul _ hm).symm
  simp_rw [hin]
  have hs1 : ∀ z', ∫⁻ z, (∫⁻ u in Ioc 0 L, Hf z' z u) ∂μ = ∫⁻ u in Ioc 0 L, (∫⁻ z, Hf z' z u ∂μ) := by
    intro z'
    refine lintegral_lintegral_swap ?_
    have : Measurable (fun p : X × ℝ => Hf z' p.1 p.2) := by
      have h2 : Measurable (fun p : X × ℝ => (z', p.1, p.2)) := by fun_prop
      exact hHm.comp h2
    exact this.aemeasurable
  simp_rw [hs1]
  have hm2 : Measurable (fun p : X × ℝ => ∫⁻ z, Hf p.1 z p.2 ∂μ) := by
    have h3 : Measurable (fun r : (X × ℝ) × X => Hf r.1.1 r.2 r.1.2) := by
      have : Measurable (fun r : (X × ℝ) × X => (r.1.1, r.2, r.1.2)) := by fun_prop
      exact hHm.comp this
    exact h3.lintegral_prod_right'
  rw [lintegral_lintegral_swap hm2.aemeasurable]
  refine lintegral_congr fun u => ?_
  have e1 : ∀ z' z, Hf z' z u = cu u * (A z z' * I u z z' + β * A z z') := by
    intro z' z; simp only [hHf]; ring
  simp_rw [e1]
  have hPm : Measurable (fun p : X × X => A p.1 p.2 * I u p.1 p.2) :=
    hA.mul (hI.comp (by fun_prop : Measurable (fun p : X × X => (u, (p.1, p.2)))))
  exact lint2_comb μ (fun z z' => A z z' * I u z z') (fun z z' => A z z') hPm hA (cu u) β

/-- `∫ F d(μ_g ⊗ μ_{g'}) = ∫ (g ⊗ g') F d(vol ⊗ vol)`, for an arbitrary `F`. -/
theorem lintegral_prod_densMeas {d : ℕ} {g g' : Phase d → ℝ} (hg : Measurable g) (hg' : Measurable g')
    (F : Phase d × Phase d → ℝ≥0∞) :
    ∫⁻ p, F p ∂((densMeas g).prod (densMeas g')) =
      ∫⁻ p, (ENNReal.ofReal (g p.1) * ENNReal.ofReal (g' p.2)) * F p
        ∂((volume : Measure (Phase d)).prod (volume : Measure (Phase d))) := by
  unfold densMeas
  rw [prod_withDensity (by fun_prop) (by fun_prop),
    lintegral_withDensity_eq_lintegral_mul_non_measurable _ (by fun_prop)
      (ae_of_all _ fun p => ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top)]
  rfl

theorem volume_pos_inter_null {d : ℕ} {g : Phase d → ℝ} (hg : Measurable g) {s : Set (Phase d)}
    (hs : MeasurableSet s) (h0 : densMeas g s = 0) : volume {z : Phase d | z ∈ s ∧ 0 < g z} = 0 := by
  unfold densMeas at h0
  rw [withDensity_apply _ hs, lintegral_eq_zero_iff (by fun_prop)] at h0
  have h1 : ∀ᵐ z ∂(volume : Measure (Phase d)), z ∈ s → ENNReal.ofReal (g z) = 0 :=
    (ae_restrict_iff' hs).1 h0
  rw [measure_eq_zero_iff_ae_notMem]
  filter_upwards [h1] with z hz ⟨hzs, hzg⟩
  have := hz hzs
  rw [ENNReal.ofReal_eq_zero] at this
  exact absurd hzg (not_lt.2 this)

theorem exp_weight_le {c h : ℝ} (hc : 0 ≤ c) (hh : 0 < h) :
    c * Real.exp (-1 / h) * (h⁻¹) ^ 3 ≤ 6 * c := by
  set x : ℝ := h⁻¹ with hx
  have hx0 : 0 < x := inv_pos.2 hh
  have h1 : x ^ 3 / (Nat.factorial 3 : ℝ) ≤ Real.exp x := Real.pow_div_factorial_le_exp x hx0.le 3
  have h2 : x ^ 3 ≤ 6 * Real.exp x := by
    have : (Nat.factorial 3 : ℝ) = 6 := by norm_num [Nat.factorial]
    rw [this, div_le_iff₀ (by norm_num)] at h1
    linarith
  have h3 : -1 / h = -x := by rw [hx]; ring
  have h4 : Real.exp (-x) * x ^ 3 ≤ 6 := by
    calc Real.exp (-x) * x ^ 3 ≤ Real.exp (-x) * (6 * Real.exp x) :=
          mul_le_mul_of_nonneg_left h2 (Real.exp_pos _).le
      _ = 6 := by
        have : Real.exp (-x) * Real.exp x = 1 := by rw [← Real.exp_add]; simp
        calc Real.exp (-x) * (6 * Real.exp x) = 6 * (Real.exp (-x) * Real.exp x) := by ring
          _ = 6 := by rw [this, mul_one]
  rw [h3]
  calc c * Real.exp (-x) * x ^ 3 = c * (Real.exp (-x) * x ^ 3) := by ring
    _ ≤ c * 6 := mul_le_mul_of_nonneg_left h4 hc
    _ = 6 * c := by ring

theorem u_arith {b t a p : ℝ} (hb : 0 < b) (ht : 0 ≤ t) (ha1 : 1 ≤ a) (hap : a ≤ p) :
    (1 + t) * kerMin p t * ((1 + t) * b) ^ (p - a) ≤ 2 ^ (1 + p - a) * b ^ (p - a) := by
  have h1t : 0 < 1 + t := by linarith
  have hexp : 0 ≤ 1 + p - a := by linarith
  have hsplit : (1 + t) * ((1 + t) * b) ^ (p - a) = (1 + t) ^ (1 + p - a) * b ^ (p - a) := by
    rw [Real.mul_rpow h1t.le hb.le, ← mul_assoc]
    congr 1
    have : (1 + p - a) = 1 + (p - a) := by ring
    rw [this, Real.rpow_add h1t, Real.rpow_one]
  have hbpos : 0 ≤ b ^ (p - a) := Real.rpow_nonneg hb.le _
  calc (1 + t) * kerMin p t * ((1 + t) * b) ^ (p - a)
      = kerMin p t * ((1 + t) ^ (1 + p - a) * b ^ (p - a)) := by rw [← hsplit]; ring
    _ ≤ 2 ^ (1 + p - a) * b ^ (p - a) := by
      unfold kerMin
      by_cases h : |t| ≤ 1
      · simp only [h, ↓reduceIte, one_mul]
        have ht1 : t ≤ 1 := (abs_of_nonneg ht ▸ h)
        exact mul_le_mul_of_nonneg_right
          (Real.rpow_le_rpow h1t.le (by linarith) hexp) hbpos
      · simp only [h, ↓reduceIte]
        have ht1 : 1 < t := by rw [abs_of_nonneg ht] at h; exact not_le.1 h
        rw [abs_of_nonneg ht]
        have ht0 : 0 < t := by linarith
        have e1 : (1 + t) ^ (1 + p - a) ≤ (2 * t) ^ (1 + p - a) :=
          Real.rpow_le_rpow h1t.le (by linarith) hexp
        have e2 : t ^ (-p) * (2 * t) ^ (1 + p - a) ≤ 2 ^ (1 + p - a) := by
          rw [Real.mul_rpow (by norm_num) ht0.le, ← mul_assoc, mul_comm (t ^ (-p)), mul_assoc,
            ← Real.rpow_add ht0]
          have : -p + (1 + p - a) = 1 - a := by ring
          rw [this]
          have : t ^ (1 - a) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos ht1.le (by linarith)
          calc (2 : ℝ) ^ (1 + p - a) * t ^ (1 - a) ≤ 2 ^ (1 + p - a) * 1 :=
                mul_le_mul_of_nonneg_left this (Real.rpow_nonneg (by norm_num) _)
            _ = _ := mul_one _
        calc t ^ (-p) * ((1 + t) ^ (1 + p - a) * b ^ (p - a))
            ≤ t ^ (-p) * ((2 * t) ^ (1 + p - a) * b ^ (p - a)) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right e1 hbpos) (Real.rpow_nonneg ht0.le _)
          _ = (t ^ (-p) * (2 * t) ^ (1 + p - a)) * b ^ (p - a) := by ring
          _ ≤ 2 ^ (1 + p - a) * b ^ (p - a) := mul_le_mul_of_nonneg_right e2 hbpos

end KineticRiesz.Impl.LaneP.LemEst
