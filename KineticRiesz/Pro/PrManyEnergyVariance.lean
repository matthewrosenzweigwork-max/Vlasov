module
public import KineticRiesz.Impl.LaneF.RestoreBasic
public import Mathlib.Probability.Independence.Integration
public import Mathlib.Probability.Moments.Variance

set_option autoImplicit false
@[expose] public section
noncomputable section
namespace KineticRiesz.Pro.PrMany
open KineticRiesz.Impl.LaneF MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal

variable {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}

/-- Conditional on the entire noise, a clipped energy depends on a pair of
independent representatives; the kinetic part is encoded by a diagonal term.
Pairs with disjoint representative coordinates have exactly zero covariance. -/
theorem sum_pair_variance (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ω : Fin n → ℝ) (hω : ∀ i, 0 ≤ ω i) (h1 : ∑ i, ω i = 1)
    (K : Fin n × Fin n → Ω × Ω → ℝ) (hK : ∀ p, Measurable (K p))
    {M : ℝ} (hM : 0 ≤ M) (hb : ∀ p z, |K p z| ≤ M) :
    let P := Measure.pi fun _ : Fin n => μ
    let H := fun z : Fin n → Ω => ∑ p : Fin n × Fin n, ω p.1 * ω p.2 * K p (z p.1,z p.2)
    variance H P ≤ 16 * M^2 * ∑ i, ω i^2 := by
  classical
  dsimp only
  let P := Measure.pi fun _ : Fin n => μ
  let F := fun (p : Fin n × Fin n) (z : Fin n → Ω) => K p (z p.1,z p.2)
  let U := fun p z => F p z - ∫ w, F p w ∂P
  let w := fun p : Fin n × Fin n => ω p.1 * ω p.2
  let H := fun z => ∑ p, w p * F p z
  let G := fun z => ∑ p, w p * U p z
  have hP : IsProbabilityMeasure P := by dsimp [P]; infer_instance
  have hw (p) : 0 ≤ w p := mul_nonneg (hω _) (hω _)
  have hFm (p) : Measurable (F p) :=
    (hK p).comp ((measurable_pi_apply p.1).prodMk (measurable_pi_apply p.2))
  have hFi (p) : Integrable (F p) P :=
    Integrable.of_bound (hFm p).aestronglyMeasurable M (ae_of_all _ fun z => hb p _)
  have hmeanB (p) : |∫ w, F p w ∂P| ≤ M := by
    calc
      _ ≤ ∫ w, |F p w| ∂P := abs_integral_le_integral_abs
      _ ≤ ∫ _w, M ∂P := integral_mono (hFi p).abs (integrable_const _) (fun z => hb p _)
      _ = _ := by simp
  have hUm (p) : Measurable (U p) := (hFm p).sub measurable_const
  have hUB (p z) : |U p z| ≤ 2*M := by
    dsimp only [U]
    exact (abs_sub_le (F p z) 0 (∫ w, F p w ∂P)).trans (by
      simp only [sub_zero,zero_sub,abs_neg]
      linarith [hb p (z p.1,z p.2),hmeanB p])
  have hU0 (p) : ∫ z, U p z ∂P = 0 := by
    dsimp only [U]
    rw [integral_sub (hFi p) (integrable_const _)]
    simp
  have hUi (p r : Fin n × Fin n) :
      Integrable (fun z => (w p * U p z) * (w r * U r z)) P := by
    refine Integrable.of_bound (((hUm p).const_mul _).mul ((hUm r).const_mul _)).aestronglyMeasurable
      (w p * w r * (2*M)^2) (ae_of_all _ fun z => ?_)
    simp only [Real.norm_eq_abs, abs_mul,abs_of_nonneg (hw p),abs_of_nonneg (hw r)]
    nlinarith [mul_le_mul (hUB p z) (hUB r z) (abs_nonneg _) (by positivity : 0 ≤ 2*M),
      mul_nonneg (hw p) (hw r)]
  have hHmean : ∫ z, H z ∂P = ∑ p, w p * ∫ z, F p z ∂P := by
    unfold H
    rw [integral_finsetSum _ fun p _ => (hFi p).const_mul _]
    simp_rw [integral_const_mul]
  have hGe (z) : H z - (∫ y, H y ∂P) = G z := by
    rw [hHmean]
    simp only [H,G,U,← Finset.sum_sub_distrib,mul_sub]
  have hG2 : ∫ z, G z^2 ∂P =
      ∑ p : Fin n × Fin n, ∑ r : Fin n × Fin n, ∫ z, (w p * U p z)*(w r * U r z) ∂P := by
    have he (z) : (G z)^2 = ∑ p : Fin n × Fin n, ∑ r : Fin n × Fin n,
      (w p * U p z)*(w r * U r z) := by
        change (∑ p : Fin n × Fin n, w p * U p z)^2 = _
        rw [pow_two, Finset.sum_mul_sum]
    simp_rw [he]
    rw [integral_finsetSum _ fun p _ => integrable_finsetSum _ fun r _ => hUi p r]
    exact Finset.sum_congr rfl fun p _ => integral_finsetSum _ fun r _ => hUi p r
  have hCov0 (p r : Fin n × Fin n)
      (h11 : p.1 ≠ r.1) (h12 : p.1 ≠ r.2) (h21 : p.2 ≠ r.1) (h22 : p.2 ≠ r.2) :
      ∫ z, (w p * U p z)*(w r * U r z) ∂P = 0 := by
    have hInd := (restore_iIndep_pi μ n).indepFun_prodMk_prodMk
      (fun i => measurable_pi_apply i) p.1 p.2 r.1 r.2 h11 h12 h21 h22
    have hInd' : IndepFun (fun z => w p * U p z) (fun z => w r * U r z) P :=
      hInd.comp (φ := fun x : Ω × Ω => w p * (K p x - ∫ z, F p z ∂P))
        (ψ := fun x : Ω × Ω => w r * (K r x - ∫ z, F r z ∂P))
        (((hK p).sub measurable_const).const_mul _)
        (((hK r).sub measurable_const).const_mul _)
    have hInt := hInd'.integral_mul_eq_mul_integral ((hUm p).const_mul _).aestronglyMeasurable
      ((hUm r).const_mul _).aestronglyMeasurable
    simpa only [Pi.mul_apply, integral_const_mul, hU0, mul_zero] using hInt
  let J := fun (p r : Fin n × Fin n) =>
    (if p.1 = r.1 then (1:ℝ) else 0) + (if p.1 = r.2 then 1 else 0) +
    (if p.2 = r.1 then 1 else 0) + (if p.2 = r.2 then 1 else 0)
  have hCov (p r : Fin n × Fin n) :
      (∫ z, (w p * U p z)*(w r * U r z) ∂P) ≤ (2*M)^2 * (w p*w r*J p r) := by
    by_cases hs : p.1 = r.1 ∨ p.1 = r.2 ∨ p.2 = r.1 ∨ p.2 = r.2
    · have hj : 1 ≤ J p r := by
        have g11 : 0 ≤ (if p.1 = r.1 then (1:ℝ) else 0) := by split_ifs <;> norm_num
        have g12 : 0 ≤ (if p.1 = r.2 then (1:ℝ) else 0) := by split_ifs <;> norm_num
        have g21 : 0 ≤ (if p.2 = r.1 then (1:ℝ) else 0) := by split_ifs <;> norm_num
        have g22 : 0 ≤ (if p.2 = r.2 then (1:ℝ) else 0) := by split_ifs <;> norm_num
        unfold J
        rcases hs with h|h|h|h
        · simp only [ite_eq_left h]; linarith only [g12,g21,g22]
        · simp only [ite_eq_left h]; linarith only [g11,g21,g22]
        · simp only [ite_eq_left h]; linarith only [g11,g12,g22]
        · simp only [ite_eq_left h]; linarith only [g11,g12,g21]
      calc
        _ ≤ w p*w r*(2*M)^2 := by
          calc
            _ ≤ ∫ _z, w p*w r*(2*M)^2 ∂P := by
              apply integral_mono (hUi p r) (integrable_const _)
              intro z
              refine (le_abs_self _).trans ?_
              simp only [abs_mul,abs_of_nonneg (hw p),abs_of_nonneg (hw r)]
              calc
                _ = (w p*w r) * (|U p z| * |U r z|) := by ring
                _ ≤ _ := by
                  have hm2 : 0 ≤ 2 * M := mul_nonneg (by norm_num) hM
                  have e : |U p z| * |U r z| ≤ (2 * M) ^ 2 := by
                    rw [pow_two]
                    exact mul_le_mul (hUB p z) (hUB r z) (abs_nonneg _) hm2
                  exact mul_le_mul_of_nonneg_left e (mul_nonneg (hw p) (hw r))
            _ = _ := by simp
        _ ≤ _ := by
          rw [show (2*M)^2 * (w p*w r*J p r) = (w p*w r*(2*M)^2)*J p r by ring]
          exact le_mul_of_one_le_right (mul_nonneg (mul_nonneg (hw p) (hw r)) (sq_nonneg _)) hj
    · push Not at hs
      rw [hCov0 p r hs.1 hs.2.1 hs.2.2.1 hs.2.2.2]
      simp [J,hs.1,hs.2.1,hs.2.2.1,hs.2.2.2]
  have hJ (p : Fin n × Fin n) : ∑ r, w r * J p r = 2*(ω p.1+ω p.2) := by
    have hleft (i : Fin n) :
        (∑ r : Fin n × Fin n, w r * (if i=r.1 then (1:ℝ) else 0)) = ω i := by
      rw [Fintype.sum_prod_type]
      change (∑ a : Fin n, ∑ b : Fin n, (ω a * ω b) * (if i = a then (1 : ℝ) else 0)) = _
      have hinner (a : Fin n) :
          (∑ b : Fin n, (ω a * ω b) * (if i = a then (1 : ℝ) else 0)) =
          ω a * (if i = a then 1 else 0) := by
        calc
          _ = ∑ b : Fin n, (ω a * (if i = a then (1 : ℝ) else 0)) * ω b := by
            apply Finset.sum_congr rfl
            intro b _
            ring
          _ = _ := by rw [← Finset.mul_sum, h1, mul_one]
      simp_rw [hinner, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    have hright (i : Fin n) :
        (∑ r : Fin n × Fin n, w r * (if i=r.2 then (1:ℝ) else 0)) = ω i := by
      rw [Fintype.sum_prod_type]
      simp only [w]
      simp_rw [mul_assoc, ← Finset.mul_sum,mul_ite,mul_one,mul_zero]
      simp only [Finset.sum_ite_eq,Finset.mem_univ,ite_true]
      rw [← Finset.sum_mul,h1,one_mul]
    simp only [J,mul_add,Finset.sum_add_distrib,hleft,hright]
    ring
  have hS : ∑ p : Fin n × Fin n, ∑ r : Fin n × Fin n, w p*w r*J p r =
      4 * ∑ i, ω i^2 := by
    simp_rw [mul_assoc, ←Finset.mul_sum, hJ]
    rw [Fintype.sum_prod_type]
    change (∑ i : Fin n, ∑ j : Fin n, (ω i * ω j) * (2 * (ω i + ω j))) = _
    have hi (i : Fin n) :
        (∑ j : Fin n, (ω i * ω j) * (2 * (ω i + ω j))) =
        2 * ω i ^ 2 + (2 * ω i) * (∑ j : Fin n, ω j ^ 2) := by
      calc
        _ = ∑ j : Fin n, ((2 * ω i ^ 2) * ω j + (2 * ω i) * ω j ^ 2) := by
          apply Finset.sum_congr rfl
          intro j _
          ring
        _ = _ := by rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, h1, mul_one]
    simp_rw [hi]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    have hj : (∑ i : Fin n, (2 * ω i) * (∑ j : Fin n, ω j ^ 2)) =
        2 * (∑ j : Fin n, ω j ^ 2) := by
      rw [← Finset.sum_mul, ← Finset.mul_sum, h1, mul_one]
    rw [hj]
    ring
  have hG : ∫ z, G z^2 ∂P ≤ 16*M^2*∑ i, ω i^2 := by
    rw [hG2]
    refine (Finset.sum_le_sum (fun p _ => Finset.sum_le_sum (fun r _ => hCov p r))).trans_eq ?_
    calc
      _ = (2 * M)^2 * (∑ p : Fin n × Fin n, ∑ r : Fin n × Fin n, w p * w r * J p r) := by
        simp only [Finset.mul_sum]
      _ = _ := by rw [hS]; ring
  change variance H P ≤ _
  have hHm : Measurable H := Finset.measurable_fun_sum _ fun p _ => (hFm p).const_mul _
  rw [variance_eq_integral hHm.aemeasurable]
  simpa only [hGe] using hG

end KineticRiesz.Pro.PrMany
