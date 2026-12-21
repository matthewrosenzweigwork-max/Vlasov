module

public import KineticRiesz.Pro.ClassLambdaPair
public import KineticRiesz.Pro.ClassLambdaExponent

/-! The physical maximum row sum in TC-19, controlled by the first moment
of the centered rows and the deterministic distance cutoff. -/
set_option autoImplicit false
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
namespace KineticRiesz.Pro.Class
open KineticRiesz.LaneF KineticRiesz.Impl.LaneA.ThClass KineticRiesz.Impl.LaneF
variable {d q n : ℕ} {hq : 2 * q ≤ d} {a b A : ℝ}

def lambdaValue (hq : 2 * q ≤ d) (a : ℝ) (Z : Fin n → Phase d) : ℝ :=
  1 + ⨆ i, (n : ℝ)⁻¹ * ∑ j ∈ Finset.univ.erase i, gridDist q hq (Z i).1 (Z j).1 ^ (-a - 1)

lemma invDist_le_scaled {x m : ℝ} (hm : 0 < m) (hx : m ^ (-A) < x)
    (hb : b ≤ a + 1) :
    x ^ (-a - 1) ≤ m ^ (A * (a + 1 - b)) * x ^ (-b) := by
  have hx0 := lt_trans (Real.rpow_pos_of_pos hm _) hx
  have h := Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos hm _) hx.le
    (show -(a + 1 - b) ≤ 0 by linarith)
  rw [← Real.rpow_mul hm.le, neg_mul_neg] at h
  refine le_trans ?_ (mul_le_mul_of_nonneg_right h (Real.rpow_nonneg hx0.le (-b)))
  rw [← Real.rpow_add hx0]
  exact le_of_eq (by ring_nf)

lemma row_upper (hq : 2 * q ≤ d) (μ : Fin n → Measure (Phase d)) (hn : 0 < n)
    (hb : b ≤ a + 1) (Z : Fin n → Phase d)
    (hsep : ∀ i j, i ≠ j → (n : ℝ) ^ (-A) < gridDist q hq (Z i).1 (Z j).1)
    {B : ℝ≥0∞} (hB : B ≠ ⊤) (hmean : ∀ i j, ‖∫ y, invDist hq b (Z i) y ∂μ j‖ₑ ≤ B) (i : Fin n) :
    (n : ℝ)⁻¹ * ∑ j ∈ Finset.univ.erase i, gridDist q hq (Z i).1 (Z j).1 ^ (-a - 1) ≤
      (n : ℝ) ^ (A * (a + 1 - b)) * ((n : ℝ)⁻¹ * ‖centeredRow hq b μ i (Z i) Z‖ + B.toReal) := by
  have hn0 : 0 < (n : ℝ) := by exact_mod_cast hn
  have hsum : (∑ j ∈ Finset.univ.erase i, invDist hq b (Z i) (Z j)) ≤
      ‖centeredRow hq b μ i (Z i) Z‖ + n * B.toReal := by
    have hh : (∑ j ∈ Finset.univ.erase i, ∫ y, invDist hq b (Z i) y ∂μ j) ≤
        (n : ℝ) * B.toReal := by
      calc
        _ ≤ ∑ _j ∈ Finset.univ.erase i, B.toReal := Finset.sum_le_sum fun j _ => by
          have h := ENNReal.toReal_mono hB (hmean i j)
          rw [toReal_enorm, Real.norm_eq_abs] at h
          exact (le_abs_self _).trans h
        _ ≤ ∑ _j : Fin n, B.toReal :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => ENNReal.toReal_nonneg)
        _ = _ := by simp
    unfold centeredRow
    rw [Real.norm_eq_abs, Finset.sum_sub_distrib]
    exact (sub_le_iff_le_add.mp (le_abs_self _)).trans (add_le_add le_rfl hh)
  have hscale : 0 ≤ (n : ℝ) ^ (A * (a + 1 - b)) := by positivity
  calc
    _ ≤ (n : ℝ)⁻¹ * ∑ j ∈ Finset.univ.erase i, (n : ℝ) ^ (A * (a + 1 - b)) *
          invDist hq b (Z i) (Z j) := by
      exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j hj =>
        invDist_le_scaled hn0 (hsep i j (Finset.mem_erase.mp hj).1.symm) hb) (by positivity)
    _ = (n : ℝ) ^ (A * (a + 1 - b)) * ((n : ℝ)⁻¹ * ∑ j ∈ Finset.univ.erase i,
          invDist hq b (Z i) (Z j)) := by rw [← Finset.mul_sum, mul_left_comm]
    _ ≤ _ := by
      refine mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hn0.le)).trans_eq ?_) hscale
      rw [mul_add, ← mul_assoc, inv_mul_cancel₀ hn0.ne', one_mul]

lemma lambda_upper (hq : 2 * q ≤ d) (μ : Fin n → Measure (Phase d)) (hn : 0 < n)
    (hA : 0 ≤ A) (hb : b ≤ a + 1) (Z : Fin n → Phase d)
    (hsep : ∀ i j, i ≠ j → (n : ℝ) ^ (-A) < gridDist q hq (Z i).1 (Z j).1)
    {B : ℝ≥0∞} (hB : B ≠ ⊤) (hmean : ∀ i j, ‖∫ y, invDist hq b (Z i) y ∂μ j‖ₑ ≤ B) :
    ENNReal.ofReal (lambdaValue hq a Z) ≤ 1 + (n : ℝ≥0∞) ^ (A * (a + 1 - b)) *
      ((n : ℝ≥0∞)⁻¹ * (⨆ i, ‖centeredRow hq b μ i (Z i) Z‖ₑ) + B) := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  let row := fun i => (n : ℝ)⁻¹ * ∑ j ∈ Finset.univ.erase i, gridDist q hq (Z i).1 (Z j).1 ^ (-a - 1)
  obtain ⟨i, -, hi⟩ := Finset.exists_max_image Finset.univ row Finset.univ_nonempty
  have hmax : (⨆ j, row j) ≤ row i := ciSup_le fun j => hi j (Finset.mem_univ _)
  have hupper := hmax.trans (row_upper hq μ hn hb Z hsep hB hmean i)
  have hn0 : 0 < (n : ℝ) := by exact_mod_cast hn
  refine (ENNReal.ofReal_le_ofReal (add_le_add (le_refl (1 : ℝ)) hupper)).trans ?_
  rw [ENNReal.ofReal_add zero_le_one (by positivity), ENNReal.ofReal_one,
    ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_rpow_of_nonneg hn0.le (mul_nonneg hA (sub_nonneg.mpr hb)),
    ENNReal.ofReal_natCast, ENNReal.ofReal_add (by positivity) ENNReal.toReal_nonneg,
    ENNReal.ofReal_toReal hB, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_inv_of_pos hn0,
    ENNReal.ofReal_natCast, ofReal_norm]
  gcongr
  exact le_iSup (fun j => ‖centeredRow hq b μ j (Z j) Z‖ₑ) i

end KineticRiesz.Pro.Class
