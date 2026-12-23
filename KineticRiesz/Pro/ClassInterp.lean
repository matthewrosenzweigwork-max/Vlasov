module

public import KineticRiesz.Impl.LaneA.ThClassSubmult
public import KineticRiesz.Impl.LaneA.ThClassSelf

/-! Real cardinal factors for smoothing the grid configurations.
The numerator uses only the constant and the two first harmonics. -/
set_option autoImplicit false
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
namespace KineticRiesz.Pro.Class
open KineticRiesz.LaneF KineticRiesz.Impl.LaneA KineticRiesz.Impl.LaneF
open ThClass ThClassAliasOp ThClassSubmult
variable {q : ℕ} {S : Fin q → ℕ}

theorem angle_sep (a b : GridIdx S) (l : Fin q) (hne : a l ≠ b l) :
    1 / (S l : ℝ) ^ 2 ≤ 1 - Real.cos (gridAngle a l - gridAngle b l) := by
  let m := S l
  have hm : 0 < (m : ℝ) := by exact_mod_cast (show 0 < S l from (Nat.zero_le _).trans_lt (a l).isLt)
  have hpi := Real.pi_pos
  have haux (i j : ℕ) (hi : i < m) (hji : j < i) :
      1 / (m : ℝ) ^ 2 ≤ 1 - Real.cos (2 * Real.pi * i / m - 2 * Real.pi * j / m) := by
    let t : ℝ := 2 * Real.pi * i / m - 2 * Real.pi * j / m
    have ht : t * m = 2 * Real.pi * ((i : ℝ) - j) := by unfold t; field_simp
    have h1 : (j : ℝ) + 1 ≤ i := by exact_mod_cast hji
    have h2 : (i : ℝ) + 1 ≤ m := by exact_mod_cast hi
    have h3 : 2 * Real.pi ≤ t * m := by rw [ht]; nlinarith
    have h4 : 2 * Real.pi ≤ (2 * Real.pi - t) * m := by rw [sub_mul, ht]; nlinarith
    have bound (u : ℝ) (hu : u ≤ Real.pi) (hu' : 2 * Real.pi ≤ u * m) :
        1 / (m : ℝ) ^ 2 ≤ 1 - Real.cos u := by
      have hu0 : 0 ≤ u := nonneg_of_mul_nonneg_left (by linarith) hm
      refine le_trans ?_ (one_sub_cos_ge (by rwa [abs_of_nonneg hu0]))
      have hu2 := pow_le_pow_left₀ (by positivity) hu' 2
      rw [mul_pow, mul_pow] at hu2
      field_simp
      nlinarith
    change _ ≤ 1 - Real.cos t
    rcases le_total t Real.pi with h | h
    · exact bound _ h h3
    · rw [← Real.cos_two_pi_sub]
      exact bound _ (by linarith) h4
  rcases lt_or_gt_of_ne (show (a l).val ≠ (b l).val from fun h => hne (Fin.ext h)) with h|h
  · rw [← Real.cos_neg, neg_sub]
    exact haux _ _ (b l).isLt h
  · exact haux _ _ (a l).isLt h

def harm (l : Fin q) (j : ℤ) : Fin q → ℤ := fun i => if l = i then j else 0

theorem cos_bound (hS : ∀ l, 0 < S l) (l : Fin q) (t : ℝ) :
    snorm (S := S) 2 (fun a => ((1 - Real.cos (gridAngle a l - t) : ℝ) : ℂ))
      ≤ 1 + Real.exp 2 := by
  let c : Fin 3 → ℂ := ![1, -(Complex.exp (-t * Complex.I))/2, -(Complex.exp (t * Complex.I))/2]
  let p : Fin 3 → Fin q → ℤ := ![0, harm l 1, harm l (-1)]
  have hf (a : GridIdx S) : ((1 - Real.cos (gridAngle a l - t) : ℝ) : ℂ) =
      ∑ i, c i * gchar (p i) a := by
    have hg (j : ℤ) : gchar (harm l j) a =
        Complex.exp (Complex.I * ((j:ℂ) * (gridAngle a l : ℂ))) := by
      unfold gchar
      rw [Finset.sum_eq_single l] <;> simp [harm, eq_comm]; aesop
    simp only [Fin.sum_univ_succ, Finset.univ_eq_empty, Finset.sum_empty, add_zero,
      c, p, Matrix.cons_val_zero, Matrix.cons_val_succ, gchar_zero, hg, Complex.ofReal_sub,
      Complex.ofReal_one, Complex.ofReal_cos, Complex.cos]
    push_cast
    rw [show ((gridAngle a l : ℂ) - t) * Complex.I =
        -(t : ℂ) * Complex.I + Complex.I * (1 * (gridAngle a l : ℂ)) by ring,
      show -((gridAngle a l : ℂ) - t) * Complex.I =
        (t : ℂ) * Complex.I + Complex.I * (-1 * (gridAngle a l : ℂ)) by ring,
      Complex.exp_add, Complex.exp_add]
    ring
  refine (snorm_le_repr hS c p _ hf (by norm_num : (0:ℝ) ≤ 2)).trans ?_
  have hl (j : ℤ) : l1 (harm l j) = j.natAbs := by
    unfold l1
    rw [Finset.sum_eq_single l] <;> simp [harm, eq_comm]; aesop
  simp only [Fin.sum_univ_succ, Finset.univ_eq_empty, Finset.sum_empty, add_zero,
    c, p, Matrix.cons_val_zero, Matrix.cons_val_succ, hl, l1_zero]
  simp [Complex.norm_exp]
  linarith


def cost (m : ℕ) : ℝ := (1 + Real.exp 2) * m ^ 2

theorem cost_ge {m : ℕ} (hm : 0 < m) : 1 ≤ cost m := by
  unfold cost
  exact one_le_mul_of_one_le_of_one_le (le_add_of_nonneg_right (Real.exp_pos _).le)
    (one_le_pow₀ (by exact_mod_cast hm))

theorem separate_factor (hS : ∀ l, 0 < S l) (m : ℕ) (hm : ∀ l, S l ≤ m)
    (a b : GridIdx S) (hne : a ≠ b) :
    ∃ F : GridIdx S → ℝ, F a = 1 ∧ F b = 0 ∧ snorm 2 (fun u => (F u : ℂ)) ≤ cost m := by
  obtain ⟨l,hl⟩ := Function.ne_iff.mp hne
  let D := 1 - Real.cos (gridAngle a l - gridAngle b l)
  have hD : 1 / (S l : ℝ) ^ 2 ≤ D := angle_sep a b l hl
  have hS' : 0 < (S l : ℝ) := by exact_mod_cast hS l
  have hp : 0 < D := lt_of_lt_of_le (by positivity) hD
  have hD' : D⁻¹ ≤ (m : ℝ)^2 := by
    have h : D⁻¹ ≤ (S l : ℝ)^2 := by
      rw [one_div] at hD
      exact inv_le_of_inv_le₀ (by positivity) hD
    exact h.trans (by gcongr; exact hm l)
  let f := fun u : GridIdx S => 1 - Real.cos (gridAngle u l - gridAngle b l)
  refine ⟨fun u => f u * D⁻¹, mul_inv_cancel₀ hp.ne', by simp [f], ?_⟩
  have h (k : GridIdx S) :
      sDFT (fun u => ((f u * D⁻¹ : ℝ) : ℂ)) k =
        sDFT (fun u => (f u : ℂ)) k * (D⁻¹ : ℝ) := by
    simp only [sDFT, Complex.ofReal_mul, mul_assoc, Finset.mul_sum]
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun u _ => by ring
  calc
    _ = snorm 2 (fun u => (f u : ℂ)) * D⁻¹ := by
      simp only [snorm, h, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (inv_pos.mpr hp), Finset.sum_mul, mul_assoc]
    _ ≤ cost m := mul_le_mul (cos_bound hS l (gridAngle b l)) hD' (by positivity) (by positivity)

theorem cardinal_function (hS : ∀ l, 0 < S l) {m : ℕ} (hm0 : 0 < m) (hm : ∀ l, S l ≤ m)
    (a : GridIdx S) (J : Finset (GridIdx S)) :
    ∃ F : GridIdx S → ℝ, F a = 1 ∧ (∀ b ∈ J, a ≠ b → F b = 0) ∧
      snorm 2 (fun u => (F u : ℂ)) ≤ cost m ^ J.card := by
  classical
  have h (b : GridIdx S) : ∃ F : GridIdx S → ℝ, F a = 1 ∧ (a ≠ b → F b = 0) ∧
      snorm 2 (fun u => (F u : ℂ)) ≤ cost m := by
    by_cases hab : a = b
    · exact ⟨fun _ => 1,rfl,fun hn => (hn hab).elim, by
        simpa using (snorm_one_le hS (by norm_num : (0:ℝ) ≤ 2)).trans (cost_ge hm0)⟩
    obtain ⟨F,h1,h2,h3⟩ := separate_factor hS m hm a b hab
    exact ⟨F,h1,fun _ => h2,h3⟩
  choose F ha hb hF using h
  refine ⟨fun u => ∏ b ∈ J, F b u, by simp [ha], fun b hJ hne =>
    Finset.prod_eq_zero hJ (hb b hne), ?_⟩
  simp only [Complex.ofReal_prod]
  refine (snorm_prod_le hS (by norm_num : (0:ℝ) ≤ 2) J
    (fun b u => (F b u : ℂ))).trans ?_
  rw [← Finset.prod_const]
  exact Finset.prod_le_prod₀ (fun _ _ => snorm_nonneg _ _) (fun b _ => hF b)

end KineticRiesz.Pro.Class
