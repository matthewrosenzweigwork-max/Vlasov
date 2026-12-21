module
public import KineticRiesz.Frozen.Shared.Config
set_option autoImplicit false
public section
noncomputable section
open MeasureTheory Filter Set Metric Topology
open scoped ENNReal NNReal
namespace KineticRiesz.Pro.Round.Recovery
variable {d N : ℕ}

def digit (d : ℕ) (r x : ℝ) : Fin (8*d+8) :=
  ⟨(⌊x/r⌋ % ((8*d+8 : ℕ) : ℤ)).toNat, by
    have h := Int.emod_lt_of_pos ⌊x/r⌋ (show (0 : ℤ) < ((8*d+8 : ℕ) : ℤ) by omega)
    omega⟩

lemma digit_near {r x y : ℝ} (hr : 0 < r)
    (hxy : |x-y| ≤ 4 * (d:ℝ) * r) (he : digit d r x = digit d r y) :
    |x-y| ≤ r := by
  let M : ℤ := ((8*d+8 : ℕ) : ℤ)
  have hp : 0 < M := by dsimp [M]; omega
  have hdiv : x/r-y/r ≤ 4 * (d:ℝ) := by
    rw [← sub_div, div_le_iff₀ hr]
    exact (le_abs_self _).trans hxy
  have hdiv' : y/r-x/r ≤ 4 * (d:ℝ) := by
    rw [← sub_div, div_le_iff₀ hr]
    exact (le_abs_self _).trans (by rwa [abs_sub_comm])
  have hmod : ⌊x/r⌋ ≡ ⌊y/r⌋ [ZMOD M] := by
    have ee : (⌊x/r⌋ % M).toNat = (⌊y/r⌋ % M).toNat := congrArg Fin.val he
    change ⌊x/r⌋ % M = ⌊y/r⌋ % M
    have h1 := Int.emod_nonneg ⌊x/r⌋ hp.ne'
    have h2 := Int.emod_nonneg ⌊y/r⌋ hp.ne'
    omega
  obtain ⟨z, hz⟩ := Int.modEq_iff_dvd.mp hmod
  have hsmall : |⌊y/r⌋ - ⌊x/r⌋| < M := by
    have hR : |(⌊y/r⌋ : ℝ) - (⌊x/r⌋ : ℝ)| < (M:ℝ) := by
      dsimp [M]
      push_cast
      rw [abs_lt]
      constructor <;> linarith [Int.floor_le (x/r),Int.floor_le (y/r),
        Int.lt_floor_add_one (x/r), Int.lt_floor_add_one (y/r), Nat.cast_nonneg (α:=ℝ) d]
    exact_mod_cast hR
  have ef : ⌊y/r⌋ = ⌊x/r⌋ := by
    rw [hz,abs_mul,abs_of_pos hp] at hsmall
    have := (mul_lt_mul_iff_right₀ hp).mp (hsmall.trans_eq (mul_one _).symm)
    have ez : z = 0 := by rw [abs_lt] at this; omega
    rw [ez,mul_zero] at hz
    exact sub_eq_zero.mp hz
  have hsmall' : |x/r-y/r| ≤ 1 := by
    have le := Int.floor_le (y/r)
    have lt := Int.lt_floor_add_one (y/r)
    rw [ef] at le lt
    rw [abs_le]
    constructor <;> linarith [Int.floor_le (x/r),Int.lt_floor_add_one (x/r)]
  rwa [← sub_div,abs_div,abs_of_pos hr,div_le_iff₀ hr,one_mul] at hsmall'

abbrev VecCode (d : ℕ) := Fin d → Fin (8*d+8)

def vecCode (r : ℝ) (x : Pos d) : VecCode d := fun i => digit d (r / (d:ℝ)) (x i)

lemma vecCode_near (hd : 0 < d) {r : ℝ} (hr : 0 < r) {x y : Pos d}
    (hxy : ‖x-y‖ ≤ 4 * r) (he : vecCode r x = vecCode r y) : ‖x-y‖ ≤ r := by
  have hd' : 0 < (d:ℝ) := by exact_mod_cast hd
  have hc (i : Fin d) : ‖(x-y).ofLp i‖ ≤ r / (d:ℝ) := by
    change ‖x i - y i‖ ≤ _
    rw [Real.norm_eq_abs]
    apply digit_near (d:=d) (div_pos hr hd') _ (congrFun he i)
    rw [mul_assoc,mul_div_cancel₀ _ hd'.ne']
    simpa [Real.norm_eq_abs] using (PiLp.norm_apply_le (x-y) i).trans hxy
  rw [EuclideanSpace.norm_eq]
  calc √(∑ i, ‖(x-y).ofLp i‖^2) ≤ √((∑ i, ‖(x-y).ofLp i‖)^2) :=
        Real.sqrt_le_sqrt (Finset.sum_sq_le_sq_sum_of_nonneg fun i _ => norm_nonneg _)
    _ = ∑ i, ‖(x-y).ofLp i‖ := Real.sqrt_sq (Finset.sum_nonneg fun _ _ => norm_nonneg _)
    _ ≤ ∑ _i : Fin d, r / (d:ℝ) := Finset.sum_le_sum fun i _ => hc i
    _ = r := by simp [mul_div_cancel₀ _ hd'.ne']

end KineticRiesz.Pro.Round.Recovery
