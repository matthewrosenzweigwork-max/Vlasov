module
public import KineticRiesz.Pro.ClassInterp
public import KineticRiesz.Impl.LaneA.ThClassBetween
public import KineticRiesz.Frozen.LaneF.NoiseOK
public import KineticRiesz.Frozen.Shared.Config

/-! A full-dimensional ball of admissible deformations.
Bounded lifts of any k coordinates quantify the widths of its projections. -/
set_option autoImplicit false
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
namespace KineticRiesz.Pro.Class
open KineticRiesz.LaneF KineticRiesz.Impl.LaneA KineticRiesz.Impl.LaneF
open ThClass ThClassAliasOp ThClassSubmult ThClassBetween

variable {d q n N k m : ℕ} {S : Fin q → ℕ} {side : Fin n → Fin q → ℕ}

abbrev Vertex (side : Fin n → Fin q → ℕ) := Σ i, GridIdx (side i)

def gauge (e : Fin N ≃ Vertex side) (U : Config d N) : ℝ :=
  ∑ i, (anorm 2 0 (fun a => (U (e.symm ⟨i,a⟩)).1) +
        anorm 2 0 (fun a => (U (e.symm ⟨i,a⟩)).2))

variable (e : Fin N ≃ Vertex side)

theorem gauge_cont : Continuous (gauge (d := d) e) := by
  unfold gauge
  apply continuous_finsetSum
  intro i _
  exact ((continuous_anorm 2 0).comp (continuous_pi fun a => (continuous_apply _).fst)).add
    ((continuous_anorm 2 0).comp (continuous_pi fun a => (continuous_apply _).snd))

theorem gauge_smul (t : ℝ) (U : Config d N) : gauge e (t • U) = |t| * gauge e U := by
  simp only [gauge, Pi.smul_apply, Prod.smul_fst, Prod.smul_snd, anorm_smul, Finset.mul_sum, mul_add]

theorem gauge_add (U V : Config d N) : gauge e (U + V) ≤ gauge e U + gauge e V := by
  unfold gauge
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  rw [add_add_add_comm]
  exact add_le_add (anorm_add_le _ _ (fun a => (U (e.symm ⟨i,a⟩)).1)
    (fun a => (V (e.symm ⟨i,a⟩)).1)) (anorm_add_le _ _ (fun a => (U (e.symm ⟨i,a⟩)).2)
    (fun a => (V (e.symm ⟨i,a⟩)).2))

theorem row_le_gauge (U : Config d N) (i : Fin n) :
    anorm 2 0 (fun a => (U (e.symm ⟨i,a⟩)).1) +
      anorm 2 0 (fun a => (U (e.symm ⟨i,a⟩)).2) ≤ gauge e U :=
  Finset.single_le_sum (f := fun i => anorm 2 0 (fun a => (U (e.symm ⟨i,a⟩)).1) +
    anorm 2 0 (fun a => (U (e.symm ⟨i,a⟩)).2))
    (fun _ _ => add_nonneg (anorm_nonneg _ _ _) (anorm_nonneg _ _ _)) (Finset.mem_univ i)

theorem norm_le_gauge (hS : ∀ i l, 0 < side i l) (U : Config d N) : ‖U‖ ≤ gauge e U := by
  have h0 : 0 ≤ gauge e U := Finset.sum_nonneg (fun _ _ =>
    add_nonneg (anorm_nonneg _ _ _) (anorm_nonneg _ _ _))
  refine (pi_norm_le_iff_of_nonneg h0).mpr fun j => ?_
  obtain ⟨⟨i,a⟩,rfl⟩ := e.symm.surjective j
  refine le_trans ?_ (row_le_gauge e U i)
  rw [Prod.norm_def]
  have hx := norm_le_anorm (hS i) (by norm_num : (0:ℝ) ≤ 2) (fun u => (U (e.symm ⟨i,u⟩)).1) a
  have hv := norm_le_anorm (hS i) (by norm_num : (0:ℝ) ≤ 2) (fun u => (U (e.symm ⟨i,u⟩)).2) a
  exact max_le (hx.trans (le_add_of_nonneg_right (anorm_nonneg _ _ _)))
    (hv.trans (le_add_of_nonneg_left (anorm_nonneg _ _ _)))

theorem gauge_noise {θ : ℝ} (U : Config d N) (h : gauge e U ≤ Real.exp (-(n:ℝ) ^ θ)) :
    NoiseOK (side := side) θ (fun i a => (U (e.symm ⟨i,a⟩)).1)
      (fun i a => (U (e.symm ⟨i,a⟩)).2) := by
  intro i
  refine le_trans ?_ ((row_le_gauge e U i).trans h)
  unfold anorm
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro k _
  rw [mul_add, ← mul_assoc, pow_zero, mul_one, two_mul, Real.exp_add]
  have h1 := Real.add_one_le_exp (freqL1 k)
  rw [add_comm] at h1
  exact add_le_add (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le) (norm_nonneg _))
    (mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (Real.exp_pos _).le
      (Real.one_le_exp (Nat.cast_nonneg _))) (norm_nonneg _))

theorem row_interp (hS : ∀ i l, 0 < side i l) (hm0 : 0 < m) (hm : ∀ i l, side i l ≤ m)
    (b : Fin k ↪ Fin N) (j : Fin k) (i : Fin n) :
    ∃ F : GridIdx (side i) → ℝ, snorm 2 (fun a => (F a : ℂ)) ≤ cost m ^ k ∧
      ∀ l a, e (b l) = ⟨i,a⟩ → F a = if j = l then 1 else 0 := by
  classical
  by_cases h : ∃ a, e (b j) = Sigma.mk i a
  · obtain ⟨a,ha⟩ := h
    let J := Finset.univ.filter fun u : GridIdx (side i) => ∃ l, e (b l) = ⟨i,u⟩
    have hcard : J.card ≤ k := by
      calc
        _ ≤ (Finset.univ.image (fun l => e (b l))).card := by
          refine Finset.card_le_card_of_injOn (fun u => ⟨i,u⟩) ?_ ?_
          · intro u hu
            obtain ⟨l,hl⟩ := (Finset.mem_filter.mp hu).2
            exact Finset.mem_image.mpr ⟨l,Finset.mem_univ _,hl⟩
          · exact fun _ _ _ _ he => Sigma.mk.inj_iff.mp he |>.2 |> eq_of_heq
        _ ≤ _ := (Finset.card_image_le).trans (by simp)
    obtain ⟨F,h1,h2,h3⟩ := cardinal_function (hS i) hm0 (hm i) a J
    refine ⟨F,h3.trans (pow_le_pow_right₀ (cost_ge hm0) hcard),?_⟩
    intro l u hu
    split
    · next he =>
        subst l
        rw [ha] at hu
        have hau : a = u := eq_of_heq (Sigma.mk.inj_iff.mp hu).2
        exact hau ▸ h1
    · next he =>
        exact h2 _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,l,hu⟩)
          (fun hau => he (b.injective (e.injective (ha.trans ((congrArg (Sigma.mk i) hau).trans hu.symm)))))
  refine ⟨fun _ => 0,?_,?_⟩
  · simp [snorm,sDFT]
    exact pow_nonneg (zero_le_one.trans (cost_ge hm0)) _
  · intro l u hu
    rw [ite_eq_right (show j ≠ l from fun he => h ⟨u,he.symm ▸ hu⟩)]

def liftCost (n k m : ℕ) : ℝ := 2 * n * k * cost m ^ k

theorem lift_exists (hS : ∀ i l, 0 < side i l) (hm0 : 0 < m) (hm : ∀ i l, side i l ≤ m)
    (b : Fin k ↪ Fin N) (V : Config d k) :
    ∃ U : Config d N, gauge e U ≤ liftCost n k m * ‖V‖ ∧ ∀ j, U (b j) = V j := by
  choose F hF hA using row_interp e hS hm0 hm b
  let G := fun z : Vertex side => ∑ j, F j z.1 z.2 • V j
  refine ⟨fun a => G (e a), ?_, ?_⟩
  · have h (v : Fin k → Pos d) (hv : ∀ j, ‖v j‖ ≤ ‖V‖) (i : Fin n) :
        anorm 2 0 (fun a => ∑ j, F j i a • v j) ≤ k * (cost m ^ k * ‖V‖) := by
      refine (anorm_sum_le 2 0 Finset.univ (fun j a => F j i a • v j)).trans ?_
      simpa using (Finset.sum_le_sum (s := Finset.univ) fun j _ =>
        (anorm_smul_const_le (hS i) (by norm_num : (0 : ℝ) ≤ 2) (F j i) (v j)).trans
          (mul_le_mul (hF j i) (hv j) (norm_nonneg _) ((snorm_nonneg _ _).trans (hF j i))))
    simp only [gauge, Equiv.apply_symm_apply, G, Prod.fst_sum, Prod.snd_sum, Prod.smul_fst, Prod.smul_snd]
    have hx := h (fun j => (V j).1) (fun j => (norm_fst_le _).trans (norm_le_pi_norm V j))
    have hv := h (fun j => (V j).2) (fun j => (norm_snd_le _).trans (norm_le_pi_norm V j))
    refine (Finset.sum_le_sum (s := Finset.univ) (fun i _ => add_le_add (hx i) (hv i))).trans_eq ?_
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, liftCost]; ring
  · intro l
    obtain ⟨i,a,ha⟩ : ∃ i a, e (b l) = Sigma.mk i a := ⟨_,_,rfl⟩
    change G (e (b l)) = V l
    rw [ha]
    simp [G, hA _ _ _ _ ha]

end KineticRiesz.Pro.Class
