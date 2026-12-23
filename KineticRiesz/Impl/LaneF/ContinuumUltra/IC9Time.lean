module

public import KineticRiesz.Impl.LaneD.X7gBall
public import Mathlib.MeasureTheory.Function.Floor

set_option autoImplicit false
public section
noncomputable section

namespace KineticRiesz.Impl.LaneF.ContinuumUltra

open Set MeasureTheory Filter KineticRiesz
open KineticRiesz.Impl.LaneD.X7g
open scoped ENNReal NNReal

variable {d : ℕ}

/-- In one closed bin of cumulative absolute acceleration, compare the derivative to a time
at which the original group is present. Relative velocity points persistently in that direction. -/
theorem screened_bin_time {b W ℓ r : ℝ} (hW : 0 < W)
    {A : ℝ → ℝ} (hAc : Continuous A) (hAo : MonotoneOn A (Icc (0 : ℝ) b))
    {Y V : ℝ → Pos d} (hY : ∀ t ∈ Icc (0 : ℝ) b, HasDerivWithinAt Y (V t) (Icc 0 b) t)
    (hV : ∀ t ∈ Icc (0 : ℝ) b, ∀ u ∈ Icc (0 : ℝ) b, ‖V t - V u‖ ≤ |A t - A u|)
    {G : Set ℝ} (hG : ∀ t ∈ G, W ≤ ‖V t‖) :
    volume {t ∈ Icc (0 : ℝ) b ∩ A ⁻¹' Icc ℓ (ℓ + W / 4) | t ∈ G ∧ ‖Y t‖ < r} ≤
      ENNReal.ofReal (2 * r / (3 * W / 4)) := by
  let I := Icc (0 : ℝ) b ∩ A ⁻¹' Icc ℓ (ℓ + W / 4)
  by_cases hn : (I ∩ G).Nonempty
  · obtain ⟨t₀, ht₀, htG⟩ := hn
    have hi : I.Nonempty := ⟨t₀, ht₀⟩
    have hIc : IsCompact I := isCompact_Icc.inter_right (isClosed_Icc.preimage hAc)
    let a := sInf I
    let u := sSup I
    have haI : a ∈ I := hIc.sInf_mem hi
    have huI : u ∈ I := hIc.sSup_mem hi
    have ha : ∀ t ∈ I, a ≤ t := fun t ht => csInf_le hIc.bddBelow ht
    have hu : ∀ t ∈ I, t ≤ u := fun t ht => le_csSup hIc.bddAbove ht
    have hIncl : Icc a u ⊆ I := by
      intro t ht
      have ht' : t ∈ Icc (0 : ℝ) b := ⟨haI.1.1.trans ht.1, ht.2.trans huI.1.2⟩
      exact ⟨ht', haI.2.1.trans (hAo haI.1 ht' ht.1), (hAo ht' huI.1 ht.2).trans huI.2.2⟩
    have hIncl' : Icc a u ⊆ Icc (0 : ℝ) b := fun t ht => (hIncl ht).1
    let v₀ := V t₀
    have hv₀ : 0 < ‖v₀‖ := hW.trans_le (hG t₀ htG)
    let e : Pos d := ‖v₀‖⁻¹ • v₀
    have he : ‖e‖ ≤ 1 := by
      dsimp only [e]
      rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hv₀.ne']
    have hInner : inner ℝ e v₀ = ‖v₀‖ := by
      dsimp only [e]
      rw [real_inner_smul_left, real_inner_self_eq_norm_sq]
      field_simp
    have hsign : ∀ t ∈ Icc a u, 3 * W / 4 ≤ inner ℝ e (V t) := by
      intro t ht
      have ht' := hIncl ht
      have hδ : ‖V t - v₀‖ ≤ W / 4 := by
        refine (hV t ht'.1 t₀ ht₀.1).trans (abs_le.2 ?_)
        constructor <;> linarith [ht'.2.1, ht'.2.2, ht₀.2.1, ht₀.2.2]
      have hl := (abs_real_inner_le_norm e (V t - v₀)).trans
        (show ‖e‖ * ‖V t - v₀‖ ≤ W / 4 from
          (mul_le_mul he hδ (norm_nonneg _) zero_le_one).trans_eq (one_mul _))
      rw [inner_sub_right, hInner] at hl
      have he₀ := (abs_le.1 hl).1
      linarith [hG t₀ htG]
    refine (measure_mono ?_).trans (volume_time_in_ball_le (by positivity) he
      (fun t ht => (hY t (hIncl' ht)).mono hIncl') hsign)
    intro t ht
    exact ⟨⟨ha t ht.1, hu t ht.1⟩, ht.2.2⟩
  · have hempty : {t ∈ I | t ∈ G ∧ ‖Y t‖ < r} = ∅ := by
      apply eq_empty_of_forall_notMem
      exact fun t ht => hn ⟨t, ht.1, ht.2.1⟩
    change volume {t ∈ I | t ∈ G ∧ ‖Y t‖ < r} ≤ _
    rw [hempty, measure_empty]
    exact zero_le

/-- Inverse images of fixed bins of cumulative absolute acceleration give a finite cover
without choosing first-hit stopping times. There are at most `10Λ/W` bins. -/
theorem screened_time_in_ball (b : ℝ) {W Λ : ℝ} (hW : 0 < W) (hWΛ : W ≤ Λ)
    {A : ℝ → ℝ} (hAc : Continuous A) (hAo : MonotoneOn A (Icc (0 : ℝ) b))
    (hA : ∀ t ∈ Icc (0 : ℝ) b, 0 ≤ A t ∧ A t ≤ 2 * Λ)
    {Y V : ℝ → Pos d} (hY : ∀ t ∈ Icc (0 : ℝ) b, HasDerivWithinAt Y (V t) (Icc 0 b) t)
    (hV : ∀ t ∈ Icc (0 : ℝ) b, ∀ u ∈ Icc (0 : ℝ) b, ‖V t - V u‖ ≤ |A t - A u|)
    {G : Set ℝ} (hG : ∀ t ∈ G, W ≤ ‖V t‖) {r : ℝ} (hr : 0 < r) :
    volume {t ∈ Icc (0 : ℝ) b | t ∈ G ∧ ‖Y t‖ < r} ≤
      ENNReal.ofReal ((80 / 3) * Λ / W ^ 2 * r) := by
  set k : ℕ := ⌈8 * Λ / W⌉₊ + 1
  let D := fun i : ℕ => {t ∈ Icc (0 : ℝ) b ∩ A ⁻¹' Icc ((i : ℝ) * (W / 4))
    ((i : ℝ) * (W / 4) + W / 4) | t ∈ G ∧ ‖Y t‖ < r}
  have hcover : {t ∈ Icc (0 : ℝ) b | t ∈ G ∧ ‖Y t‖ < r} ⊆
      ⋃ i ∈ Finset.range k, D i := by
    intro t ht
    let i := ⌊4 * A t / W⌋₊
    have hval0 : 0 ≤ 4 * A t / W := div_nonneg (mul_nonneg (by norm_num) (hA t ht.1).1) hW.le
    have hi := Nat.floor_le hval0
    have hlt := Nat.lt_floor_add_one (4 * A t / W)
    have hib : i < k := by
      apply Nat.lt_succ_of_le
      apply (Nat.floor_le_floor ?_).trans (Nat.floor_le_ceil (8 * Λ / W))
      apply div_le_div_of_nonneg_right _ hW.le
      linarith [(hA t ht.1).2]
    have hR1 : (i : ℝ) * (W / 4) ≤ A t := by
      have := (le_div_iff₀ hW).mp (show (i : ℝ) ≤ 4 * A t / W from hi)
      nlinarith
    have hR2 : A t ≤ (i : ℝ) * (W / 4) + W / 4 := by
      have := (div_lt_iff₀ hW).mp (show 4 * A t / W < (i : ℝ) + 1 from hlt)
      nlinarith
    exact mem_iUnion.2 ⟨i, mem_iUnion.2 ⟨Finset.mem_range.2 hib, ⟨⟨ht.1, hR1, hR2⟩, ht.2⟩⟩⟩
  have hkn : (k : ℝ) ≤ 10 * Λ / W := by
    have he0 : 0 ≤ 8 * Λ / W := div_nonneg (mul_nonneg (by norm_num) (hW.le.trans hWΛ)) hW.le
    have he := Nat.ceil_lt_add_one he0
    have hW' : 1 ≤ Λ / W := (one_le_div hW).2 hWΛ
    have heq : 8 * Λ / W = 8 * (Λ / W) := by ring
    have hEq : 10 * Λ / W = 10 * (Λ / W) := by ring
    push_cast [k]
    linarith
  refine (measure_mono hcover).trans ((measure_biUnion_finset_le _ _).trans ?_)
  calc _ ≤ ∑ _i ∈ Finset.range k, ENNReal.ofReal (2 * r / (3 * W / 4)) :=
        Finset.sum_le_sum fun i _ => screened_bin_time hW hAc hAo hY hV hG
    _ = ENNReal.ofReal ((k : ℝ) * (2 * r / (3 * W / 4))) := by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
        ← ENNReal.ofReal_mul (Nat.cast_nonneg k)]
    _ ≤ _ := by
      refine ENNReal.ofReal_le_ofReal ((mul_le_mul_of_nonneg_right hkn (by positivity)).trans_eq ?_)
      field_simp; ring

end KineticRiesz.Impl.LaneF.ContinuumUltra
