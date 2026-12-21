module

public import KineticRiesz.LaneG.PerturbIface
public import KineticRiesz.LaneG.PerturbForce
public import KineticRiesz.Frozen.LaneG.IsAllowedCenters
public import KineticRiesz.Frozen.LaneG.SepB
public import KineticRiesz.Impl.LaneH.FieldSum

/-!
# lem:perturb, piece P2 (core): external force sums on the allowed set
(sec:many, l.6198-6225; l.6299-6302). Author Lane H, for Lane G's provider.

Everything here is stated with the explicit `A_N` expression, so that the final file
`KineticRiesz.LaneG.PerturbP2` only unfolds the frozen `accelA` / `lipL`.

* `p2_sum_rpow_neg_le_count`: dyadic-shell bound `∑_{l≠i} |c_l - c_i|^{-t}` from separation `B`
  and eq:count.
* `p2_invN_sum_le`: `N⁻¹ ∑_{l≠i} |c_l - c_i|^{-(s+1)} ≤ K (1+log N)² (1 + B^{d-s-1} + N⁻¹ B^{-s-1})`.
* `p2_invN_norm_extForce_le`: `N⁻¹ |extForce| ≤ (m/N) 2^{s+1} ∑_{l≠i} |C_l - C_i|^{-(s+1)}`.
* `p2_invN_norm_extForce_sub_le`: the same for differences, two allowed center sets.
-/

set_option autoImplicit false

public section

noncomputable section

namespace KineticRiesz.Impl.LaneG.Perturb

open Set Filter Topology KineticRiesz.LaneG

/-! ### Elementary pieces -/

theorem p2_norm_rieszForce_eq {d : ℕ} (s : ℝ) {y : Pos d} (hy : y ≠ 0) :
    ‖rieszForce s y‖ = ‖y‖ ^ (-(s + 1)) := by
  have hn : 0 < ‖y‖ := norm_pos_iff.2 hy
  unfold rieszForce
  rw [norm_smul, norm_inv, Real.norm_of_nonneg (by positivity), ← Real.rpow_neg hn.le]
  conv_lhs => rhs; rw [← Real.rpow_one ‖y‖]
  rw [← Real.rpow_add hn]; congr 1; ring

theorem p2_half_le_norm_sub {d : ℕ} {B : ℝ} {ci cl xj xk : Pos d} (hsep : 8 * B < ‖ci - cl‖)
    (hxj : ‖xj - ci‖ ≤ B) (hxk : ‖xk - cl‖ ≤ B) : ‖ci - cl‖ / 2 ≤ ‖xj - xk‖ := by
  have h : ci - cl = (xj - xk) - (xj - ci) + (xk - cl) := by abel
  have h1 := norm_add_le ((xj - xk) - (xj - ci)) (xk - cl)
  have h2 := norm_sub_le (xj - xk) (xj - ci)
  rw [← h] at h1
  have hB : 0 ≤ B := le_trans (norm_nonneg _) hxj
  linarith

theorem p2_div_two_rpow_neg {D t : ℝ} (hD : 0 ≤ D) : (D / 2) ^ (-t) = 2 ^ t * D ^ (-t) := by
  rw [Real.div_rpow hD (by norm_num), Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), div_inv_eq_mul,
    mul_comm]

/-- summing a group function over the particles of the other groups -/
theorem p2_sum_filter_grpOf {m n : ℕ} (g : Fin n → ℝ) (i : Fin n) :
    ∑ j' ∈ Finset.univ.filter (fun j' : Fin (m * n) => grpOf j' ≠ i), g (grpOf j') =
      m * ∑ l ∈ Finset.univ.filter (· ≠ i), g l := by
  rw [Finset.sum_filter, Finset.sum_filter, ← Equiv.sum_comp finProdFinEquiv]
  simp only [grpOf, Equiv.symm_apply_apply]
  rw [Fintype.sum_prod_type]
  simp

/-- the total from a per-term bound by a group function -/
theorem p2_norm_sum_le {d m n : ℕ} (j : Fin (m * n))
    (v : Fin (m * n) → Pos d) (F : Fin n → ℝ)
    (hF : ∀ j', grpOf j' ≠ grpOf j → ‖v j'‖ ≤ F (grpOf j')) :
    ‖∑ j' ∈ Finset.univ.filter (fun j' => grpOf j' ≠ grpOf j), v j'‖ ≤
      m * ∑ l ∈ Finset.univ.filter (· ≠ grpOf j), F l := by
  rw [← p2_sum_filter_grpOf]
  exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun j' hj' => hF j' (Finset.mem_filter.1 hj').2)

theorem p2_sup_bound {d N : ℕ} (X X' : Config d N) (k : Fin N) :
    ‖(X k).1 - (X' k).1‖ ≤ ⨆ k, ‖(X k).1 - (X' k).1‖ :=
  le_ciSup (f := fun k => ‖(X k).1 - (X' k).1‖) (Set.finite_range _).bddAbove k

/-! ### The dyadic-shell sum -/

theorem p2_sum_rpow_neg_le_shells {d n Nn : ℕ} {B C₀ R₀ t : ℝ} (hB : 0 < B) (ht : 0 ≤ t)
    (hBR : B ≤ R₀) (c : Fin n → Pos d) (i : Fin n) (hsep : ∀ j, j ≠ i → B < ‖c j - c i‖)
    (hcount : ∀ R ∈ Icc B R₀,
      ((Finset.univ.filter fun l => l ≠ i ∧ ‖c l - c i‖ ≤ R).card : ℝ) ≤
        C₀ * ((Nn : ℝ) * R ^ d + Real.log Nn))
    (hdiam : ∀ j, ‖c j - c i‖ ≤ R₀) {K : ℕ} (hK : R₀ ≤ 2 ^ (K + 1) * B) :
    ∑ j ∈ Finset.univ.filter (· ≠ i), ‖c j - c i‖ ^ (-t) ≤
      ∑ k ∈ Finset.range (K + 1), (2 ^ k * B) ^ (-t) *
        (C₀ * ((Nn : ℝ) * (min (2 ^ (k + 1) * B) R₀) ^ d + Real.log Nn)) := by
  classical
  set r : Fin n → ℝ := fun j => ‖c j - c i‖ with hr
  calc ∑ j ∈ Finset.univ.filter (· ≠ i), r j ^ (-t)
      ≤ ∑ j ∈ Finset.univ.filter (· ≠ i), ∑ k ∈ Finset.range (K + 1),
          (if r j ≤ 2 ^ (k + 1) * B ∧ 2 ^ k * B < r j then (2 ^ k * B) ^ (-t) else 0) :=
        Finset.sum_le_sum fun j hj =>
          KineticRiesz.Impl.LaneH.rpow_neg_le_shell_sum hB ht
            (hsep j (Finset.mem_filter.1 hj).2) ((hdiam j).trans hK)
    _ = ∑ k ∈ Finset.range (K + 1), ∑ j ∈ Finset.univ.filter (· ≠ i),
          (if r j ≤ 2 ^ (k + 1) * B ∧ 2 ^ k * B < r j then (2 ^ k * B) ^ (-t) else 0) :=
        Finset.sum_comm
    _ ≤ _ := by
        refine Finset.sum_le_sum fun k _ => ?_
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
        have hpos : 0 ≤ (2 ^ k * B) ^ (-t) := by positivity
        refine mul_le_mul_of_nonneg_left ?_ hpos
        have hBm : B ≤ min (2 ^ (k + 1) * B) R₀ := by
          refine le_min ?_ hBR
          have : (1 : ℝ) ≤ 2 ^ (k + 1) := one_le_pow₀ (by norm_num)
          nlinarith
        refine le_trans ?_ (hcount _ ⟨hBm, min_le_right _ _⟩)
        have hsub : (Finset.univ.filter (· ≠ i)).filter
            (fun j => r j ≤ 2 ^ (k + 1) * B ∧ 2 ^ k * B < r j) ⊆
            Finset.univ.filter fun l => l ≠ i ∧ ‖c l - c i‖ ≤ min (2 ^ (k + 1) * B) R₀ := by
          intro j hj
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
          exact ⟨hj.1, le_min hj.2.1 (hdiam j)⟩
        exact_mod_cast Finset.card_le_card hsub

/-- the dyadic-shell bound, closed form -/
theorem p2_sum_rpow_neg_le_count {d n Nn : ℕ} {B C₀ R₀ t : ℝ} (hB : 0 < B) (ht : 0 ≤ t)
    (hC₀ : 0 ≤ C₀) (hBR : B ≤ R₀) (c : Fin n → Pos d) (i : Fin n)
    (hsep : ∀ j, j ≠ i → B < ‖c j - c i‖)
    (hcount : ∀ R ∈ Icc B R₀,
      ((Finset.univ.filter fun l => l ≠ i ∧ ‖c l - c i‖ ≤ R).card : ℝ) ≤
        C₀ * ((Nn : ℝ) * R ^ d + Real.log Nn))
    (hdiam : ∀ j, ‖c j - c i‖ ≤ R₀) :
    ∑ j ∈ Finset.univ.filter (· ≠ i), ‖c j - c i‖ ^ (-t) ≤
      (1 + Real.log (R₀ / B) / Real.log 2) *
        (C₀ * (2 ^ d * Nn * (B ^ ((d : ℝ) - t) + R₀ ^ ((d : ℝ) - t)) +
          B ^ (-t) * Real.log Nn)) := by
  obtain ⟨K, hK1, hK2⟩ := KineticRiesz.Impl.LaneH.exists_dyadic_index hB hBR
  set Q := C₀ * (2 ^ d * Nn * (B ^ ((d : ℝ) - t) + R₀ ^ ((d : ℝ) - t)) +
    B ^ (-t) * Real.log Nn) with hQ
  have hterm : ∀ k ∈ Finset.range (K + 1), (2 ^ k * B) ^ (-t) *
      (C₀ * ((Nn : ℝ) * (min (2 ^ (k + 1) * B) R₀) ^ d + Real.log Nn)) ≤ Q := by
    intro k hk
    have hkK : k ≤ K := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
    have hx0 : 0 < 2 ^ k * B := by positivity
    have hBx : B ≤ 2 ^ k * B := by
      have : (1 : ℝ) ≤ 2 ^ k := one_le_pow₀ (by norm_num)
      nlinarith
    have hxR : 2 ^ k * B ≤ R₀ := by
      have : (2 : ℝ) ^ k ≤ 2 ^ K := pow_le_pow_right₀ (by norm_num) hkK
      nlinarith
    have hmin : (min (2 ^ (k + 1) * B) R₀) ^ d ≤ 2 ^ d * (2 ^ k * B) ^ d := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ (le_min (by positivity) (hB.le.trans hBR)) (by
        rw [pow_succ]; exact (min_le_left _ _).trans (le_of_eq (by ring))) d
    have hpow : (2 ^ k * B) ^ (-t) * (2 ^ k * B) ^ d = (2 ^ k * B) ^ ((d : ℝ) - t) := by
      rw [← Real.rpow_natCast (2 ^ k * B) d, ← Real.rpow_add hx0]; congr 1; ring
    have hneg : (2 ^ k * B) ^ (-t) ≤ B ^ (-t) :=
      Real.rpow_le_rpow_of_nonpos hB hBx (by linarith)
    have hIcc := KineticRiesz.Impl.LaneH.rpow_le_add_of_mem_Icc (e := (d : ℝ) - t) hB hBx hxR
    have hx1 : 0 ≤ (2 ^ k * B) ^ (-t) := by positivity
    calc (2 ^ k * B) ^ (-t) * (C₀ * ((Nn : ℝ) * (min (2 ^ (k + 1) * B) R₀) ^ d + Real.log Nn))
        = C₀ * ((Nn : ℝ) * ((2 ^ k * B) ^ (-t) * (min (2 ^ (k + 1) * B) R₀) ^ d) +
            (2 ^ k * B) ^ (-t) * Real.log Nn) := by ring
      _ ≤ C₀ * ((Nn : ℝ) * ((2 ^ k * B) ^ (-t) * (2 ^ d * (2 ^ k * B) ^ d)) +
            B ^ (-t) * Real.log Nn) := by
          have hlogL : 0 ≤ Real.log (Nn : ℝ) := Real.log_natCast_nonneg Nn
          gcongr
      _ = C₀ * (2 ^ d * Nn * (2 ^ k * B) ^ ((d : ℝ) - t) + B ^ (-t) * Real.log Nn) := by
            rw [← hpow]; ring
      _ ≤ Q := by rw [hQ]; gcongr
  have hKlog : (K : ℝ) ≤ Real.log (R₀ / B) / Real.log 2 := by
    rw [le_div_iff₀ (Real.log_pos (by norm_num))]
    have h2K : (2 : ℝ) ^ K ≤ R₀ / B := by rw [le_div_iff₀ hB]; exact hK1
    calc (K : ℝ) * Real.log 2 = Real.log ((2 : ℝ) ^ K) := by rw [Real.log_pow]
      _ ≤ Real.log (R₀ / B) := Real.log_le_log (by positivity) h2K
  have hQ0 : 0 ≤ Q := by
    have hlogL : 0 ≤ Real.log (Nn : ℝ) := Real.log_natCast_nonneg Nn
    rw [hQ]; have := hB.le.trans hBR; positivity
  calc _ ≤ _ := p2_sum_rpow_neg_le_shells hB ht hBR c i hsep hcount hdiam hK2
    _ ≤ ∑ _k ∈ Finset.range (K + 1), Q := Finset.sum_le_sum hterm
    _ = ((K : ℝ) + 1) * Q := by simp
    _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) hQ0

/-! ### `N⁻¹ ∑ |c_l - c_i|^{-(s+1)} ≤ K A_N` for `s > 0` (explicit `A_N`) -/

/-- eventually `1 ≤ N` and `B = N^{-D} ≤ R₀` -/
theorem p2_exists_sepB_le {D R₀ : ℝ} (hD : 0 < D) (hR₀ : 0 < R₀) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → 1 ≤ N ∧ sepB D N ≤ R₀ := by
  have h1 := ((tendsto_rpow_neg_atTop hD).comp tendsto_natCast_atTop_atTop).eventually
    (gt_mem_nhds hR₀)
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.1 (h1.and (eventually_ge_atTop 1))
  exact ⟨N₀, fun N hN => ⟨(hN₀ N hN).2, (hN₀ N hN).1.le⟩⟩

theorem p2_invN_sum_le {d : ℕ} {s D C₀ R₀ : ℝ} (hs : 0 < s) (hD : 0 < D) (hC₀ : 0 < C₀)
    (hR₀ : 0 < R₀) :
    ∃ K : ℝ, 0 < K ∧ ∃ N₀ : ℕ, ∀ Nn : ℕ, N₀ ≤ Nn → 1 ≤ Nn ∧ sepB D Nn ≤ R₀ ∧
      ∀ {n : ℕ} (c : Fin n → Pos d) (i : Fin n),
      (∀ j, j ≠ i → sepB D Nn < ‖c j - c i‖) →
      (∀ R ∈ Icc (sepB D Nn) R₀,
        ((Finset.univ.filter fun l => l ≠ i ∧ ‖c l - c i‖ ≤ R).card : ℝ) ≤
          C₀ * ((Nn : ℝ) * R ^ d + Real.log Nn)) →
      (∀ j, ‖c j - c i‖ ≤ R₀) →
      (Nn : ℝ)⁻¹ * ∑ l ∈ Finset.univ.filter (· ≠ i), ‖c l - c i‖ ^ (-(s + 1)) ≤
        K * ((1 + Real.log Nn) ^ 2 *
          (1 + sepB D Nn ^ ((d : ℝ) - s - 1) + (Nn : ℝ)⁻¹ * sepB D Nn ^ (-s - 1))) := by
  set e : ℝ := (d : ℝ) - (s + 1) with he
  set c1 : ℝ := 1 + (|Real.log R₀| + D) / Real.log 2 with hc1
  set W : ℝ := 2 ^ d * (1 + R₀ ^ e) with hW
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hc1p : 1 ≤ c1 := by
    rw [hc1]; have : 0 ≤ (|Real.log R₀| + D) / Real.log 2 := by positivity
    linarith
  have hWp : 1 ≤ W := by
    rw [hW]
    have h2 : (1 : ℝ) ≤ 2 ^ d := one_le_pow₀ (by norm_num)
    have : 0 ≤ R₀ ^ e := Real.rpow_nonneg hR₀.le _
    nlinarith
  refine ⟨c1 * C₀ * W, by positivity, ?_⟩
  obtain ⟨N₀, hN₀⟩ := p2_exists_sepB_le hD hR₀
  refine ⟨N₀, fun Nn hNn => ⟨(hN₀ Nn hNn).1, (hN₀ Nn hNn).2, fun {n} c i hsep hcount hdiam => ?_⟩⟩
  obtain ⟨hN1, hBR⟩ := hN₀ Nn hNn
  have hNp : (0 : ℝ) < Nn := by exact_mod_cast hN1
  set B := sepB D Nn with hBdef
  have hB : 0 < B := by rw [hBdef, sepB]; exact Real.rpow_pos_of_pos hNp _
  have hsum := p2_sum_rpow_neg_le_count (Nn := Nn) hB (by linarith : (0 : ℝ) ≤ s + 1) hC₀.le hBR c i
    hsep hcount hdiam
  rw [← he] at hsum
  set Lg := Real.log (Nn : ℝ) with hLg
  have hLg0 : 0 ≤ Lg := Real.log_natCast_nonneg Nn
  set Y : ℝ := 1 + Lg with hY
  set q : ℝ := (Nn : ℝ)⁻¹ * B ^ (-(s + 1)) with hq
  set P : ℝ := 1 + B ^ e + q with hP
  have hBe : 0 ≤ B ^ e := Real.rpow_nonneg hB.le _
  have hq0 : 0 ≤ q := by rw [hq]; positivity
  have hRe : 0 ≤ R₀ ^ e := Real.rpow_nonneg hR₀.le _
  have hacc : (1 + Real.log Nn) ^ 2 *
      (1 + B ^ ((d : ℝ) - s - 1) + (Nn : ℝ)⁻¹ * B ^ (-s - 1)) = Y ^ 2 * P := by
    have h1 : (d : ℝ) - s - 1 = e := by rw [he]; ring
    have h2 : -s - 1 = -(s + 1) := by ring
    rw [h1, h2]
  have hκ : 1 + Real.log (R₀ / B) / Real.log 2 ≤ c1 * Y := by
    have hl : Real.log (R₀ / B) = Real.log R₀ + D * Lg := by
      rw [Real.log_div hR₀.ne' hB.ne', hBdef, sepB, Real.log_rpow hNp]; ring
    rw [hl, hc1, hY]
    have hab : Real.log R₀ ≤ |Real.log R₀| := le_abs_self _
    have hA0 : 0 ≤ |Real.log R₀| := abs_nonneg _
    have hnum : Real.log R₀ + D * Lg ≤ (|Real.log R₀| + D) * (1 + Lg) := by nlinarith
    have h1 : (Real.log R₀ + D * Lg) / Real.log 2 ≤ (|Real.log R₀| + D) * (1 + Lg) / Real.log 2 :=
      div_le_div_of_nonneg_right hnum hlog2.le
    have h2 : (|Real.log R₀| + D) * (1 + Lg) / Real.log 2 =
        (|Real.log R₀| + D) / Real.log 2 * (1 + Lg) := by ring
    have h3 : 0 ≤ (|Real.log R₀| + D) / Real.log 2 := by positivity
    nlinarith
  have hbr : 2 ^ d * (B ^ e + R₀ ^ e) + q * Lg ≤ W * Y * P := by
    have h2d : (1 : ℝ) ≤ 2 ^ d := one_le_pow₀ (by norm_num)
    have hWP : 2 ^ d * (B ^ e + R₀ ^ e) ≤ W * P := by
      rw [hW, hP]; nlinarith [mul_nonneg hBe hRe, mul_nonneg hRe hq0]
    have hqP : q * Lg ≤ W * P * Lg := by
      have : q ≤ W * P := by
        rw [hP]; nlinarith [mul_nonneg (sub_nonneg.2 hWp) hq0]
      exact mul_le_mul_of_nonneg_right this hLg0
    have : W * Y * P = W * P + W * P * Lg := by rw [hY]; ring
    linarith
  have hκ0 : 0 ≤ 1 + Real.log (R₀ / B) / Real.log 2 := by
    have : (1 : ℝ) ≤ R₀ / B := by rw [le_div_iff₀ hB]; linarith
    have := Real.log_nonneg this
    positivity
  have hrhs : (Nn : ℝ)⁻¹ * ((1 + Real.log (R₀ / B) / Real.log 2) *
      (C₀ * (2 ^ d * Nn * (B ^ e + R₀ ^ e) + B ^ (-(s + 1)) * Lg))) =
      (1 + Real.log (R₀ / B) / Real.log 2) * (C₀ * (2 ^ d * (B ^ e + R₀ ^ e) + q * Lg)) := by
    rw [hq]; field_simp
  have hX0 : 0 ≤ C₀ * (2 ^ d * (B ^ e + R₀ ^ e) + q * Lg) := by positivity
  rw [hacc]
  calc (Nn : ℝ)⁻¹ * ∑ l ∈ Finset.univ.filter (· ≠ i), ‖c l - c i‖ ^ (-(s + 1))
      ≤ (Nn : ℝ)⁻¹ * ((1 + Real.log (R₀ / B) / Real.log 2) *
          (C₀ * (2 ^ d * Nn * (B ^ e + R₀ ^ e) + B ^ (-(s + 1)) * Lg))) :=
        mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = (1 + Real.log (R₀ / B) / Real.log 2) * (C₀ * (2 ^ d * (B ^ e + R₀ ^ e) + q * Lg)) := hrhs
    _ ≤ (c1 * Y) * (C₀ * (W * Y * P)) := by
        refine mul_le_mul hκ (mul_le_mul_of_nonneg_left hbr hC₀.le) hX0 (by positivity)
    _ = c1 * C₀ * W * (Y ^ 2 * P) := by ring

/-! ### Per-particle reductions to the center sums -/

/-- separation data extracted from the allowed set -/
theorem p2_allowed_sep {d : ℕ} {s D ρC ρP C₀ R₀ r ρ₄ c : ℝ} {m n : ℕ} {C P : Fin n → Pos d}
    (hA : IsAllowedCenters d s D ρC ρP C₀ R₀ r ρ₄ c m n C P) {X : Config d (m * n)}
    (hX : ∀ j, ‖(X j).1 - C (grpOf j)‖ ≤ sepB D (m * n)) (j j' : Fin (m * n))
    (hjj : grpOf j' ≠ grpOf j) :
    8 * sepB D (m * n) < ‖C (grpOf j) - C (grpOf j')‖ ∧
      ‖C (grpOf j) - C (grpOf j')‖ / 2 ≤ ‖(X j).1 - (X j').1‖ := by
  have h8 := hA.2.1 (grpOf j) (grpOf j') (Ne.symm hjj)
  exact ⟨h8, p2_half_le_norm_sub h8 (hX j) (hX j')⟩

/-- the center sum `∑_{l≠i} |C_l - C_i|^{-(s+1)}` -/
@[expose] def p2CenterSum {d n : ℕ} (s : ℝ) (C : Fin n → Pos d) (i : Fin n) : ℝ :=
  ∑ l ∈ Finset.univ.filter (· ≠ i), ‖C l - C i‖ ^ (-(s + 1))

/-- (A), reduction: `|extForce s X j| ≤ m 2^{s+1} ∑_{l≠i} |C_l - C_i|^{-(s+1)}` -/
theorem p2_norm_extForce_le {d m n : ℕ} {s D ρC ρP C₀ R₀ r ρ₄ c : ℝ} (hs : 0 ≤ s)
    {C P : Fin n → Pos d} (hA : IsAllowedCenters d s D ρC ρP C₀ R₀ r ρ₄ c m n C P)
    {X : Config d (m * n)} (hX : ∀ j, ‖(X j).1 - C (grpOf j)‖ ≤ sepB D (m * n))
    (j : Fin (m * n)) :
    ‖extForce s X j‖ ≤ m * (2 ^ (s + 1) * p2CenterSum s C (grpOf j)) := by
  have hB0 : 0 ≤ sepB D (m * n) := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hterm : ∀ j', grpOf j' ≠ grpOf j → ‖rieszForce s ((X j).1 - (X j').1)‖ ≤
      2 ^ (s + 1) * ‖C (grpOf j') - C (grpOf j)‖ ^ (-(s + 1)) := by
    intro j' hjj
    obtain ⟨h8, hhalf⟩ := p2_allowed_sep hA hX j j' hjj
    have hpos : 0 < ‖C (grpOf j) - C (grpOf j')‖ / 2 := by linarith
    have hne : (X j).1 - (X j').1 ≠ 0 := norm_pos_iff.1 (hpos.trans_le hhalf)
    rw [p2_norm_rieszForce_eq s hne]
    calc ‖(X j).1 - (X j').1‖ ^ (-(s + 1)) ≤ (‖C (grpOf j) - C (grpOf j')‖ / 2) ^ (-(s + 1)) :=
          Real.rpow_le_rpow_of_nonpos hpos hhalf (by linarith)
      _ = _ := by rw [p2_div_two_rpow_neg (norm_nonneg _), norm_sub_rev]
  have h := p2_norm_sum_le j (fun j' => rieszForce s ((X j).1 - (X j').1))
    (fun l => 2 ^ (s + 1) * ‖C l - C (grpOf j)‖ ^ (-(s + 1))) hterm
  unfold extForce
  refine h.trans (le_of_eq ?_)
  rw [p2CenterSum, ← Finset.mul_sum]

/-- (L), reduction: for two allowed center sets,
`|extForce s X j - extForce s X' j| ≤ m (s+3) 2^{s+1} δ B⁻¹ (S(C) + S(C'))`, `δ = sup_k |x_k - x'_k|` -/
theorem p2_norm_extForce_sub_le {d m n : ℕ} {s D ρC ρP C₀ R₀ r ρ₄ c : ℝ} (hs : 0 ≤ s)
    {C P C' P' : Fin n → Pos d} (hA : IsAllowedCenters d s D ρC ρP C₀ R₀ r ρ₄ c m n C P)
    (hA' : IsAllowedCenters d s D ρC ρP C₀ R₀ r ρ₄ c m n C' P')
    {X X' : Config d (m * n)} (hX : ∀ j, ‖(X j).1 - C (grpOf j)‖ ≤ sepB D (m * n))
    (hX' : ∀ j, ‖(X' j).1 - C' (grpOf j)‖ ≤ sepB D (m * n)) (j : Fin (m * n)) :
    ‖extForce s X j - extForce s X' j‖ ≤
      m * ((s + 3) * 2 ^ (s + 1) * (⨆ k, ‖(X k).1 - (X' k).1‖) * (sepB D (m * n))⁻¹ *
        (p2CenterSum s C (grpOf j) + p2CenterSum s C' (grpOf j))) := by
  set B := sepB D (m * n) with hBdef
  set δ := ⨆ k, ‖(X k).1 - (X' k).1‖ with hδ
  set i := grpOf j with hi
  have hδ0 : 0 ≤ δ := (norm_nonneg _).trans (p2_sup_bound X X' j)
  have hterm : ∀ j', grpOf j' ≠ grpOf j →
      ‖rieszForce s ((X j).1 - (X j').1) - rieszForce s ((X' j).1 - (X' j').1)‖ ≤
        (s + 3) * 2 ^ (s + 1) * δ * B⁻¹ *
          (‖C (grpOf j') - C i‖ ^ (-(s + 1)) + ‖C' (grpOf j') - C' i‖ ^ (-(s + 1))) := by
    intro j' hjj
    obtain ⟨h8, hhalf⟩ := p2_allowed_sep hA hX j j' hjj
    obtain ⟨h8', hhalf'⟩ := p2_allowed_sep hA' hX' j j' hjj
    have hB0 : 0 ≤ B := Real.rpow_nonneg (Nat.cast_nonneg _) _
    set ρ := ‖C i - C (grpOf j')‖ / 2 with hρdef
    set ρ' := ‖C' i - C' (grpOf j')‖ / 2 with hρ'def
    have hρ : 0 < ρ := by rw [hρdef]; linarith
    have hρ' : 0 < ρ' := by rw [hρ'def]; linarith
    have hBp : 0 < B := by
      have hN : (0 : ℝ) < ((m * n : ℕ) : ℝ) := by
        exact_mod_cast Nat.pos_of_ne_zero fun h => by rw [h] at j; exact j.elim0
      exact Real.rpow_pos_of_pos hN _
    set a := (X j).1 - (X j').1 with ha
    set b := (X' j).1 - (X' j').1 with hb
    have ha0 : a ≠ 0 := norm_pos_iff.1 (hρ.trans_le hhalf)
    have hb0 : b ≠ 0 := norm_pos_iff.1 (hρ'.trans_le hhalf')
    have hab : ‖a - b‖ ≤ 2 * δ := by
      have : a - b = ((X j).1 - (X' j).1) - ((X j').1 - (X' j').1) := by rw [ha, hb]; abel
      rw [this]
      have := norm_sub_le ((X j).1 - (X' j).1) ((X j').1 - (X' j').1)
      linarith [p2_sup_bound X X' j, p2_sup_bound X X' j']
    have hpt := rieszForce_sub_le hs ha0 hb0
    -- `|y|^{-(s+2)} ≤ ρ^{-(s+1)} (4B)⁻¹` for `|y| ≥ ρ ≥ 4B`
    have hsplit : ∀ {y : Pos d} {ρ₀ : ℝ}, 0 < ρ₀ → 4 * B ≤ ρ₀ → ρ₀ ≤ ‖y‖ →
        ‖y‖ ^ (-(s + 2)) ≤ ρ₀ ^ (-(s + 1)) * (4 * B)⁻¹ := by
      intro y ρ₀ hρ₀ h4 hy
      have hy0 : 0 < ‖y‖ := hρ₀.trans_le hy
      have h1 : ‖y‖ ^ (-(s + 2)) = ‖y‖ ^ (-(s + 1)) * ‖y‖⁻¹ := by
        rw [← Real.rpow_neg_one, ← Real.rpow_add hy0]; congr 1; ring
      rw [h1]
      exact mul_le_mul (Real.rpow_le_rpow_of_nonpos hρ₀ hy (by linarith))
        (inv_anti₀ (by positivity) (h4.trans hy)) (by positivity) (by positivity)
    have h1 := hsplit hρ (by rw [hρdef]; linarith) hhalf
    have h2 := hsplit hρ' (by rw [hρ'def]; linarith) hhalf'
    have hρs : ρ ^ (-(s + 1)) = 2 ^ (s + 1) * ‖C (grpOf j') - C i‖ ^ (-(s + 1)) := by
      rw [hρdef, p2_div_two_rpow_neg (norm_nonneg _), norm_sub_rev]
    have hρs' : ρ' ^ (-(s + 1)) = 2 ^ (s + 1) * ‖C' (grpOf j') - C' i‖ ^ (-(s + 1)) := by
      rw [hρ'def, p2_div_two_rpow_neg (norm_nonneg _), norm_sub_rev]
    have hc0 : 0 ≤ s + 3 := by linarith
    calc _ ≤ (s + 3) * ‖a - b‖ * (‖a‖ ^ (-(s + 2)) + ‖b‖ ^ (-(s + 2))) := hpt
      _ ≤ (s + 3) * (2 * δ) * (ρ ^ (-(s + 1)) * (4 * B)⁻¹ + ρ' ^ (-(s + 1)) * (4 * B)⁻¹) := by
          gcongr
      _ = (s + 3) * δ * B⁻¹ * (ρ ^ (-(s + 1)) + ρ' ^ (-(s + 1))) / 2 := by
          field_simp; ring
      _ ≤ (s + 3) * δ * B⁻¹ * (ρ ^ (-(s + 1)) + ρ' ^ (-(s + 1))) := by
          have : 0 ≤ (s + 3) * δ * B⁻¹ * (ρ ^ (-(s + 1)) + ρ' ^ (-(s + 1))) := by positivity
          linarith
      _ = _ := by rw [hρs, hρs']; ring
  have hdiff : extForce s X j - extForce s X' j =
      ∑ j' ∈ Finset.univ.filter (fun j' => grpOf j' ≠ grpOf j),
        (rieszForce s ((X j).1 - (X j').1) - rieszForce s ((X' j).1 - (X' j').1)) := by
    unfold extForce; rw [← Finset.sum_sub_distrib]
  rw [hdiff]
  refine (p2_norm_sum_le j _ (fun l => (s + 3) * 2 ^ (s + 1) * δ * B⁻¹ *
    (‖C l - C i‖ ^ (-(s + 1)) + ‖C' l - C' i‖ ^ (-(s + 1)))) hterm).trans (le_of_eq ?_)
  rw [p2CenterSum, p2CenterSum, ← Finset.sum_add_distrib, ← Finset.mul_sum]

end KineticRiesz.Impl.LaneG.Perturb
