module

public import KineticRiesz.Frozen.LaneH.CenterEvent
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# G4a: the external-field shell sum (l.7739-7757)

Deterministic dyadic-shell bound for `∑_{j ≠ i} |c_i - c_j|^{-t}` under `CenterEvent`
(separation `8B` and eq:count), and the `o_L(1)` statement after multiplying by `ℓ^t`,
`ℓ = L^{-1/s}`, `B = L^{-D}`, for every `t > s` (t = s+1+j covers the derivatives of order j).
-/

set_option autoImplicit false

public section

namespace KineticRiesz.Impl.LaneH

open Filter Topology Real

/-- a single radius `B < r ≤ 2^{K+1} B` is caught by its dyadic shell -/
theorem rpow_neg_le_shell_sum {r B t : ℝ} (hB : 0 < B) (ht : 0 ≤ t) (hr : B < r) {K : ℕ}
    (hK : r ≤ 2 ^ (K + 1) * B) :
    r ^ (-t) ≤ ∑ k ∈ Finset.range (K + 1),
      if r ≤ 2 ^ (k + 1) * B ∧ 2 ^ k * B < r then (2 ^ k * B) ^ (-t) else 0 := by
  classical
  have hex : ∃ k : ℕ, r ≤ 2 ^ (k + 1) * B := ⟨K, hK⟩
  have hk1 : r ≤ 2 ^ (Nat.find hex + 1) * B := Nat.find_spec hex
  have hkK : Nat.find hex ≤ K := Nat.find_min' hex hK
  have hk2 : 2 ^ (Nat.find hex) * B < r := by
    rcases Nat.eq_zero_or_pos (Nat.find hex) with h0 | hpos
    · rw [h0]; simpa using hr
    · have hm := Nat.find_min hex (show Nat.find hex - 1 < Nat.find hex by omega)
      push Not at hm
      have he : Nat.find hex - 1 + 1 = Nat.find hex := by omega
      rwa [he] at hm
  have hmem : Nat.find hex ∈ Finset.range (K + 1) := Finset.mem_range.2 (by omega)
  calc r ^ (-t) ≤ (2 ^ (Nat.find hex) * B) ^ (-t) :=
        Real.rpow_le_rpow_of_nonpos (by positivity) hk2.le (by linarith)
    _ = if r ≤ 2 ^ (Nat.find hex + 1) * B ∧ 2 ^ (Nat.find hex) * B < r then
          (2 ^ (Nat.find hex) * B) ^ (-t) else 0 := by simp [hk1, hk2]
    _ ≤ _ := Finset.single_le_sum
        (f := fun k : ℕ => if r ≤ 2 ^ (k + 1) * B ∧ 2 ^ k * B < r then (2 ^ k * B) ^ (-t) else 0)
        (fun k _ => by split_ifs <;> positivity) hmem

/-- the dyadic-shell bound, first form: summing eq:count over shells `2^k B < r ≤ 2^{k+1} B` -/
theorem sum_rpow_neg_le_shells {d L : ℕ} {B C₀ R₀ t : ℝ} (hB : 0 < B) (ht : 0 ≤ t)
    (hBR : B ≤ R₀) {ϖ : Fin L → Pos d × Pos d} (hE : LaneH.CenterEvent B C₀ R₀ ϖ) (i : Fin L)
    (hdiam : ∀ j, ‖(ϖ j).1 - (ϖ i).1‖ ≤ R₀) {K : ℕ} (hK : R₀ ≤ 2 ^ (K + 1) * B) :
    ∑ j ∈ Finset.univ.filter (· ≠ i), ‖(ϖ j).1 - (ϖ i).1‖ ^ (-t) ≤
      ∑ k ∈ Finset.range (K + 1), (2 ^ k * B) ^ (-t) *
        (C₀ * ((L : ℝ) * (min (2 ^ (k + 1) * B) R₀) ^ d + Real.log L)) := by
  classical
  set r : Fin L → ℝ := fun j => ‖(ϖ j).1 - (ϖ i).1‖ with hr
  have hsep : ∀ j ∈ Finset.univ.filter (· ≠ i), B < r j := by
    intro j hj
    have hji : j ≠ i := (Finset.mem_filter.1 hj).2
    have h8 := hE.1 j i hji
    simp only [hr]; linarith
  calc ∑ j ∈ Finset.univ.filter (· ≠ i), r j ^ (-t)
      ≤ ∑ j ∈ Finset.univ.filter (· ≠ i), ∑ k ∈ Finset.range (K + 1),
          (if r j ≤ 2 ^ (k + 1) * B ∧ 2 ^ k * B < r j then (2 ^ k * B) ^ (-t) else 0) :=
        Finset.sum_le_sum fun j hj =>
          rpow_neg_le_shell_sum hB ht (hsep j hj) ((hdiam j).trans hK)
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
        refine le_trans ?_ (hE.2 i _ hBm (min_le_right _ _))
        exact_mod_cast Finset.card_le_card fun j hj => by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
          exact ⟨hj.1, le_min hj.2.1 (hdiam j)⟩

/-- the minimal dyadic index: `2^K B ≤ R₀ ≤ 2^{K+1} B` -/
theorem exists_dyadic_index {B R₀ : ℝ} (hB : 0 < B) (hBR : B ≤ R₀) :
    ∃ K : ℕ, 2 ^ K * B ≤ R₀ ∧ R₀ ≤ 2 ^ (K + 1) * B := by
  classical
  have hex : ∃ k : ℕ, R₀ ≤ 2 ^ (k + 1) * B := by
    obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (R₀ / B) (by norm_num : (1 : ℝ) < 2)
    refine ⟨n, ?_⟩
    have h1 : R₀ ≤ 2 ^ n * B := by rw [div_lt_iff₀ hB] at hn; exact hn.le
    have h2 : (2 : ℝ) ^ n ≤ 2 ^ (n + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
    nlinarith
  refine ⟨Nat.find hex, ?_, Nat.find_spec hex⟩
  rcases Nat.eq_zero_or_pos (Nat.find hex) with h0 | hpos
  · rw [h0]; simpa using hBR
  · have hm := Nat.find_min hex (show Nat.find hex - 1 < Nat.find hex by omega)
    push Not at hm
    have he : Nat.find hex - 1 + 1 = Nat.find hex := by omega
    rw [he] at hm; exact hm.le

theorem rpow_le_add_of_mem_Icc {x B R e : ℝ} (hB : 0 < B) (hx : B ≤ x) (hxR : x ≤ R) :
    x ^ e ≤ B ^ e + R ^ e := by
  rcases le_or_gt 0 e with he | he
  · have := Real.rpow_le_rpow (hB.le.trans hx) hxR he
    have : 0 ≤ B ^ e := by positivity
    linarith
  · have := Real.rpow_le_rpow_of_nonpos hB hx he.le
    have : 0 ≤ R ^ e := Real.rpow_nonneg ((hB.le.trans hx).trans hxR) e
    linarith

/-- the dyadic-shell bound, closed form (l.7746-7750 before inserting `B = L^{-D}`) -/
theorem sum_rpow_neg_le {d L : ℕ} {B C₀ R₀ t : ℝ} (hB : 0 < B) (ht : 0 ≤ t) (hC₀ : 0 ≤ C₀)
    (hBR : B ≤ R₀) {ϖ : Fin L → Pos d × Pos d} (hE : LaneH.CenterEvent B C₀ R₀ ϖ) (i : Fin L)
    (hdiam : ∀ j, ‖(ϖ j).1 - (ϖ i).1‖ ≤ R₀) :
    ∑ j ∈ Finset.univ.filter (· ≠ i), ‖(ϖ j).1 - (ϖ i).1‖ ^ (-t) ≤
      (1 + Real.log (R₀ / B) / Real.log 2) *
        (C₀ * (2 ^ d * L * (B ^ ((d : ℝ) - t) + R₀ ^ ((d : ℝ) - t)) + B ^ (-t) * Real.log L)) := by
  obtain ⟨K, hK1, hK2⟩ := exists_dyadic_index hB hBR
  have hlogL : 0 ≤ Real.log (L : ℝ) := Real.log_natCast_nonneg L
  set Q := C₀ * (2 ^ d * L * (B ^ ((d : ℝ) - t) + R₀ ^ ((d : ℝ) - t)) + B ^ (-t) * Real.log L)
    with hQ
  have hterm : ∀ k ∈ Finset.range (K + 1), (2 ^ k * B) ^ (-t) *
      (C₀ * ((L : ℝ) * (min (2 ^ (k + 1) * B) R₀) ^ d + Real.log L)) ≤ Q := by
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
    have hIcc := rpow_le_add_of_mem_Icc (e := (d : ℝ) - t) hB hBx hxR
    have hx1 : 0 ≤ (2 ^ k * B) ^ (-t) := by positivity
    calc (2 ^ k * B) ^ (-t) * (C₀ * ((L : ℝ) * (min (2 ^ (k + 1) * B) R₀) ^ d + Real.log L))
        = C₀ * ((L : ℝ) * ((2 ^ k * B) ^ (-t) * (min (2 ^ (k + 1) * B) R₀) ^ d) +
            (2 ^ k * B) ^ (-t) * Real.log L) := by ring
      _ ≤ C₀ * ((L : ℝ) * ((2 ^ k * B) ^ (-t) * (2 ^ d * (2 ^ k * B) ^ d)) +
            B ^ (-t) * Real.log L) := by gcongr
      _ = C₀ * (2 ^ d * L * (2 ^ k * B) ^ ((d : ℝ) - t) + B ^ (-t) * Real.log L) := by
            rw [← hpow]; ring
      _ ≤ Q := by rw [hQ]; gcongr
  have hKlog : (K : ℝ) ≤ Real.log (R₀ / B) / Real.log 2 := by
    rw [le_div_iff₀ (Real.log_pos (by norm_num))]
    have h2K : (2 : ℝ) ^ K ≤ R₀ / B := by rw [le_div_iff₀ hB]; exact hK1
    calc (K : ℝ) * Real.log 2 = Real.log ((2 : ℝ) ^ K) := by rw [Real.log_pow]
      _ ≤ Real.log (R₀ / B) := Real.log_le_log (by positivity) h2K
  have hQ0 : 0 ≤ Q := by
    rw [hQ]; have := hB.le.trans hBR; positivity
  calc _ ≤ _ := sum_rpow_neg_le_shells hB ht hBR hE i hdiam hK2
    _ ≤ ∑ _k ∈ Finset.range (K + 1), Q := Finset.sum_le_sum hterm
    _ = ((K : ℝ) + 1) * Q := by simp
    _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) hQ0

theorem tendsto_log_pow_mul_rpow_of_neg (n : ℕ) {a : ℝ} (ha : a < 0) :
    Tendsto (fun x : ℝ => Real.log x ^ n * x ^ a) atTop (𝓝 0) := by
  have h := (isLittleO_log_rpow_rpow_atTop (n : ℝ) (neg_pos.2 ha)).tendsto_div_nhds_zero
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 1] with x hx
  have hx0 : 0 < x := by linarith
  rw [Real.rpow_natCast, Real.rpow_neg hx0.le, div_inv_eq_mul]

/-- G4a, `o_L(1)` form (l.7744-7754): for every `t > s`, uniformly over center configurations in
`CenterEvent (L^{-D}) C₀ R₀` of diameter at most `R₀`,
`ℓ^t ∑_{j ≠ i} |c_i - c_j|^{-t} → 0` with `ℓ = L^{-1/s}`.
`t = s + 1` is the field bound and `t = s + 1 + j` the bound for its `j`-th derivatives. -/
theorem fieldSum_small {d : ℕ} (hd : 1 ≤ d) {s t D C₀ R₀ : ℝ} (hs : 0 < s) (hst : s < t)
    (hD : 1 / (d : ℝ) < D) (hDs : D < 1 / s) (hC₀ : 0 ≤ C₀) (hR₀ : 0 < R₀) :
    ∀ ε > 0, ∀ᶠ L : ℕ in atTop, ∀ ϖ : Fin L → Pos d × Pos d,
      LaneH.CenterEvent ((L : ℝ) ^ (-D)) C₀ R₀ ϖ → ∀ i : Fin L,
      (∀ j, ‖(ϖ j).1 - (ϖ i).1‖ ≤ R₀) →
      ((L : ℝ) ^ (-1 / s)) ^ t *
        ∑ j ∈ Finset.univ.filter (· ≠ i), ‖(ϖ j).1 - (ϖ i).1‖ ^ (-t) ≤ ε := by
  intro ε hε
  have hdpos : (0 : ℝ) < d := by exact_mod_cast hd
  have hDd : 1 < D * d := by rwa [div_lt_iff₀ hdpos] at hD
  have hD0 : 0 < D := by
    have : 0 < 1 / (d : ℝ) := by positivity
    linarith
  have ht : 0 < t := hs.trans hst
  have hts : 1 < t / s := (one_lt_div hs).2 hst
  have hDs' : D - 1 / s < 0 := by linarith
  set a1 : ℝ := 1 - t / s - D * ((d : ℝ) - t) with ha1
  set a2 : ℝ := 1 - t / s with ha2
  set a3 : ℝ := D * t - t / s with ha3
  have ha3n : a3 < 0 := by
    have : a3 = t * (D - 1 / s) := by rw [ha3]; ring
    rw [this]; exact mul_neg_of_pos_of_neg ht hDs'
  have ha1n : a1 < 0 := by
    have : a1 = (1 - D * d) + t * (D - 1 / s) := by rw [ha1]; ring
    rw [this]; have := mul_neg_of_pos_of_neg ht hDs'; linarith
  have ha2n : a2 < 0 := by rw [ha2]; linarith
  set κ0 : ℝ := 1 + Real.log R₀ / Real.log 2
  set κ1 : ℝ := D / Real.log 2
  set c2 : ℝ := 2 ^ d * R₀ ^ ((d : ℝ) - t)
  set E : ℝ → ℝ := fun x => (κ0 + κ1 * Real.log x) *
    (C₀ * (2 ^ d * x ^ a1 + c2 * x ^ a2 + x ^ a3 * Real.log x)) with hE
  set F : ℝ → ℝ := fun x => (x ^ (-1 / s)) ^ t *
    ((1 + Real.log (R₀ / x ^ (-D)) / Real.log 2) *
      (C₀ * (2 ^ d * x * ((x ^ (-D)) ^ ((d : ℝ) - t) + R₀ ^ ((d : ℝ) - t)) +
        (x ^ (-D)) ^ (-t) * Real.log x))) with hF
  have hEt : Tendsto E atTop (𝓝 0) := by
    have h0 := fun n a (ha : a < 0) => tendsto_log_pow_mul_rpow_of_neg n ha
    have hsum := ((((((h0 0 a1 ha1n).const_mul (κ0 * C₀ * 2 ^ d)).add
      ((h0 1 a1 ha1n).const_mul (κ1 * C₀ * 2 ^ d))).add
      ((h0 0 a2 ha2n).const_mul (κ0 * C₀ * c2))).add
      ((h0 1 a2 ha2n).const_mul (κ1 * C₀ * c2))).add
      ((h0 1 a3 ha3n).const_mul (κ0 * C₀))).add
      ((h0 2 a3 ha3n).const_mul (κ1 * C₀))
    simp only [mul_zero, add_zero] at hsum
    refine hsum.congr fun x => ?_
    simp only [hE]; ring
  have hFE : F =ᶠ[atTop] E := by
    filter_upwards [eventually_gt_atTop 0] with x hx
    simp only [hF, hE]
    have hxD : 0 < x ^ (-D) := Real.rpow_pos_of_pos hx _
    rw [Real.log_div hR₀.ne' hxD.ne', Real.log_rpow hx, ← Real.rpow_mul hx.le,
      ← Real.rpow_mul hx.le, ← Real.rpow_mul hx.le]
    have e1 : x ^ (-1 / s * t) * x * x ^ (-D * ((d : ℝ) - t)) = x ^ a1 := by
      rw [show x ^ (-1 / s * t) * x * x ^ (-D * ((d : ℝ) - t)) =
        x ^ (-1 / s * t) * x ^ (1 : ℝ) * x ^ (-D * ((d : ℝ) - t)) by rw [Real.rpow_one],
        ← Real.rpow_add hx, ← Real.rpow_add hx, ha1]; congr 1; ring
    have e2 : x ^ (-1 / s * t) * x = x ^ a2 := by
      rw [show x ^ (-1 / s * t) * x = x ^ (-1 / s * t) * x ^ (1 : ℝ) by rw [Real.rpow_one],
        ← Real.rpow_add hx, ha2]; congr 1; ring
    have e3 : x ^ (-1 / s * t) * x ^ (-D * -t) = x ^ a3 := by
      rw [← Real.rpow_add hx, ha3]; congr 1; ring
    set κ := 1 + (Real.log R₀ - -D * Real.log x) / Real.log 2
    have hκ : κ = κ0 + κ1 * Real.log x := by simp only [κ, κ0, κ1]; ring
    rw [hκ, ← e1, ← e2, ← e3]; simp only [c2]; ring
  have hFt : Tendsto F atTop (𝓝 0) := hEt.congr' hFE.symm
  have hFn := (hFt.comp tendsto_natCast_atTop_atTop).eventually (gt_mem_nhds hε)
  have hBn := ((tendsto_rpow_neg_atTop hD0).comp tendsto_natCast_atTop_atTop).eventually
    (gt_mem_nhds hR₀)
  filter_upwards [hFn, hBn, eventually_ge_atTop 1] with L hFL hBL hL1
  intro ϖ hEv i hdiam
  simp only [Function.comp_apply] at hFL hBL
  have hLpos : (0 : ℝ) < L := by exact_mod_cast hL1
  have hB : 0 < (L : ℝ) ^ (-D) := Real.rpow_pos_of_pos hLpos _
  have hsum := sum_rpow_neg_le hB ht.le hC₀ hBL.le hEv i hdiam
  calc _ ≤ ((L : ℝ) ^ (-1 / s)) ^ t * ((1 + Real.log (R₀ / (L : ℝ) ^ (-D)) / Real.log 2) *
        (C₀ * (2 ^ d * L * (((L : ℝ) ^ (-D)) ^ ((d : ℝ) - t) + R₀ ^ ((d : ℝ) - t)) +
          ((L : ℝ) ^ (-D)) ^ (-t) * Real.log L))) :=
        mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = F L := rfl
    _ ≤ ε := hFL.le

end KineticRiesz.Impl.LaneH
