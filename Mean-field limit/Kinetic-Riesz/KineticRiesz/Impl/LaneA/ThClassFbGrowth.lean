module

public import KineticRiesz.Frozen.LaneF.IsGridFamily

/-!
# th:class TC-18b/c piece 5c-2 (author A): growth of a grid family (source l.3819-3824)

From `IsGridFamily` (with `β, λ > 0`): eventually `n^β/2 ≤ m ≤ 2n^β`, and the number of grids `n = nG N` tends
to infinity (otherwise `N = ∑_i ∏_ℓ side ≤ n (m + C√m + Cn^λ)^q` would stay bounded).
-/

set_option autoImplicit false

@[expose] public section

open Filter Topology

namespace KineticRiesz.Impl.LaneA.ThClassFbGrowth

open KineticRiesz KineticRiesz.LaneF

/-- `m ∈ [n^β/2, 2n^β]` eventually. -/
theorem side_bounds_ev {q : ℕ} {β η lam : ℝ} {nG m : ℕ → ℕ} {side : (N : ℕ) → Fin (nG N) → Fin q → ℕ}
    (hG : IsGridFamily q β η lam nG m side) :
    ∀ᶠ N in atTop, (nG N : ℝ) ^ β / 2 ≤ m N ∧ (m N : ℝ) ≤ 2 * (nG N : ℝ) ^ β := by
  have h := hG.1.isLittleO.def (show (0 : ℝ) < 1 / 2 by norm_num)
  filter_upwards [h] with N hN
  simp only [Pi.sub_apply, Real.norm_eq_abs] at hN
  have h0 : 0 ≤ (nG N : ℝ) ^ β := Real.rpow_nonneg (Nat.cast_nonneg _) _
  rw [abs_of_nonneg h0] at hN
  have := abs_le.1 hN
  constructor <;> linarith [this.1, this.2]

/-- Every side is at most `m + |C|√m + |C| n^λ` once the family clause holds. -/
theorem side_le_of_clause {q n : ℕ} {lam C : ℝ} {m : ℕ} {side : Fin n → Fin q → ℕ}
    (spec exc : Finset (Fin n))
    (hord : ∀ i, i ∉ exc → ∀ ℓ, side i ℓ = m)
    (hsp : ∀ i ∈ spec, ∀ ℓ, |(side i ℓ : ℝ) - (m : ℝ)| ≤ C * Real.sqrt (m : ℝ))
    (hex : ∀ i ∈ exc \ spec, ∀ ℓ, |(side i ℓ : ℝ) - (m : ℝ)| ≤ C * (n : ℝ) ^ lam) (i : Fin n) (ℓ : Fin q) :
    (side i ℓ : ℝ) ≤ m + |C| * Real.sqrt m + |C| * (n : ℝ) ^ lam := by
  have h1 : 0 ≤ |C| * Real.sqrt m := mul_nonneg (abs_nonneg _) (Real.sqrt_nonneg _)
  have h2 : 0 ≤ |C| * (n : ℝ) ^ lam := mul_nonneg (abs_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  by_cases hi : i ∈ exc
  · by_cases hs : i ∈ spec
    · have := (abs_le.1 (hsp i hs ℓ)).2
      have : C * Real.sqrt m ≤ |C| * Real.sqrt m :=
        mul_le_mul_of_nonneg_right (le_abs_self C) (Real.sqrt_nonneg _)
      linarith
    · have := (abs_le.1 (hex i (Finset.mem_sdiff.2 ⟨hi, hs⟩) ℓ)).2
      have : C * (n : ℝ) ^ lam ≤ |C| * (n : ℝ) ^ lam :=
        mul_le_mul_of_nonneg_right (le_abs_self C) (Real.rpow_nonneg (Nat.cast_nonneg _) _)
      linarith
  · rw [hord i hi ℓ]; linarith

/-- The number of grids tends to infinity. -/
theorem tendsto_nG {q : ℕ} {β η lam : ℝ} {nG m : ℕ → ℕ} {side : (N : ℕ) → Fin (nG N) → Fin q → ℕ}
    (hG : IsGridFamily q β η lam nG m side) (hβ : 0 < β) (hlam : 0 < lam) :
    Tendsto (fun N => (nG N : ℝ)) atTop atTop := by
  obtain ⟨C, hev⟩ := hG.2
  refine tendsto_atTop.2 fun B => ?_
  set B' : ℝ := max B 1 with hB'
  have hB'0 : 0 ≤ B' := le_trans zero_le_one (le_max_right _ _)
  set V : ℝ := 2 * B' ^ β + |C| * Real.sqrt (2 * B' ^ β) + |C| * B' ^ lam with hV
  have hV0 : 0 ≤ V := by positivity
  filter_upwards [hev, side_bounds_ev hG, eventually_gt_atTop ⌈B' * V ^ q⌉₊] with N hN hm hNbig
  by_contra hlt'
  have hlt := not_le.1 hlt'
  obtain ⟨_, hsum, spec, exc, _, _, _, hord, hsp, hex⟩ := hN
  have hnB : (nG N : ℝ) ≤ B' := hlt.le.trans (le_max_left _ _)
  have hn0 : (0 : ℝ) ≤ nG N := Nat.cast_nonneg _
  have hmB : (m N : ℝ) ≤ 2 * B' ^ β :=
    hm.2.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hn0 hnB hβ.le) (by norm_num))
  have hside : ∀ i ℓ, (side N i ℓ : ℝ) ≤ V := fun i ℓ => by
    refine (side_le_of_clause spec exc hord hsp hex i ℓ).trans ?_
    have h1 : Real.sqrt (m N) ≤ Real.sqrt (2 * B' ^ β) := Real.sqrt_le_sqrt hmB
    have h2 : (nG N : ℝ) ^ lam ≤ B' ^ lam := Real.rpow_le_rpow hn0 hnB hlam.le
    have h3 := mul_le_mul_of_nonneg_left h1 (abs_nonneg C)
    have h4 := mul_le_mul_of_nonneg_left h2 (abs_nonneg C)
    rw [hV]; linarith
  have hNle : (N : ℝ) ≤ B' * V ^ q := by
    have hcast : (N : ℝ) = ∑ i, ∏ ℓ, (side N i ℓ : ℝ) := by
      have h := congrArg (Nat.cast (R := ℝ)) hsum
      push_cast at h
      exact h.symm
    rw [hcast]
    calc ∑ i, ∏ ℓ, (side N i ℓ : ℝ) ≤ ∑ _i : Fin (nG N), V ^ q := by
          refine Finset.sum_le_sum fun i _ => ?_
          calc ∏ ℓ, (side N i ℓ : ℝ) ≤ ∏ _ℓ : Fin q, V :=
                Finset.prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _) fun ℓ _ => hside i ℓ
            _ = V ^ q := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      _ = (nG N : ℝ) * V ^ q := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ ≤ B' * V ^ q := mul_le_mul_of_nonneg_right hnB (pow_nonneg hV0 _)
  have := Nat.le_ceil (B' * V ^ q)
  have hc : ((⌈B' * V ^ q⌉₊ : ℕ) : ℝ) < N := by exact_mod_cast hNbig
  linarith

end KineticRiesz.Impl.LaneA.ThClassFbGrowth
