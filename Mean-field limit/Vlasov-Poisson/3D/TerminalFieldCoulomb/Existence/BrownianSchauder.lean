import Mathlib

/-!
# Schauder tents and the Lévy–Ciesielski covariance identity (real analysis only)

Ingredients for an explicit construction of real Brownian motion (needed for the existence of a
standard launch, advisory A26(a)).  Everything here is deterministic real analysis:

* `tent`: the unit tent on `[0,1]` (peak `1` at `1/2`);
* `interp n f`: the piecewise-linear interpolation of `f` on the grid `2^{-n} ℕ`;
* `interp_succ`: one refinement step adds the midpoint second difference times a tent;
* `covK K u v = u v + ∑_{k<K} 2^{-(k+2)} ∑_{j<2^k} tent(2^k u - j) tent(2^k v - j)` equals the
  interpolation of `min u ·` (`covK_eq_interp`), hence tends to `min u v` (`tendsto_covK`);
* `tendsto_covSum`: the version glued over unit time blocks tends to `min s t` on `[0,∞)`.
-/

namespace TerminalFieldCoulomb.BrownianConstruction

open Finset Filter Topology

/-- The unit tent `r ↦ max 0 (1 - |2r - 1|)`, supported on `[0,1]` with peak `1` at `1/2`. -/
noncomputable def tent (r : ℝ) : ℝ := max 0 (1 - |2 * r - 1|)

theorem tent_nonneg (r : ℝ) : 0 ≤ tent r := le_max_left _ _

theorem tent_le_one (r : ℝ) : tent r ≤ 1 :=
  max_le zero_le_one (by linarith [abs_nonneg (2 * r - 1)])

theorem continuous_tent : Continuous tent := by unfold tent; fun_prop

theorem tent_eq_zero_of_nonpos {r : ℝ} (h : r ≤ 0) : tent r = 0 := by
  unfold tent; rw [abs_of_nonpos (by linarith)]; exact max_eq_left (by linarith)

theorem tent_eq_zero_of_one_le {r : ℝ} (h : 1 ≤ r) : tent r = 0 := by
  unfold tent; rw [abs_of_nonneg (by linarith)]; exact max_eq_left (by linarith)

theorem tent_of_le_half {r : ℝ} (h0 : 0 ≤ r) (h : r ≤ 1 / 2) : tent r = 2 * r := by
  unfold tent; rw [abs_of_nonpos (by linarith), max_eq_right] <;> linarith

theorem tent_of_half_le {r : ℝ} (h : 1 / 2 ≤ r) (h1 : r ≤ 1) : tent r = 2 - 2 * r := by
  unfold tent; rw [abs_of_nonneg (by linarith), max_eq_right] <;> linarith

/-- Off the floor cell of `x`, the shifted tent vanishes. -/
theorem tent_sub_eq_zero {x : ℝ} (hx : 0 ≤ x) {j : ℕ} (hj : j ≠ ⌊x⌋₊) : tent (x - j) = 0 := by
  rcases lt_or_gt_of_ne hj with h | h
  · apply tent_eq_zero_of_one_le
    have h1 : ((j : ℝ) + 1) ≤ (⌊x⌋₊ : ℝ) := by exact_mod_cast h
    linarith [Nat.floor_le hx]
  · apply tent_eq_zero_of_nonpos
    linarith [Nat.lt_of_floor_lt h]

theorem sum_tent_mul {x : ℝ} (hx : 0 ≤ x) {n : ℕ} (hxn : x ≤ n) (g : ℕ → ℝ) :
    ∑ j ∈ range n, tent (x - j) * g j = tent (x - ⌊x⌋₊) * g ⌊x⌋₊ := by
  by_cases h : ⌊x⌋₊ < n
  · rw [sum_eq_single ⌊x⌋₊]
    · intro b _ hb; rw [tent_sub_eq_zero hx hb, zero_mul]
    · intro h'; exact absurd (mem_range.2 h) h'
  · have hfl : ⌊x⌋₊ = n := le_antisymm (Nat.floor_le_of_le hxn) (not_lt.1 h)
    have hxeq : x = n := le_antisymm hxn (by
      have := Nat.floor_le hx; rw [hfl] at this; exact this)
    rw [hfl, hxeq, sub_self, tent_eq_zero_of_nonpos le_rfl, zero_mul]
    refine sum_eq_zero fun j hj => ?_
    have hjn : j ≠ ⌊x⌋₊ := by rw [hfl]; exact (mem_range.1 hj).ne
    rw [← hxeq, tent_sub_eq_zero hx hjn, zero_mul]

/-- At a fixed level the tents have disjoint supports: a uniform bound on the coefficients
bounds the level sum. -/
theorem abs_sum_tent_mul_le {x : ℝ} (hx : 0 ≤ x) (n : ℕ) (g : ℕ → ℝ) {c : ℝ} (hc : 0 ≤ c)
    (hg : ∀ j < n, |g j| ≤ c) : |∑ j ∈ range n, tent (x - j) * g j| ≤ c := by
  by_cases h : ⌊x⌋₊ < n
  · rw [sum_eq_single ⌊x⌋₊]
    · rw [abs_mul, abs_of_nonneg (tent_nonneg _)]
      calc tent (x - ⌊x⌋₊) * |g ⌊x⌋₊| ≤ 1 * c :=
            mul_le_mul (tent_le_one _) (hg _ h) (abs_nonneg _) zero_le_one
        _ = c := one_mul c
    · intro b _ hb; rw [tent_sub_eq_zero hx hb, zero_mul]
    · intro h'; exact absurd (mem_range.2 h) h'
  · rw [sum_eq_zero fun j hj => by
      rw [tent_sub_eq_zero hx (fun he => h (he ▸ mem_range.1 hj)), zero_mul]]
    simpa using hc

theorem abs_sum_tent_mul_le_sum (x : ℝ) (n : ℕ) (g : ℕ → ℝ) :
    |∑ j ∈ range n, tent (x - j) * g j| ≤ ∑ j ∈ range n, |g j| := by
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ => ?_)
  rw [abs_mul, abs_of_nonneg (tent_nonneg _)]
  exact mul_le_of_le_one_left (abs_nonneg _) (tent_le_one _)

/-! ### Piecewise-linear interpolation on dyadic grids -/

/-- Piecewise-linear interpolation of `f` on the grid `2^{-n} ℕ`. -/
noncomputable def interp (n : ℕ) (f : ℝ → ℝ) (v : ℝ) : ℝ :=
  (1 - (2 ^ n * v - ⌊2 ^ n * v⌋₊)) * f (⌊2 ^ n * v⌋₊ / 2 ^ n) +
    (2 ^ n * v - ⌊2 ^ n * v⌋₊) * f ((⌊2 ^ n * v⌋₊ + 1) / 2 ^ n)

/-- The midpoint second difference of `f` on the level-`n` cell number `j`. -/
noncomputable def mid2 (n : ℕ) (f : ℝ → ℝ) (j : ℕ) : ℝ :=
  f ((j + 1 / 2) / 2 ^ n) - (f (j / 2 ^ n) + f ((j + 1) / 2 ^ n)) / 2

theorem interp_succ (n : ℕ) (f : ℝ → ℝ) {v : ℝ} (hv : 0 ≤ v) :
    interp (n + 1) f v =
      interp n f v + mid2 n f ⌊2 ^ n * v⌋₊ * tent (2 ^ n * v - ⌊2 ^ n * v⌋₊) := by
  have hp : (0 : ℝ) < 2 ^ n := by positivity
  set x := (2 : ℝ) ^ n * v with hxdef
  have hx : 0 ≤ x := by positivity
  set j := ⌊x⌋₊ with hj
  have hjle : (j : ℝ) ≤ x := Nat.floor_le hx
  have hjlt : x < j + 1 := Nat.lt_floor_add_one x
  have h2 : (2 : ℝ) ^ (n + 1) * v = 2 * x := by rw [hxdef, pow_succ]; ring
  have hq : ((2 : ℝ) ^ (n + 1)) = 2 * 2 ^ n := by rw [pow_succ]; ring
  unfold interp mid2
  rw [h2]
  rcases lt_or_ge (x - j) (1 / 2) with hr | hr
  · have hfl : ⌊2 * x⌋₊ = 2 * j := by
      rw [Nat.floor_eq_iff (by positivity)]; push_cast; constructor <;> linarith
    rw [hfl, tent_of_le_half (by linarith) hr.le]
    have e1 : ((2 * j : ℕ) : ℝ) / 2 ^ (n + 1) = j / 2 ^ n := by
      rw [hq]; push_cast; field_simp
    have e2 : (((2 * j : ℕ) : ℝ) + 1) / 2 ^ (n + 1) = (j + 1 / 2) / 2 ^ n := by
      rw [hq]; push_cast; field_simp
    have e3 : ((2 * j : ℕ) : ℝ) = 2 * j := by push_cast; ring
    rw [e1, e2, e3]; ring
  · have hfl : ⌊2 * x⌋₊ = 2 * j + 1 := by
      rw [Nat.floor_eq_iff (by positivity)]; push_cast; constructor <;> linarith
    rw [hfl, tent_of_half_le hr (by linarith)]
    have e1 : ((2 * j + 1 : ℕ) : ℝ) / 2 ^ (n + 1) = (j + 1 / 2) / 2 ^ n := by
      rw [hq]; push_cast; field_simp
    have e2 : (((2 * j + 1 : ℕ) : ℝ) + 1) / 2 ^ (n + 1) = (j + 1) / 2 ^ n := by
      rw [hq]; push_cast; field_simp; ring
    have e3 : ((2 * j + 1 : ℕ) : ℝ) = 2 * j + 1 := by push_cast; ring
    rw [e1, e2, e3]; ring

/-- Second difference of `min u ·`: a scaled tent in `u`. -/
theorem mid2_min (u : ℝ) (n j : ℕ) :
    mid2 n (fun w => min u w) j = (1 / 2) ^ (n + 2) * tent (2 ^ n * u - j) := by
  have hp : (0 : ℝ) < 2 ^ n := by positivity
  set p := (2 : ℝ) ^ n
  set y := p * u - j with hy
  have hu : u = (j + y) / p := by rw [hy]; field_simp; ring
  have key : ∀ c : ℝ, min u ((j + c) / p) = (j + min y c) / p := by
    intro c; rw [hu, min_div_div_right hp.le, min_add_add_left]
  have k0 : min u (j / p) = (j + min y 0) / p := by rw [← key 0, add_zero]
  have e4 : (1 / 2 : ℝ) ^ (n + 2) = 1 / (4 * p) := by
    rw [pow_add, one_div_pow, one_div_pow]; norm_num; ring
  unfold mid2
  simp only
  rw [key, k0, key, e4]
  have core : min y (1 / 2) - (min y 0 + min y 1) / 2 = tent y / 4 := by
    rcases le_total y 0 with h | h
    · rw [tent_eq_zero_of_nonpos h, min_eq_left (by linarith), min_eq_left h,
        min_eq_left (by linarith)]; ring
    rcases le_total y (1 / 2) with h' | h'
    · rw [tent_of_le_half h h', min_eq_left h', min_eq_right h, min_eq_left (by linarith)]; ring
    rcases le_total y 1 with h'' | h''
    · rw [tent_of_half_le h' h'', min_eq_right h', min_eq_right h, min_eq_left h'']; ring
    · rw [tent_eq_zero_of_one_le h'', min_eq_right h', min_eq_right h, min_eq_right h'']; ring
  have : ((j : ℝ) + min y (1 / 2)) / p - ((j + min y 0) / p + (j + min y 1) / p) / 2 =
      (min y (1 / 2) - (min y 0 + min y 1) / 2) / p := by ring
  rw [this, core]; field_simp

/-! ### The truncated Lévy–Ciesielski covariance on `[0,1]` -/

/-- `covK K u v = u v + ∑_{k<K} 2^{-(k+2)} ∑_{j<2^k} tent(2^k u - j) tent(2^k v - j)`. -/
noncomputable def covK (K : ℕ) (u v : ℝ) : ℝ :=
  u * v + ∑ k ∈ range K, (1 / 2) ^ (k + 2) *
    ∑ j ∈ range (2 ^ k), tent (2 ^ k * u - j) * tent (2 ^ k * v - j)

theorem covK_eq_interp (K : ℕ) {u v : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) (hv0 : 0 ≤ v)
    (hv1 : v ≤ 1) : covK K u v = interp K (fun w => min u w) v := by
  induction K with
  | zero =>
    unfold covK interp
    simp only [range_zero, sum_empty, add_zero, pow_zero, one_mul, div_one]
    rcases lt_or_eq_of_le hv1 with h | h
    · have : ⌊v⌋₊ = 0 := Nat.floor_eq_zero.2 h
      rw [this]; simp [min_eq_right hu0, min_eq_left hu1]; ring
    · subst h; simp [min_eq_left hu1]
  | succ K ih =>
    rw [interp_succ K _ hv0, ← ih, mid2_min]
    unfold covK
    rw [sum_range_succ, add_assoc]
    congr 2
    have hx0 : 0 ≤ (2 : ℝ) ^ K * v := by positivity
    have hxn : (2 : ℝ) ^ K * v ≤ ((2 ^ K : ℕ) : ℝ) := by
      push_cast; exact mul_le_of_le_one_right (by positivity) hv1
    have := sum_tent_mul hx0 hxn (fun j => tent (2 ^ K * u - j))
    simp_rw [mul_comm (tent (2 ^ K * u - _)) (tent (2 ^ K * v - _))]
    rw [this]; ring

theorem abs_interp_sub_le (n : ℕ) {g : ℝ → ℝ} (hg : ∀ a b, |g a - g b| ≤ |a - b|) {v : ℝ}
    (hv : 0 ≤ v) : |interp n g v - g v| ≤ (1 / 2) ^ n := by
  have hp : (0 : ℝ) < 2 ^ n := by positivity
  set x := (2 : ℝ) ^ n * v with hxdef
  have hx : 0 ≤ x := by positivity
  set j := ⌊x⌋₊
  have hjle : (j : ℝ) ≤ x := Nat.floor_le hx
  have hjlt : x < j + 1 := Nat.lt_floor_add_one x
  set r := x - j with hr
  have hv' : v = x / 2 ^ n := by rw [hxdef]; field_simp
  have ha : |(j : ℝ) / 2 ^ n - v| ≤ r / 2 ^ n := by
    rw [hv', ← sub_div, abs_div, abs_of_pos hp, abs_sub_comm]
    exact div_le_div_of_nonneg_right (by rw [abs_of_nonneg (by linarith)]) hp.le
  have hb : |((j : ℝ) + 1) / 2 ^ n - v| ≤ (1 - r) / 2 ^ n := by
    rw [hv', ← sub_div, abs_div, abs_of_pos hp]
    exact div_le_div_of_nonneg_right (by rw [abs_of_nonneg (by linarith)]; linarith) hp.le
  have e : interp n g v - g v = (1 - r) * (g (j / 2 ^ n) - g v) + r * (g ((j + 1) / 2 ^ n) - g v) := by
    unfold interp; ring
  rw [e]
  have hr0 : 0 ≤ r := by linarith
  have hr1 : 0 ≤ 1 - r := by linarith
  calc |(1 - r) * (g (j / 2 ^ n) - g v) + r * (g ((j + 1) / 2 ^ n) - g v)|
      ≤ (1 - r) * |g (j / 2 ^ n) - g v| + r * |g ((j + 1) / 2 ^ n) - g v| := by
        refine (abs_add_le _ _).trans ?_
        rw [abs_mul, abs_mul, abs_of_nonneg hr0, abs_of_nonneg hr1]
    _ ≤ (1 - r) * (r / 2 ^ n) + r * ((1 - r) / 2 ^ n) := by
        gcongr
        · exact (hg _ _).trans ha
        · exact (hg _ _).trans hb
    _ ≤ (1 / 2) ^ n := by
        have e' : (1 - r) * (r / 2 ^ n) + r * ((1 - r) / 2 ^ n) = (2 * r * (1 - r)) / 2 ^ n := by
          ring
        rw [e', one_div_pow]
        apply div_le_div_of_nonneg_right _ hp.le
        nlinarith

theorem tendsto_covK {u v : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) (hv0 : 0 ≤ v) (hv1 : v ≤ 1) :
    Tendsto (fun K => covK K u v) atTop (𝓝 (min u v)) := by
  have hg : ∀ a b, |min u a - min u b| ≤ |a - b| := fun a b => abs_min_sub_min_le_max _ _ _ _ |>.trans
    (by simp)
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ => norm_nonneg _) (fun K => ?_)
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num))
  rw [Real.norm_eq_abs, covK_eq_interp K hu0 hu1 hv0 hv1]
  exact abs_interp_sub_le K hg hv0

/-! ### Gluing unit time blocks -/

/-- Clamp to `[0,1]`. -/
noncomputable def clamp01 (r : ℝ) : ℝ := max 0 (min r 1)

theorem clamp01_nonneg (r : ℝ) : 0 ≤ clamp01 r := le_max_left _ _

theorem clamp01_le_one (r : ℝ) : clamp01 r ≤ 1 := max_le zero_le_one (min_le_right _ _)

theorem clamp01_of_nonpos {r : ℝ} (h : r ≤ 0) : clamp01 r = 0 :=
  max_eq_left (min_le_of_left_le h)

theorem monotone_clamp01 : Monotone clamp01 := fun _ _ h => max_le_max le_rfl (min_le_min h le_rfl)

theorem continuous_clamp01 : Continuous clamp01 := by unfold clamp01; fun_prop

theorem sum_clamp01 {w : ℝ} (hw : 0 ≤ w) (M : ℕ) :
    ∑ m ∈ range M, clamp01 (w - m) = min w M := by
  induction M with
  | zero => simp [hw]
  | succ M ih =>
    rw [sum_range_succ, ih]; push_cast
    unfold clamp01
    rcases le_total w M with h | h
    · rw [min_eq_left h, min_eq_left (by linarith : w ≤ M + 1), min_eq_left (by linarith),
        max_eq_left (by linarith)]; ring
    rcases le_total w (M + 1) with h' | h'
    · rw [min_eq_right h, min_eq_left h', min_eq_left (by linarith),
        max_eq_right (by linarith)]; ring
    · rw [min_eq_right h, min_eq_right h', min_eq_right (by linarith), max_eq_right (by linarith)]

theorem covK_zero_left (K : ℕ) (v : ℝ) : covK K 0 v = 0 := by
  unfold covK
  simp only [zero_mul, mul_zero, zero_sub, zero_add]
  refine sum_eq_zero fun k _ => ?_
  rw [sum_eq_zero fun j _ => by
    rw [tent_eq_zero_of_nonpos (by simp), zero_mul], mul_zero]

/-- The glued truncated covariance `∑_{m<K} covK K (clamp(s-m)) (clamp(t-m))`. -/
noncomputable def covSum (K : ℕ) (s t : ℝ) : ℝ :=
  ∑ m ∈ range K, covK K (clamp01 (s - m)) (clamp01 (t - m))

theorem tendsto_covSum {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    Tendsto (fun K => covSum K s t) atTop (𝓝 (min s t)) := by
  obtain ⟨M, hM⟩ := exists_nat_gt (max s t)
  have hsM : s < M := lt_of_le_of_lt (le_max_left s t) hM
  have hev : ∀ᶠ K in atTop, ∑ m ∈ range M, covK K (clamp01 (s - m)) (clamp01 (t - m)) =
      covSum K s t := by
    filter_upwards [eventually_ge_atTop M] with K hK
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hK
    unfold covSum
    rw [sum_range_add, sum_eq_zero (s := range d) fun i _ => ?_, add_zero]
    rw [clamp01_of_nonpos (by push_cast; linarith), covK_zero_left]
  refine Tendsto.congr' hev ?_
  have hlim : Tendsto (fun K => ∑ m ∈ range M, covK K (clamp01 (s - m)) (clamp01 (t - m)))
      atTop (𝓝 (∑ m ∈ range M, min (clamp01 (s - m)) (clamp01 (t - m)))) :=
    tendsto_finsetSum _ fun m _ => tendsto_covK (clamp01_nonneg _) (clamp01_le_one _)
      (clamp01_nonneg _) (clamp01_le_one _)
  convert hlim using 2
  have : ∀ m : ℕ, min (clamp01 (s - m)) (clamp01 (t - m)) = clamp01 (min s t - m) := by
    intro m; rw [← monotone_clamp01.map_min, min_sub_sub_right]
  simp_rw [this]
  rw [sum_clamp01 (le_min hs ht), min_eq_left (le_trans (min_le_left _ _) hsM.le)]

end TerminalFieldCoulomb.BrownianConstruction
