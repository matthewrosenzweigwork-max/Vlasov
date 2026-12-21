module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.Asymptotics.SpecificAsymptotics
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Algebra.Order.Floor.Semifield
public import KineticRiesz.Frozen.LaneF.ExtraCond
public import KineticRiesz.Frozen.LaneF.IsGridFamily
public import KineticRiesz.Frozen.LaneF.PowersCond
public import KineticRiesz.Frozen.LaneF.OrbitExcess

/-!
# Provider for `KineticRiesz.LaneF.lem_powers` (l.3803-3891)

Exports `KineticRiesz.Impl.LaneF.lem_powers`, whose statement is the frozen `lem_powers` anchor verbatim.
Since provider modules cannot import each other, this single module is the verbatim concatenation of the
bodies of `Powers.lean` (exponent half `powers_exponents`, l.3825-3859), `Grid.lean` (grid half
`gridFamily`, l.3854-3891) and the composition `lem_powers`. The definitions `orbitExcess`, `ExtraCond`,
`PowersCond`, `IsGridFamily` are imported from the sealed definition anchors `KineticRiesz.Frozen.LaneF.*`.
-/

/-! ## Part 1: exponent choice (Powers.lean) -/

set_option autoImplicit false

public section

namespace KineticRiesz.Impl.LaneF

open KineticRiesz.LaneF

/-- `(s-q)_+ ≤ e + (p-2)/2` with `p = d - q`, `e = orbitExcess d q s`. -/
theorem posPart_le_orbitExcess (d q : ℕ) (s : ℝ) (hq : 2 * q ≤ d) (hp : 2 ≤ d - q) :
    max (s - (q : ℝ)) 0 ≤ orbitExcess d q s + (((d - q : ℕ) : ℝ) - 2) / 2 := by
  have hqd : q ≤ d := by omega
  have hcast : ((d - q : ℕ) : ℝ) = (d : ℝ) - q := by push_cast [Nat.cast_sub hqd]; ring
  have hP : (2 : ℝ) ≤ ((d - q : ℕ) : ℝ) := by exact_mod_cast hp
  have h1 : s + 1 - ((d : ℝ) + q) / 2 ≤ orbitExcess d q s := le_max_left _ _
  have h2 : (0 : ℝ) ≤ orbitExcess d q s := le_max_right _ _
  rw [hcast] at hP ⊢
  apply max_le <;> linarith

/-- Case `p = 2` (l.3826, l.3829-3830; concrete admissible values). -/
theorem powers_exponents_two (q : ℕ) (s e : ℝ) (he0 : 0 ≤ e) (he : e < 1 / 4)
    (hσ : max (s - (q : ℝ)) 0 ≤ e) :
    ∃ β η lam A A' A'' R θ : ℝ, PowersCond 2 q s e β η lam A A' A'' R θ ∧ 1 ≤ η + lam := by
  have hσ0 : (0 : ℝ) ≤ max (s - (q : ℝ)) 0 := le_max_right _ _
  set a : ℝ := (1 + 5 / 2 * e) / 2 with ha
  have ha1 : a < 1 := by rw [ha]; linarith
  have ha0 : 0 < a := by rw [ha]; linarith
  refine ⟨7 / 2, 0, 7 / 4, 5 / 2, 3 / 2, 3 / 2, (3 * a + 1) / 4, (a + 1) / 2, ?_, by norm_num⟩
  refine ⟨by norm_num, le_rfl, by norm_num, by norm_num, by norm_num, by norm_num, le_rfl,
    by norm_num, by linarith, by linarith, by linarith, by nlinarith, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num, by norm_num, by linarith, fun _ => by linarith,
    fun h => absurd h (by norm_num)⟩

/-- Case `p = 3` (l.3827-3828, l.3831; `β = (5-4e)/3 ∈ (4/3, 1/(e+1/2))`, `η = 1-β/2`, `λ = β/2`). -/
theorem powers_exponents_three (q : ℕ) (s e : ℝ) (he0 : 0 ≤ e) (he : e < 1 / 4)
    (hσ : max (s - (q : ℝ)) 0 ≤ e + 1 / 2) :
    ∃ β η lam A A' A'' R θ : ℝ, PowersCond 3 q s e β η lam A A' A'' R θ ∧ 1 ≤ η + lam := by
  have hσ0 : (0 : ℝ) ≤ max (s - (q : ℝ)) 0 := le_max_right _ _
  set β : ℝ := (5 - 4 * e) / 3 with hβ
  have hβ43 : 4 / 3 < β := by rw [hβ]; linarith
  have hβ2 : β ≤ 5 / 3 := by rw [hβ]; linarith
  have hβσ : β * (e + 1 / 2) < 1 := by
    rw [hβ]; nlinarith [mul_pos (by linarith : (0 : ℝ) < 1 - 2 * e) (by linarith : (0 : ℝ) < 1 - 4 * e)]
  refine ⟨β, 1 - β / 2, β / 2, (1 + β) / 2, 1 / 2 + β / 8, 1 / 2 + β / 8, 1 / 2, 3 / 5, ?_, by linarith⟩
  refine ⟨by linarith, by linarith, by linarith, by linarith, le_rfl, by linarith, le_rfl,
    by linarith, by norm_num, by norm_num, by norm_num, ?_, ?_, ?_, ?_, by linarith, by linarith,
    by linarith, by linarith, fun h => absurd h (by norm_num), fun _ => ?_⟩
  · calc β * max (s - (q : ℝ)) 0 ≤ β * (e + 1 / 2) :=
          mul_le_mul_of_nonneg_left hσ (by linarith)
      _ < 1 := hβσ
  · norm_num; linarith
  · norm_num; linarith
  · norm_num; linarith
  · norm_num; linarith

/-- Case `p ≥ 4` (l.3832-3851): `β` slightly below `2/(p-2+2e)`, `η` slightly above `1/(p-2)`,
`λ = β - η`. The margin `m = min(g, D)` uses eq:extra, `g = (1-2e/(p-2))/(p-2+2e) - (1+e)/p > 0`,
and `D = 2/(p-2+2e) - 2/(p-1) > 0`. -/
theorem powers_exponents_ge_four (p q : ℕ) (s e : ℝ) (hp : 4 ≤ p) (he0 : 0 ≤ e) (he : e < 1 / 4)
    (hσ : max (s - (q : ℝ)) 0 ≤ e + ((p : ℝ) - 2) / 2) (hext : ExtraCond p e) :
    ∃ β η lam A A' A'' R θ : ℝ, PowersCond p q s e β η lam A A' A'' R θ ∧ β ≤ η + lam := by
  have hσ0 : (0 : ℝ) ≤ max (s - (q : ℝ)) 0 := le_max_right _ _
  set σ := max (s - (q : ℝ)) 0 with hσdef
  have hP : (4 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
  set P : ℝ := (p : ℝ) with hPdef
  have hP1 : 0 < P - 1 := by linarith
  have hP2 : 0 < P - 2 := by linarith
  have hE : 0 < P - 2 + 2 * e := by linarith
  set X : ℝ := 2 / (P - 2 + 2 * e) with hX
  set Y : ℝ := 1 / (P - 2) with hY
  set Z : ℝ := 1 / (P - 1) with hZ
  set W : ℝ := (1 + e) / P with hW
  have hXE : X * (P - 2 + 2 * e) = 2 := by rw [hX]; field_simp
  have hYZ : Z + Y * Z = Y := by rw [hY, hZ]; field_simp; ring
  have hZ3 : Z ≤ 1 / 3 := by rw [hZ]; rw [div_le_div_iff₀ hP1 (by norm_num)]; linarith
  have hZ0 : 0 < Z := by rw [hZ]; positivity
  have hY0 : 0 < Y := by rw [hY]; positivity
  have hZY : Z < Y := by rw [hZ, hY]; exact one_div_lt_one_div_of_lt hP2 (by linarith)
  have hY2 : Y ≤ 1 / 2 := by rw [hY, div_le_div_iff₀ hP2 (by norm_num)]; linarith
  have hX0 : 0 < X := by rw [hX]; positivity
  have hXY : X ≤ 2 * Y := by
    rw [hX, hY, mul_one_div, div_le_div_iff₀ hE hP2]; nlinarith
  have hW0 : 0 < W := by rw [hW]; positivity
  have hW1 : W ≤ 5 / 16 := by rw [hW, div_le_iff₀ (by linarith)]; nlinarith
  have hLim : (1 - 2 * e / (P - 2)) / (P - 2 + 2 * e) = X - Y := by
    rw [hX, hY]; field_simp; ring
  have hg : 0 < X - Y - W := by
    have h := hext
    unfold ExtraCond at h
    rw [← hPdef, hLim] at h
    linarith
  have hD : 0 < X - 2 * Z := by
    have : 2 * Z < X := by
      rw [hZ, hX, mul_one_div]
      exact div_lt_div_of_pos_left (by norm_num) hE (by linarith)
    linarith
  set m : ℝ := min (X - Y - W) (X - 2 * Z) with hm
  have hm0 : 0 < m := lt_min hg hD
  have hmg : m ≤ X - Y - W := min_le_left _ _
  have hmD : m ≤ X - 2 * Z := min_le_right _ _
  have hmZ : m * Z ≤ m / 3 := by nlinarith
  have hmZ0 : 0 ≤ m * Z := by positivity
  set β : ℝ := X - m / 4 with hβ
  set η : ℝ := Y + m / 4 with hη
  set A' : ℝ := (1 + η) * Z + m / 8 with hA'
  have hA'eq : A' = Y + m * Z / 4 + m / 8 := by rw [hA', hη]; linear_combination hYZ
  have hA'β : A' < β := by rw [hA'eq, hβ]; linarith
  have h2Zβ : 2 * Z < β := by rw [hβ]; linarith
  set A : ℝ := (max (2 * Z) A' + β) / 2 with hA
  have hmax : max (2 * Z) A' < β := max_lt h2Zβ hA'β
  have hdivZ : ∀ x : ℝ, x / (P - 1) = x * Z := fun x => by rw [hZ]; ring
  refine ⟨β, η, β - η, A, A', (Z + β / 2) / 2, W + m / 8, W + m / 4, ?_, by linarith⟩
  refine ⟨by linarith, by linarith, by linarith, by linarith, by linarith, ?_, ?_, by linarith,
    by linarith, by linarith, by linarith, ?_, ?_, ?_, ?_, ?_, ?_, by linarith, ?_,
    fun h => absurd h (by omega), fun _ => by linarith⟩
  · rw [hA]; linarith [le_max_right (2 * Z) A']
  · rw [hA'eq]; linarith
  · show β * σ < 1
    rcases eq_or_lt_of_le hσ0 with h0 | hpos
    · rw [← h0]; simp
    · have h1 : σ ≤ (P - 2 + 2 * e) / 2 := by linarith
      have h2 : X * σ ≤ 1 := by
        calc X * σ ≤ X * ((P - 2 + 2 * e) / 2) := mul_le_mul_of_nonneg_left h1 hX0.le
          _ = 1 := by linarith [hXE]
      have hβX : β < X := by linarith
      have h3 : β * σ < X * σ := mul_lt_mul_of_pos_right hβX hpos
      linarith
  · rw [hdivZ]; rw [hA]; linarith [le_max_left (2 * Z) A']
  · rw [hdivZ]; rw [hA']; linarith
  · rw [hdivZ]; linarith
  · rw [hA]; linarith
  · rw [hA'eq, hη]; linarith
  · rw [hA'eq]; linarith

/-- Exponent half of lem:powers: for `2 ≤ p = d - q`, eq:orbits and (for `p ≥ 4`) eq:extra, there are
exponents satisfying eq:powers that are also compatible with the grid construction. -/
theorem powers_exponents (d q : ℕ) (s : ℝ) (hq : 2 * q ≤ d) (hp : 2 ≤ d - q)
    (horb : orbitExcess d q s < 1 / 4)
    (hextra : 4 ≤ d - q → ExtraCond (d - q) (orbitExcess d q s)) :
    ∃ β η lam A A' A'' R θ : ℝ,
      PowersCond (d - q) q s (orbitExcess d q s) β η lam A A' A'' R θ ∧
      (d - q ≤ 3 → 1 ≤ η + lam) ∧ (4 ≤ d - q → β ≤ η + lam) := by
  have he0 : (0 : ℝ) ≤ orbitExcess d q s := le_max_right _ _
  have hσ := posPart_le_orbitExcess d q s hq hp
  rcases (by omega : d - q = 2 ∨ d - q = 3 ∨ 4 ≤ d - q) with h2 | h3 | h4
  · rw [h2] at hσ ⊢
    obtain ⟨β, η, lam, A, A', A'', R, θ, hc, hc'⟩ :=
      powers_exponents_two q s _ he0 horb (by simpa using hσ)
    exact ⟨β, η, lam, A, A', A'', R, θ, hc, fun _ => hc', fun h => absurd h (by norm_num)⟩
  · rw [h3] at hσ ⊢
    have h33 : ((3 : ℕ) : ℝ) = 3 := by norm_num
    rw [h33] at hσ
    have hσ3 : max (s - (q : ℝ)) 0 ≤ orbitExcess d q s + 1 / 2 := by linarith
    obtain ⟨β, η, lam, A, A', A'', R, θ, hc, hc'⟩ :=
      powers_exponents_three q s _ he0 horb hσ3
    exact ⟨β, η, lam, A, A', A'', R, θ, hc, fun _ => hc', fun h => absurd h (by norm_num)⟩
  · obtain ⟨β, η, lam, A, A', A'', R, θ, hc, hc'⟩ :=
      powers_exponents_ge_four (d - q) q s _ h4 he0 horb hσ (hextra h4)
    exact ⟨β, η, lam, A, A', A'', R, θ, hc, fun h => absurd h (by omega), fun _ => hc'⟩

end KineticRiesz.Impl.LaneF

/-! ## Part 2: grid family (Grid.lean) -/

set_option autoImplicit false

public section

open Filter Asymptotics

namespace KineticRiesz.Impl.LaneF

open KineticRiesz.LaneF

/-! ### 1. Floor and rpow asymptotics -/

theorem tendsto_natCast_rpow {γ : ℝ} (hγ : 0 < γ) :
    Tendsto (fun N : ℕ => (N : ℝ) ^ γ) atTop atTop :=
  (tendsto_rpow_atTop hγ).comp tendsto_natCast_atTop_atTop

/-- `⌊N^γ⌋ ∼ N^γ`. -/
theorem floorRpow_equiv {γ : ℝ} (hγ : 0 < γ) :
    (fun N : ℕ => ((⌊(N : ℝ) ^ γ⌋₊ : ℕ) : ℝ)) ~[atTop] (fun N : ℕ => (N : ℝ) ^ γ) :=
  isEquivalent_nat_floor.comp_tendsto (tendsto_natCast_rpow hγ)

/-- `N / ⌊N^γ⌋ ∼ N^{1-γ}` (natural division), for `0 < γ < 1`. -/
theorem divFloorRpow_equiv {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1) :
    (fun N : ℕ => ((N / ⌊(N : ℝ) ^ γ⌋₊ : ℕ) : ℝ)) ~[atTop] (fun N : ℕ => (N : ℝ) ^ (1 - γ)) := by
  have ha := floorRpow_equiv hγ0
  have hX : (fun N : ℕ => (N : ℝ) / ((⌊(N : ℝ) ^ γ⌋₊ : ℕ) : ℝ)) ~[atTop]
      (fun N : ℕ => (N : ℝ) ^ (1 - γ)) := by
    have h1 := (IsEquivalent.refl (u := fun N : ℕ => (N : ℝ)) (l := atTop)).div ha
    refine h1.congr_right ?_
    filter_upwards [eventually_gt_atTop 0] with N hN
    have hN' : (0 : ℝ) < N := by exact_mod_cast hN
    simp only [Pi.div_apply]
    rw [Real.rpow_sub hN', Real.rpow_one]
  have hXt : Tendsto (fun N : ℕ => (N : ℝ) / ((⌊(N : ℝ) ^ γ⌋₊ : ℕ) : ℝ)) atTop atTop :=
    hX.symm.tendsto_atTop (tendsto_natCast_rpow (by linarith))
  have hb := (isEquivalent_nat_floor (R := ℝ)).comp_tendsto hXt
  refine (hb.congr_left ?_).trans hX
  filter_upwards with N
  simp only [Function.comp_apply]
  rw [Nat.floor_div_eq_div]

/-- If `x ∼ N^μ` with `x ≥ 0`, then `x^β ∼ N^{μβ}`. -/
theorem rpow_equiv_of_equiv {x : ℕ → ℝ} {μ β : ℝ}
    (h : x ~[atTop] (fun N : ℕ => (N : ℝ) ^ μ)) :
    (fun N => x N ^ β) ~[atTop] (fun N : ℕ => (N : ℝ) ^ (μ * β)) := by
  have h1 := h.rpow (r := β) (fun N => by simp only [Pi.zero_apply]; positivity)
  refine h1.congr_right ?_
  filter_upwards with N
  simp only [Pi.pow_apply]
  rw [← Real.rpow_mul (Nat.cast_nonneg N)]

/-! ### 2. Distributing a remainder `R` over the first `K` grids -/

/-- Side of grid `i`: `m`, plus `⌊R/K⌋` or `⌊R/K⌋ + 1` for the first `K` grids. -/
def distSide (m R K i : ℕ) : ℕ :=
  m + (if i < K then R / K + (if i < R % K then 1 else 0) else 0)

theorem sum_range_indicator (r t : ℕ) :
    ∑ i ∈ Finset.range (r + t), (if i < r then 1 else 0 : ℕ) = r := by
  rw [Finset.sum_range_add]
  have h1 : ∀ i ∈ Finset.range r, (if i < r then 1 else 0 : ℕ) = 1 := fun i hi => by
    split_ifs with h
    · rfl
    · exact absurd (Finset.mem_range.1 hi) h
  have h2 : ∀ i ∈ Finset.range t, (if r + i < r then 1 else 0 : ℕ) = 0 := fun i _ => by
    split_ifs with h
    · omega
    · rfl
  rw [Finset.sum_congr rfl h1, Finset.sum_congr rfl h2]
  simp

theorem sum_distSide (m R K n : ℕ) (hK : 0 < K) (hKn : K ≤ n) :
    ∑ i : Fin n, distSide m R K i.val = n * m + R := by
  rw [Fin.sum_univ_eq_sum_range (fun i => distSide m R K i)]
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hKn
  rw [Finset.sum_range_add]
  have h1 : ∑ i ∈ Finset.range K, distSide m R K i =
      K * m + K * (R / K) + R % K := by
    have : ∀ i ∈ Finset.range K, distSide m R K i =
        (m + R / K) + (if i < R % K then 1 else 0) := by
      intro i hi
      rw [Finset.mem_range] at hi
      simp only [distSide, hi, ite_true]
      ring
    rw [Finset.sum_congr rfl this, Finset.sum_add_distrib]
    have hmod : R % K ≤ K := (Nat.mod_lt R hK).le
    obtain ⟨u, hu⟩ := Nat.exists_eq_add_of_le hmod
    have hind := sum_range_indicator (R % K) u
    rw [← hu] at hind
    rw [hind]; simp; ring
  have h2 : ∑ i ∈ Finset.range t, distSide m R K (K + i) = t * m := by
    have : ∀ i ∈ Finset.range t, distSide m R K (K + i) = m := by
      intro i _; simp [distSide]
    rw [Finset.sum_congr rfl this]; simp
  rw [h1, h2]
  have := Nat.div_add_mod R K
  nlinarith [this]

theorem card_filter_lt_le (n K : ℕ) :
    ((Finset.univ : Finset (Fin n)).filter (fun i => i.val < K)).card ≤ K := by
  calc ((Finset.univ : Finset (Fin n)).filter (fun i => i.val < K)).card
      ≤ (Finset.range K).card := by
        apply Finset.card_le_card_of_injOn (fun i => i.val)
        · intro i hi
          simpa using hi
        · intro i _ j _ h; exact Fin.ext h
    _ = K := Finset.card_range K

/-! ### 3. Assembly for `q = 1` -/

/-- Assembly from any `(n, m)` with `m ∼ n^β`, `n → ∞`, `n m ≤ N` and remainder `N - n m ≲ n^{η+λ}`.
The exceptional grids are the first `⌈n^η⌉`, there are no special grids, and deviations are
`≤ R/⌈n^η⌉ + 1 ≲ n^λ`. -/
theorem gridFamily_one_of (β η lam : ℝ) (hη0 : 0 ≤ η) (hη1 : η ≤ 1) (hlam : 0 < lam)
    (n m : ℕ → ℕ) (hequiv : (fun N => (m N : ℝ)) ~[atTop] (fun N => (n N : ℝ) ^ β))
    (hn : Tendsto n atTop atTop) (hm : ∀ᶠ N in atTop, 0 < m N)
    (hle : ∀ᶠ N in atTop, n N * m N ≤ N) (c : ℝ) (hc : 0 ≤ c)
    (hR : ∀ᶠ N in atTop, ((N - n N * m N : ℕ) : ℝ) ≤ c * (n N : ℝ) ^ (η + lam)) :
    ∃ side : (N : ℕ) → Fin (n N) → Fin 1 → ℕ, IsGridFamily 1 β η lam n m side := by
  let K : ℕ → ℕ := fun N => ⌈(n N : ℝ) ^ η⌉₊
  refine ⟨fun N i _ => distSide (m N) (N - n N * m N) (K N) i.val, hequiv, c + 3, ?_⟩
  filter_upwards [hm, hle, hR, hn.eventually_ge_atTop 1] with N hmN hleN hRN hnN
  have hn1 : (1 : ℝ) ≤ (n N : ℝ) := by exact_mod_cast hnN
  have hnη : (1 : ℝ) ≤ (n N : ℝ) ^ η := Real.one_le_rpow hn1 hη0
  have hnl : (1 : ℝ) ≤ (n N : ℝ) ^ lam := Real.one_le_rpow hn1 hlam.le
  have hK0 : 0 < K N := Nat.ceil_pos.2 (by linarith)
  have hKn : K N ≤ n N := by
    apply Nat.ceil_le.2
    calc (n N : ℝ) ^ η ≤ (n N : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hn1 hη1
      _ = n N := Real.rpow_one _
  have hKreal : (n N : ℝ) ^ η ≤ (K N : ℝ) := Nat.le_ceil _
  have hKle : (K N : ℝ) ≤ (n N : ℝ) ^ η + 1 := (Nat.ceil_lt_add_one (by linarith)).le
  refine ⟨fun i _ => by simp [distSide]; omega, ?_, ∅,
    (Finset.univ : Finset (Fin (n N))).filter (fun i => i.val < K N), Finset.empty_subset _,
    ?_, by simp; linarith, ?_, by simp, ?_⟩
  · simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, pow_one]
    rw [sum_distSide _ _ _ _ hK0 hKn]
    omega
  · have hcard := card_filter_lt_le (n N) (K N)
    have : ((((Finset.univ : Finset (Fin (n N))).filter (fun i => i.val < K N)).card : ℕ) : ℝ)
        ≤ (K N : ℝ) := by exact_mod_cast hcard
    nlinarith
  · intro i hi ℓ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hi
    simp [distSide, Nat.not_lt.2 hi]
  · intro i _ ℓ
    -- deviation `≤ R / K + 1`
    set R := N - n N * m N with hRdef
    have hdev : (distSide (m N) R (K N) i.val : ℝ) - (m N : ℝ) ≤ (R / K N : ℕ) + 1 := by
      simp only [distSide]
      split_ifs <;> push_cast <;> linarith [(Nat.cast_nonneg (R / K N) : (0 : ℝ) ≤ _)]
    have hdev0 : 0 ≤ (distSide (m N) R (K N) i.val : ℝ) - (m N : ℝ) := by
      have : (m N : ℝ) ≤ (distSide (m N) R (K N) i.val : ℝ) := by
        exact_mod_cast Nat.le_add_right _ _
      linarith
    have hdiv : ((R / K N : ℕ) : ℝ) ≤ (R : ℝ) / (K N : ℝ) := Nat.cast_div_le
    have hRK : (R : ℝ) / (K N : ℝ) ≤ c * (n N : ℝ) ^ lam := by
      have hKpos : (0 : ℝ) < (K N : ℝ) := by exact_mod_cast hK0
      rw [div_le_iff₀ hKpos]
      have h1 : (n N : ℝ) ^ (η + lam) = (n N : ℝ) ^ η * (n N : ℝ) ^ lam :=
        Real.rpow_add (by linarith) η lam
      have h2 : c * (n N : ℝ) ^ lam * (n N : ℝ) ^ η ≤ c * (n N : ℝ) ^ lam * (K N : ℝ) :=
        mul_le_mul_of_nonneg_left hKreal (by positivity)
      nlinarith
    rw [abs_of_nonneg hdev0]
    nlinarith

/-- Checkpoint `q = 1` of the grid half of lem:powers, under the compatibility returned by
`powers_exponents`: `1 ≤ η + λ` (the source's choice for `p ≤ 3`: `n = ⌊N^{1/(1+β)}⌋`, `m = ⌊N/n⌋`) or
`β ≤ η + λ` (for `p ≥ 4`: `m = ⌊N^{β/(1+β)}⌋`, `n = ⌊N/m⌋`), l.3854-3858. -/
theorem gridFamily_one (β η lam : ℝ) (hβ : 0 < β) (hη0 : 0 ≤ η) (hη1 : η < 1) (hlam : 0 < lam)
    (hcompat : 1 ≤ η + lam ∨ β ≤ η + lam) :
    ∃ (n m : ℕ → ℕ) (side : (N : ℕ) → Fin (n N) → Fin 1 → ℕ), IsGridFamily 1 β η lam n m side := by
  have hβ1 : 0 < 1 + β := by linarith
  rcases hcompat with h1 | h2
  · -- n = ⌊N^γ⌋, m = N / n, γ = 1/(1+β)
    set γ : ℝ := 1 / (1 + β) with hγ
    have hγ0 : 0 < γ := by positivity
    have hγ1 : γ < 1 := by rw [hγ, div_lt_one hβ1]; linarith
    let a : ℕ → ℕ := fun N => ⌊(N : ℝ) ^ γ⌋₊
    let b : ℕ → ℕ := fun N => N / a N
    have ha := floorRpow_equiv hγ0
    have hb := divFloorRpow_equiv hγ0 hγ1
    have hexp : γ * β = 1 - γ := by rw [hγ]; field_simp; ring
    have hequiv : (fun N => (b N : ℝ)) ~[atTop] (fun N => (a N : ℝ) ^ β) := by
      have := rpow_equiv_of_equiv (β := β) ha
      rw [hexp] at this
      exact hb.trans this.symm
    have hat : Tendsto a atTop atTop := by
      have : Tendsto (fun N => (a N : ℝ)) atTop atTop := ha.symm.tendsto_atTop (tendsto_natCast_rpow hγ0)
      exact tendsto_natCast_atTop_iff.1 this
    have hbt : Tendsto (fun N => (b N : ℝ)) atTop atTop :=
      hb.symm.tendsto_atTop (tendsto_natCast_rpow (by linarith))
    refine ⟨a, b, gridFamily_one_of β η lam hη0 hη1.le hlam a b hequiv hat ?_ ?_ 1 zero_le_one ?_⟩
    · filter_upwards [hbt.eventually_ge_atTop 1] with N hN
      exact_mod_cast (show (0 : ℝ) < b N by linarith)
    · filter_upwards with N
      exact Nat.div_mul_le_self N (a N) |>.trans_eq' (Nat.mul_comm _ _)
    · filter_upwards [hat.eventually_ge_atTop 1] with N hN
      have hmod : N - a N * b N = N % a N := by
        have := Nat.mod_add_div N (a N); simp only [b]; omega
      have hlt : N % a N < a N := Nat.mod_lt _ (by omega)
      have hn1 : (1 : ℝ) ≤ (a N : ℝ) := by exact_mod_cast hN
      rw [hmod, one_mul]
      calc ((N % a N : ℕ) : ℝ) ≤ (a N : ℝ) := by exact_mod_cast hlt.le
        _ = (a N : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
        _ ≤ (a N : ℝ) ^ (η + lam) := Real.rpow_le_rpow_of_exponent_le hn1 h1
  · -- m = ⌊N^γ⌋, n = N / m, γ = β/(1+β)
    set γ : ℝ := β / (1 + β) with hγ
    have hγ0 : 0 < γ := by positivity
    have hγ1 : γ < 1 := by rw [hγ, div_lt_one hβ1]; linarith
    let a : ℕ → ℕ := fun N => ⌊(N : ℝ) ^ γ⌋₊
    let b : ℕ → ℕ := fun N => N / a N
    have ha := floorRpow_equiv hγ0
    have hb := divFloorRpow_equiv hγ0 hγ1
    have hexp : (1 - γ) * β = γ := by rw [hγ]; field_simp; ring
    have hequiv : (fun N => (a N : ℝ)) ~[atTop] (fun N => (b N : ℝ) ^ β) := by
      have := rpow_equiv_of_equiv (β := β) hb
      rw [hexp] at this
      exact ha.trans this.symm
    have hat : Tendsto (fun N => (a N : ℝ)) atTop atTop :=
      ha.symm.tendsto_atTop (tendsto_natCast_rpow hγ0)
    have hbt' : Tendsto (fun N => (b N : ℝ)) atTop atTop :=
      hb.symm.tendsto_atTop (tendsto_natCast_rpow (by linarith))
    have hbt : Tendsto b atTop atTop := tendsto_natCast_atTop_iff.1 hbt'
    -- `a ≤ c b^β` eventually, from `a ∼ b^β`
    obtain ⟨c, hc0, hcb⟩ := hequiv.isBigO.exists_pos
    have hcb' := hcb.bound
    refine ⟨b, a, gridFamily_one_of β η lam hη0 hη1.le hlam b a hequiv hbt ?_ ?_ c hc0.le ?_⟩
    · filter_upwards [hat.eventually_ge_atTop 1] with N hN
      exact_mod_cast (show (0 : ℝ) < a N by linarith)
    · filter_upwards with N
      exact Nat.div_mul_le_self N (a N)
    · filter_upwards [hat.eventually_ge_atTop 1, hbt.eventually_ge_atTop 1, hcb'] with N hN hbN hcN
      have hapos : 0 < a N := by exact_mod_cast (show (0 : ℝ) < a N by linarith)
      have hmod : N - b N * a N = N % a N := by
        have := Nat.mod_add_div N (a N); simp only [b]; rw [Nat.mul_comm]; omega
      have hlt : N % a N < a N := Nat.mod_lt _ hapos
      have hb1 : (1 : ℝ) ≤ (b N : ℝ) := by exact_mod_cast hbN
      have hpow : (b N : ℝ) ^ β ≤ (b N : ℝ) ^ (η + lam) := Real.rpow_le_rpow_of_exponent_le hb1 h2
      rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)] at hcN
      rw [hmod]
      calc ((N % a N : ℕ) : ℝ) ≤ (a N : ℝ) := by exact_mod_cast hlt.le
        _ ≤ c * (b N : ℝ) ^ β := hcN
        _ ≤ c * (b N : ℝ) ^ (η + lam) := mul_le_mul_of_nonneg_left hpow hc0.le


/-! ### 4. General `q`: the source's two choices of `(n, m)` (l.3854-3858)

Write `R = N - n m^q = R₁ m^{q-1} + R₀` with `R₀ < m^{q-1}`. This section bounds `R₁ ≲ n^{η+λ}`; `R₀`
is realized later by the special boxes (l.3859-3876). -/

/-- `N / d ∼ N^{1-μ}` (natural division) when `d ∼ N^μ` and `μ < 1`. -/
theorem natDiv_equiv {d : ℕ → ℕ} {μ : ℝ} (hμ : μ < 1)
    (hd : (fun N => (d N : ℝ)) ~[atTop] (fun N : ℕ => (N : ℝ) ^ μ)) :
    (fun N : ℕ => ((N / d N : ℕ) : ℝ)) ~[atTop] (fun N : ℕ => (N : ℝ) ^ (1 - μ)) := by
  have hX : (fun N : ℕ => (N : ℝ) / (d N : ℝ)) ~[atTop] (fun N : ℕ => (N : ℝ) ^ (1 - μ)) := by
    have h1 := (IsEquivalent.refl (u := fun N : ℕ => (N : ℝ)) (l := atTop)).div hd
    refine h1.congr_right ?_
    filter_upwards [eventually_gt_atTop 0] with N hN
    have hN' : (0 : ℝ) < N := by exact_mod_cast hN
    simp only [Pi.div_apply]
    rw [Real.rpow_sub hN', Real.rpow_one]
  have hXt : Tendsto (fun N : ℕ => (N : ℝ) / (d N : ℝ)) atTop atTop :=
    hX.symm.tendsto_atTop (tendsto_natCast_rpow (by linarith))
  have hb := (isEquivalent_nat_floor (R := ℝ)).comp_tendsto hXt
  refine (hb.congr_left ?_).trans hX
  filter_upwards with N
  simp only [Function.comp_apply]
  rw [Nat.floor_div_eq_div]

/-- `(m+1)^{k+1} + m^k ≤ m^{k+1} + 2^{k+1} m^k` for `m ≥ 1`, i.e. `(m+1)^q - m^q ≤ (2^q - 1) m^{q-1}`. -/
theorem succ_pow_add_le (m k : ℕ) (hm : 1 ≤ m) :
    (m + 1) ^ (k + 1) + m ^ k ≤ m ^ (k + 1) + 2 ^ (k + 1) * m ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hmk : m ^ k ≤ m ^ (k + 1) := Nat.pow_le_pow_right hm (Nat.le_succ k)
    have h2 : 1 ≤ 2 ^ (k + 1) := Nat.one_le_two_pow
    have h3 : 2 ^ (k + 1) * m ^ k ≤ 2 ^ (k + 1) * m ^ (k + 1) := Nat.mul_le_mul_left _ hmk
    have h4 := Nat.mul_le_mul_left (m + 1) ih
    have e1 : (m + 1) ^ (k + 1 + 1) = (m + 1) * (m + 1) ^ (k + 1) := by ring
    have e2 : m ^ (k + 1 + 1) = m * m ^ (k + 1) := by ring
    have e3 : m ^ (k + 1) = m * m ^ k := by ring
    have e4 : 2 ^ (k + 1 + 1) = 2 * 2 ^ (k + 1) := by ring
    rw [e1, e2, e4]
    rw [e3] at hmk h3 ⊢
    nlinarith

/-- Parameters `(n, m)` for general `q`, from the source's choice for `p ≤ 3` if `1 ≤ η + λ`
(`n = ⌊N^{1/(1+qβ)}⌋`, `m = ⌊(N/n)^{1/q}⌋`) and for `p ≥ 4` if `β ≤ η + λ`
(`m = ⌊N^{β/(1+qβ)}⌋`, `n = ⌊N/m^q⌋`): `m ∼ n^β`, `n, m → ∞`, `n m^q ≤ N`, and the coefficient
`R₁ = ⌊(N - n m^q)/m^{q-1}⌋` of `m^{q-1}` in the remainder is `≲ n^{η+λ}`. -/
theorem gridParams (q : ℕ) (hq : 0 < q) (β η lam : ℝ) (hβ : 0 < β)
    (hcompat : 1 ≤ η + lam ∨ β ≤ η + lam) :
    ∃ n m : ℕ → ℕ, (fun N => (m N : ℝ)) ~[atTop] (fun N => (n N : ℝ) ^ β) ∧
      Tendsto n atTop atTop ∧ Tendsto m atTop atTop ∧
      (∀ᶠ N in atTop, n N * m N ^ q ≤ N) ∧
      ∃ c : ℝ, 0 ≤ c ∧ ∀ᶠ N in atTop,
        (((N - n N * m N ^ q) / m N ^ (q - 1) : ℕ) : ℝ) ≤ c * (n N : ℝ) ^ (η + lam) := by
  obtain ⟨q', rfl⟩ : ∃ q', q = q' + 1 := ⟨q - 1, by omega⟩
  have hqR : (0 : ℝ) < ((q' + 1 : ℕ) : ℝ) := by exact_mod_cast hq
  have hqβ : 0 < 1 + ((q' + 1 : ℕ) : ℝ) * β := by positivity
  rcases hcompat with h1 | h2
  · -- `p ≤ 3`: `n = a = ⌊N^γ⌋`, `x = N / a`, `m = ⌊x^{1/q}⌋`, `γ = 1/(1+qβ)`
    set Q : ℝ := ((q' + 1 : ℕ) : ℝ) with hQ
    set γ : ℝ := 1 / (1 + Q * β) with hγ
    have hγ0 : 0 < γ := by positivity
    have hγ1 : γ < 1 := by
      rw [hγ, div_lt_one hqβ]; have : 0 < Q * β := by positivity
      linarith
    let a : ℕ → ℕ := fun N => ⌊(N : ℝ) ^ γ⌋₊
    let x : ℕ → ℕ := fun N => N / a N
    let y : ℕ → ℝ := fun N => (x N : ℝ) ^ (Q⁻¹)
    let mm : ℕ → ℕ := fun N => ⌊y N⌋₊
    have ha := floorRpow_equiv hγ0
    have hx := divFloorRpow_equiv hγ0 hγ1
    have hy : y ~[atTop] (fun N : ℕ => (N : ℝ) ^ ((1 - γ) * Q⁻¹)) := rpow_equiv_of_equiv hx
    have hexp0 : 0 < (1 - γ) * Q⁻¹ := by
      have : 0 < 1 - γ := by linarith
      positivity
    have hyt : Tendsto y atTop atTop := hy.symm.tendsto_atTop (tendsto_natCast_rpow hexp0)
    have hm : (fun N => (mm N : ℝ)) ~[atTop] y :=
      (isEquivalent_nat_floor (R := ℝ)).comp_tendsto hyt
    have hexp : γ * β = (1 - γ) * Q⁻¹ := by
      rw [hγ]; field_simp; ring
    have hequiv : (fun N => (mm N : ℝ)) ~[atTop] (fun N => (a N : ℝ) ^ β) := by
      have := rpow_equiv_of_equiv (β := β) ha
      rw [hexp] at this
      exact (hm.trans hy).trans this.symm
    have hat' : Tendsto (fun N => (a N : ℝ)) atTop atTop :=
      ha.symm.tendsto_atTop (tendsto_natCast_rpow hγ0)
    have hat : Tendsto a atTop atTop := tendsto_natCast_atTop_iff.1 hat'
    have hmt' : Tendsto (fun N => (mm N : ℝ)) atTop atTop := hm.symm.tendsto_atTop hyt
    have hmt : Tendsto mm atTop atTop := tendsto_natCast_atTop_iff.1 hmt'
    have hQne : (q' + 1 : ℕ) ≠ 0 := by omega
    -- `m^q ≤ x < (m+1)^q`
    have hmx : ∀ N, mm N ^ (q' + 1) ≤ x N ∧ x N < (mm N + 1) ^ (q' + 1) := by
      intro N
      have hy0 : 0 ≤ y N := by positivity
      have hyq : y N ^ (q' + 1) = (x N : ℝ) :=
        Real.rpow_inv_natCast_pow (Nat.cast_nonneg _) hQne
      constructor
      · have h := pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.floor_le hy0) (q' + 1)
        rw [hyq] at h
        exact_mod_cast h
      · have h := pow_lt_pow_left₀ (Nat.lt_floor_add_one (y N)) hy0 hQne
        rw [hyq] at h
        exact_mod_cast h
    refine ⟨a, mm, hequiv, hat, hmt, ?_, 2 ^ (q' + 1), by positivity, ?_⟩
    · filter_upwards with N
      calc a N * mm N ^ (q' + 1) ≤ a N * x N := Nat.mul_le_mul_left _ (hmx N).1
        _ ≤ N := Nat.mul_div_le N (a N)
    · filter_upwards [hat.eventually_ge_atTop 1, hmt.eventually_ge_atTop 1] with N haN hmN
      have hlt1 : N < a N * (x N + 1) := Nat.lt_mul_div_succ N haN
      have hlt2 : x N + 1 ≤ (mm N + 1) ^ (q' + 1) := (hmx N).2
      have hsp := succ_pow_add_le (mm N) q' hmN
      have hmq : 0 < mm N ^ q' := pow_pos hmN _
      have hR : N - a N * mm N ^ (q' + 1) < 2 ^ (q' + 1) * a N * mm N ^ q' := by
        have h3 : N < a N * (mm N + 1) ^ (q' + 1) :=
          lt_of_lt_of_le hlt1 (Nat.mul_le_mul_left _ hlt2)
        have h4 : a N * ((mm N + 1) ^ (q' + 1) + mm N ^ q') ≤
            a N * (mm N ^ (q' + 1) + 2 ^ (q' + 1) * mm N ^ q') := Nat.mul_le_mul_left _ hsp
        have h5 : a N * mm N ^ q' ≥ 0 := Nat.zero_le _
        rw [Nat.mul_add, Nat.mul_add] at h4
        have e : a N * (2 ^ (q' + 1) * mm N ^ q') = 2 ^ (q' + 1) * a N * mm N ^ q' := by ring
        have h6 : 0 < 2 ^ (q' + 1) * a N * mm N ^ q' := by positivity
        omega
      have hdiv : (N - a N * mm N ^ (q' + 1)) / mm N ^ (q' + 1 - 1) < 2 ^ (q' + 1) * a N := by
        rw [Nat.add_sub_cancel, Nat.div_lt_iff_lt_mul hmq]
        exact hR
      have ha1 : (1 : ℝ) ≤ (a N : ℝ) := by exact_mod_cast haN
      have hpow : (a N : ℝ) ≤ (a N : ℝ) ^ (η + lam) := by
        calc (a N : ℝ) = (a N : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
          _ ≤ (a N : ℝ) ^ (η + lam) := Real.rpow_le_rpow_of_exponent_le ha1 h1
      have hdivR : (((N - a N * mm N ^ (q' + 1)) / mm N ^ (q' + 1 - 1) : ℕ) : ℝ) ≤
          (2 : ℝ) ^ (q' + 1) * (a N : ℝ) := by exact_mod_cast hdiv.le
      calc _ ≤ (2 : ℝ) ^ (q' + 1) * (a N : ℝ) := hdivR
        _ ≤ (2 : ℝ) ^ (q' + 1) * (a N : ℝ) ^ (η + lam) :=
          mul_le_mul_of_nonneg_left hpow (by positivity)
  · -- `p ≥ 4`: `m = a = ⌊N^γ⌋`, `n = b = N / a^q`, `γ = β/(1+qβ)`
    set Q : ℝ := ((q' + 1 : ℕ) : ℝ) with hQ
    set γ : ℝ := β / (1 + Q * β) with hγ
    have hγ0 : 0 < γ := by positivity
    have hγQ : γ * Q < 1 := by
      rw [hγ, div_mul_eq_mul_div, div_lt_one hqβ]; linarith
    let a : ℕ → ℕ := fun N => ⌊(N : ℝ) ^ γ⌋₊
    let b : ℕ → ℕ := fun N => N / a N ^ (q' + 1)
    have ha := floorRpow_equiv hγ0
    have haq : (fun N => ((a N ^ (q' + 1) : ℕ) : ℝ)) ~[atTop] (fun N : ℕ => (N : ℝ) ^ (γ * Q)) := by
      have := rpow_equiv_of_equiv (β := Q) ha
      refine this.congr_left ?_
      filter_upwards with N
      rw [hQ, Real.rpow_natCast]; push_cast; rfl
    have hb : (fun N => (b N : ℝ)) ~[atTop] (fun N : ℕ => (N : ℝ) ^ (1 - γ * Q)) :=
      natDiv_equiv hγQ haq
    have hexp : (1 - γ * Q) * β = γ := by rw [hγ]; field_simp; ring
    have hequiv : (fun N => (a N : ℝ)) ~[atTop] (fun N => (b N : ℝ) ^ β) := by
      have := rpow_equiv_of_equiv (β := β) hb
      rw [hexp] at this
      exact ha.trans this.symm
    have hat' : Tendsto (fun N => (a N : ℝ)) atTop atTop :=
      ha.symm.tendsto_atTop (tendsto_natCast_rpow hγ0)
    have hat : Tendsto a atTop atTop := tendsto_natCast_atTop_iff.1 hat'
    have hbt' : Tendsto (fun N => (b N : ℝ)) atTop atTop :=
      hb.symm.tendsto_atTop (tendsto_natCast_rpow (by linarith))
    have hbt : Tendsto b atTop atTop := tendsto_natCast_atTop_iff.1 hbt'
    obtain ⟨c, hc0, hcb⟩ := hequiv.isBigO.exists_pos
    have hcb' := hcb.bound
    refine ⟨b, a, hequiv, hbt, hat, ?_, c, hc0.le, ?_⟩
    · filter_upwards with N
      rw [Nat.mul_comm]
      exact Nat.mul_div_le N (a N ^ (q' + 1))
    · filter_upwards [hat.eventually_ge_atTop 1, hbt.eventually_ge_atTop 1, hcb'] with N haN hbN hcN
      have hmq : 0 < a N ^ q' := pow_pos haN _
      have hmod : N - b N * a N ^ (q' + 1) = N % a N ^ (q' + 1) := by
        exact Nat.mod_eq_sub_div_mul.symm
      have hlt : N % a N ^ (q' + 1) < a N * a N ^ q' :=
        calc N % a N ^ (q' + 1) < a N ^ (q' + 1) := Nat.mod_lt _ (pow_pos haN _)
          _ = a N * a N ^ q' := by ring
      have hdiv : (N - b N * a N ^ (q' + 1)) / a N ^ (q' + 1 - 1) < a N := by
        rw [Nat.add_sub_cancel, Nat.div_lt_iff_lt_mul hmq, hmod]
        exact hlt
      have hb1 : (1 : ℝ) ≤ (b N : ℝ) := by exact_mod_cast hbN
      have hpow : (b N : ℝ) ^ β ≤ (b N : ℝ) ^ (η + lam) := Real.rpow_le_rpow_of_exponent_le hb1 h2
      rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)] at hcN
      have hdivR : (((N - b N * a N ^ (q' + 1)) / a N ^ (q' + 1 - 1) : ℕ) : ℝ) ≤ (a N : ℝ) := by
        exact_mod_cast hdiv.le
      calc _ ≤ (a N : ℝ) := hdivR
        _ ≤ c * (b N : ℝ) ^ β := hcN
        _ ≤ c * (b N : ℝ) ^ (η + lam) := mul_le_mul_of_nonneg_left hpow hc0.le

/-! ### 5. Distributing `R₁` over the last sides (l.3877-3879) -/

/-- Side vector of the `R₁` distribution step: sides `m`, except the last, which is `distSide m R K i`. -/
def distSideQ (q m R K i : ℕ) (ℓ : Fin q) : ℕ :=
  if ℓ.val + 1 = q then distSide m R K i else m

theorem prod_distSideQ (q m R K i : ℕ) (hq : 0 < q) :
    ∏ ℓ : Fin q, distSideQ q m R K i ℓ = m ^ (q - 1) * distSide m R K i := by
  obtain ⟨q', rfl⟩ : ∃ q', q = q' + 1 := ⟨q - 1, by omega⟩
  rw [Fin.prod_univ_castSucc]
  have h1 : ∀ j : Fin q', distSideQ (q' + 1) m R K i j.castSucc = m := by
    intro j
    have := j.isLt
    simp only [distSideQ, Fin.val_castSucc]
    split_ifs with h
    · omega
    · rfl
  rw [Finset.prod_congr rfl (fun j _ => h1 j)]
  simp [distSideQ]

/-- `∑_i ∏_ℓ side = n m^q + R₁ m^{q-1}`. -/
theorem sum_prod_distSideQ (q m R K n : ℕ) (hq : 0 < q) (hK : 0 < K) (hKn : K ≤ n) :
    ∑ i : Fin n, ∏ ℓ : Fin q, distSideQ q m R K i.val ℓ = n * m ^ q + R * m ^ (q - 1) := by
  simp only [prod_distSideQ q m R K _ hq]
  rw [← Finset.mul_sum, sum_distSide m R K n hK hKn]
  obtain ⟨q', rfl⟩ : ∃ q', q = q' + 1 := ⟨q - 1, by omega⟩
  rw [Nat.add_sub_cancel, pow_succ]
  ring

/-- `0 ≤ distSide m R K i - m ≤ R / K + 1` (real division). -/
theorem distSide_dev (m R K i : ℕ) :
    |(distSide m R K i : ℝ) - (m : ℝ)| ≤ (R : ℝ) / (K : ℝ) + 1 := by
  have hdev : (distSide m R K i : ℝ) - (m : ℝ) ≤ (R / K : ℕ) + 1 := by
    simp only [distSide]
    split_ifs <;> push_cast <;> linarith [(Nat.cast_nonneg (R / K) : (0 : ℝ) ≤ _)]
  have hdev0 : 0 ≤ (distSide m R K i : ℝ) - (m : ℝ) := by
    have : (m : ℝ) ≤ (distSide m R K i : ℝ) := by exact_mod_cast Nat.le_add_right _ _
    linarith
  have hdiv : ((R / K : ℕ) : ℝ) ≤ (R : ℝ) / (K : ℝ) := Nat.cast_div_le
  rw [abs_of_nonneg hdev0]
  linarith

/-! ### 6. Checkpoint: general `q`, up to the residue `R₀ < m^{q-1}`

All of `IsGridFamily q` except that the total is `N - R₀`, with
`R₀ = (N - n m^q) mod m^{q-1} < m^{q-1}`, and without special grids. At `q = 1`, `R₀ = 0`. -/

theorem gridPartial (q : ℕ) (hq : 0 < q) (β η lam : ℝ) (hβ : 0 < β) (hη0 : 0 ≤ η) (hη1 : η < 1)
    (hlam : 0 < lam) (hcompat : 1 ≤ η + lam ∨ β ≤ η + lam) :
    ∃ (n m : ℕ → ℕ) (side : (N : ℕ) → Fin (n N) → Fin q → ℕ),
      (fun N => (m N : ℝ)) ~[atTop] (fun N => (n N : ℝ) ^ β) ∧
      Tendsto n atTop atTop ∧ Tendsto m atTop atTop ∧
      ∃ C : ℝ, ∀ᶠ N in atTop,
        (∀ i ℓ, 0 < side N i ℓ) ∧
        (∑ i, ∏ ℓ, side N i ℓ) + (N - n N * m N ^ q) % m N ^ (q - 1) = N ∧
        (N - n N * m N ^ q) % m N ^ (q - 1) < m N ^ (q - 1) ∧
        ∃ exc : Finset (Fin (n N)),
          (exc.card : ℝ) ≤ C * (n N : ℝ) ^ η ∧
          (∀ i, i ∉ exc → ∀ ℓ, side N i ℓ = m N) ∧
          (∀ i ∈ exc, ∀ ℓ, |(side N i ℓ : ℝ) - (m N : ℝ)| ≤ C * (n N : ℝ) ^ lam) := by
  obtain ⟨n, m, hequiv, hn, hm, hle, c, hc, hR⟩ := gridParams q hq β η lam hβ hcompat
  let K : ℕ → ℕ := fun N => ⌈(n N : ℝ) ^ η⌉₊
  let R₁ : ℕ → ℕ := fun N => (N - n N * m N ^ q) / m N ^ (q - 1)
  refine ⟨n, m, fun N i ℓ => distSideQ q (m N) (R₁ N) (K N) i.val ℓ, hequiv, hn, hm, c + 3, ?_⟩
  filter_upwards [hm.eventually_ge_atTop 1, hle, hR, hn.eventually_ge_atTop 1] with N hmN hleN hRN hnN
  have hn1 : (1 : ℝ) ≤ (n N : ℝ) := by exact_mod_cast hnN
  have hnη : (1 : ℝ) ≤ (n N : ℝ) ^ η := Real.one_le_rpow hn1 hη0
  have hnl : (1 : ℝ) ≤ (n N : ℝ) ^ lam := Real.one_le_rpow hn1 hlam.le
  have hK0 : 0 < K N := Nat.ceil_pos.2 (by linarith)
  have hKn : K N ≤ n N := by
    apply Nat.ceil_le.2
    calc (n N : ℝ) ^ η ≤ (n N : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hn1 hη1.le
      _ = n N := Real.rpow_one _
  have hKreal : (n N : ℝ) ^ η ≤ (K N : ℝ) := Nat.le_ceil _
  have hKle : (K N : ℝ) ≤ (n N : ℝ) ^ η + 1 := (Nat.ceil_lt_add_one (by linarith)).le
  have hmq : 0 < m N ^ (q - 1) := pow_pos hmN _
  refine ⟨fun i ℓ => ?_, ?_, Nat.mod_lt _ hmq,
    (Finset.univ : Finset (Fin (n N))).filter (fun i => i.val < K N), ?_, ?_, ?_⟩
  · simp only [distSideQ, distSide]
    split_ifs <;> first | exact hmN | exact Nat.lt_of_lt_of_le hmN (Nat.le_add_right _ _)
  · rw [sum_prod_distSideQ _ _ _ _ _ hq hK0 hKn]
    have h1 := Nat.div_add_mod (N - n N * m N ^ q) (m N ^ (q - 1))
    have h2 : R₁ N * m N ^ (q - 1) = m N ^ (q - 1) * R₁ N := Nat.mul_comm _ _
    simp only [R₁] at h2 ⊢
    omega
  · have hcard := card_filter_lt_le (n N) (K N)
    have : ((((Finset.univ : Finset (Fin (n N))).filter (fun i => i.val < K N)).card : ℕ) : ℝ)
        ≤ (K N : ℝ) := by exact_mod_cast hcard
    nlinarith
  · intro i hi ℓ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hi
    simp [distSideQ, distSide, Nat.not_lt.2 hi]
  · intro i _ ℓ
    have hKpos : (0 : ℝ) < (K N : ℝ) := by exact_mod_cast hK0
    have hRK : (R₁ N : ℝ) / (K N : ℝ) ≤ c * (n N : ℝ) ^ lam := by
      rw [div_le_iff₀ hKpos]
      have h1 : (n N : ℝ) ^ (η + lam) = (n N : ℝ) ^ η * (n N : ℝ) ^ lam :=
        Real.rpow_add (by linarith) η lam
      have h2 : c * (n N : ℝ) ^ lam * (n N : ℝ) ^ η ≤ c * (n N : ℝ) ^ lam * (K N : ℝ) :=
        mul_le_mul_of_nonneg_left hKreal (by positivity)
      have h3 : (R₁ N : ℝ) ≤ c * (n N : ℝ) ^ (η + lam) := hRN
      nlinarith
    simp only [distSideQ]
    split_ifs
    · have := distSide_dev (m N) (R₁ N) (K N) i.val
      nlinarith
    · simp only [sub_self, abs_zero]; positivity


/-! ### 7. Special boxes realizing the residue `R₀` (l.3859-3876)

Work with `q = q' + 1`. For each `e < q'` (the source's `k = q' - e` perturbed sides) and each of the
two collections `b` (increments all `1`, or `L, 1, …, 1`), the boxes are indexed by `σ : Fin q' → Bool`.
Box `σ` has side `m + h_j` at `j < q' - e` with `σ j`, side `m` at the other first sides, and last side
`m + ε(σ) c` with `ε(σ) = (-1)^{#{j < q'-e : ¬σ j}}`. Route deviation (recorded): the boxes run over all
`σ : Fin q' → Bool`, so each collection's digit contribution is `c ∏ h_j (2m)^e` and digits are taken in
base `2m`, with `L = ⌊√(2m)⌋ + 1`, `L² > 2m`. -/

/-- Increment `h_j`: `L` at `j = 0` in the second collection, otherwise `1`. -/
def hInc (L : ℕ) (b : Bool) (j : ℕ) : ℕ := if b = true ∧ j = 0 then L else 1

/-- First `q'` sides of special box `(e, b, σ)`. -/
def pertSide (q' m L e : ℕ) (b : Bool) (σ : Fin q' → Bool) (j : Fin q') : ℕ :=
  if j.val < q' - e ∧ σ j = true then m + hInc L b j.val else m

/-- Sign factor at coordinate `j`. -/
def sgnF (q' e : ℕ) (σ : Fin q' → Bool) (j : Fin q') : ℤ :=
  if j.val < q' - e ∧ σ j = false then -1 else 1

/-- `ε(σ) = (-1)^{#{j < q' - e : ¬σ j}}`. -/
def sgn (q' e : ℕ) (σ : Fin q' → Bool) : ℤ := ∏ j, sgnF q' e σ j

/-- Last side `m + ε c`. -/
def lastSide (m c : ℕ) (ε : ℤ) : ℕ := if ε = 1 then m + c else m - c

/-- Side vector of special box `(e, b, σ)` with last-side change `c`. -/
def specBox (q' m L e c : ℕ) (b : Bool) (σ : Fin q' → Bool) : Fin (q' + 1) → ℕ :=
  Fin.snoc (pertSide q' m L e b σ) (lastSide m c (sgn q' e σ))

theorem sgn_cases (q' e : ℕ) (σ : Fin q' → Bool) : sgn q' e σ = 1 ∨ sgn q' e σ = -1 := by
  unfold sgn
  apply Finset.prod_induction _ (fun x : ℤ => x = 1 ∨ x = -1)
  · rintro a b (rfl | rfl) (rfl | rfl) <;> simp
  · simp
  · intro j _; unfold sgnF; split_ifs <;> simp

theorem cast_lastSide (m c : ℕ) (ε : ℤ) (hε : ε = 1 ∨ ε = -1) (hc : c ≤ m) :
    ((lastSide m c ε : ℕ) : ℤ) = m + ε * c := by
  rcases hε with rfl | rfl
  · simp [lastSide]
  · simp only [lastSide, show ((-1 : ℤ) = 1) = False from by norm_num, ite_false]
    rw [Nat.cast_sub hc]; ring

theorem prod_specBox (q' m L e c : ℕ) (b : Bool) (σ : Fin q' → Bool) :
    ∏ ℓ, specBox q' m L e c b σ ℓ = (∏ j, pertSide q' m L e b σ j) * lastSide m c (sgn q' e σ) := by
  rw [Fin.prod_univ_castSucc]
  simp only [specBox, Fin.snoc_castSucc, Fin.snoc_last]

theorem sum_bool_pert (q' m L e : ℕ) (b : Bool) (j : Fin q') :
    ∑ t : Bool, ((if j.val < q' - e ∧ t = true then m + hInc L b j.val else m : ℕ) : ℤ) *
      (if j.val < q' - e ∧ t = false then -1 else 1) =
    if j.val < q' - e then (hInc L b j.val : ℤ) else 2 * m := by
  rw [Fintype.sum_bool]
  by_cases h : j.val < q' - e <;> simp [h]
  ring

theorem prod_inc (q' L e : ℕ) (X : ℤ) (b : Bool) (he : e < q') :
    ∏ j : Fin q', (if j.val < q' - e then (hInc L b j.val : ℤ) else X) =
      (if b = true then (L : ℤ) else 1) * X ^ e := by
  obtain ⟨q'', rfl⟩ : ∃ q'', q' = q'' + 1 := ⟨q' - 1, by omega⟩
  rw [Fin.prod_univ_succ]
  have h0 : (if (0 : Fin (q'' + 1)).val < q'' + 1 - e then (hInc L b (0 : Fin (q'' + 1)).val : ℤ)
      else X) = if b = true then (L : ℤ) else 1 := by
    simp only [Fin.val_zero, show 0 < q'' + 1 - e by omega, ite_true, hInc, and_true]
    split_ifs <;> simp_all
  rw [h0]
  congr 1
  have h1 : ∀ i : Fin q'', (if (Fin.succ i).val < q'' + 1 - e then (hInc L b (Fin.succ i).val : ℤ)
      else X) = (fun k : ℕ => if k + 1 < q'' + 1 - e then (1 : ℤ) else X) i.val := by
    intro i
    simp [hInc, Fin.val_succ]
  rw [Finset.prod_congr rfl (fun i _ => h1 i), Fin.prod_univ_eq_prod_range
    (fun k : ℕ => if k + 1 < q'' + 1 - e then (1 : ℤ) else X) q'']
  obtain ⟨r, hr⟩ : ∃ r, q'' = r + e := ⟨q'' - e, by omega⟩
  rw [hr, Finset.prod_range_add]
  have h2 : ∀ k ∈ Finset.range r, (if k + 1 < r + e + 1 - e then (1 : ℤ) else X) = 1 := by
    intro k hk; rw [Finset.mem_range] at hk; simp [show k + 1 < r + e + 1 - e by omega]
  have h3 : ∀ k ∈ Finset.range e, (if r + k + 1 < r + e + 1 - e then (1 : ℤ) else X) = X := by
    intro k _; simp [show ¬ (r + k + 1 < r + e + 1 - e) by omega]
  rw [Finset.prod_congr rfl h2, Finset.prod_congr rfl h3]
  simp

/-- Collection sum: `∑_σ vol = m ∑_σ ∏_j pertSide + c ∏_j h_j (2m)^e`. -/
theorem sum_specBox (q' m L e c : ℕ) (b : Bool) (he : e < q') (hc : c ≤ m) :
    ∑ σ : Fin q' → Bool, ((∏ ℓ, specBox q' m L e c b σ ℓ : ℕ) : ℤ) =
      (m : ℤ) * ∑ σ : Fin q' → Bool, ((∏ j, pertSide q' m L e b σ j : ℕ) : ℤ) +
      (c : ℤ) * ((if b = true then (L : ℤ) else 1) * (2 * (m : ℤ)) ^ e) := by
  have h1 : ∀ σ : Fin q' → Bool, ((∏ ℓ, specBox q' m L e c b σ ℓ : ℕ) : ℤ) =
      (m : ℤ) * ((∏ j, pertSide q' m L e b σ j : ℕ) : ℤ) +
      (c : ℤ) * ∏ j, ((pertSide q' m L e b σ j : ℕ) : ℤ) * sgnF q' e σ j := by
    intro σ
    rw [prod_specBox, Nat.cast_mul, cast_lastSide _ _ _ (sgn_cases q' e σ) hc,
      Finset.prod_mul_distrib, sgn]
    push_cast; ring
  rw [Finset.sum_congr rfl (fun σ _ => h1 σ), Finset.sum_add_distrib, ← Finset.mul_sum,
    ← Finset.mul_sum]
  congr 2
  have h2 : (∑ σ : Fin q' → Bool, ∏ j, ((pertSide q' m L e b σ j : ℕ) : ℤ) * sgnF q' e σ j) =
      ∏ j : Fin q', ∑ t : Bool,
        ((if j.val < q' - e ∧ t = true then m + hInc L b j.val else m : ℕ) : ℤ) *
        (if j.val < q' - e ∧ t = false then -1 else 1) :=
    (Fintype.prod_sum (fun (j : Fin q') (t : Bool) =>
      ((if j.val < q' - e ∧ t = true then m + hInc L b j.val else m : ℕ) : ℤ) *
        (if j.val < q' - e ∧ t = false then -1 else 1))).symm
  rw [h2, Finset.prod_congr rfl (fun j _ => sum_bool_pert q' m L e b j)]
  exact prod_inc q' L e (2 * (m : ℤ)) b he

/-- `∑_{i<k} (r / B^i mod B) B^i = r mod B^k`. -/
theorem sum_digits (r B k : ℕ) :
    ∑ i ∈ Finset.range k, (r / B ^ i % B) * B ^ i = r % B ^ k := by
  induction k with
  | zero => simp [Nat.mod_one]
  | succ k ih =>
    rw [Finset.sum_range_succ, ih, Nat.mod_pow_succ]; ring

/-- Digit-dependent last-side change: `d % L` (first collection), `d / L` (second). -/
def digitC (L d : ℕ) (b : Bool) : ℕ := if b = true then d / L else d % L

theorem sum_bool_digitC (L d : ℕ) :
    ∑ b : Bool, ((digitC L d b : ℕ) : ℤ) * (if b = true then (L : ℤ) else 1) = d := by
  rw [Fintype.sum_bool]
  simp only [digitC, ite_true, Bool.false_eq_true, ite_false, mul_one]
  have h : d / L * L + d % L = d := by rw [Nat.mul_comm]; exact Nat.div_add_mod d L
  exact_mod_cast h

/-- The special-box index type and its boxes, for given `m`, `L` and digits `d`. -/
abbrev SpecIdx (q' : ℕ) := Fin q' × Bool × (Fin q' → Bool)

def specVec (q' m L : ℕ) (d : ℕ → ℕ) (x : SpecIdx q') : Fin (q' + 1) → ℕ :=
  specBox q' m L x.1.val (digitC L (d x.1.val) x.2.1) x.2.1 x.2.2

/-- Base volume (all last sides `m`). -/
def specBase (q' m L : ℕ) : ℕ :=
  ∑ x : SpecIdx q', m * ∏ j, pertSide q' m L x.1.val x.2.1 x.2.2 j

/-- Total special volume `= base + ∑_e d_e (2m)^e`. -/
theorem sum_specVec (q' m L : ℕ) (d : ℕ → ℕ) (hc : ∀ e b, digitC L (d e) b ≤ m) :
    ∑ x : SpecIdx q', ∏ ℓ, specVec q' m L d x ℓ =
      specBase q' m L + ∑ e ∈ Finset.range q', d e * (2 * m) ^ e := by
  have hA : ∀ (e : Fin q') (b : Bool),
      ∑ σ : Fin q' → Bool, ((∏ ℓ, specVec q' m L d (e, b, σ) ℓ : ℕ) : ℤ) =
      ∑ σ : Fin q' → Bool, ((m * ∏ j, pertSide q' m L e.val b σ j : ℕ) : ℤ) +
      ((digitC L (d e.val) b : ℕ) : ℤ) * (if b = true then (L : ℤ) else 1) *
        (2 * (m : ℤ)) ^ e.val := by
    intro e b
    simp only [specVec]
    rw [sum_specBox q' m L e.val _ b e.isLt (hc _ _), Finset.mul_sum]
    push_cast; ring
  have hB : ∀ e : Fin q', ∑ b : Bool, ((digitC L (d e.val) b : ℕ) : ℤ) *
      (if b = true then (L : ℤ) else 1) * (2 * (m : ℤ)) ^ e.val =
      (d e.val : ℤ) * (2 * (m : ℤ)) ^ e.val := by
    intro e
    rw [← Finset.sum_mul, sum_bool_digitC]
  have key : (∑ x : SpecIdx q', ((∏ ℓ, specVec q' m L d x ℓ : ℕ) : ℤ)) =
      ∑ x : SpecIdx q', ((m * ∏ j, pertSide q' m L x.1.val x.2.1 x.2.2 j : ℕ) : ℤ) +
      ∑ e : Fin q', (d e.val : ℤ) * (2 * (m : ℤ)) ^ e.val := by
    simp only [Fintype.sum_prod_type]
    rw [Finset.sum_congr rfl (fun e _ => Finset.sum_congr rfl (fun b _ => hA e b))]
    simp only [Finset.sum_add_distrib]
    congr 1
    exact Finset.sum_congr rfl (fun e _ => hB e)
  have hR : ∑ e : Fin q', (d e.val : ℤ) * (2 * (m : ℤ)) ^ e.val =
      ∑ e ∈ Finset.range q', (d e : ℤ) * (2 * (m : ℤ)) ^ e :=
    Fin.sum_univ_eq_sum_range (fun e => (d e : ℤ) * (2 * (m : ℤ)) ^ e) q'
  rw [hR] at key
  have : ((∑ x : SpecIdx q', ∏ ℓ, specVec q' m L d x ℓ : ℕ) : ℤ) =
      ((specBase q' m L + ∑ e ∈ Finset.range q', d e * (2 * m) ^ e : ℕ) : ℤ) := by
    rw [specBase]; push_cast; push_cast at key; exact key
  exact_mod_cast this

/-- Every special side lies in `[m + 1 - L, m + L]`. -/
theorem specVec_bounds (q' m L : ℕ) (d : ℕ → ℕ) (hL1 : 1 ≤ L) (hc : ∀ e b, digitC L (d e) b < L)
    (x : SpecIdx q') (ℓ : Fin (q' + 1)) :
    m + 1 ≤ specVec q' m L d x ℓ + L ∧ specVec q' m L d x ℓ ≤ m + L := by
  induction ℓ using Fin.lastCases with
  | last =>
    simp only [specVec, specBox, Fin.snoc_last, lastSide]
    have := hc x.1.val x.2.1
    split_ifs <;> omega
  | cast j =>
    simp only [specVec, specBox, Fin.snoc_castSucc, pertSide, hInc]
    split_ifs <;> omega

/-- `(m+L)^{k+1} + L m^k ≤ m^{k+1} + 2^{k+1} L m^k` for `L ≤ m`. -/
theorem add_pow_le (m L k : ℕ) (hL : L ≤ m) :
    (m + L) ^ (k + 1) + L * m ^ k ≤ m ^ (k + 1) + 2 ^ (k + 1) * L * m ^ k := by
  induction k with
  | zero => simp; omega
  | succ k ih =>
    have h4 := Nat.mul_le_mul_left (m + L) ih
    have h5 : L * L * m ^ k ≤ L * m * m ^ k :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hL)
    obtain ⟨P, hP⟩ : ∃ P, 2 ^ (k + 1) = P + 1 := ⟨2 ^ (k + 1) - 1, by have := Nat.one_le_two_pow (n := k + 1); omega⟩
    have h6 := Nat.mul_le_mul_left P h5
    have e1 : (m + L) ^ (k + 1 + 1) = (m + L) * (m + L) ^ (k + 1) := by ring
    have e2 : m ^ (k + 1 + 1) = m * (m * m ^ k) := by ring
    have e3 : m ^ (k + 1) = m * m ^ k := by ring
    have e4 : 2 ^ (k + 1 + 1) = 2 * 2 ^ (k + 1) := by ring
    rw [e1, e2, e4, e3, hP]
    rw [e3, hP] at h4
    nlinarith

/-- `A (⌊√(2m)⌋ + 1) < m` for `m ≥ 8A² + 2A + 1`. -/
theorem mul_sqrt_lt (A m : ℕ) (hm : 8 * A * A + 2 * A + 1 ≤ m) :
    A * (Nat.sqrt (2 * m) + 1) < m := by
  set s := Nat.sqrt (2 * m) with hs
  have hss : s * s ≤ 2 * m := Nat.sqrt_le (2 * m)
  by_contra h
  replace h := Nat.le_of_not_lt h
  have h1 : m * m ≤ (A * (s + 1)) * (A * (s + 1)) := Nat.mul_le_mul h h
  have h2 : (s + 1) * (s + 1) ≤ 2 * (s * s) + 2 := by nlinarith
  have h3 : (A * (s + 1)) * (A * (s + 1)) ≤ A * A * (4 * m + 2) := by
    have := Nat.mul_le_mul_left (A * A) h2
    nlinarith
  have h4 : m * (8 * A * A + 2 * A + 1) ≤ m * m := Nat.mul_le_mul_left _ hm
  nlinarith

/-- `L = ⌊√(2m)⌋ + 1 ≤ 3 √m` for `m ≥ 1`. -/
theorem sqrtL_le (m : ℕ) (hm : 1 ≤ m) :
    ((Nat.sqrt (2 * m) + 1 : ℕ) : ℝ) ≤ 3 * Real.sqrt (m : ℝ) := by
  have h1 : ((Nat.sqrt (2 * m) : ℕ) : ℝ) ≤ Real.sqrt ((2 * m : ℕ) : ℝ) := Real.nat_sqrt_le_real_sqrt
  have hm' : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have h2 : Real.sqrt ((2 * m : ℕ) : ℝ) ≤ 2 * Real.sqrt (m : ℝ) := by
    rw [Real.sqrt_le_left (by positivity)]
    push_cast
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    linarith
  have h3 : (1 : ℝ) ≤ Real.sqrt (m : ℝ) := by
    rw [show (1 : ℝ) = Real.sqrt 1 from Real.sqrt_one.symm]
    exact Real.sqrt_le_sqrt hm'
  push_cast
  linarith

/-! ### 8. Layout and assembly of `IsGridFamily q`

Indices `j < s₀` are the special boxes, `j = s₀` is the absorber (last side `m - u`, covering a
negative remaining coefficient; route deviation, recorded), and `j = s₀ + 1 + k` is the distribution
block (`distSideQ` with `R' = R₁ - t` over its first `⌈n^η⌉` grids). -/

/-- Number of special boxes. -/
@[expose] def nSpec (q' : ℕ) : ℕ := Fintype.card (SpecIdx q')

/-- Absorber box: sides `m`, last side `m - u`. -/
def absorber (q' m u : ℕ) (ℓ : Fin (q' + 1)) : ℕ := if ℓ.val + 1 = q' + 1 then m - u else m

theorem prod_absorber (q' m u : ℕ) : ∏ ℓ, absorber q' m u ℓ = m ^ q' * (m - u) := by
  rw [Fin.prod_univ_castSucc]
  have h1 : ∀ j : Fin q', absorber q' m u j.castSucc = m := by
    intro j
    have := j.isLt
    simp only [absorber, Fin.val_castSucc]
    split_ifs with h
    · omega
    · rfl
  rw [Finset.prod_congr rfl (fun j _ => h1 j)]
  simp [absorber]

/-- Side vector of grid `j`. -/
noncomputable def layout (q' m L : ℕ) (d : ℕ → ℕ) (u R K j : ℕ) : Fin (q' + 1) → ℕ :=
  if h : j < nSpec q' then specVec q' m L d ((Fintype.equivFin (SpecIdx q')).symm ⟨j, h⟩)
  else if j = nSpec q' then absorber q' m u
  else distSideQ (q' + 1) m R K (j - nSpec q' - 1)

theorem layout_spec (q' m L : ℕ) (d : ℕ → ℕ) (u R K j : ℕ) (h : j < nSpec q') :
    layout q' m L d u R K j = specVec q' m L d ((Fintype.equivFin (SpecIdx q')).symm ⟨j, h⟩) := by
  unfold layout; simp only [h, dite_true]

theorem layout_abs (q' m L : ℕ) (d : ℕ → ℕ) (u R K j : ℕ) (h : j = nSpec q') :
    layout q' m L d u R K j = absorber q' m u := by
  unfold layout; simp only [h, lt_irrefl, dite_false, ite_true]

theorem layout_dist (q' m L : ℕ) (d : ℕ → ℕ) (u R K j : ℕ) (h : nSpec q' < j) :
    layout q' m L d u R K j = distSideQ (q' + 1) m R K (j - nSpec q' - 1) := by
  have h1 : ¬ j < nSpec q' := by omega
  have h2 : ¬ j = nSpec q' := by omega
  unfold layout; simp only [h1, h2, dite_false, ite_false]

theorem sum_layout (q' m L : ℕ) (d : ℕ → ℕ) (u R K n' : ℕ) (hK : 0 < K) (hKn : K ≤ n') :
    ∑ j ∈ Finset.range (nSpec q' + (1 + n')), ∏ ℓ, layout q' m L d u R K j ℓ =
      (∑ x : SpecIdx q', ∏ ℓ, specVec q' m L d x ℓ) + m ^ q' * (m - u) +
      (n' * m ^ (q' + 1) + R * m ^ q') := by
  rw [Finset.sum_range_add, Finset.sum_range_add, Finset.sum_range_one]
  have h1 : ∑ j ∈ Finset.range (nSpec q'), ∏ ℓ, layout q' m L d u R K j ℓ =
      ∑ x : SpecIdx q', ∏ ℓ, specVec q' m L d x ℓ := by
    rw [Finset.sum_range]
    simp only [layout, Fin.is_lt, dite_true]
    exact Equiv.sum_comp (Fintype.equivFin (SpecIdx q')).symm (fun x => ∏ ℓ, specVec q' m L d x ℓ)
  have h2 : ∏ ℓ, layout q' m L d u R K (nSpec q' + 0) ℓ = m ^ q' * (m - u) := by
    simp only [layout, Nat.add_zero, lt_irrefl, dite_false, ite_true]
    exact prod_absorber q' m u
  have h3 : ∀ k ∈ Finset.range n', ∏ ℓ, layout q' m L d u R K (nSpec q' + (1 + k)) ℓ =
      ∏ ℓ, distSideQ (q' + 1) m R K k ℓ := by
    intro k _
    have ha : ¬ (nSpec q' + (1 + k) < nSpec q') := by omega
    have hb : ¬ (nSpec q' + (1 + k) = nSpec q') := by omega
    simp only [layout, ha, hb, dite_false, ite_false,
      show nSpec q' + (1 + k) - nSpec q' - 1 = k by omega]
  rw [h1, h2, Finset.sum_congr rfl h3,
    Finset.sum_range (fun k => ∏ ℓ, distSideQ (q' + 1) m R K k ℓ),
    sum_prod_distSideQ (q' + 1) m R K n' (Nat.succ_pos q') hK hKn, Nat.add_sub_cancel]
  ring

/-- `n^η + B ≤ n` eventually, for `η < 1` and `n → ∞`. -/
theorem eventually_rpow_add_le {n : ℕ → ℕ} (hn : Tendsto n atTop atTop) {η : ℝ} (hη1 : η < 1)
    (B : ℝ) : ∀ᶠ N in atTop, (n N : ℝ) ^ η + B ≤ n N := by
  have hnR : Tendsto (fun N => (n N : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hn
  have h0 : Tendsto (fun N => (n N : ℝ) ^ (-(1 - η))) atTop (nhds 0) :=
    (tendsto_rpow_neg_atTop (by linarith)).comp hnR
  filter_upwards [h0.eventually (gt_mem_nhds (show (0 : ℝ) < 1 / 2 by norm_num)),
    hnR.eventually_ge_atTop (2 * B), hnR.eventually_ge_atTop 1] with N h1 h2 h3
  have hpos : (0 : ℝ) < n N := by linarith
  have e : (n N : ℝ) ^ η = (n N : ℝ) ^ (-(1 - η)) * n N := by
    rw [← Real.rpow_add_one hpos.ne']; congr 1; ring
  rw [e]
  nlinarith

/-- Grid half of lem:powers for general `q ≥ 1` (l.3854-3891), under the compatibility returned by
`powers_exponents` (`1 ≤ η + λ` for `p ≤ 3`, `β ≤ η + λ` for `p ≥ 4`). -/
theorem gridFamily (q : ℕ) (hq : 0 < q) (β η lam : ℝ) (hβ : 0 < β) (hη0 : 0 ≤ η) (hη1 : η < 1)
    (hlam : 0 < lam) (hcompat : 1 ≤ η + lam ∨ β ≤ η + lam) :
    ∃ (n m : ℕ → ℕ) (side : (N : ℕ) → Fin (n N) → Fin q → ℕ), IsGridFamily q β η lam n m side := by
  obtain ⟨q', rfl⟩ : ∃ q', q = q' + 1 := ⟨q - 1, by omega⟩
  obtain ⟨n, m, hequiv, hn, hm, hle, c, hc, hR⟩ := gridParams (q' + 1) hq β η lam hβ hcompat
  simp only [Nat.add_sub_cancel] at hR
  set s₀ : ℕ := nSpec q' with hs₀
  set A : ℕ := s₀ * 2 ^ (q' + 1) + 1 with hA
  let M : ℕ → ℕ := fun N => m N ^ q'
  let L : ℕ → ℕ := fun N => Nat.sqrt (2 * m N) + 1
  let R₀ : ℕ → ℕ := fun N => (N - n N * m N ^ (q' + 1)) % M N
  let R₁ : ℕ → ℕ := fun N => (N - n N * m N ^ (q' + 1)) / M N
  let B : ℕ → ℕ := fun N => specBase q' (m N) (L N)
  let r : ℕ → ℕ := fun N => (M N - B N % M N + R₀ N) % M N
  let d : ℕ → ℕ → ℕ := fun N e => r N / (2 * m N) ^ e % (2 * m N)
  let t : ℕ → ℕ := fun N => (B N + r N - s₀ * m N ^ (q' + 1)) / M N
  let u : ℕ → ℕ := fun N => t N - R₁ N
  let R' : ℕ → ℕ := fun N => R₁ N - t N
  let K : ℕ → ℕ := fun N => ⌈(n N : ℝ) ^ η⌉₊
  refine ⟨n, m, fun N i => layout q' (m N) (L N) (d N) (u N) (R' N) (K N) i.val, hequiv,
    c + 3 * A + s₀ + 6, ?_⟩
  filter_upwards [hm.eventually_ge_atTop (8 * A * A + 2 * A + 1), hle, hR,
    hn.eventually_ge_atTop 1, eventually_rpow_add_le hn hη1 ((s₀ : ℝ) + 2)]
    with N hmN hleN hRN hnN hnK
  -- basic sizes
  have hA1 : 1 ≤ A := by omega
  have hAL : A * L N < m N := mul_sqrt_lt A (m N) hmN
  have hL1 : 1 ≤ L N := by simp only [L]; omega
  have hLm : L N < m N := lt_of_le_of_lt (Nat.le_mul_of_pos_left _ hA1) hAL
  have hm1 : 1 ≤ m N := by omega
  have hMpos : 0 < M N := pow_pos hm1 _
  have hLL : 2 * m N < L N * L N := Nat.lt_succ_sqrt (2 * m N)
  have hdig : ∀ e, d N e < 2 * m N := fun e => Nat.mod_lt _ (by omega)
  have hcL : ∀ e b, digitC (L N) (d N e) b < L N := by
    intro e b
    cases b
    · exact Nat.mod_lt _ (by omega)
    · simp only [digitC, ite_true]
      exact (Nat.div_lt_iff_lt_mul (by omega)).2 (lt_trans (hdig e) hLL)
  have hcm : ∀ e b, digitC (L N) (d N e) b ≤ m N := fun e b => ((hcL e b).trans hLm).le
  -- the residue and the digits
  have hr : r N < M N := Nat.mod_lt _ hMpos
  have hr2 : r N < (2 * m N) ^ q' :=
    lt_of_lt_of_le hr (Nat.pow_le_pow_left (by omega) q')
  have hdsum : ∑ e ∈ Finset.range q', d N e * (2 * m N) ^ e = r N := by
    rw [sum_digits, Nat.mod_eq_of_lt hr2]
  have hV : ∑ x : SpecIdx q', ∏ ℓ, specVec q' (m N) (L N) (d N) x ℓ = B N + r N := by
    rw [sum_specVec q' (m N) (L N) (d N) hcm, hdsum]
  have hR₀ : R₀ N < M N := Nat.mod_lt _ hMpos
  have hVmod : (B N + r N) % M N = R₀ N := by
    have h1 : (B N + r N) % M N = (B N + (M N - B N % M N + R₀ N)) % M N := by
      simp only [r]; rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    have h2 : B N + (M N - B N % M N + R₀ N) = (R₀ N + M N) + M N * (B N / M N) := by
      have := Nat.div_add_mod (B N) (M N)
      have := Nat.mod_lt (B N) hMpos
      omega
    rw [h1, h2, Nat.add_mul_mod_self_left, Nat.add_mod_right, Nat.mod_eq_of_lt hR₀]
  -- size of the special volume
  have hBlo : s₀ * m N ^ (q' + 1) ≤ B N := by
    have := Finset.card_nsmul_le_sum (Finset.univ : Finset (SpecIdx q'))
      (fun x => m N * ∏ j, pertSide q' (m N) (L N) x.1.val x.2.1 x.2.2 j) (m N ^ (q' + 1)) (by
        intro x _
        rw [pow_succ, Nat.mul_comm]
        apply Nat.mul_le_mul_left
        have := Finset.pow_card_le_prod (Finset.univ : Finset (Fin q'))
          (fun j => pertSide q' (m N) (L N) x.1.val x.2.1 x.2.2 j) (m N) (by
            intro j _; simp only [pertSide]; split_ifs <;> omega)
        simpa using this)
    rw [Finset.card_univ, smul_eq_mul] at this
    exact this
  have hVhi : B N + r N ≤ s₀ * (m N + L N) ^ (q' + 1) := by
    rw [← hV]
    have := Finset.sum_le_card_nsmul (Finset.univ : Finset (SpecIdx q'))
      (fun x => ∏ ℓ, specVec q' (m N) (L N) (d N) x ℓ) ((m N + L N) ^ (q' + 1)) (by
        intro x _
        have := Finset.prod_le_pow_card (Finset.univ : Finset (Fin (q' + 1)))
          (fun ℓ => specVec q' (m N) (L N) (d N) x ℓ) (m N + L N) (by
            intro ℓ _; exact (specVec_bounds q' (m N) (L N) (d N) hL1 hcL x ℓ).2)
        simpa using this)
    rw [Finset.card_univ, smul_eq_mul] at this
    exact this
  have hpow := add_pow_le (m N) (L N) q' hLm.le
  set E := B N + r N - s₀ * m N ^ (q' + 1) with hEdef
  have hEeq : B N + r N = s₀ * m N ^ (q' + 1) + E := by omega
  have hEmod : E % M N = R₀ N := by
    have h1 : s₀ * m N ^ (q' + 1) = M N * (s₀ * m N) := by simp only [M]; ring
    rw [← hVmod, hEeq, h1, Nat.mul_add_mod]
  have hE : E = M N * t N + R₀ N := by
    have := Nat.div_add_mod E (M N)
    simp only [t]; rw [← hEdef, hEmod] at *; omega
  have hEle : E ≤ s₀ * 2 ^ (q' + 1) * L N * M N := by
    have h1 : s₀ * ((m N + L N) ^ (q' + 1) + L N * m N ^ q') ≤
        s₀ * (m N ^ (q' + 1) + 2 ^ (q' + 1) * L N * m N ^ q') := Nat.mul_le_mul_left _ hpow
    have h2 : s₀ * 2 ^ (q' + 1) * L N * M N = s₀ * (2 ^ (q' + 1) * L N * m N ^ q') := by
      simp only [M]; ring
    rw [h2]
    rw [Nat.mul_add, Nat.mul_add] at h1
    omega
  have ht : t N ≤ s₀ * 2 ^ (q' + 1) * L N := by
    simp only [t]; rw [← hEdef]
    exact Nat.div_le_of_le_mul (by rw [Nat.mul_comm]; exact hEle)
  have hu : u N ≤ t N := Nat.sub_le _ _
  have huL : u N ≤ s₀ * 2 ^ (q' + 1) * L N := hu.trans ht
  have hum : u N < m N := by
    have : s₀ * 2 ^ (q' + 1) * L N ≤ A * L N := Nat.mul_le_mul_right _ (by omega)
    omega
  have hR'le : R' N ≤ R₁ N := Nat.sub_le _ _
  -- the distribution block
  have hn1 : (1 : ℝ) ≤ (n N : ℝ) := by exact_mod_cast hnN
  have hnη : (1 : ℝ) ≤ (n N : ℝ) ^ η := Real.one_le_rpow hn1 hη0
  have hnl : (1 : ℝ) ≤ (n N : ℝ) ^ lam := Real.one_le_rpow hn1 hlam.le
  have hK0 : 0 < K N := Nat.ceil_pos.2 (by linarith)
  have hKreal : (n N : ℝ) ^ η ≤ (K N : ℝ) := Nat.le_ceil _
  have hKle : (K N : ℝ) ≤ (n N : ℝ) ^ η + 1 := (Nat.ceil_lt_add_one (by linarith)).le
  have hKn : s₀ + 1 + K N ≤ n N := by
    have : ((s₀ + 1 + K N : ℕ) : ℝ) ≤ (n N : ℝ) := by push_cast; linarith
    exact_mod_cast this
  set n' := n N - s₀ - 1 with hn'
  have hnsplit : n N = s₀ + (1 + n') := by omega
  have hKn' : K N ≤ n' := by omega
  have hside_pos : ∀ (j : ℕ) (ℓ : Fin (q' + 1)),
      0 < layout q' (m N) (L N) (d N) (u N) (R' N) (K N) j ℓ := by
    intro j ℓ
    rcases lt_trichotomy j s₀ with hj | hj | hj
    · rw [layout_spec _ _ _ _ _ _ _ _ hj]
      have := (specVec_bounds q' (m N) (L N) (d N) hL1 hcL
        ((Fintype.equivFin (SpecIdx q')).symm ⟨j, hj⟩) ℓ).1
      omega
    · rw [layout_abs _ _ _ _ _ _ _ _ hj]
      simp only [absorber]; split_ifs <;> omega
    · rw [layout_dist _ _ _ _ _ _ _ _ hj]
      simp only [distSideQ, distSide]
      split_ifs <;> first | exact hm1 | exact Nat.lt_of_lt_of_le hm1 (Nat.le_add_right _ _)
  refine ⟨fun i ℓ => hside_pos i.val ℓ, ?_,
    (Finset.univ : Finset (Fin (n N))).filter (fun i => i.val < s₀ + 1),
    (Finset.univ : Finset (Fin (n N))).filter (fun i => i.val < s₀ + 1 + K N), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- total cardinality
    rw [Fin.sum_univ_eq_sum_range (fun j => ∏ ℓ, layout q' (m N) (L N) (d N) (u N) (R' N) (K N) j ℓ),
      hnsplit, sum_layout q' (m N) (L N) (d N) (u N) (R' N) (K N) n' hK0 hKn', hV]
    have f1 : M N * R₁ N + R₀ N + n N * m N ^ (q' + 1) = N := by
      have := Nat.div_add_mod (N - n N * m N ^ (q' + 1)) (M N)
      simp only [R₁, R₀]; omega
    have f3 : m N ^ q' * (m N - u N) + m N ^ q' * u N = m N ^ q' * m N := by
      rw [← Nat.mul_add, Nat.sub_add_cancel hum.le]
    have f4 : R' N + t N = R₁ N + u N := by simp only [R', u]; omega
    have f6 : n N = s₀ + 1 + n' := by omega
    simp only [M] at f1 hE
    rw [hEeq, hE]
    have f1z : ((m N : ℤ) ^ q' * (R₁ N : ℤ) + (R₀ N : ℤ) + (n N : ℤ) * (m N : ℤ) ^ (q' + 1)) = N := by
      exact_mod_cast f1
    have f4z : (R' N : ℤ) + (t N : ℤ) = (R₁ N : ℤ) + (u N : ℤ) := by exact_mod_cast f4
    have f6z : (n N : ℤ) = (s₀ : ℤ) + 1 + (n' : ℤ) := by exact_mod_cast f6
    zify [hum.le]
    rw [f6z] at f1z
    linear_combination f1z + (m N : ℤ) ^ q' * f4z
  · intro i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
  · have hcard := card_filter_lt_le (n N) (s₀ + 1 + K N)
    have : ((((Finset.univ : Finset (Fin (n N))).filter (fun i => i.val < s₀ + 1 + K N)).card : ℕ)
        : ℝ) ≤ ((s₀ + 1 + K N : ℕ) : ℝ) := by exact_mod_cast hcard
    push_cast at this
    have hc0 : (0 : ℝ) ≤ c := hc
    have hs0 : (0 : ℝ) ≤ s₀ := Nat.cast_nonneg _
    have hA0 : (0 : ℝ) ≤ A := Nat.cast_nonneg _
    have hm1' : ((s₀ : ℝ) + 3) * (n N : ℝ) ^ η ≤ (c + 3 * A + s₀ + 6) * (n N : ℝ) ^ η :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    have hm2 : ((s₀ : ℝ) + 2) * 1 ≤ ((s₀ : ℝ) + 2) * (n N : ℝ) ^ η :=
      mul_le_mul_of_nonneg_left hnη (by positivity)
    linarith
  · have hcard := card_filter_lt_le (n N) (s₀ + 1)
    have : ((((Finset.univ : Finset (Fin (n N))).filter (fun i => i.val < s₀ + 1)).card : ℕ)
        : ℝ) ≤ ((s₀ + 1 : ℕ) : ℝ) := by exact_mod_cast hcard
    push_cast at this
    have hc0 : (0 : ℝ) ≤ c := hc
    have hA0 : (0 : ℝ) ≤ A := Nat.cast_nonneg _
    linarith
  · intro i hi ℓ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hi
    have hc' : ¬ (i.val - s₀ - 1 < K N) := by omega
    rw [layout_dist _ _ _ _ _ _ _ _ (show s₀ < i.val by omega)]
    simp only [distSideQ, distSide]
    split_ifs <;> rfl
  · intro i hi ℓ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
    have hsq : (1 : ℝ) ≤ Real.sqrt (m N : ℝ) := by
      rw [show (1 : ℝ) = Real.sqrt 1 from Real.sqrt_one.symm]
      exact Real.sqrt_le_sqrt (by exact_mod_cast hm1)
    have hL3 : ((L N : ℕ) : ℝ) ≤ 3 * Real.sqrt (m N : ℝ) := sqrtL_le (m N) hm1
    have hc0 : (0 : ℝ) ≤ c := hc
    have hs0 : (0 : ℝ) ≤ s₀ := Nat.cast_nonneg _
    have hAR : ((A : ℕ) : ℝ) = (s₀ : ℝ) * 2 ^ (q' + 1) + 1 := by simp only [hA]; push_cast; ring
    by_cases hlt : i.val < s₀
    · rw [layout_spec _ _ _ _ _ _ _ _ hlt]
      have hb := specVec_bounds q' (m N) (L N) (d N) hL1 hcL
        ((Fintype.equivFin (SpecIdx q')).symm ⟨i.val, hlt⟩) ℓ
      set v := specVec q' (m N) (L N) (d N) ((Fintype.equivFin (SpecIdx q')).symm ⟨i.val, hlt⟩) ℓ
        with hv
      have h1 : |(v : ℝ) - (m N : ℝ)| ≤ (L N : ℝ) := by
        rw [abs_le]; constructor
        · have : (m N : ℝ) + 1 ≤ (v : ℝ) + (L N : ℝ) := by exact_mod_cast hb.1
          linarith
        · have : (v : ℝ) ≤ (m N : ℝ) + (L N : ℝ) := by exact_mod_cast hb.2
          linarith
      have h2 : 3 * Real.sqrt (m N : ℝ) ≤ (c + 3 * A + s₀ + 6) * Real.sqrt (m N : ℝ) :=
        mul_le_mul_of_nonneg_right (by linarith) (Real.sqrt_nonneg _)
      linarith
    · have heq : i.val = s₀ := by omega
      rw [layout_abs _ _ _ _ _ _ _ _ heq]
      simp only [absorber]
      split_ifs
      · have h1 : |((m N - u N : ℕ) : ℝ) - (m N : ℝ)| = (u N : ℝ) := by
          rw [Nat.cast_sub hum.le]; simp [abs_of_nonneg]
        have h2 : (u N : ℝ) ≤ (s₀ : ℝ) * 2 ^ (q' + 1) * (L N : ℝ) := by exact_mod_cast huL
        have h3 : (0 : ℝ) ≤ (s₀ : ℝ) * 2 ^ (q' + 1) := by positivity
        have h4 : (s₀ : ℝ) * 2 ^ (q' + 1) * (L N : ℝ) ≤
            (s₀ : ℝ) * 2 ^ (q' + 1) * (3 * Real.sqrt (m N : ℝ)) := mul_le_mul_of_nonneg_left hL3 h3
        have h5 : (3 * ((s₀ : ℝ) * 2 ^ (q' + 1))) * Real.sqrt (m N : ℝ) ≤
            (c + 3 * A + s₀ + 6) * Real.sqrt (m N : ℝ) :=
          mul_le_mul_of_nonneg_right (by rw [hAR]; linarith) (Real.sqrt_nonneg _)
        rw [h1]
        linarith
      · simp only [sub_self, abs_zero]; positivity
  · intro i hi ℓ
    simp only [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hi
    rw [layout_dist _ _ _ _ _ _ _ _ (show s₀ < i.val by omega)]
    simp only [distSideQ]
    have hKpos : (0 : ℝ) < (K N : ℝ) := by exact_mod_cast hK0
    have hRK : (R' N : ℝ) / (K N : ℝ) ≤ c * (n N : ℝ) ^ lam := by
      rw [div_le_iff₀ hKpos]
      have h1 : (n N : ℝ) ^ (η + lam) = (n N : ℝ) ^ η * (n N : ℝ) ^ lam :=
        Real.rpow_add (by linarith) η lam
      have h2 : c * (n N : ℝ) ^ lam * (n N : ℝ) ^ η ≤ c * (n N : ℝ) ^ lam * (K N : ℝ) :=
        mul_le_mul_of_nonneg_left hKreal (by positivity)
      have h3' : (R' N : ℝ) ≤ (R₁ N : ℝ) := by exact_mod_cast hR'le
      have hR1 : (R₁ N : ℝ) ≤ c * (n N : ℝ) ^ (η + lam) := hRN
      calc (R' N : ℝ) ≤ c * ((n N : ℝ) ^ η * (n N : ℝ) ^ lam) := by rw [← h1]; linarith
        _ = c * (n N : ℝ) ^ lam * (n N : ℝ) ^ η := by ring
        _ ≤ _ := h2
    have hc0 : (0 : ℝ) ≤ c := hc
    have hA0 : (0 : ℝ) ≤ A := Nat.cast_nonneg _
    have hs0 : (0 : ℝ) ≤ s₀ := Nat.cast_nonneg _
    split_ifs
    · have := distSide_dev (m N) (R' N) (K N) (i.val - s₀ - 1)
      have h5 : (c + 1) * (n N : ℝ) ^ lam ≤ (c + 3 * A + s₀ + 6) * (n N : ℝ) ^ lam :=
        mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      have h6 : c * (n N : ℝ) ^ lam + 1 ≤ (c + 1) * (n N : ℝ) ^ lam := by linarith
      linarith
    · simp only [sub_self, abs_zero]; positivity

end KineticRiesz.Impl.LaneF

/-! ## Part 3: lem_powers -/

set_option autoImplicit false

public section

namespace KineticRiesz.Impl.LaneF

open KineticRiesz.LaneF

set_option linter.unusedVariables false in
/-- lem:powers (l.3803-3824). -/
theorem lem_powers (d q : ℕ) (s : ℝ) (hd : 2 ≤ d) (hs0 : 0 ≤ s) (hs : s < (d : ℝ) - 1)
    (hq0 : 0 < q) (hq : 2 * q ≤ d) (hp : 2 ≤ d - q)
    (horb : orbitExcess d q s < 1 / 4)
    (hextra : 4 ≤ d - q → ExtraCond (d - q) (orbitExcess d q s)) :
    ∃ β η lam A A' A'' R θ : ℝ,
      PowersCond (d - q) q s (orbitExcess d q s) β η lam A A' A'' R θ ∧
      ∃ (n m : ℕ → ℕ) (side : (N : ℕ) → Fin (n N) → Fin q → ℕ),
        IsGridFamily q β η lam n m side := by
  obtain ⟨β, η, lam, A, A', A'', R, θ, hP, h3, h4⟩ := powers_exponents d q s hq hp horb hextra
  have hcompat : 1 ≤ η + lam ∨ β ≤ η + lam := by
    rcases le_or_gt (d - q) 3 with h | h
    · exact Or.inl (h3 h)
    · exact Or.inr (h4 (by omega))
  exact ⟨β, η, lam, A, A', A'', R, θ, hP,
    gridFamily q hq0 β η lam hP.1 hP.2.1 hP.2.2.1 hP.2.2.2.1 hcompat⟩

end KineticRiesz.Impl.LaneF
