module

public import KineticRiesz.Impl.LaneC.ShiftsAdd
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# S2 (eq:good): the large-`N` inequalities of the assembly (l.1939-1956)

"`exp((-N^{-δ/3} + CH²)/B)` … Decrease `δ` so that `H² = o(N^{-δ/3})`" and "A polynomial grid
therefore suffices … for any fixed large `D₀`": a polynomial number of Chernoff events, each of
probability `exp(-c N^β / (1 + log N))`, is `O(N^{-D})`.
-/

set_option autoImplicit false

public section
noncomputable section

namespace KineticRiesz.Impl.LaneC.ShiftsAux

open Filter Topology

/-- `c (A log N + 1) N^{-ε} ≤ 1` eventually. -/
theorem ev_S (A c : ℝ) (hA : 0 ≤ A) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, c * (A * Real.log N + 1) * (N : ℝ) ^ (-ε) ≤ 1 := by
  obtain ⟨N₀, h⟩ := eventually_log_mul_rpow_le (|c| * (A + 1)) hε
  filter_upwards [eventually_atTop.2 ⟨N₀, h⟩, eventually_ge_atTop 1] with N hN hN1
  have hN1' : (1 : ℝ) ≤ N := by exact_mod_cast hN1
  have hL : 0 ≤ Real.log N := Real.log_nonneg hN1'
  have hp : 0 ≤ (N : ℝ) ^ (-ε) := Real.rpow_nonneg (by linarith) _
  have hS : A * Real.log N + 1 ≤ (A + 1) * (1 + Real.log N) := by nlinarith
  have hS0 : 0 ≤ A * Real.log N + 1 := by positivity
  calc c * (A * Real.log N + 1) * (N : ℝ) ^ (-ε) ≤ |c| * ((A + 1) * (1 + Real.log N)) * (N : ℝ) ^ (-ε) := by
        refine mul_le_mul_of_nonneg_right ?_ hp
        exact mul_le_mul (le_abs_self c) hS hS0 (abs_nonneg c)
    _ = |c| * (A + 1) * (1 + Real.log N) * (N : ℝ) ^ (-ε) := by ring
    _ ≤ 1 := hN

/-- A polynomial number of events of probability `exp(-c N^β/(1+log N))` is `≤ N^{-D}/2`. -/
theorem ev_exp_poly {c β q : ℝ} (D : ℝ) (hc : 0 < c) (hβ : 0 < β) (hq : 0 ≤ q) (k : ℕ) :
    ∀ᶠ N : ℕ in atTop, (N : ℝ) * (2 * (N : ℝ) ^ q + 3) ^ k *
      Real.exp (-(c * (N : ℝ) ^ β / (1 + Real.log N))) ≤ (N : ℝ) ^ (-D) / 2 := by
  set c' := c / (1 + 2 / β) with hc'
  have hc'0 : 0 < c' := by positivity
  set E : ℝ := 1 + k * q + D with hE
  have ht : Tendsto (fun N : ℕ => ((N : ℝ) ^ (β / 2)) ^ (2 * E / β) *
      Real.exp (-c' * (N : ℝ) ^ (β / 2))) atTop (𝓝 0) :=
    (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (2 * E / β) c' hc'0).comp
      ((tendsto_rpow_atTop (half_pos hβ)).comp tendsto_natCast_atTop_atTop)
  have h5 : (0 : ℝ) < 1 / (2 * 5 ^ k) := by positivity
  filter_upwards [ht.eventually (gt_mem_nhds h5), eventually_ge_atTop 1] with N hN hN1
  have hn1 : (1 : ℝ) ≤ N := by exact_mod_cast hN1
  have hn0 : (0 : ℝ) < N := by linarith
  set n : ℝ := (N : ℝ) with hn
  have hy : 1 ≤ n ^ (β / 2) := Real.one_le_rpow hn1 (by linarith)
  have hL : 0 ≤ Real.log n := Real.log_nonneg hn1
  -- polynomial part
  have hq1 : 1 ≤ n ^ q := Real.one_le_rpow hn1 hq
  have hpoly : (2 * n ^ q + 3) ^ k ≤ 5 ^ k * n ^ ((k : ℝ) * q) := by
    calc (2 * n ^ q + 3) ^ k ≤ (5 * n ^ q) ^ k := pow_le_pow_left₀ (by positivity) (by linarith) k
      _ = 5 ^ k * n ^ ((k : ℝ) * q) := by
          rw [mul_pow, ← Real.rpow_natCast (n ^ q), ← Real.rpow_mul hn0.le, mul_comm q]
  -- exponent part
  have hlog : 1 + Real.log n ≤ (1 + 2 / β) * n ^ (β / 2) := by
    have h1 := Real.log_le_rpow_div hn0.le (half_pos hβ)
    have : n ^ (β / 2) / (β / 2) = 2 / β * n ^ (β / 2) := by field_simp
    nlinarith
  have hsplit : n ^ β = n ^ (β / 2) * n ^ (β / 2) := by
    rw [← Real.rpow_add hn0]; ring_nf
  have hexp : Real.exp (-(c * n ^ β / (1 + Real.log n))) ≤ Real.exp (-c' * n ^ (β / 2)) := by
    refine Real.exp_le_exp.2 ?_
    have h1 : c' * n ^ (β / 2) ≤ c * n ^ β / (1 + Real.log n) := by
      rw [le_div_iff₀ (by linarith), hsplit, hc']
      have hb : 0 < 1 + 2 / β := by positivity
      rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_le_iff₀ hb]
      have : 0 ≤ c * n ^ (β / 2) := by positivity
      nlinarith [mul_le_mul_of_nonneg_left hlog this]
    linarith
  have hyE : (n ^ (β / 2)) ^ (2 * E / β) = n ^ E := by
    rw [← Real.rpow_mul hn0.le]; congr 1; field_simp
  rw [hyE] at hN
  have hnE : n * n ^ ((k : ℝ) * q) = n ^ E * n ^ (-D) := by
    rw [← Real.rpow_add hn0, hE, show 1 + (k : ℝ) * q + D + -D = 1 + k * q by ring,
      Real.rpow_add hn0, Real.rpow_one]
  have hpos : 0 ≤ Real.exp (-(c * n ^ β / (1 + Real.log n))) := (Real.exp_pos _).le
  have hD : 0 < n ^ (-D) := Real.rpow_pos_of_pos hn0 _
  calc n * (2 * n ^ q + 3) ^ k * Real.exp (-(c * n ^ β / (1 + Real.log n)))
      ≤ n * (5 ^ k * n ^ ((k : ℝ) * q)) * Real.exp (-c' * n ^ (β / 2)) := by
        gcongr
    _ = 5 ^ k * n ^ (-D) * (n ^ E * Real.exp (-c' * n ^ (β / 2))) := by
        rw [show n * (5 ^ k * n ^ ((k : ℝ) * q)) = 5 ^ k * (n * n ^ ((k : ℝ) * q)) by ring, hnE]
        ring
    _ ≤ 5 ^ k * n ^ (-D) * (1 / (2 * 5 ^ k)) := by
        gcongr
    _ = n ^ (-D) / 2 := by field_simp

/-- `c (1 + log N) N^{-ε} ≤ 1` eventually. -/
theorem ev_L (c : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, c * (1 + Real.log N) * (N : ℝ) ^ (-ε) ≤ 1 := by
  obtain ⟨N₀, h⟩ := eventually_log_mul_rpow_le c hε
  exact eventually_atTop.2 ⟨N₀, h⟩

theorem rpow_split {n : ℝ} (hn : 0 < n) (a b : ℝ) : n ^ (-(a + b)) = n ^ (-a) * n ^ (-b) := by
  rw [← Real.rpow_add hn]; ring_nf

/-- From `c S N^{-(ε)} ≤ 1` (with `ε = e - δ/4`) to `c' S N^{-e} ≤ N^{-δ/4}/k`. -/
theorem ev_frac (A c : ℝ) (hA : 0 ≤ A) {e ε : ℝ} (heε : 0 < e - ε) (k : ℝ) (hk : 0 < k) :
    ∀ᶠ N : ℕ in atTop, c * (A * Real.log N + 1) * (N : ℝ) ^ (-e) ≤ (N : ℝ) ^ (-ε) / k := by
  filter_upwards [ev_S A (k * c) hA heε, eventually_ge_atTop 1] with N h hN1
  have hn1 : (1 : ℝ) ≤ N := by exact_mod_cast hN1
  have hn0 : (0 : ℝ) < N := by linarith
  have e1 : (N : ℝ) ^ (-e) = (N : ℝ) ^ (-ε) * (N : ℝ) ^ (-(e - ε)) := by
    rw [← Real.rpow_add hn0]; ring_nf
  have p : 0 < (N : ℝ) ^ (-ε) := Real.rpow_pos_of_pos hn0 _
  rw [e1, le_div_iff₀ hk]
  have : k * c * (A * Real.log N + 1) * (N : ℝ) ^ (-(e - ε)) * (N : ℝ) ^ (-ε) ≤ 1 * (N : ℝ) ^ (-ε) :=
    mul_le_mul_of_nonneg_right h p.le
  linarith

/-- **The large-`N` inequalities of the S2 assembly.** `S = A log N + 1` bounds the number of scales;
`a₁, a₂` are the grid exponents (`R = N^{a₁}`, `η = N^{-a₂}`). -/
theorem good_asym {δ κ D A CJ Cm cf cl Rmin a₁ a₂ : ℝ} (d : ℕ) (hδ : 0 < δ) (hδ1 : δ < 1)
    (hκ : 0 < κ) (hA : 0 ≤ A) (hCJ : 0 < CJ) (hCm : 0 ≤ Cm) (hcf : 0 ≤ cf) (hcl : 0 ≤ cl)
    (ha₁ : 0 < a₁) (ha₂ : 0 ≤ a₂) :
    ∀ᶠ N : ℕ in atTop,
      Rmin ≤ (N : ℝ) ^ a₁ ∧
      2 * (N : ℝ) ^ (-(δ / 3) - κ) + cf * (A * Real.log N + 1) * (N : ℝ) ^ (-(3 : ℝ)) ≤
        (N : ℝ) ^ (-(δ / 4)) ∧
      (N : ℝ) ^ (-(δ / 4)) / 2 + CJ * (1 + Real.log N) * (N : ℝ) ^ (-δ) +
        cl * (A * Real.log N + 1) * (N : ℝ) ^ (-(3 : ℝ)) ≤ (N : ℝ) ^ (-(δ / 4)) ∧
      4 * Cm * (N : ℝ) ^ (-(δ / 3) - κ) ≤ (N : ℝ) ^ (-(δ / 4)) / 4 ∧
      1 / 2 + 2 * (A * Real.log N + 1) * (N : ℝ) ^ (-δ - κ) +
        cl * (A * Real.log N + 1) * (N : ℝ) ^ (-(3 : ℝ)) ≤ 1 ∧
      4 * Cm * (A * Real.log N + 1) * (N : ℝ) ^ (-κ) ≤ 1 / 4 ∧
      (N : ℝ) * (2 * (N : ℝ) ^ (a₁ + a₂) + 3) ^ (2 * d) *
        Real.exp (-((N : ℝ) ^ (-(δ / 4)) / 4) / (CJ * (1 + Real.log N) * (N : ℝ) ^ (-δ))) ≤
          (N : ℝ) ^ (-D) / 2 ∧
      (N : ℝ) * (2 * (N : ℝ) ^ (a₁ + a₂) + 3) ^ (2 * d) *
        Real.exp (-(1 / 4) / (2 * (A * Real.log N + 1) * (N : ℝ) ^ (-δ - κ))) ≤
          (N : ℝ) ^ (-D) / 2 := by
  have hR : ∀ᶠ N : ℕ in atTop, Rmin ≤ (N : ℝ) ^ a₁ :=
    ((tendsto_rpow_atTop ha₁).comp tendsto_natCast_atTop_atTop).eventually (eventually_ge_atTop Rmin)
  -- the S-free terms are the `A = 0` case of `ev_frac`
  have f1 := ev_frac 0 2 le_rfl (e := δ / 3 + κ) (ε := δ / 4) (by linarith) 2 two_pos
  have f2 := ev_frac A cf hA (e := 3) (ε := δ / 4) (by linarith) 2 two_pos
  have f3 := ev_frac 1 CJ zero_le_one (e := δ) (ε := δ / 4) (by linarith) 4 four_pos
  have f4 := ev_frac A cl hA (e := 3) (ε := δ / 4) (by linarith) 4 four_pos
  have f5 := ev_frac 0 (4 * Cm) le_rfl (e := δ / 3 + κ) (ε := δ / 4) (by linarith) 4 four_pos
  have f6 := ev_S A 8 hA (by positivity : 0 < δ + κ)
  have f7 := ev_S A (4 * cl) hA (by norm_num : (0 : ℝ) < 3)
  have f8 := ev_S A (16 * Cm) hA hκ
  have x1 := ev_exp_poly (c := 1 / (4 * CJ)) (β := 3 * δ / 4) (q := a₁ + a₂) D (by positivity)
    (by positivity) (by linarith) (2 * d)
  have x2 := ev_exp_poly (c := 1 / (8 * (A + 1))) (β := δ + κ) (q := a₁ + a₂) D (by positivity)
    (by positivity) (by linarith) (2 * d)
  filter_upwards [hR, f1, f2, f3, f4, f5, f6, f7, f8, x1, x2, eventually_ge_atTop 1] with
    N hR f1 f2 f3 f4 f5 f6 f7 f8 x1 x2 hN1
  have hn1 : (1 : ℝ) ≤ N := by exact_mod_cast hN1
  have hn0 : (0 : ℝ) < N := by linarith
  have hL : 0 ≤ Real.log N := Real.log_nonneg hn1
  have ek : (N : ℝ) ^ (-(δ / 3) - κ) = (N : ℝ) ^ (-(δ / 3 + κ)) := by ring_nf
  have e1 : (1 : ℝ) * Real.log N + 1 = 1 + Real.log N := by ring
  have e0 : (0 : ℝ) * Real.log N + 1 = 1 := by ring
  rw [e0, mul_one] at f1 f5
  rw [e1] at f3
  have hp3 : 0 ≤ (N : ℝ) ^ (-(3 : ℝ)) := Real.rpow_nonneg hn0.le _
  refine ⟨hR, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [ek]; linarith
  · linarith
  · rw [ek]; linarith
  · have ek2 : (N : ℝ) ^ (-δ - κ) = (N : ℝ) ^ (-(δ + κ)) := by ring_nf
    rw [ek2]; linarith
  · linarith
  · -- F7
    refine le_trans ?_ x1
    gcongr
    have e : (N : ℝ) ^ (-δ) * (N : ℝ) ^ (3 * δ / 4) = (N : ℝ) ^ (-(δ / 4)) := by
      rw [← Real.rpow_add hn0]; ring_nf
    have hp : 0 < (N : ℝ) ^ (-δ) := Real.rpow_pos_of_pos hn0 _
    have hL1 : 0 < 1 + Real.log N := by linarith
    rw [← e]
    apply le_of_eq
    field_simp
  · -- F8
    refine le_trans ?_ x2
    gcongr
    have e : (N : ℝ) ^ (-δ - κ) * (N : ℝ) ^ (δ + κ) = 1 := by
      rw [← Real.rpow_add hn0, show -δ - κ + (δ + κ) = 0 by ring, Real.rpow_zero]
    have hp : 0 < (N : ℝ) ^ (-δ - κ) := Real.rpow_pos_of_pos hn0 _
    have hp2 : 0 < (N : ℝ) ^ (δ + κ) := Real.rpow_pos_of_pos hn0 _
    have hL1 : 0 < 1 + Real.log N := by linarith
    have hSA : A * Real.log N + 1 ≤ (A + 1) * (1 + Real.log N) := by nlinarith
    have hS0 : 0 < A * Real.log N + 1 := by positivity
    have hinv : (N : ℝ) ^ (-δ - κ) = ((N : ℝ) ^ (δ + κ))⁻¹ := by
      rw [show -δ - κ = -(δ + κ) by ring, Real.rpow_neg hn0.le]
    rw [hinv, neg_div, neg_le_neg_iff]
    set y := (N : ℝ) ^ (δ + κ)
    set S := A * Real.log N + 1
    have key : 1 / 4 / (2 * S * y⁻¹) = y / (8 * S) := by field_simp; ring
    rw [key, div_le_div_iff₀ hL1 (by positivity)]
    have k2 : 1 / (8 * (A + 1)) * y * (8 * S) = y * S / (A + 1) := by field_simp
    rw [k2, div_le_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left hSA hp2.le]

end KineticRiesz.Impl.LaneC.ShiftsAux
