import Mathlib
import TerminalFieldCoulomb.Hierarchy.BarrierIntegrable

/-!
# From the absorbed `L^q` identity to the barrier hypothesis (A43(b),(c); nodes
`cmp_norm_ineq`, `cmp_barrier`, `lem_comparison`, the corresponding source passage)

Scalar composition layer. At a time `u` and level `k`, the output of `lq_rhs_le`
(`R ≤ (c_β + c_p/2)M^q + ((q−1)/(2ν) + 1/2)M^{q−2}∑ℓᵢ² + M^{q−1}σ`), the Minkowski split
`ℓᵢ ≤ aᵢ + 2bM` (`|Cᵢ| ≤ 2bH_k`), and the eq:allflux norm bounds
`aᵢ ≤ C_J κ M_{k+1}`, `σ ≤ C_{S1} k κ A₁ M_{k+1} + N C_{S2} κ D M_{k+2} + 2N b D M_{k+1}`
give the a.e. hypothesis `hbd` of `barrier_descending(_int)` with one constant
`C = max(C_d, 2C_J², C_{S1}, C_{S2}, 2)` (A43(c): `c₀ + 8k ≤ C_d k`, and `2(q/ν)∑aᵢ²` becomes
`2C_J² k (q/ν) κ² M_{k+1}²/M_k`).

* `normineq_const`, `le_normineq_const`: the constant.
* `hbd_of_flux_norms`: the pointwise-in-time composition.
* `LqAbsorbedData`: the per-level, per-time data (the `lq_rhs_le` conclusion with the flux norms
  bounded as in eq:allflux); a `Prop`-valued abbreviation of the hypothesis consumed below.
* `eq_barrier_of_absorbed`, `eq_ordinary_of_absorbed`: eq:barrier and eq:ordinary from the
  integrated identity `N_k(s) = N_k(0) + ∫₀ˢ q R_k` at every level `k ≤ N` and the absorbed data.
  Levels `k = N − 1, N` (edge levels, A43(b)) need no separate treatment: the data there are the
  same inequalities with `M_{N+1} = M_{N+2} = 0` (`htop`).
-/

namespace TerminalFieldCoulomb.Hierarchy

open Set Filter Topology MeasureTheory

/-- The single constant of eq:normineq assembled from the pieces. -/
noncomputable def normineq_const (Cd CJ CS1 CS2 : ℝ) : ℝ :=
  max (max Cd (2 * CJ ^ 2)) (max CS1 (max CS2 2))

theorem le_normineq_const (Cd CJ CS1 CS2 : ℝ) :
    Cd ≤ normineq_const Cd CJ CS1 CS2 ∧ 2 * CJ ^ 2 ≤ normineq_const Cd CJ CS1 CS2 ∧
      CS1 ≤ normineq_const Cd CJ CS1 CS2 ∧ CS2 ≤ normineq_const Cd CJ CS1 CS2 ∧
      2 ≤ normineq_const Cd CJ CS1 CS2 := by
  unfold normineq_const
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
  simp only [le_max_iff, le_refl, true_or, or_true]

theorem normineq_const_nonneg (Cd CJ CS1 CS2 : ℝ) : 0 ≤ normineq_const Cd CJ CS1 CS2 :=
  le_trans (by norm_num) (le_normineq_const Cd CJ CS1 CS2).2.2.2.2

/-- **Pointwise composition** (the corresponding source passage, eq:allflux, eq:normineq): the bound of `lq_rhs_le`,
`ℓᵢ ≤ aᵢ + 2bM`, `0 ≤ aᵢ ≤ C_J κ M₁`, `c_β + c_p/2 + 8k ≤ C_d k`,
`σ ≤ C_{S1} k κ A₁ M₁ + N C_{S2} κ D M₂ + 2N b D M₁`, `ν ≤ 1`, `q b² ≤ ν` give
`qR ≤ q M^{q−1}(C k M + C k (q/ν) κ² M₁²/M + C k κ A₁ M₁ + C N D (κ M₂ + b M₁))`. -/
theorem hbd_of_flux_norms {k N : ℕ} {q ν b M R cβ cp σ κ A1 D M1 M2 Cd CJ CS1 CS2 : ℝ}
    (ℓ a : Fin k → ℝ) (hM : 0 < M) (hq : 2 ≤ q) (hν : 0 < ν) (hν1 : ν ≤ 1)
    (hqb : q * b ^ 2 ≤ ν) (hb : 0 ≤ b) (hκ : 0 ≤ κ) (hA1 : 0 ≤ A1) (hD : 0 ≤ D) (hM1 : 0 ≤ M1)
    (hM2 : 0 ≤ M2)
    (hℓ0 : ∀ i, 0 ≤ ℓ i) (hℓ : ∀ i, ℓ i ≤ a i + 2 * b * M)
    (ha0 : ∀ i, 0 ≤ a i) (ha : ∀ i, a i ≤ CJ * κ * M1)
    (hR : R ≤ (cβ + cp / 2) * M ^ q + ((q - 1) / (2 * ν) + 1 / 2) * M ^ (q - 2) * ∑ i, ℓ i ^ 2 +
      M ^ (q - 1) * σ)
    (hcd : cβ + cp / 2 + 8 * k ≤ Cd * k)
    (hσ : σ ≤ CS1 * k * κ * A1 * M1 + N * CS2 * κ * D * M2 + 2 * N * b * D * M1) :
    q * R ≤ q * M ^ (q - 1) *
      (normineq_const Cd CJ CS1 CS2 * k * M +
        normineq_const Cd CJ CS1 CS2 * k * (q / ν) * κ ^ 2 * M1 ^ 2 / M +
        normineq_const Cd CJ CS1 CS2 * k * κ * A1 * M1 +
        normineq_const Cd CJ CS1 CS2 * N * D * (κ * M2 + b * M1)) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := le_normineq_const Cd CJ CS1 CS2
  set C := normineq_const Cd CJ CS1 CS2
  have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hN : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have hq0 : 0 ≤ q := by linarith
  have habs := rhs_le_absorbed ℓ a hM hq hν hν1 hqb hℓ0 hℓ hR
  have hsum : ∑ i, a i ^ 2 ≤ k * (CJ * κ * M1) ^ 2 := by
    have := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) =>
      pow_le_pow_left₀ (ha0 i) (ha i) 2
    simpa using this
  have hQ : 0 ≤ q / ν := by positivity
  have t1 : (cβ + cp / 2 + 8 * k) * M ≤ C * k * M :=
    mul_le_mul_of_nonneg_right (hcd.trans (mul_le_mul_of_nonneg_right h1 hk)) hM.le
  have t2 : 2 * (q / ν) * (∑ i, a i ^ 2) / M ≤ C * k * (q / ν) * κ ^ 2 * M1 ^ 2 / M := by
    rw [div_le_div_iff_of_pos_right hM]
    have e : 2 * (q / ν) * (k * (CJ * κ * M1) ^ 2) = (2 * CJ ^ 2) * (k * (q / ν) * κ ^ 2 * M1 ^ 2) := by
      ring
    have hx : 0 ≤ k * (q / ν) * κ ^ 2 * M1 ^ 2 := by positivity
    calc 2 * (q / ν) * (∑ i, a i ^ 2) ≤ 2 * (q / ν) * (k * (CJ * κ * M1) ^ 2) :=
          mul_le_mul_of_nonneg_left hsum (by positivity)
      _ = (2 * CJ ^ 2) * (k * (q / ν) * κ ^ 2 * M1 ^ 2) := e
      _ ≤ C * (k * (q / ν) * κ ^ 2 * M1 ^ 2) := mul_le_mul_of_nonneg_right h2 hx
      _ = C * k * (q / ν) * κ ^ 2 * M1 ^ 2 := by ring
  have t3 : σ ≤ C * k * κ * A1 * M1 + C * N * D * (κ * M2 + b * M1) := by
    have e1 := mul_le_mul_of_nonneg_right h3 (by positivity : 0 ≤ k * κ * A1 * M1)
    have e2 := mul_le_mul_of_nonneg_right h4 (by positivity : 0 ≤ N * κ * D * M2)
    have e3 := mul_le_mul_of_nonneg_right h5 (by positivity : 0 ≤ N * b * D * M1)
    have r1 : CS1 * k * κ * A1 * M1 = CS1 * (k * κ * A1 * M1) := by ring
    have r2 : N * CS2 * κ * D * M2 = CS2 * (N * κ * D * M2) := by ring
    have r3 : 2 * N * b * D * M1 = 2 * (N * b * D * M1) := by ring
    have r4 : C * k * κ * A1 * M1 + C * N * D * (κ * M2 + b * M1) =
        C * (k * κ * A1 * M1) + C * (N * κ * D * M2) + C * (N * b * D * M1) := by ring
    linarith
  have hMq : 0 ≤ M ^ (q - 1) := Real.rpow_nonneg hM.le _
  have hin : (cβ + cp / 2 + 8 * k) * M + 2 * (q / ν) * (∑ i, a i ^ 2) / M + σ ≤
      C * k * M + C * k * (q / ν) * κ ^ 2 * M1 ^ 2 / M + C * k * κ * A1 * M1 +
        C * N * D * (κ * M2 + b * M1) := by linarith
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (habs.trans (mul_le_mul_of_nonneg_left hin hMq)) hq0

/-- **The absorbed `L^q` data at level `k` and time `u`** (the corresponding source passage): there are
`R` (the right side of the `L^q` identity, `g_k(u) = qR`), the weight constants `c_β, c_p`, the
flux norms `ℓᵢ = ‖Lᵢ‖_q`, `aᵢ`, and `σ = ‖S‖_q` with the conclusion of `lq_rhs_le` at
`M = M_k(u)`, the split `ℓᵢ ≤ aᵢ + 2b(u)M`, and eq:allflux in the form
`aᵢ ≤ C_J κ M_{k+1}`, `σ ≤ C_{S1} k κ A₁ M_{k+1} + N C_{S2} κ D M_{k+2} + 2N b D M_{k+1}`. -/
def LqAbsorbedData (k N : ℕ) (q ν κ Cd CJ CS1 CS2 bu A1u Du gu Mk Mk1 Mk2 : ℝ) : Prop :=
  ∃ (R cβ cp σ : ℝ) (ℓ a : Fin k → ℝ), gu = q * R ∧
    R ≤ (cβ + cp / 2) * Mk ^ q + ((q - 1) / (2 * ν) + 1 / 2) * Mk ^ (q - 2) * ∑ i, ℓ i ^ 2 +
      Mk ^ (q - 1) * σ ∧
    (∀ i, 0 ≤ ℓ i ∧ ℓ i ≤ a i + 2 * bu * Mk) ∧ (∀ i, 0 ≤ a i ∧ a i ≤ CJ * κ * Mk1) ∧
    cβ + cp / 2 + 8 * k ≤ Cd * k ∧
    σ ≤ CS1 * k * κ * A1u * Mk1 + N * CS2 * κ * Du * Mk2 + 2 * N * bu * Du * Mk1

/-- **eq:barrier from the integrated `L^q` identity and the absorbed data** (the corresponding source passage). The
hypotheses `hNc`, `hgi`, `hrep` are the time-integrated `L^q` identity
`N_k(s) = N_k(0) + ∫₀ˢ g_k`, `g_k = qR_k` at every level `k ≤ N`; `hdat` is the absorbed bound at
a.e. time where `N_k > 0`. With `C = normineq_const C_d C_J C_{S1} C_{S2}`, `Q = q/ν`,
`B_* = barB C₀ C T`, the smallness `C Q κ² B_*² + C κ A₁ B_* ≤ 1` and `C(B_* + B_*²) ≤ C_*`:
`M_k(s) ≤ 2e^{16R} B_*^k exp(C_* N ∫₀ˢ D(κ + b))` for `k ≤ N`, `s ∈ [0, t]`. -/
theorem eq_barrier_of_absorbed {q ν t T κ Cs C0 R Cd CJ CS1 CS2 : ℝ} {N : ℕ} {Nf g : ℕ → ℝ → ℝ}
    {D A1 b : ℝ → ℝ} (hq : 2 ≤ q) (hν : 0 < ν) (hν1 : ν ≤ 1) (hκ : 0 ≤ κ) (hC0 : 0 ≤ C0)
    (hCs0 : 0 ≤ Cs) (ht : 0 ≤ t) (htT : t ≤ T)
    (hDi : IntervalIntegrable D volume 0 t) (hb : Continuous b) (hD0 : ∀ s, 0 ≤ D s)
    (hb0 : ∀ s, 0 ≤ b s) (hqb : ∀ s ∈ Icc 0 t, q * b s ^ 2 ≤ ν)
    (hA0 : ∀ s ∈ Icc 0 t, 0 ≤ A1 s)
    (hnn : ∀ j, ∀ s ∈ Icc 0 t, 0 ≤ Nf j s) (htop : ∀ j, N < j → ∀ s ∈ Icc 0 t, Nf j s = 0)
    (hNc : ∀ k ≤ N, ContinuousOn (Nf k) (Icc 0 t))
    (hgi : ∀ k ≤ N, IntervalIntegrable (g k) volume 0 t)
    (hrep : ∀ k ≤ N, ∀ s ∈ Icc 0 t, Nf k s = Nf k 0 + ∫ u in (0 : ℝ)..s, g k u)
    (hdat : ∀ k ≤ N, ∀ᵐ u, u ∈ Ioc 0 t → 0 < Nf k u →
      LqAbsorbedData k N q ν κ Cd CJ CS1 CS2 (b u) (A1 u) (D u) (g k u) (Nf k u ^ (1 / q))
        (Nf (k + 1) u ^ (1 / q)) (Nf (k + 2) u ^ (1 / q)))
    (hinit : ∀ k ≤ N, Nf k 0 ^ (1 / q) ≤ 2 * C0 ^ k * Real.exp (16 * R))
    (hsmall : ∀ s ∈ Icc 0 t,
      normineq_const Cd CJ CS1 CS2 * (q / ν) * κ ^ 2 *
          barB C0 (normineq_const Cd CJ CS1 CS2) T ^ 2 +
        normineq_const Cd CJ CS1 CS2 * κ * A1 s * barB C0 (normineq_const Cd CJ CS1 CS2) T ≤ 1)
    (hCs : normineq_const Cd CJ CS1 CS2 * (barB C0 (normineq_const Cd CJ CS1 CS2) T +
      barB C0 (normineq_const Cd CJ CS1 CS2) T ^ 2) ≤ Cs) :
    ∀ k ≤ N, ∀ s ∈ Icc 0 t, Nf k s ^ (1 / q) ≤
      2 * Real.exp (16 * R) * barB C0 (normineq_const Cd CJ CS1 CS2) T ^ k *
        Real.exp (Cs * N * ∫ u in (0 : ℝ)..s, D u * (κ + b u)) := by
  refine eq_barrier_of_integrated_int (by linarith) (normineq_const_nonneg _ _ _ _)
    (by positivity : 0 ≤ q / ν) hκ hC0 hCs0 ht htT hDi hb hD0 hb0 hA0 hnn htop hNc hgi hrep
    (fun k hk => ?_) hinit hsmall hCs
  filter_upwards [hdat k hk] with u hu huI hpos
  obtain ⟨Rr, cβ, cp, σ, ℓ, a, hg, hR, hℓ, ha, hcd, hσ⟩ := hu huI hpos
  have hu0 : u ∈ Icc 0 t := ⟨huI.1.le, huI.2⟩
  rw [hg]
  exact hbd_of_flux_norms ℓ a (Real.rpow_pos_of_pos hpos _) hq hν hν1 (hqb u hu0) (hb0 u) hκ
    (hA0 u hu0) (hD0 u) (Real.rpow_nonneg (hnn _ u hu0) _) (Real.rpow_nonneg (hnn _ u hu0) _)
    (fun i => (hℓ i).1) (fun i => (hℓ i).2) (fun i => (ha i).1) (fun i => (ha i).2) hR hcd hσ

/-- **eq:ordinary from the integrated `L^q` identity and the absorbed data** (`w = 1`, the corresponding source passage): for
`w = 1` the sources vanish (`σ ≤ 0`), and the data at levels `1 ≤ k ≤ N` give
`M_k(s) ≤ 2B_*^k(1+2R/k)^{8k}` under `C Q κ² (B_*(1+2R)^8)² ≤ 1`. -/
theorem eq_ordinary_of_absorbed {q ν t T κ C0 R Cd CJ : ℝ} {N : ℕ} {Nf g : ℕ → ℝ → ℝ}
    {b : ℝ → ℝ} (hq : 2 ≤ q) (hν : 0 < ν) (hν1 : ν ≤ 1) (hκ : 0 ≤ κ) (hC0 : 0 ≤ C0)
    (hR : 0 ≤ R) (ht : 0 ≤ t) (htT : t ≤ T) (hb0 : ∀ s, 0 ≤ b s)
    (hqb : ∀ s ∈ Icc 0 t, q * b s ^ 2 ≤ ν)
    (hnn : ∀ j, ∀ s ∈ Icc 0 t, 0 ≤ Nf j s) (htop : ∀ j, N < j → ∀ s ∈ Icc 0 t, Nf j s = 0)
    (hNc : ∀ k, 1 ≤ k → k ≤ N → ContinuousOn (Nf k) (Icc 0 t))
    (hgi : ∀ k, 1 ≤ k → k ≤ N → IntervalIntegrable (g k) volume 0 t)
    (hrep : ∀ k, 1 ≤ k → k ≤ N → ∀ s ∈ Icc 0 t, Nf k s = Nf k 0 + ∫ u in (0 : ℝ)..s, g k u)
    (hdat : ∀ k, 1 ≤ k → k ≤ N → ∀ᵐ u, u ∈ Ioc 0 t → 0 < Nf k u →
      LqAbsorbedData k N q ν κ Cd CJ 0 0 (b u) 0 0 (g k u) (Nf k u ^ (1 / q))
        (Nf (k + 1) u ^ (1 / q)) (Nf (k + 2) u ^ (1 / q)))
    (hinit : ∀ k, 1 ≤ k → k ≤ N → Nf k 0 ^ (1 / q) ≤ 2 * C0 ^ k * ordWeight R k)
    (hsmall : normineq_const Cd CJ 0 0 * (q / ν) * κ ^ 2 *
      (barB C0 (normineq_const Cd CJ 0 0) T * (1 + 2 * R) ^ 8) ^ 2 ≤ 1) :
    ∀ k, 1 ≤ k → k ≤ N → ∀ s ∈ Icc 0 t,
      Nf k s ^ (1 / q) ≤ 2 * barB C0 (normineq_const Cd CJ 0 0) T ^ k * ordWeight R k := by
  refine eq_ordinary_of_integrated (by linarith) (normineq_const_nonneg _ _ _ _)
    (by positivity : 0 ≤ q / ν) hκ hC0 hR ht htT hnn htop hNc hgi hrep
    (fun k hk hkN => ?_) hinit hsmall
  filter_upwards [hdat k hk hkN] with u hu huI hpos
  obtain ⟨Rr, cβ, cp, σ, ℓ, a, hg, hRr, hℓ, ha, hcd, hσ⟩ := hu huI hpos
  have hu0 : u ∈ Icc 0 t := ⟨huI.1.le, huI.2⟩
  rw [hg]
  have h := hbd_of_flux_norms (N := N) (A1 := 0) (D := 0) ℓ a (Real.rpow_pos_of_pos hpos _) hq hν
    hν1 (hqb u hu0) (hb0 u) hκ le_rfl le_rfl (Real.rpow_nonneg (hnn _ u hu0) _)
    (Real.rpow_nonneg (hnn _ u hu0) _) (fun i => (hℓ i).1) (fun i => (hℓ i).2)
    (fun i => (ha i).1) (fun i => (ha i).2) hRr hcd hσ
  simpa using h

end TerminalFieldCoulomb.Hierarchy
