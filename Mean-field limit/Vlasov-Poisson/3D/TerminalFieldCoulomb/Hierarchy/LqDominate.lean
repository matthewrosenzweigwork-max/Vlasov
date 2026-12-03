import Mathlib
import TerminalFieldCoulomb.Hierarchy.ExhaustionConcrete

/-!
# Polynomial domination of the corrected bulk and boundary integrands
(`hier_smooth_regularity`; the corresponding source passage; A49(c), A51(c), A52(3), A55(c))

* `abs_lqA'_le_poly`: `|a′| ≤ K (1 + ‖Z‖)^p (|H| + ‖DH‖ + ∑ᵢ (‖Jᵢ‖ + ‖Cᵢ‖) + |B|)`,
  `p = n⌈q⌉ + 2n + 2`, at the limit scalar families, from `0 ≤ H ≤ c₀`, `‖DH‖ ≤ c₁`,
  `e^φ ≤ A(1 + ‖Z‖)^n`, `‖Dφ‖ ≤ L(1 + ‖Z‖)`, `‖D(e^φ H)‖ ≤ C_D(1 + ‖Z‖)^{n+1}(|H| + ‖DH‖)`,
  `‖rf‖ ≤ R(1 + ‖Z‖)`, `|Δ_Vφ| ≤ M`; `K` depends only on these constants and `ν, q, k`
  (all terms: `F^{q−2}|∇_vF|²`, `F^q|∇_vφ|²`, `F^q Dφ(rf)`, the `J + C` fluxes, `B`, `F^qΔ_Vφ`).
* `lqBdMajor_le_poly`: the same for the boundary majorant (without `B`).
* `integrable_abs_le_of_poly_dom`, `integrable_polyWeight_domSum`: integrability and one
  `L¹` bound for all `r ∈ [0, T]` from uniform weighted masses of the pieces.
* `lqBd'_bound_of_cutoff`: `bound_bd` from `‖Dχₙ‖ ≤ C/(n + 1)` and the majorant bound.
-/

namespace TerminalFieldCoulomb.Hierarchy
open Set Function Filter Topology MeasureTheory

variable {k : ℕ}

theorem norm_velBasis_le (i : Fin k) (c : Fin 3) : ‖velBasis i c‖ ≤ 1 := by
  unfold velBasis velUnit1
  rw [Pi.norm_single, Prod.norm_def]; simp

theorem abs_apply_velBasis_le (g : (Fin k → Phase1) →L[ℝ] ℝ) (i : Fin k) (c : Fin 3) :
    |g (velBasis i c)| ≤ ‖g‖ := by
  rw [← Real.norm_eq_abs]
  exact (g.le_opNorm _).trans (by
    have := norm_velBasis_le i c
    nlinarith [norm_nonneg g])

theorem sum_sq_velBasis_le (g : (Fin k → Phase1) →L[ℝ] ℝ) :
    ∑ i : Fin k, ∑ c : Fin 3, (g (velBasis i c)) ^ 2 ≤ 3 * k * ‖g‖ ^ 2 := by
  calc ∑ i : Fin k, ∑ c : Fin 3, (g (velBasis i c)) ^ 2 ≤ ∑ _i : Fin k, ∑ _c : Fin 3, ‖g‖ ^ 2 :=
        Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun c _ => by
          rw [← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) (abs_apply_velBasis_le g i c) 2
    _ = 3 * k * ‖g‖ ^ 2 := by simp; ring

theorem norm_sum_vIn_le (J C : Fin k → Space) :
    ‖∑ i, vIn i (J i + C i)‖ ≤ ∑ i, (‖J i‖ + ‖C i‖) :=
  (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => by
    rw [norm_vIn_apply]; exact norm_add_le _ _)

theorem rpow_le_pow_ceil {F Λ : ℝ} (hF : 0 ≤ F) (hFΛ : F ≤ Λ) (hΛ : 1 ≤ Λ) {s q : ℝ}
    (hs : 0 ≤ s) (hsq : s ≤ q) : F ^ s ≤ Λ ^ ⌈q⌉₊ := by
  calc F ^ s ≤ Λ ^ s := Real.rpow_le_rpow hF hFΛ hs
    _ ≤ Λ ^ ((⌈q⌉₊ : ℕ) : ℝ) := Real.rpow_le_rpow_of_exponent_le hΛ (hsq.trans (Nat.le_ceil q))
    _ = Λ ^ ⌈q⌉₊ := Real.rpow_natCast _ _

theorem rpow_eq_rpow_sub_one_mul {F q : ℝ} (hF : 0 ≤ F) (hq : 1 ≤ q) :
    F ^ q = F ^ (q - 1) * F := by
  have h := Real.rpow_add' hF (show (q - 1) + 1 ≠ 0 by linarith)
  rw [sub_add_cancel, Real.rpow_one] at h
  exact h


set_option maxHeartbeats 1000000 in
/-- **Polynomial domination of the corrected bulk integrand** `lqA'` (limit scalar families). -/
theorem abs_lqA'_le_poly {ν q : ℝ} (hν : 0 ≤ ν) (hq : 2 ≤ q) {A c0 c1 L R CD M : ℝ} (n : ℕ)
    (hA : 0 ≤ A) (hc0 : 0 ≤ c0) (hc1 : 0 ≤ c1) (hL : 0 ≤ L) (hR : 0 ≤ R) (hCD : 0 ≤ CD)
    (hM : 0 ≤ M) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (φ H : (Fin k → Phase1) → ℝ) (rf : (Fin k → Phase1) → Fin k → Phase1)
      (J C : (Fin k → Phase1) → Fin k → Space) (B : (Fin k → Phase1) → ℝ) (Z : Fin k → Phase1),
      0 ≤ H Z → H Z ≤ c0 → ‖fderiv ℝ H Z‖ ≤ c1 → Real.exp (φ Z) ≤ A * (1 + ‖Z‖) ^ n →
      ‖fderiv ℝ φ Z‖ ≤ L * (1 + ‖Z‖) →
      ‖fderiv ℝ (expWt φ H) Z‖ ≤ CD * (1 + ‖Z‖) ^ (n + 1) * (|H Z| + ‖fderiv ℝ H Z‖) →
      ‖rf Z‖ ≤ R * (1 + ‖Z‖) →
      |∑ i, ∑ c, fderiv ℝ (fderiv ℝ φ) Z (velBasis i c) (velBasis i c)| ≤ M →
      |lqA' ν φ H rf J C B (fun x => q * x ^ (q - 1)) (fun x => q * (q - 1) * x ^ (q - 2))
          (fun x => (q - 2) * x ^ q) Z| ≤
        K * (1 + ‖Z‖) ^ (n * ⌈q⌉₊ + 2 * n + 2) *
          (|H Z| + ‖fderiv ℝ H Z‖ + ∑ i, (‖J Z i‖ + ‖C Z i‖) + |B Z|) := by
  have hq0 : 0 ≤ q := by linarith
  have hq1 : 0 ≤ q - 1 := by linarith
  have hq2 : 0 ≤ q - 2 := by linarith
  set Q := ⌈q⌉₊ with hQ
  set cΦ : ℝ := (A * c0 + 1) ^ Q with hcΦ
  have hcΦ0 : 0 ≤ cΦ := by positivity
  set D0 : ℝ := CD * (c0 + c1) with hD0
  have hD00 : 0 ≤ D0 := by positivity
  set p := n * Q + 2 * n + 2 with hp
  set K1 := ν * (q * (q - 1)) * cΦ * (3 * k) * (CD * D0) with hK1
  set K2 := ν * q * (3 * k) * A * L ^ 2 * cΦ with hK2
  set K3 := q * A * L * R * cΦ with hK3
  set K4 := A * q * L * cΦ with hK4
  set K5 := A * (q * (q - 1)) * D0 * cΦ with hK5
  set K6 := A * q * cΦ with hK6
  set K7 := ν * (q - 2) * M * A * cΦ with hK7
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hqq : 0 ≤ q * (q - 1) := mul_nonneg hq0 hq1
  have hk0' : (0 : ℝ) ≤ 3 * k := by positivity
  have hK1n : 0 ≤ K1 := by
    rw [hK1]; exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hν (mul_nonneg hq0 hq1)) hcΦ0)
      hk0') (mul_nonneg hCD hD00)
  have hK2n : 0 ≤ K2 := by
    rw [hK2]; exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hν hq0) hk0') hA)
      (sq_nonneg L)) hcΦ0
  have hK3n : 0 ≤ K3 := by
    rw [hK3]; exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hq0 hA) hL) hR) hcΦ0
  have hK4n : 0 ≤ K4 := by
    rw [hK4]; exact mul_nonneg (mul_nonneg (mul_nonneg hA hq0) hL) hcΦ0
  have hK5n : 0 ≤ K5 := by
    rw [hK5]; exact mul_nonneg (mul_nonneg (mul_nonneg hA (mul_nonneg hq0 hq1)) hD00) hcΦ0
  have hK6n : 0 ≤ K6 := by
    rw [hK6]; exact mul_nonneg (mul_nonneg hA hq0) hcΦ0
  have hK7n : 0 ≤ K7 := by
    rw [hK7]; exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hν hq2) hM) hA) hcΦ0
  refine ⟨K1 + K2 + K3 + K4 + K5 + K6 + K7, by
    linarith [hK1n, hK2n, hK3n, hK4n, hK5n, hK6n, hK7n], ?_⟩
  intro φ H rf J C B Z hH0 hHc hDH he hDφ hDF hrf hM2
  set x : ℝ := 1 + ‖Z‖ with hxdef
  have hx1 : 1 ≤ x := le_add_of_nonneg_right (norm_nonneg _)
  have hx0 : 0 ≤ x := by linarith
  have hxp : ∀ a, a ≤ p → x ^ a ≤ x ^ p := fun a ha => pow_le_pow_right₀ hx1 ha
  set e := Real.exp (φ Z) with hedef
  have he0 : 0 < e := Real.exp_pos _
  set F := expWt φ H Z with hFdef
  have hF : F = e * H Z := rfl
  have hF0 : 0 ≤ F := by rw [hF]; exact mul_nonneg he0.le hH0
  set Dφ := fderiv ℝ φ Z with hDφdef
  set DF := fderiv ℝ (expWt φ H) Z with hDFdef
  set DH := fderiv ℝ H Z with hDHdef
  set SJ := ∑ i, (‖J Z i‖ + ‖C Z i‖) with hSJ
  have hSJ0 : 0 ≤ SJ := Finset.sum_nonneg fun i _ => by positivity
  set S := |H Z| + ‖DH‖ + SJ + |B Z| with hS
  have hHabs : |H Z| = H Z := abs_of_nonneg hH0
  have hHS : H Z ≤ S := by
    have := abs_nonneg (B Z); have := norm_nonneg DH; rw [hS, hHabs]; linarith
  have hSJS : SJ ≤ S := by
    have := abs_nonneg (B Z); have := norm_nonneg DH; rw [hS, hHabs]; linarith
  have hBS : |B Z| ≤ S := by
    have := norm_nonneg DH; rw [hS, hHabs]; linarith
  have hHDS : |H Z| + ‖DH‖ ≤ S := by
    have := abs_nonneg (B Z); rw [hS]; linarith
  have hS0 : 0 ≤ S := (abs_nonneg _).trans hBS
  have hform : lqA' ν φ H rf J C B (fun x => q * x ^ (q - 1))
      (fun x => q * (q - 1) * x ^ (q - 2)) (fun x => (q - 2) * x ^ q) Z =
      -ν * (q * (q - 1) * F ^ (q - 2)) * ∑ i : Fin k, ∑ c : Fin 3, (DF (velBasis i c)) ^ 2 +
        ν * F * (q * F ^ (q - 1)) * ∑ i : Fin k, ∑ c : Fin 3, (Dφ (velBasis i c)) ^ 2 +
        q * F ^ (q - 1) * F * Dφ (rf Z) +
        e * (q * F ^ (q - 1)) * Dφ (∑ i, vIn i (J Z i + C Z i)) +
        e * (q * (q - 1) * F ^ (q - 2)) * DF (∑ i, vIn i (J Z i + C Z i)) +
        e * (q * F ^ (q - 1)) * B Z -
        ν * ∑ i : Fin k, ∑ c : Fin 3,
          fderiv ℝ (fderiv ℝ φ) Z (velBasis i c) (velBasis i c) * ((q - 2) * F ^ q) := rfl
  rw [hform]
  clear_value x e F Dφ DF DH SJ S K1 K2 K3 K4 K5 K6 K7 cΦ D0 p Q
  -- weight and powers of `F`
  have hxn1 : 1 ≤ x ^ n := one_le_pow₀ hx1
  have hΛ1 : 1 ≤ (A * c0 + 1) * x ^ n :=
    one_le_mul_of_one_le_of_one_le (by nlinarith [mul_nonneg hA hc0]) hxn1
  have hFle : F ≤ A * x ^ n * H Z := by rw [hF]; exact mul_le_mul_of_nonneg_right he hH0
  have hFΛ : F ≤ (A * c0 + 1) * x ^ n := by
    refine hFle.trans ?_
    have : A * x ^ n * H Z ≤ A * x ^ n * c0 :=
      mul_le_mul_of_nonneg_left hHc (by positivity)
    refine this.trans (le_of_eq_of_le (by ring : A * x ^ n * c0 = A * c0 * x ^ n + 0) ?_)
    have := pow_nonneg hx0 n
    rw [add_mul, one_mul]; linarith
  have hΦ : ∀ s, 0 ≤ s → s ≤ q → F ^ s ≤ cΦ * x ^ (n * Q) := fun s hs hsq => by
    have := rpow_le_pow_ceil hF0 hFΛ hΛ1 hs hsq
    rwa [← hQ, mul_pow, ← pow_mul, ← hcΦ] at this
  have hΦ0 : 0 ≤ cΦ * x ^ (n * Q) := by positivity
  have hFq : F ^ q ≤ cΦ * x ^ (n * Q) * (A * x ^ n * H Z) := by
    rw [rpow_eq_rpow_sub_one_mul hF0 (by linarith)]
    exact mul_le_mul (hΦ _ hq1 (by linarith)) hFle hF0 hΦ0
  have hDF0 : ‖DF‖ ≤ CD * x ^ (n + 1) * (c0 + c1) := by
    refine hDF.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    rw [hHabs]; linarith
  have hDFS : ‖DF‖ ≤ CD * x ^ (n + 1) * S :=
    hDF.trans (mul_le_mul_of_nonneg_left hHDS (by positivity))
  have hV : ‖∑ i, vIn i (J Z i + C Z i)‖ ≤ SJ := by rw [hSJ]; exact norm_sum_vIn_le _ _
  have hDφV : |Dφ (∑ i, vIn i (J Z i + C Z i))| ≤ L * x * SJ := by
    rw [← Real.norm_eq_abs]
    exact (Dφ.le_opNorm _).trans (mul_le_mul hDφ hV (norm_nonneg _) (by positivity))
  have hDFV : |DF (∑ i, vIn i (J Z i + C Z i))| ≤ CD * x ^ (n + 1) * (c0 + c1) * SJ := by
    rw [← Real.norm_eq_abs]
    exact (DF.le_opNorm _).trans (mul_le_mul hDF0 hV (norm_nonneg _) (by positivity))
  have hDφrf : |Dφ (rf Z)| ≤ L * x * (R * x) := by
    rw [← Real.norm_eq_abs]
    exact (Dφ.le_opNorm _).trans (mul_le_mul hDφ hrf (norm_nonneg _) (by positivity))
  have hsDF := sum_sq_velBasis_le DF
  have hsDφ := sum_sq_velBasis_le Dφ
  have hsDF0 : 0 ≤ ∑ i : Fin k, ∑ c : Fin 3, (DF (velBasis i c)) ^ 2 :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hsDφ0 : 0 ≤ ∑ i : Fin k, ∑ c : Fin 3, (Dφ (velBasis i c)) ^ 2 :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hP1 : 0 ≤ F ^ (q - 1) := Real.rpow_nonneg hF0 _
  have hP2 : 0 ≤ F ^ (q - 2) := Real.rpow_nonneg hF0 _
  have hPq : 0 ≤ F ^ q := Real.rpow_nonneg hF0 _
  have hDφx : ‖Dφ‖ ^ 2 ≤ (L * x) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hDφ 2
  -- the seven terms
  have t1 : |-ν * (q * (q - 1) * F ^ (q - 2)) *
      ∑ i : Fin k, ∑ c : Fin 3, (DF (velBasis i c)) ^ 2| ≤ K1 * x ^ p * S := by
    rw [abs_mul, abs_mul, abs_neg, abs_of_nonneg hν, abs_of_nonneg (mul_nonneg hqq hP2),
      abs_of_nonneg hsDF0]
    have hDF2 : ‖DF‖ ^ 2 ≤ (CD * x ^ (n + 1) * (c0 + c1)) * (CD * x ^ (n + 1) * S) := by
      rw [sq]; exact mul_le_mul hDF0 hDFS (norm_nonneg _) (by positivity)
    calc ν * (q * (q - 1) * F ^ (q - 2)) * ∑ i : Fin k, ∑ c : Fin 3, (DF (velBasis i c)) ^ 2
        ≤ ν * (q * (q - 1) * (cΦ * x ^ (n * Q))) *
            (3 * k * ((CD * x ^ (n + 1) * (c0 + c1)) * (CD * x ^ (n + 1) * S))) := by
          gcongr
          · exact hΦ _ hq2 (by linarith)
          · exact hsDF.trans (mul_le_mul_of_nonneg_left hDF2 (by positivity))
      _ = K1 * (x ^ (n * Q) * x ^ (n + 1) * x ^ (n + 1)) * S := by rw [hK1, hD0]; ring
      _ = K1 * x ^ p * S := by rw [← pow_add, ← pow_add, hp]; ring_nf
  have t2 : |ν * F * (q * F ^ (q - 1)) *
      ∑ i : Fin k, ∑ c : Fin 3, (Dφ (velBasis i c)) ^ 2| ≤ K2 * x ^ p * S := by
    rw [abs_of_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hν hF0) (mul_nonneg hq0 hP1)) hsDφ0)]
    calc ν * F * (q * F ^ (q - 1)) * ∑ i : Fin k, ∑ c : Fin 3, (Dφ (velBasis i c)) ^ 2
        ≤ ν * (A * x ^ n * S) * (q * (cΦ * x ^ (n * Q))) * (3 * k * (L * x) ^ 2) := by
          gcongr
          · exact hFle.trans (mul_le_mul_of_nonneg_left hHS (by positivity))
          · exact hΦ _ hq1 (by linarith)
          · exact hsDφ.trans (mul_le_mul_of_nonneg_left hDφx (by positivity))
      _ = K2 * (x ^ (n + n * Q + 2)) * S := by rw [hK2]; rw [pow_add, pow_add]; ring
      _ ≤ K2 * x ^ p * S := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
          (hxp _ (by rw [hp]; omega)) hK2n) hS0
  have t3 : |q * F ^ (q - 1) * F * Dφ (rf Z)| ≤ K3 * x ^ p * S := by
    rw [abs_mul, abs_of_nonneg (mul_nonneg (mul_nonneg hq0 hP1) hF0)]
    calc q * F ^ (q - 1) * F * |Dφ (rf Z)|
        ≤ q * (cΦ * x ^ (n * Q)) * (A * x ^ n * S) * (L * x * (R * x)) := by
          gcongr
          · exact hΦ _ hq1 (by linarith)
          · exact hFle.trans (mul_le_mul_of_nonneg_left hHS (by positivity))
      _ = K3 * (x ^ (n + n * Q + 2)) * S := by rw [hK3]; rw [pow_add, pow_add]; ring
      _ ≤ K3 * x ^ p * S := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
          (hxp _ (by rw [hp]; omega)) hK3n) hS0
  have t4 : |e * (q * F ^ (q - 1)) * Dφ (∑ i, vIn i (J Z i + C Z i))| ≤ K4 * x ^ p * S := by
    rw [abs_mul, abs_of_nonneg (mul_nonneg he0.le (mul_nonneg hq0 hP1))]
    calc e * (q * F ^ (q - 1)) * |Dφ (∑ i, vIn i (J Z i + C Z i))|
        ≤ (A * x ^ n) * (q * (cΦ * x ^ (n * Q))) * (L * x * S) := by
          gcongr
          · exact hΦ _ hq1 (by linarith)
          · exact hDφV.trans (mul_le_mul_of_nonneg_left hSJS (by positivity))
      _ = K4 * (x ^ (n + n * Q + 1)) * S := by rw [hK4]; rw [pow_add, pow_add]; ring
      _ ≤ K4 * x ^ p * S := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
          (hxp _ (by rw [hp]; omega)) hK4n) hS0
  have t5 : |e * (q * (q - 1) * F ^ (q - 2)) * DF (∑ i, vIn i (J Z i + C Z i))| ≤
      K5 * x ^ p * S := by
    rw [abs_mul, abs_of_nonneg (mul_nonneg he0.le (mul_nonneg hqq hP2))]
    calc e * (q * (q - 1) * F ^ (q - 2)) * |DF (∑ i, vIn i (J Z i + C Z i))|
        ≤ (A * x ^ n) * (q * (q - 1) * (cΦ * x ^ (n * Q))) *
            (CD * x ^ (n + 1) * (c0 + c1) * S) := by
          gcongr
          · exact hΦ _ hq2 (by linarith)
          · exact hDFV.trans (mul_le_mul_of_nonneg_left hSJS (by positivity))
      _ = K5 * (x ^ (n + n * Q + (n + 1))) * S := by rw [hK5, hD0]; rw [pow_add, pow_add]; ring
      _ ≤ K5 * x ^ p * S := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
          (hxp _ (by rw [hp]; omega)) hK5n) hS0
  have t6 : |e * (q * F ^ (q - 1)) * B Z| ≤ K6 * x ^ p * S := by
    rw [abs_mul, abs_of_nonneg (mul_nonneg he0.le (mul_nonneg hq0 hP1))]
    calc e * (q * F ^ (q - 1)) * |B Z|
        ≤ (A * x ^ n) * (q * (cΦ * x ^ (n * Q))) * S := by
          gcongr
          exact hΦ _ hq1 (by linarith)
      _ = K6 * (x ^ (n + n * Q)) * S := by rw [hK6]; rw [pow_add]; ring
      _ ≤ K6 * x ^ p * S := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
          (hxp _ (by rw [hp]; omega)) hK6n) hS0
  have t7 : |ν * ∑ i : Fin k, ∑ c : Fin 3,
      fderiv ℝ (fderiv ℝ φ) Z (velBasis i c) (velBasis i c) * ((q - 2) * F ^ q)| ≤
        K7 * x ^ p * S := by
    simp only [← Finset.sum_mul]
    rw [abs_mul, abs_mul, abs_of_nonneg hν, abs_of_nonneg (mul_nonneg hq2 hPq)]
    calc ν * (|∑ i : Fin k, ∑ c : Fin 3, fderiv ℝ (fderiv ℝ φ) Z (velBasis i c) (velBasis i c)| *
          ((q - 2) * F ^ q))
        ≤ ν * (M * ((q - 2) * (cΦ * x ^ (n * Q) * (A * x ^ n * S)))) := by
          gcongr
          exact hFq.trans (mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hHS (by positivity)) hΦ0)
      _ = K7 * (x ^ (n * Q + n)) * S := by rw [hK7]; rw [pow_add]; ring
      _ ≤ K7 * x ^ p * S := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
          (hxp _ (by rw [hp]; omega)) hK7n) hS0
  calc _ ≤ |-ν * (q * (q - 1) * F ^ (q - 2)) * ∑ i : Fin k, ∑ c : Fin 3, (DF (velBasis i c)) ^ 2| +
        |ν * F * (q * F ^ (q - 1)) * ∑ i : Fin k, ∑ c : Fin 3, (Dφ (velBasis i c)) ^ 2| +
        |q * F ^ (q - 1) * F * Dφ (rf Z)| +
        |e * (q * F ^ (q - 1)) * Dφ (∑ i, vIn i (J Z i + C Z i))| +
        |e * (q * (q - 1) * F ^ (q - 2)) * DF (∑ i, vIn i (J Z i + C Z i))| +
        |e * (q * F ^ (q - 1)) * B Z| +
        |ν * ∑ i : Fin k, ∑ c : Fin 3,
          fderiv ℝ (fderiv ℝ φ) Z (velBasis i c) (velBasis i c) * ((q - 2) * F ^ q)| := by
        refine (abs_sub _ _).trans ?_
        gcongr
        refine (abs_add_le _ _).trans ?_; gcongr
        refine (abs_add_le _ _).trans ?_; gcongr
        refine (abs_add_le _ _).trans ?_; gcongr
        refine (abs_add_le _ _).trans ?_; gcongr
        exact abs_add_le _ _
    _ ≤ K1 * x ^ p * S + K2 * x ^ p * S + K3 * x ^ p * S + K4 * x ^ p * S + K5 * x ^ p * S +
        K6 * x ^ p * S + K7 * x ^ p * S := by gcongr
    _ = (K1 + K2 + K3 + K4 + K5 + K6 + K7) * x ^ p * S := by ring

theorem norm_fluxA_le_sum (ν : ℝ) (H : (Fin k → Phase1) → ℝ) (rf Z : Fin k → Phase1)
    (J C : Fin k → Space) :
    ‖fluxA ν H rf Z J C‖ ≤
      |H Z| * ‖rf‖ + |ν| * (3 * k * ‖fderiv ℝ H Z‖) + ∑ i, (‖J i‖ + ‖C i‖) := by
  unfold fluxA
  have h2 : ‖∑ i : Fin k, ∑ c : Fin 3, (fderiv ℝ H Z (velBasis i c)) • velBasis i c‖ ≤
      3 * k * ‖fderiv ℝ H Z‖ := by
    refine (norm_sum_le _ _).trans ?_
    calc ∑ i : Fin k, ‖∑ c : Fin 3, (fderiv ℝ H Z (velBasis i c)) • velBasis i c‖
        ≤ ∑ _i : Fin k, ∑ _c : Fin 3, ‖fderiv ℝ H Z‖ :=
          Finset.sum_le_sum fun i _ => (norm_sum_le _ _).trans (Finset.sum_le_sum fun c _ => by
            rw [norm_smul, Real.norm_eq_abs]
            have := abs_apply_velBasis_le (fderiv ℝ H Z) i c
            have := norm_velBasis_le i c
            nlinarith [abs_nonneg (fderiv ℝ H Z (velBasis i c)), norm_nonneg (velBasis i c)])
      _ = 3 * k * ‖fderiv ℝ H Z‖ := by simp; ring
  calc _ ≤ ‖H Z • rf - ν • ∑ i : Fin k, ∑ c : Fin 3, (fderiv ℝ H Z (velBasis i c)) • velBasis i c‖ +
        ‖∑ i, vIn i (J i + C i)‖ := norm_add_le _ _
    _ ≤ (‖H Z • rf‖ + ‖ν • ∑ i : Fin k, ∑ c : Fin 3,
          (fderiv ℝ H Z (velBasis i c)) • velBasis i c‖) + ∑ i, (‖J i‖ + ‖C i‖) :=
        add_le_add (norm_sub_le _ _) (norm_sum_vIn_le _ _)
    _ ≤ _ := by
        rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
        have := mul_le_mul_of_nonneg_left h2 (abs_nonneg ν)
        linarith

set_option maxHeartbeats 1000000 in
/-- **Polynomial domination of the boundary majorant** `lqBdMajor` (limit scalar families). -/
theorem lqBdMajor_le_poly {ν q : ℝ} (hq : 2 ≤ q) {A c0 R L : ℝ} (n : ℕ)
    (hA : 0 ≤ A) (hc0 : 0 ≤ c0) (hL : 0 ≤ L) (hR : 0 ≤ R) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (φ H : (Fin k → Phase1) → ℝ) (rf : (Fin k → Phase1) → Fin k → Phase1)
      (J C : (Fin k → Phase1) → Fin k → Space) (Z : Fin k → Phase1),
      0 ≤ H Z → H Z ≤ c0 → Real.exp (φ Z) ≤ A * (1 + ‖Z‖) ^ n →
      ‖fderiv ℝ φ Z‖ ≤ L * (1 + ‖Z‖) → ‖rf Z‖ ≤ R * (1 + ‖Z‖) →
      lqBdMajor ν φ H rf J C (fun x => q * x ^ (q - 1)) (fun x => (q - 2) * x ^ q)
          (fun x => (q - 1) * x ^ q) Z ≤
        K * (1 + ‖Z‖) ^ (n * ⌈q⌉₊ + 2 * n + 2) *
          (|H Z| + ‖fderiv ℝ H Z‖ + ∑ i, (‖J Z i‖ + ‖C Z i‖)) := by
  have hq0 : 0 ≤ q := by linarith
  have hq1 : 0 ≤ q - 1 := by linarith
  have hq2 : 0 ≤ q - 2 := by linarith
  set Q := ⌈q⌉₊ with hQ
  set cΦ : ℝ := (A * c0 + 1) ^ Q with hcΦ
  have hcΦ0 : 0 ≤ cΦ := by positivity
  set p := n * Q + 2 * n + 2 with hp
  have hk0' : (0 : ℝ) ≤ 3 * k := by positivity
  set K1 := |ν| * (3 * k) * L * (q - 2) * cΦ * A with hK1
  set K2 := (q - 1) * cΦ * A * R with hK2
  set K3 := A * q * cΦ * (R + |ν| * (3 * k) + 1) with hK3
  have hK1n : 0 ≤ K1 := by
    rw [hK1]; exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (abs_nonneg ν)
      hk0') hL) hq2) hcΦ0) hA
  have hK2n : 0 ≤ K2 := by rw [hK2]; exact mul_nonneg (mul_nonneg (mul_nonneg hq1 hcΦ0) hA) hR
  have hK3n : 0 ≤ K3 := by
    rw [hK3]; exact mul_nonneg (mul_nonneg (mul_nonneg hA hq0) hcΦ0)
      (by have := abs_nonneg ν; positivity)
  refine ⟨K1 + K2 + K3, by linarith, ?_⟩
  intro φ H rf J C Z hH0 hHc he hDφ hrf
  have hform : lqBdMajor ν φ H rf J C (fun x => q * x ^ (q - 1)) (fun x => (q - 2) * x ^ q)
      (fun x => (q - 1) * x ^ q) Z =
      |ν| * ∑ i : Fin k, ∑ c : Fin 3, ‖velBasis i c‖ ^ 2 * ‖fderiv ℝ φ Z‖ *
          |(q - 2) * expWt φ H Z ^ q| +
        |(q - 1) * expWt φ H Z ^ q| * ‖rf Z‖ +
        Real.exp (φ Z) * |q * expWt φ H Z ^ (q - 1)| *
          ‖fluxA ν H (rf Z) Z (J Z) (C Z)‖ := rfl
  have hfl := norm_fluxA_le_sum ν H (rf Z) Z (J Z) (C Z)
  rw [hform]
  set x : ℝ := 1 + ‖Z‖ with hxdef
  have hx1 : 1 ≤ x := le_add_of_nonneg_right (norm_nonneg _)
  have hx0 : 0 ≤ x := by linarith
  have hxp : ∀ a, a ≤ p → x ^ a ≤ x ^ p := fun a ha => pow_le_pow_right₀ hx1 ha
  set e := Real.exp (φ Z) with hedef
  have he0 : 0 < e := Real.exp_pos _
  set F := expWt φ H Z with hFdef
  have hF : F = e * H Z := rfl
  have hF0 : 0 ≤ F := by rw [hF]; exact mul_nonneg he0.le hH0
  set DH := fderiv ℝ H Z with hDHdef
  set SJ := ∑ i, (‖J Z i‖ + ‖C Z i‖) with hSJ
  have hSJ0 : 0 ≤ SJ := Finset.sum_nonneg fun i _ => by positivity
  set S := |H Z| + ‖DH‖ + SJ with hS
  clear_value x e F DH SJ S K1 K2 K3 cΦ p Q
  have hHabs : |H Z| = H Z := abs_of_nonneg hH0
  have hHS : H Z ≤ S := by have := norm_nonneg DH; rw [hS, hHabs]; linarith
  have hS0 : 0 ≤ S := hH0.trans hHS
  have hxn1 : 1 ≤ x ^ n := one_le_pow₀ hx1
  have hΛ1 : 1 ≤ (A * c0 + 1) * x ^ n :=
    one_le_mul_of_one_le_of_one_le (by nlinarith [mul_nonneg hA hc0]) hxn1
  have hFle : F ≤ A * x ^ n * H Z := by rw [hF]; exact mul_le_mul_of_nonneg_right he hH0
  have hFΛ : F ≤ (A * c0 + 1) * x ^ n := by
    refine hFle.trans ?_
    have : A * x ^ n * H Z ≤ A * x ^ n * c0 :=
      mul_le_mul_of_nonneg_left hHc (by positivity)
    refine this.trans (le_of_eq_of_le (by ring : A * x ^ n * c0 = A * c0 * x ^ n + 0) ?_)
    have := pow_nonneg hx0 n
    rw [add_mul, one_mul]; linarith
  have hΦ : ∀ s, 0 ≤ s → s ≤ q → F ^ s ≤ cΦ * x ^ (n * Q) := fun s hs hsq => by
    have := rpow_le_pow_ceil hF0 hFΛ hΛ1 hs hsq
    rwa [← hQ, mul_pow, ← pow_mul, ← hcΦ] at this
  have hΦ0 : 0 ≤ cΦ * x ^ (n * Q) := by positivity
  have hFq : F ^ q ≤ cΦ * x ^ (n * Q) * (A * x ^ n * S) := by
    rw [rpow_eq_rpow_sub_one_mul hF0 (by linarith)]
    exact mul_le_mul (hΦ _ hq1 (by linarith))
      (hFle.trans (mul_le_mul_of_nonneg_left hHS (by positivity))) hF0 hΦ0
  have hPq : 0 ≤ F ^ q := Real.rpow_nonneg hF0 _
  have hP1 : 0 ≤ F ^ (q - 1) := Real.rpow_nonneg hF0 _
  have hfl' : ‖fluxA ν H (rf Z) Z (J Z) (C Z)‖ ≤ (R + |ν| * (3 * k) + 1) * x * S := by
    have hDHS : ‖DH‖ ≤ S := by have := abs_nonneg (H Z); rw [hS]; linarith
    have hSJS : SJ ≤ S := by have := abs_nonneg (H Z); have := norm_nonneg DH; rw [hS]; linarith
    have hHS' : |H Z| ≤ S := by rw [hHabs]; exact hHS
    have a1 : |H Z| * ‖rf Z‖ ≤ S * (R * x) := mul_le_mul hHS' hrf (norm_nonneg _) hS0
    have a2 : |ν| * (3 * k * ‖DH‖) ≤ |ν| * (3 * k) * x * S := by
      have : ‖DH‖ ≤ x * S := by nlinarith
      have := mul_le_mul_of_nonneg_left this (mul_nonneg (abs_nonneg ν) hk0')
      nlinarith
    have a3 : SJ ≤ x * S := by nlinarith
    nlinarith
  have t1 : |ν| * ∑ i : Fin k, ∑ c : Fin 3, ‖velBasis i c‖ ^ 2 * ‖fderiv ℝ φ Z‖ *
      |(q - 2) * F ^ q| ≤ K1 * x ^ p * S := by
    have hb : ∀ (i : Fin k) (c : Fin 3), ‖velBasis i c‖ ^ 2 * ‖fderiv ℝ φ Z‖ * |(q - 2) * F ^ q| ≤
        L * x * ((q - 2) * (cΦ * x ^ (n * Q) * (A * x ^ n * S))) := fun (i : Fin k) (c : Fin 3) => by
      rw [abs_of_nonneg (mul_nonneg hq2 hPq)]
      have h1 : ‖velBasis i c‖ ^ 2 ≤ 1 := by
        have := norm_velBasis_le i c; nlinarith [norm_nonneg (velBasis i c)]
      calc ‖velBasis i c‖ ^ 2 * ‖fderiv ℝ φ Z‖ * ((q - 2) * F ^ q)
          ≤ 1 * (L * x) * ((q - 2) * (cΦ * x ^ (n * Q) * (A * x ^ n * S))) := by
            gcongr
        _ = _ := by ring
    calc _ ≤ |ν| * ∑ _i : Fin k, ∑ _c : Fin 3,
          L * x * ((q - 2) * (cΦ * x ^ (n * Q) * (A * x ^ n * S))) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun c _ =>
            hb i c) (abs_nonneg ν)
      _ = K1 * x ^ (n * Q + n + 1) * S := by simp; rw [hK1, pow_add, pow_add]; ring
      _ ≤ K1 * x ^ p * S := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
          (hxp _ (by rw [hp]; omega)) hK1n) hS0
  have t2 : |(q - 1) * F ^ q| * ‖rf Z‖ ≤ K2 * x ^ p * S := by
    rw [abs_of_nonneg (mul_nonneg hq1 hPq)]
    calc (q - 1) * F ^ q * ‖rf Z‖ ≤ (q - 1) * (cΦ * x ^ (n * Q) * (A * x ^ n * S)) * (R * x) := by
          gcongr
      _ = K2 * x ^ (n * Q + n + 1) * S := by rw [hK2, pow_add, pow_add]; ring
      _ ≤ K2 * x ^ p * S := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
          (hxp _ (by rw [hp]; omega)) hK2n) hS0
  have t3 : e * |q * F ^ (q - 1)| * ‖fluxA ν H (rf Z) Z (J Z) (C Z)‖ ≤ K3 * x ^ p * S := by
    rw [abs_of_nonneg (mul_nonneg hq0 hP1)]
    calc e * (q * F ^ (q - 1)) * ‖fluxA ν H (rf Z) Z (J Z) (C Z)‖
        ≤ (A * x ^ n) * (q * (cΦ * x ^ (n * Q))) * ((R + |ν| * (3 * k) + 1) * x * S) := by
          gcongr
          exact hΦ _ hq1 (by linarith)
      _ = K3 * x ^ (n + n * Q + 1) * S := by rw [hK3, pow_add, pow_add]; ring
      _ ≤ K3 * x ^ p * S := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
          (hxp _ (by rw [hp]; omega)) hK3n) hS0
  linarith

/-- **Uniform `L¹` bound from polynomial domination**: if `|f r| ≤ K (1 + ‖Z‖)^p S r` with
`(1 + ‖Z‖)^p S r` integrable and `∫ (1 + ‖Z‖)^p S r ≤ c` for every `r ∈ [0, T]`, then every
`f r` is integrable with `∫ |f r| ≤ K c` (one constant for all `r`). -/
theorem integrable_abs_le_of_poly_dom {T K c : ℝ} (p : ℕ) {f S : ℝ → (Fin k → Phase1) → ℝ}
    (hK : 0 ≤ K) (hfm : ∀ r ∈ Icc 0 T, AEStronglyMeasurable (f r))
    (hSi : ∀ r ∈ Icc 0 T, Integrable fun Z => (1 + ‖Z‖) ^ p * S r Z)
    (hSc : ∀ r ∈ Icc 0 T, ∫ Z, (1 + ‖Z‖) ^ p * S r Z ≤ c)
    (hf : ∀ r ∈ Icc 0 T, ∀ Z, |f r Z| ≤ K * (1 + ‖Z‖) ^ p * S r Z) :
    ∀ r ∈ Icc 0 T, Integrable (f r) ∧ ∫ Z, |f r Z| ≤ K * c := by
  intro r hr
  have hI : Integrable fun Z => K * ((1 + ‖Z‖) ^ p * S r Z) := (hSi r hr).const_mul K
  have hle : ∀ Z, |f r Z| ≤ K * ((1 + ‖Z‖) ^ p * S r Z) := fun Z => by
    rw [← mul_assoc]; exact hf r hr Z
  have hfi : Integrable (f r) :=
    hI.mono' (hfm r hr) (Eventually.of_forall fun Z => by rw [Real.norm_eq_abs]; exact hle Z)
  refine ⟨hfi, (integral_mono hfi.abs hI hle).trans ?_⟩
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left (hSc r hr) hK

/-- **Weighted mass of the domination sum** `S = |H| + ‖DH‖ + ∑ᵢ (‖Jᵢ‖ + ‖Cᵢ‖) + |B|` from the
weighted masses of its pieces. -/
theorem integrable_polyWeight_domSum {p : ℕ} {H B : (Fin k → Phase1) → ℝ}
    {DH : (Fin k → Phase1) → (Fin k → Phase1) →L[ℝ] ℝ} {J C : (Fin k → Phase1) → Fin k → Space}
    {dH dD dJ dC dB : ℝ}
    (hH : Integrable fun Z => (1 + ‖Z‖) ^ p * ‖H Z‖) (hHc : ∫ Z, (1 + ‖Z‖) ^ p * ‖H Z‖ ≤ dH)
    (hD : Integrable fun Z => (1 + ‖Z‖) ^ p * ‖DH Z‖) (hDc : ∫ Z, (1 + ‖Z‖) ^ p * ‖DH Z‖ ≤ dD)
    (hJ : ∀ i, Integrable fun Z => (1 + ‖Z‖) ^ p * ‖J Z i‖)
    (hJc : ∀ i, ∫ Z, (1 + ‖Z‖) ^ p * ‖J Z i‖ ≤ dJ)
    (hC : ∀ i, Integrable fun Z => (1 + ‖Z‖) ^ p * ‖C Z i‖)
    (hCc : ∀ i, ∫ Z, (1 + ‖Z‖) ^ p * ‖C Z i‖ ≤ dC)
    (hB : Integrable fun Z => (1 + ‖Z‖) ^ p * ‖B Z‖) (hBc : ∫ Z, (1 + ‖Z‖) ^ p * ‖B Z‖ ≤ dB) :
    (Integrable fun Z => (1 + ‖Z‖) ^ p *
        (|H Z| + ‖DH Z‖ + ∑ i, (‖J Z i‖ + ‖C Z i‖) + |B Z|)) ∧
      ∫ Z, (1 + ‖Z‖) ^ p * (|H Z| + ‖DH Z‖ + ∑ i, (‖J Z i‖ + ‖C Z i‖) + |B Z|) ≤
        dH + dD + k * (dJ + dC) + dB := by
  have hJC : ∀ i, Integrable fun Z => (1 + ‖Z‖) ^ p * ‖J Z i‖ + (1 + ‖Z‖) ^ p * ‖C Z i‖ :=
    fun i => (hJ i).add (hC i)
  have hsum : Integrable fun Z => ∑ i, ((1 + ‖Z‖) ^ p * ‖J Z i‖ + (1 + ‖Z‖) ^ p * ‖C Z i‖) :=
    integrable_finsetSum _ fun i _ => hJC i
  have heq : (fun Z => (1 + ‖Z‖) ^ p * (|H Z| + ‖DH Z‖ + ∑ i, (‖J Z i‖ + ‖C Z i‖) + |B Z|)) =
      fun Z => (1 + ‖Z‖) ^ p * ‖H Z‖ + (1 + ‖Z‖) ^ p * ‖DH Z‖ +
        ∑ i, ((1 + ‖Z‖) ^ p * ‖J Z i‖ + (1 + ‖Z‖) ^ p * ‖C Z i‖) + (1 + ‖Z‖) ^ p * ‖B Z‖ := by
    funext Z
    simp only [Real.norm_eq_abs, mul_add, Finset.mul_sum]
  rw [heq]
  have i1 : Integrable fun Z => (1 + ‖Z‖) ^ p * ‖H Z‖ + (1 + ‖Z‖) ^ p * ‖DH Z‖ := hH.add hD
  have i2 : Integrable fun Z => (1 + ‖Z‖) ^ p * ‖H Z‖ + (1 + ‖Z‖) ^ p * ‖DH Z‖ +
      ∑ i, ((1 + ‖Z‖) ^ p * ‖J Z i‖ + (1 + ‖Z‖) ^ p * ‖C Z i‖) := i1.add hsum
  refine ⟨i2.add hB, ?_⟩
  rw [integral_add i2 hB, integral_add i1 hsum, integral_add hH hD,
    integral_finsetSum _ fun i _ => hJC i]
  have : ∑ i : Fin k, ∫ Z, ((1 + ‖Z‖) ^ p * ‖J Z i‖ + (1 + ‖Z‖) ^ p * ‖C Z i‖) ≤
      ∑ _i : Fin k, (dJ + dC) := Finset.sum_le_sum fun i _ => by
    rw [integral_add (hJ i) (hC i)]; exact add_le_add (hJc i) (hCc i)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at this
  linarith

/-- **`bound_bd` (`hKb`) from the cutoff gradients** (A55(c)): for cutoffs with
`‖Dχₙ‖ ≤ C/(n + 1)` (`exists_cutoff_family_fd`) and an integrable boundary majorant
`lqBdMajor` with `∫ lqBdMajor(r) ≤ K'` on `[0, T]`, `∫|bd′ₙ(r)| ≤ C K'/(n + 1) → 0`. -/
theorem lqBd'_bound_of_cutoff {T C K' ν : ℝ} (hC : 0 ≤ C) {χ : ℕ → (Fin k → Phase1) → ℝ}
    (hχD : ∀ (n : ℕ) Z, ‖fderiv ℝ (χ n) Z‖ ≤ C / ((n : ℝ) + 1))
    {φ : (Fin k → Phase1) → ℝ} {H : ℝ → (Fin k → Phase1) → ℝ}
    {rf : ℝ → (Fin k → Phase1) → Fin k → Phase1} {J Cf : ℝ → (Fin k → Phase1) → Fin k → Space}
    {p₁ pΦ pG : ℝ → ℝ}
    (hbm : ∀ n, ∀ r ∈ Icc 0 T,
      AEStronglyMeasurable (lqBd' ν φ (H r) (χ n) (rf r) (J r) (Cf r) p₁ pΦ pG))
    (hih : ∀ r ∈ Icc 0 T, Integrable (lqBdMajor ν φ (H r) (rf r) (J r) (Cf r) p₁ pΦ pG))
    (hK : ∀ r ∈ Icc 0 T, ∫ Z, lqBdMajor ν φ (H r) (rf r) (J r) (Cf r) p₁ pΦ pG Z ≤ K') :
    ∃ c : ℕ → ℝ, Tendsto c atTop (𝓝 0) ∧ ∀ n, ∀ r ∈ Icc 0 T,
      Integrable (lqBd' ν φ (H r) (χ n) (rf r) (J r) (Cf r) p₁ pΦ pG) ∧
      ∫ Z, |lqBd' ν φ (H r) (χ n) (rf r) (J r) (Cf r) p₁ pΦ pG Z| ≤ c n := by
  refine ⟨fun n => C / ((n : ℝ) + 1) * K', ?_, fun n r hr => ?_⟩
  · have : Tendsto (fun n : ℕ => C * K' * (1 / ((n : ℝ) + 1))) atTop (𝓝 (C * K' * 0)) :=
      tendsto_one_div_add_atTop_nhds_zero_nat.const_mul _
    rw [mul_zero] at this
    exact this.congr fun n => by ring
  have habs : ∀ Z, |lqBdMajor ν φ (H r) (rf r) (J r) (Cf r) p₁ pΦ pG Z| =
      lqBdMajor ν φ (H r) (rf r) (J r) (Cf r) p₁ pΦ pG Z := fun Z =>
    abs_of_nonneg (lqBdMajor_nonneg _ _ _ _ _ _ _ _ _ Z)
  refine integral_abs_boundary_le (d := fun Z => ‖fderiv ℝ (χ n) Z‖) hC (hih r hr) (hbm n r hr)
    (hχD n) (fun Z => by rw [habs]; exact abs_lqBd'_le _ _ _ _ _ _ _ _ _ _ Z) ?_
  simp only [habs]; exact hK r hr

end TerminalFieldCoulomb.Hierarchy
