import Mathlib
import TerminalFieldCoulomb.Hierarchy.LqCastResidualFree
import TerminalFieldCoulomb.Hierarchy.LqABridge
import TerminalFieldCoulomb.Hierarchy.BarrierLevelData
import TerminalFieldCoulomb.Hierarchy.LqWeightPieces
import TerminalFieldCoulomb.Hierarchy.BarrierComposeGL

/-!
# `hdat` and the data-discharged eq:barrier composition at `G_L` (nodes `cmp_norm_ineq`,
`cmp_operator_bound`, `cmp_barrier`, `lem_comparison`; the corresponding source passage)

* `abs_lqRHS_pieces_le_poly`, `integrable_lqRHS_pieces`: polynomial domination and integrability of
  the four pieces of `lqRHSDens` (the `hI1`–`hI4` of `lqAbsorbedData_level`) at the limit families.
* `lqAbsorbedData_rate_GL`: for one density and mark at a fixed time, the bulk rate `∫ lqA′`
  (`= q · lqRHS` by `lqA'_eq_q_lqRHSDens`) satisfies `LqAbsorbedData` with `A₁ = velSupA1 w`,
  `D = velLpD p w`, `C_d = 8(2 + M_E²) + 104`, `C_J = C_{S2} = C_flux C_w`, `C_{S1} = C_flux`.
* `integrable_levelWeight_rpow_GL`, `lqAbsorbedData_levelRate_GL`: `hdat` of
  `cmp_barrier_of_absorbed_GL` for one system at every `k ≤ N` and `r ∈ [0, T]` (edge levels
  included), with `g_k = lqLevelRate`.
* `barrierConstGL`, `cmp_barrier_GL`: eq:barrier for one system with `C₀(f₀, q, L)` chosen first,
  `hinit0`, `hdat` and `D` integrable (A43(a)) discharged; remaining antecedents are the source
  hypotheses `q b² ≤ ν`, the smallness, `C(B_* + B_*²) ≤ C_*`, `p ≥ 1/2` and `∫ f₀ w(0) = 1`.
-/

namespace TerminalFieldCoulomb.Hierarchy
open Set Function Filter Topology MeasureTheory
open scoped RealInnerProductSpace

variable {k : ℕ}

theorem norm_velSlot_le (L : (Fin k → Phase1) →L[ℝ] ℝ) (i : Fin k) : ‖velSlot L i‖ ≤ ‖L‖ := by
  unfold velSlot
  rw [LinearIsometryEquiv.norm_map]
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun X => ?_
  rw [ContinuousLinearMap.comp_apply]
  refine (L.le_opNorm _).trans ?_
  rw [norm_vIn_apply]

theorem sum_norm_sq_velSlot_le (L : (Fin k → Phase1) →L[ℝ] ℝ) :
    ∑ i, ‖velSlot L i‖ ^ 2 ≤ k * ‖L‖ ^ 2 := by
  calc ∑ i, ‖velSlot L i‖ ^ 2 ≤ ∑ _i : Fin k, ‖L‖ ^ 2 :=
        Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _) (norm_velSlot_le L i) 2
    _ = k * ‖L‖ ^ 2 := by simp

theorem continuous_velSlot (i : Fin k) : Continuous fun L : (Fin k → Phase1) →L[ℝ] ℝ => velSlot L i :=
  (InnerProductSpace.toDual ℝ Space).symm.continuous.comp
    (((ContinuousLinearMap.compL ℝ Space (Fin k → Phase1) ℝ).flip (vIn i)).continuous)


/-- The weight bracket `β = Dφ(rf) + ν∑|∇_{vᵢ}φ|² − ν(1 − 2/q)Δ_Vφ` (the corresponding source passage) of `lqA'_eq_q_lqRHSDens`. -/
noncomputable def lqBracket (ν q : ℝ) (φ : (Fin k → Phase1) → ℝ)
    (rf : (Fin k → Phase1) → Fin k → Phase1) (Z : Fin k → Phase1) : ℝ :=
  fderiv ℝ φ Z (rf Z) + ν * ∑ i, ‖velSlot (fderiv ℝ φ Z) i‖ ^ 2 -
    ν * (1 - 2 / q) * ∑ i, ∑ c, fderiv ℝ (fderiv ℝ φ) Z (velBasis i c) (velBasis i c)

set_option maxHeartbeats 1600000 in
/-- **Polynomial domination of the four pieces of `lqRHSDens`** at the limit families
(`F = e^φ H`, `gFᵢ = ∇_{vᵢ}F`, `pφᵢ = ∇_{vᵢ}φ`, `PJ = e^φ J`, `PC = e^φ C`, `S = e^φ B`), under the
hypotheses of `abs_lqA'_le_poly`; same exponent `n⌈q⌉ + 2n + 2`. -/
theorem abs_lqRHS_pieces_le_poly {ν q : ℝ} (hν : 0 ≤ ν) (hq : 2 ≤ q) {A c0 c1 L R CD M : ℝ}
    (n : ℕ) (hA : 0 ≤ A) (hc0 : 0 ≤ c0) (hc1 : 0 ≤ c1) (hL : 0 ≤ L) (hR : 0 ≤ R)
    (hCD : 0 ≤ CD) (hM : 0 ≤ M) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (φ H : (Fin k → Phase1) → ℝ) (rf : (Fin k → Phase1) → Fin k → Phase1)
      (J C : (Fin k → Phase1) → Fin k → Space) (B : (Fin k → Phase1) → ℝ) (Z : Fin k → Phase1),
      0 ≤ H Z → H Z ≤ c0 → ‖fderiv ℝ H Z‖ ≤ c1 → Real.exp (φ Z) ≤ A * (1 + ‖Z‖) ^ n →
      ‖fderiv ℝ φ Z‖ ≤ L * (1 + ‖Z‖) →
      ‖fderiv ℝ (expWt φ H) Z‖ ≤ CD * (1 + ‖Z‖) ^ (n + 1) * (|H Z| + ‖fderiv ℝ H Z‖) →
      ‖rf Z‖ ≤ R * (1 + ‖Z‖) →
      |∑ i, ∑ c, fderiv ℝ (fderiv ℝ φ) Z (velBasis i c) (velBasis i c)| ≤ M →
      (|expWt φ H Z ^ (q - 2) * ∑ i, ‖velSlot (fderiv ℝ (expWt φ H) Z) i‖ ^ 2| ≤
          K * (1 + ‖Z‖) ^ (n * ⌈q⌉₊ + 2 * n + 2) *
            (|H Z| + ‖fderiv ℝ H Z‖ + ∑ i, (‖J Z i‖ + ‖C Z i‖) + |B Z|)) ∧
      (|expWt φ H Z ^ q * lqBracket ν q φ rf Z| ≤
          K * (1 + ‖Z‖) ^ (n * ⌈q⌉₊ + 2 * n + 2) *
            (|H Z| + ‖fderiv ℝ H Z‖ + ∑ i, (‖J Z i‖ + ‖C Z i‖) + |B Z|)) ∧
      (∀ i, |(q - 1) * expWt φ H Z ^ (q - 2) * ⟪velSlot (fderiv ℝ (expWt φ H) Z) i,
            Real.exp (φ Z) • J Z i + Real.exp (φ Z) • C Z i⟫ +
          expWt φ H Z ^ (q - 1) * ⟪velSlot (fderiv ℝ φ Z) i,
            Real.exp (φ Z) • J Z i + Real.exp (φ Z) • C Z i⟫| ≤
          K * (1 + ‖Z‖) ^ (n * ⌈q⌉₊ + 2 * n + 2) *
            (|H Z| + ‖fderiv ℝ H Z‖ + ∑ i, (‖J Z i‖ + ‖C Z i‖) + |B Z|)) ∧
      (|expWt φ H Z ^ (q - 1) * (Real.exp (φ Z) * B Z)| ≤
          K * (1 + ‖Z‖) ^ (n * ⌈q⌉₊ + 2 * n + 2) *
            (|H Z| + ‖fderiv ℝ H Z‖ + ∑ i, (‖J Z i‖ + ‖C Z i‖) + |B Z|)) := by
  have hq0 : 0 ≤ q := by linarith
  have hq1 : 0 ≤ q - 1 := by linarith
  have hq2 : 0 ≤ q - 2 := by linarith
  set Q := ⌈q⌉₊ with hQ
  set cΦ : ℝ := (A * c0 + 1) ^ Q with hcΦ
  have hcΦ0 : 0 ≤ cΦ := by positivity
  set D0 : ℝ := CD * (c0 + c1) with hD0
  have hD00 : 0 ≤ D0 := by positivity
  set p := n * Q + 2 * n + 2 with hp
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  set K1 := cΦ * k * (CD * D0) with hK1
  set K2 := cΦ * A * (L * R + ν * k * L ^ 2 + ν * M) with hK2
  set K3 := (q - 1) * cΦ * D0 * A + cΦ * L * A with hK3
  set K4 := cΦ * A with hK4
  have hK1n : 0 ≤ K1 := by positivity
  have hK2n : 0 ≤ K2 := by positivity
  have hK3n : 0 ≤ K3 := by positivity
  have hK4n : 0 ≤ K4 := by positivity
  refine ⟨K1 + K2 + K3 + K4, by positivity, ?_⟩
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
  have hJCi : ∀ i, ‖J Z i‖ + ‖C Z i‖ ≤ S := fun i => (Finset.single_le_sum
    (f := fun i => ‖J Z i‖ + ‖C Z i‖) (fun i _ => by positivity) (Finset.mem_univ i)).trans hSJS
  clear_value x e F Dφ DF DH SJ S K1 K2 K3 K4 cΦ D0 p Q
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
  have hDF0 : ‖DF‖ ≤ CD * x ^ (n + 1) * (c0 + c1) := by
    refine hDF.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    rw [hHabs]; linarith
  have hDFS : ‖DF‖ ≤ CD * x ^ (n + 1) * S :=
    hDF.trans (mul_le_mul_of_nonneg_left hHDS (by positivity))
  have hP1 : 0 ≤ F ^ (q - 1) := Real.rpow_nonneg hF0 _
  have hP2 : 0 ≤ F ^ (q - 2) := Real.rpow_nonneg hF0 _
  have hPq : 0 ≤ F ^ q := Real.rpow_nonneg hF0 _
  refine ⟨?_, ?_, fun i => ?_, ?_⟩
  · -- piece 1
    have hs := sum_norm_sq_velSlot_le DF
    have hs0 : 0 ≤ ∑ i, ‖velSlot DF i‖ ^ 2 := Finset.sum_nonneg fun _ _ => by positivity
    rw [abs_of_nonneg (mul_nonneg hP2 hs0)]
    have hDF2 : ‖DF‖ ^ 2 ≤ (CD * x ^ (n + 1) * (c0 + c1)) * (CD * x ^ (n + 1) * S) := by
      rw [sq]; exact mul_le_mul hDF0 hDFS (norm_nonneg _) (by positivity)
    calc F ^ (q - 2) * ∑ i, ‖velSlot DF i‖ ^ 2
        ≤ (cΦ * x ^ (n * Q)) * (k * ((CD * x ^ (n + 1) * (c0 + c1)) * (CD * x ^ (n + 1) * S))) := by
          gcongr
          · exact hΦ _ hq2 (by linarith)
          · exact hs.trans (mul_le_mul_of_nonneg_left hDF2 hk0)
      _ = K1 * (x ^ (n * Q) * x ^ (n + 1) * x ^ (n + 1)) * S := by rw [hK1, hD0]; ring
      _ = K1 * x ^ p * S := by rw [← pow_add, ← pow_add, hp]; ring_nf
      _ ≤ (K1 + K2 + K3 + K4) * x ^ p * S := by gcongr; linarith
  · -- piece 2
    have hβ : |lqBracket ν q φ rf Z| ≤ (L * R + ν * k * L ^ 2 + ν * M) * x ^ 2 := by
      unfold lqBracket
      rw [← hDφdef]
      have h1 : |Dφ (rf Z)| ≤ L * x * (R * x) := by
        rw [← Real.norm_eq_abs]
        exact (Dφ.le_opNorm _).trans (mul_le_mul hDφ hrf (norm_nonneg _) (by positivity))
      have h2 := sum_norm_sq_velSlot_le Dφ
      have h20 : 0 ≤ ∑ i, ‖velSlot Dφ i‖ ^ 2 := Finset.sum_nonneg fun _ _ => by positivity
      have hDφx : ‖Dφ‖ ^ 2 ≤ (L * x) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hDφ 2
      have h2' : ∑ i, ‖velSlot Dφ i‖ ^ 2 ≤ k * (L * x) ^ 2 :=
        h2.trans (mul_le_mul_of_nonneg_left hDφx hk0)
      have hq' : 0 ≤ 1 - 2 / q := by
        rw [sub_nonneg, div_le_one (by linarith)]; exact hq
      have hq'' : 1 - 2 / q ≤ 1 := by
        have : 0 ≤ 2 / q := by positivity
        linarith
      have h3 : |ν * (1 - 2 / q) * ∑ i, ∑ c, fderiv ℝ (fderiv ℝ φ) Z (velBasis i c) (velBasis i c)| ≤
          ν * M := by
        rw [abs_mul, abs_mul, abs_of_nonneg hν, abs_of_nonneg hq']
        calc ν * (1 - 2 / q) * |∑ i, ∑ c, fderiv ℝ (fderiv ℝ φ) Z (velBasis i c) (velBasis i c)|
            ≤ ν * 1 * M := by gcongr
          _ = ν * M := by ring
      have hx2 : 1 ≤ x ^ 2 := one_le_pow₀ hx1
      calc _ ≤ |Dφ (rf Z) + ν * ∑ i, ‖velSlot Dφ i‖ ^ 2| +
            |ν * (1 - 2 / q) * ∑ i, ∑ c, fderiv ℝ (fderiv ℝ φ) Z (velBasis i c) (velBasis i c)| :=
            abs_sub _ _
        _ ≤ (|Dφ (rf Z)| + ν * (k * (L * x) ^ 2)) + ν * M := by
            gcongr
            refine (abs_add_le _ _).trans ?_
            rw [abs_of_nonneg (mul_nonneg hν h20)]
            gcongr
        _ ≤ (L * x * (R * x) + ν * (k * (L * x) ^ 2)) + ν * M * x ^ 2 := by
            have := mul_le_mul_of_nonneg_left hx2 (mul_nonneg hν hM)
            linarith [h1]
        _ = (L * R + ν * k * L ^ 2 + ν * M) * x ^ 2 := by ring
    rw [abs_mul, abs_of_nonneg hPq]
    calc F ^ q * |lqBracket ν q φ rf Z|
        ≤ (cΦ * x ^ (n * Q) * (A * x ^ n * S)) * ((L * R + ν * k * L ^ 2 + ν * M) * x ^ 2) := by
          gcongr
      _ = K2 * x ^ (n * Q + n + 2) * S := by rw [hK2, hK4, pow_add, pow_add]; ring
      _ ≤ (K1 + K2 + K3 + K4) * x ^ p * S := by
          gcongr
          · linarith
          · rw [hp]; omega
  · -- piece 3
    have hv : ‖e • J Z i + e • C Z i‖ ≤ e * S := by
      rw [← smul_add, norm_smul, Real.norm_of_nonneg he0.le]
      exact mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (hJCi i)) he0.le
    have i1 : |⟪velSlot DF i, e • J Z i + e • C Z i⟫| ≤ ‖DF‖ * (e * S) := by
      rw [← Real.norm_eq_abs]
      exact (norm_inner_le_norm _ _).trans (mul_le_mul (norm_velSlot_le DF i) hv (norm_nonneg _)
        (norm_nonneg _))
    have i2 : |⟪velSlot Dφ i, e • J Z i + e • C Z i⟫| ≤ ‖Dφ‖ * (e * S) := by
      rw [← Real.norm_eq_abs]
      exact (norm_inner_le_norm _ _).trans (mul_le_mul (norm_velSlot_le Dφ i) hv (norm_nonneg _)
        (norm_nonneg _))
    calc _ ≤ |(q - 1) * F ^ (q - 2) * ⟪velSlot DF i, e • J Z i + e • C Z i⟫| +
          |F ^ (q - 1) * ⟪velSlot Dφ i, e • J Z i + e • C Z i⟫| := abs_add_le _ _
      _ ≤ (q - 1) * (cΦ * x ^ (n * Q)) * ((CD * x ^ (n + 1) * (c0 + c1)) * (A * x ^ n * S)) +
          (cΦ * x ^ (n * Q)) * ((L * x) * (A * x ^ n * S)) := by
          rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg hq1, abs_of_nonneg hP2, abs_of_nonneg hP1]
          gcongr
          · exact hΦ _ hq2 (by linarith)
          · exact i1.trans (mul_le_mul hDF0 (mul_le_mul_of_nonneg_right he hS0)
              (by positivity) (by positivity))
          · exact hΦ _ hq1 (by linarith)
          · exact i2.trans (mul_le_mul hDφ (mul_le_mul_of_nonneg_right he hS0)
              (by positivity) (by positivity))
      _ = ((q - 1) * cΦ * D0 * A) * x ^ (n * Q + (n + 1) + n) * S +
          (cΦ * L * A) * x ^ (n * Q + 1 + n) * S := by rw [hD0, pow_add, pow_add, pow_add, pow_add]; ring
      _ ≤ ((q - 1) * cΦ * D0 * A) * x ^ p * S + (cΦ * L * A) * x ^ p * S := by
          gcongr
          · rw [hp]; omega
          · rw [hp]; omega
      _ = K3 * x ^ p * S := by rw [hK3]; ring
      _ ≤ (K1 + K2 + K3 + K4) * x ^ p * S := by gcongr; linarith
  · -- piece 4
    rw [abs_mul, abs_of_nonneg hP1, abs_mul, abs_of_nonneg he0.le]
    calc F ^ (q - 1) * (e * |B Z|) ≤ (cΦ * x ^ (n * Q)) * ((A * x ^ n) * S) := by
          gcongr
          exact hΦ _ hq1 (by linarith)
      _ = K4 * x ^ (n * Q + n) * S := by rw [hK4, pow_add]; ring
      _ ≤ (K1 + K2 + K3 + K4) * x ^ p * S := by
          gcongr
          · linarith
          · rw [hp]; omega


/-- **Integrability of the four pieces of `lqRHSDens`** (the hypotheses `hI1`–`hI4` of
`lqAbsorbedData_level`) at one time, from the polynomial domination `abs_lqRHS_pieces_le_poly`
and the `(1 + ‖Z‖)^p`-weighted masses of `H, DH, J, C, B`, `p = n⌈q⌉ + 2n + 2`. -/
theorem integrable_lqRHS_pieces {ν q : ℝ} (hν : 0 ≤ ν) (hq : 2 ≤ q) {n : ℕ}
    {A L R M c0 c1 : ℝ} (hA : 0 ≤ A) (hL : 0 ≤ L) (hR : 0 ≤ R) (hM : 0 ≤ M)
    {φ : (Fin k → Phase1) → ℝ} (hφ : ContDiff ℝ 2 φ)
    (he : ∀ Z, Real.exp (φ Z) ≤ A * (1 + ‖Z‖) ^ n)
    (hDφ : ∀ Z, ‖fderiv ℝ φ Z‖ ≤ L * (1 + ‖Z‖))
    (hΔφ : ∀ Z, |∑ i, ∑ c, fderiv ℝ (fderiv ℝ φ) Z (velBasis i c) (velBasis i c)| ≤ M)
    {H : (Fin k → Phase1) → ℝ} (hH : ContDiff ℝ 1 H) (hH0 : ∀ Z, 0 ≤ H Z)
    (hHc : ∀ Z, ‖H Z‖ ≤ c0) (hDHc : ∀ Z, ‖fderiv ℝ H Z‖ ≤ c1)
    {rf : (Fin k → Phase1) → Fin k → Phase1} (hrfc : Continuous rf)
    (hrf : ∀ Z, ‖rf Z‖ ≤ R * (1 + ‖Z‖))
    {J C : (Fin k → Phase1) → Fin k → Space} {B : (Fin k → Phase1) → ℝ}
    (hJm : ∀ i, AEStronglyMeasurable (fun Z => Real.exp (φ Z) • J Z i))
    (hCm : ∀ i, AEStronglyMeasurable (fun Z => Real.exp (φ Z) • C Z i))
    (hBm : AEStronglyMeasurable (fun Z => Real.exp (φ Z) * B Z))
    (hHw : Integrable fun Z => (1 + ‖Z‖) ^ (n * ⌈q⌉₊ + 2 * n + 2) * ‖H Z‖)
    (hDw : Integrable fun Z => (1 + ‖Z‖) ^ (n * ⌈q⌉₊ + 2 * n + 2) * ‖fderiv ℝ H Z‖)
    (hJw : ∀ i, Integrable fun Z => (1 + ‖Z‖) ^ (n * ⌈q⌉₊ + 2 * n + 2) * ‖J Z i‖)
    (hCw : ∀ i, Integrable fun Z => (1 + ‖Z‖) ^ (n * ⌈q⌉₊ + 2 * n + 2) * ‖C Z i‖)
    (hBw : Integrable fun Z => (1 + ‖Z‖) ^ (n * ⌈q⌉₊ + 2 * n + 2) * ‖B Z‖) :
    Integrable (fun Z => expWt φ H Z ^ (q - 2) * ∑ i, ‖velSlot (fderiv ℝ (expWt φ H) Z) i‖ ^ 2) ∧
    Integrable (fun Z => expWt φ H Z ^ q * lqBracket ν q φ rf Z) ∧
    (∀ i, Integrable (fun Z => (q - 1) * expWt φ H Z ^ (q - 2) *
        ⟪velSlot (fderiv ℝ (expWt φ H) Z) i, Real.exp (φ Z) • J Z i + Real.exp (φ Z) • C Z i⟫ +
      expWt φ H Z ^ (q - 1) *
        ⟪velSlot (fderiv ℝ φ Z) i, Real.exp (φ Z) • J Z i + Real.exp (φ Z) • C Z i⟫)) ∧
    Integrable (fun Z => expWt φ H Z ^ (q - 1) * (Real.exp (φ Z) * B Z)) := by
  have hc0 : 0 ≤ c0 := (norm_nonneg _).trans (hHc 0)
  have hc1 : 0 ≤ c1 := (norm_nonneg _).trans (hDHc 0)
  have hCD : 0 ≤ A * (L + 1) := by positivity
  obtain ⟨K, hK0, hK⟩ := abs_lqRHS_pieces_le_poly (k := k) hν hq n hA hc0 hc1 hL hR hCD hM
  have hS := integrable_polyWeight_domSum (DH := fun Z => fderiv ℝ H Z) hHw le_rfl hDw le_rfl
    hJw (fun i => Finset.single_le_sum (f := fun j => ∫ Z, (1 + ‖Z‖) ^ (n * ⌈q⌉₊ + 2 * n + 2) *
      ‖J Z j‖) (fun j _ => integral_nonneg fun Z => by positivity) (Finset.mem_univ i))
    hCw (fun i => Finset.single_le_sum (f := fun j => ∫ Z, (1 + ‖Z‖) ^ (n * ⌈q⌉₊ + 2 * n + 2) *
      ‖C Z j‖) (fun j _ => integral_nonneg fun Z => by positivity) (Finset.mem_univ i)) hBw le_rfl
  have hG : Integrable fun Z => K * ((1 + ‖Z‖) ^ (n * ⌈q⌉₊ + 2 * n + 2) *
      (|H Z| + ‖fderiv ℝ H Z‖ + ∑ i, (‖J Z i‖ + ‖C Z i‖) + |B Z|)) := hS.1.const_mul K
  have hHle : ∀ Z, H Z ≤ c0 := fun Z =>
    (le_abs_self _).trans (by rw [← Real.norm_eq_abs]; exact hHc Z)
  have hφ1 : Differentiable ℝ φ := hφ.differentiable two_ne_zero
  have hb := fun Z => hK φ H rf J C B Z (hH0 Z) (hHle Z) (hDHc Z) (he Z) (hDφ Z)
    (norm_fderiv_expWt_le_poly (hφ1 Z) (hH.differentiable one_ne_zero Z) hA hL (he Z) (hDφ Z))
    (hrf Z) (hΔφ Z)
  -- continuity
  have hFc1 : ContDiff ℝ 1 (expWt φ H) :=
    ((hφ.of_le (by norm_num)).exp).mul hH
  have hFc : Continuous (expWt φ H) := hFc1.continuous
  have hDFc : Continuous (fderiv ℝ (expWt φ H)) := hFc1.continuous_fderiv one_ne_zero
  have hDφc : Continuous (fderiv ℝ φ) := hφ.continuous_fderiv (by norm_num)
  have hD2c : Continuous (fderiv ℝ (fderiv ℝ φ)) :=
    (hφ.fderiv_right (m := 1) (by norm_num)).continuous_fderiv one_ne_zero
  have hq1 : 0 ≤ q - 1 := by linarith
  have hq2 : 0 ≤ q - 2 := by linarith
  have hpow : ∀ s : ℝ, 0 ≤ s → Continuous fun Z => expWt φ H Z ^ s := fun s hs =>
    hFc.rpow_const (p := s) fun _ => Or.inr hs
  have hgF : ∀ i, Continuous fun Z => velSlot (fderiv ℝ (expWt φ H) Z) i := fun i =>
    (continuous_velSlot i).comp hDFc
  have hpφ : ∀ i, Continuous fun Z => velSlot (fderiv ℝ φ Z) i := fun i =>
    (continuous_velSlot i).comp hDφc
  have hβc : Continuous (lqBracket ν q φ rf) := by
    unfold lqBracket
    refine ((hDφc.clm_apply hrfc).add (continuous_const.mul (continuous_finsetSum _ fun i _ =>
      ((hpφ i).norm.pow 2)))).sub (continuous_const.mul (continuous_finsetSum _ fun i _ =>
        continuous_finsetSum _ fun c _ =>
          (hD2c.clm_apply continuous_const).clm_apply continuous_const))
  have dom : ∀ {f : (Fin k → Phase1) → ℝ}, AEStronglyMeasurable f →
      (∀ Z, |f Z| ≤ K * (1 + ‖Z‖) ^ (n * ⌈q⌉₊ + 2 * n + 2) *
        (|H Z| + ‖fderiv ℝ H Z‖ + ∑ i, (‖J Z i‖ + ‖C Z i‖) + |B Z|)) → Integrable f :=
    fun hm hf => hG.mono' hm (Eventually.of_forall fun Z => by
      rw [Real.norm_eq_abs, ← mul_assoc]; exact hf Z)
  refine ⟨dom ?_ fun Z => (hb Z).1, dom ?_ fun Z => (hb Z).2.1,
    fun i => dom ?_ fun Z => (hb Z).2.2.1 i, dom ?_ fun Z => (hb Z).2.2.2⟩
  · exact ((hpow _ hq2).mul (continuous_finsetSum _ fun i _ =>
      (hgF i).norm.pow 2)).aestronglyMeasurable
  · exact ((hpow _ (by linarith)).mul hβc).aestronglyMeasurable
  · have hv := (hJm i).add (hCm i)
    exact ((continuous_const.mul (hpow _ hq2)).aestronglyMeasurable.mul
      ((hgF i).aestronglyMeasurable.inner hv)).add
      ((hpow _ hq1).aestronglyMeasurable.mul ((hpφ i).aestronglyMeasurable.inner hv))
  · exact (hpow _ hq1).aestronglyMeasurable.mul hBm


section Concrete

open TerminalFieldCoulomb.Potential TerminalFieldCoulomb.Existence TerminalFieldCoulomb.Glassey

variable {ψ : Space → ℝ} {ξ : ℝ → ℝ} {ζ a : ℝ} {b : ℝ → ℝ} {E : ℝ → Space → Space}
  {p q ν ME : ℝ}

/-- **`LqAbsorbedData` at one time for the corrected bulk rate at `G_L`** (the corresponding source passage): for a density
`G` on `PS N`, a mark `w` with `|w|, ‖Dw‖ ≤ C_w`, level `k`, `k + m = N`, the rate
`∫ lqA′` (the bulk of the integrated identity) satisfies the absorbed data with `A₁ = velSupA1 w`,
`D = velLpD p w`, `C_d = 8(2 + M_E²) + 104`, `C_J = C_{S2} = C_flux C_w`, `C_{S1} = C_flux`. -/
theorem lqAbsorbedData_rate_GL (hψ : IsRadialMollifier ψ) (hξ : IsClipProfile ξ) (hζ : 0 < ζ)
    (hζa : ζ < a) (hb : Continuous b) (hbpos : ∀ s, 0 < b s) (hEc : Continuous (Function.uncurry E))
    (hEM : ∀ s x, ‖E s x‖ ≤ ME) (hpq : p.HolderConjugate q) (hq : 4 ≤ q)
    (hν : 0 < ν) (hν1 : ν ≤ 1) {N k m : ℕ} (h : k + m = N)
    {G : PS N → ℝ} (hG : Measurable G) (hGi : Integrable G) (hG0 : ∀ z, 0 ≤ G z)
    (hsym : ∀ (σ : Equiv.Perm (Fin N)) {f : PS N → ℝ}, Measurable f →
      (∃ c, ∀ y, |f y| ≤ c) → ∫ y, G y * f (relabel σ y) = ∫ y, G y * f y)
    {w : Phase1 → ℝ} (hwc : Continuous w) (hDwc : Continuous (fderiv ℝ w)) (hw0 : ∀ z, 0 ≤ w z)
    {Cw : ℝ} (hw : ∀ z, |w z| ≤ Cw) (hDwB : ∀ z, ‖fderiv ℝ w z‖ ≤ Cw) (u : ℝ)
    {c0 c1 : ℝ} (hH1 : ContDiff ℝ 1 (markedMarginalCast k m h G w))
    (hHc : ∀ Z, ‖markedMarginalCast k m h G w Z‖ ≤ c0)
    (hDHc : ∀ Z, ‖fderiv ℝ (markedMarginalCast k m h G w) Z‖ ≤ c1)
    (hHw : Integrable fun Z => (1 + ‖Z‖) ^ (16 * k * ⌈q⌉₊ + 2 * (16 * k) + 2) *
      ‖markedMarginalCast k m h G w Z‖)
    (hDw : Integrable fun Z => (1 + ‖Z‖) ^ (16 * k * ⌈q⌉₊ + 2 * (16 * k) + 2) *
      ‖fderiv ℝ (markedMarginalCast k m h G w) Z‖)
    (hJw : ∀ i, Integrable fun Z => (1 + ‖Z‖) ^ (16 * k * ⌈q⌉₊ + 2 * (16 * k) + 2) *
      ‖fluxJ ψ ζ a k m (fun z => G (castPS h z)) w Z i‖)
    (hCw : ∀ i, Integrable fun Z => (1 + ‖Z‖) ^ (16 * k * ⌈q⌉₊ + 2 * (16 * k) + 2) *
      ‖fluxC ψ ξ a b E u (fun z => G (castPS h z)) w Z i‖)
    (hBw : Integrable fun Z => (1 + ‖Z‖) ^ (16 * k * ⌈q⌉₊ + 2 * (16 * k) + 2) *
      ‖srcS1 ψ ζ a k m (fun z => G (castPS h z)) w Z +
        srcS2 ψ ζ a k m (fun z => G (castPS h z)) w Z +
        omSource (fun z => G (castPS h z)) w
          (fun j y => clipTerm ψ ξ a b E (k + m) u y.1 (Fin.natAdd k j)) Z‖)
    (hMk : Integrable fun Z => ‖retWeight N (fun x => potentialSmooth ψ ζ x - potentialSmooth ψ a x) Z *
      markedMarginalCast k m h G w Z‖ ^ q)
    (hM1 : ∀ m' (h' : k + 1 + m' = N), Integrable fun Z =>
      ‖retWeight N (fun x => potentialSmooth ψ ζ x - potentialSmooth ψ a x) Z *
        markedMarginalCast (k + 1) m' h' G w Z‖ ^ q)
    (hM2 : ∀ m' (h' : k + 2 + m' = N), Integrable fun Z =>
      ‖retWeight N (fun x => potentialSmooth ψ ζ x - potentialSmooth ψ a x) Z *
        markedMarginalCast (k + 2) m' h' G w Z‖ ^ q) :
    LqAbsorbedData k N q ν (Comparison.kappa a q) (8 * (2 + ME ^ 2) + 104)
      (Comparison.fluxConst * Cw) Comparison.fluxConst (Comparison.fluxConst * Cw) (b u)
      (velSupA1 w) (velLpD p w)
      (∫ Z, lqA' ν (logWeight N (fun x => potentialSmooth ψ ζ x - potentialSmooth ψ a x))
        (markedMarginalCast k m h G w) (retField ψ ζ a N E u)
        (fluxJ ψ ζ a k m (fun z => G (castPS h z)) w)
        (fluxC ψ ξ a b E u (fun z => G (castPS h z)) w)
        (fun Z => srcS1 ψ ζ a k m (fun z => G (castPS h z)) w Z +
          srcS2 ψ ζ a k m (fun z => G (castPS h z)) w Z +
          omSource (fun z => G (castPS h z)) w
            (fun j y => clipTerm ψ ξ a b E (k + m) u y.1 (Fin.natAdd k j)) Z)
        (fun x => q * x ^ (q - 1)) (fun x => q * (q - 1) * x ^ (q - 2))
        (fun x => (q - 2) * x ^ q) Z)
      (levelNormQ N (fun x => potentialSmooth ψ ζ x - potentialSmooth ψ a x) q G w k ^ (1 / q))
      (levelNormQ N (fun x => potentialSmooth ψ ζ x - potentialSmooth ψ a x) q G w (k + 1) ^ (1 / q))
      (levelNormQ N (fun x => potentialSmooth ψ ζ x - potentialSmooth ψ a x) q G w (k + 2) ^
        (1 / q)) := by
  subst h
  have ha : 0 < a := hζ.trans hζa
  have hq2 : 2 ≤ q := by linarith
  have hp0 : 0 < p := hpq.pos
  obtain ⟨hGp2, hGK, hGp0, hodd⟩ := zetaPotential_weight_hyp hψ hζ hζa
  set Gp := fun x => potentialSmooth ψ ζ x - potentialSmooth ψ a x with hGpdef
  have hGpm : Measurable Gp := hGp2.continuous.measurable
  obtain ⟨BG, hGB⟩ := exists_pairPot_le hψ hζ ha
  obtain ⟨K, hK0, hK⟩ := exists_norm_kLoc_le hψ hζ ha
  have hBK : ∀ x, ‖kLoc ψ ζ a x‖ ≤ K := hK
  have hME : 0 ≤ ME := (norm_nonneg _).trans (hEM 0 0)
  have hBG : 0 ≤ BG := (hGp0 0).trans (hGB 0)
  have hφ := contDiff_logWeight (N := k + m) (k := k) hGp2 hGp0
  set φ := logWeight (k + m) Gp (k := k) with hφdef
  set H := markedMarginalCast k m rfl G w with hHdef
  have hwm : Measurable w := hwc.measurable
  have hB : ∀ z, velDerivNorm w z ≤ Cw := fun z => (velDerivNorm_le w z).trans (hDwB z)
  have hD := lintegral_velGrad_le_velLpD hp0 hB
  have hDw' : ∀ z, velDerivNorm w z ≤ velSupA1 w := velDerivNorm_le_velSupA1 hB
  have hee : ∀ Z, Real.exp (φ Z) = retWeight (k + m) Gp Z := exp_logWeight hGp0
  have hFe : expWt φ H = fun Z => retWeight (k + m) Gp Z * H Z :=
    funext fun Z => by simp only [expWt, hee]
  -- measurability of the weighted fluxes
  have hpair : Measurable fun Z : Fin k → Phase1 => (u, Z) := measurable_const.prodMk measurable_id
  have hPJ : ∀ i, AEStronglyMeasurable (fun Z => Real.exp (φ Z) •
      fluxJ ψ ζ a k m (fun z => G (castPS rfl z)) w Z i) := fun i => by
    simp only [hee]
    exact (memLp_fluxJ_level hψ hζ hζa hGp0 hGpm hpq hq hG hwm hw hM1 i).aestronglyMeasurable
  have hPC : ∀ i, AEStronglyMeasurable (fun Z => Real.exp (φ Z) •
      fluxC ψ ξ a b E u (fun z => G (castPS rfl z)) w Z i) := fun i => by
    simp only [hee]
    exact ((measurable_retWeight hGpm).smul ((measurable_fluxC_joint (Gc := fun _ => G)
      (wc := fun _ => w) (sc := fun _ => u) hξ hψ ha hb hbpos hEc continuous_const
      (hG.comp measurable_snd) (hwm.comp measurable_snd) i).comp hpair)).aestronglyMeasurable
  have hS1m := (memLp_srcS1_level hψ hζ hζa hGp0 hGpm hpq hq hG hGi hG0 hwm hw hDw' hM1).aestronglyMeasurable
  have hS2m := (memLp_srcS2_level hψ hζ hζa hGp0 hGpm hpq hq hG hGi hG0 hwm hw hDw' hD hM2).aestronglyMeasurable
  have hS3meas : Measurable fun Z => omSource (fun z => G (castPS rfl z)) w
      (fun j y => clipTerm ψ ξ a b E (k + m) u y.1 (Fin.natAdd k j)) Z :=
    (measurable_omSource_joint (Gc := fun _ => G) (wc := fun _ => w) (sc := fun _ => u) hξ hψ
      ha hb hbpos hEc continuous_const (hG.comp measurable_snd) (hwm.comp measurable_snd)
      (hDwc.comp continuous_snd)).comp hpair
  have hS3m : AEStronglyMeasurable fun Z => retWeight (k + m) Gp Z *
      omSource (fun z => G (castPS rfl z)) w
        (fun j y => clipTerm ψ ξ a b E (k + m) u y.1 (Fin.natAdd k j)) Z :=
    ((measurable_retWeight hGpm).mul hS3meas).aestronglyMeasurable
  have hPB : AEStronglyMeasurable fun Z => Real.exp (φ Z) *
      (srcS1 ψ ζ a k m (fun z => G (castPS rfl z)) w Z +
        srcS2 ψ ζ a k m (fun z => G (castPS rfl z)) w Z +
        omSource (fun z => G (castPS rfl z)) w
          (fun j y => clipTerm ψ ξ a b E (k + m) u y.1 (Fin.natAdd k j)) Z) := by
    simp only [hee, mul_add]
    exact (hS1m.add hS2m).add hS3m
  have hrfc : Continuous (retField ψ ζ a (k + m) E u (k := k)) :=
    (continuous_retField hψ hζ ha hEc).comp (continuous_const.prodMk continuous_id)
  obtain ⟨hI1, hI2, hI3, hI4⟩ := integrable_lqRHS_pieces (ν := ν) (q := q) hν.le hq2
    (n := 16 * k) (A := (2 + 2 * k * BG) ^ (8 * k)) (L := 32 * k + 32 * (k : ℝ) ^ 2 * K)
    (R := 1 + ME + k * K) (M := 48 * k) (by positivity) (by positivity) (by positivity)
    (by positivity) hφ (fun Z => by rw [hee]; exact retWeight_le_poly hGp0 hGB Z)
    (norm_fderiv_logWeight_le_lin hGp2 hGK hGp0 hBK)
    (abs_velLap_logWeight_le hGp2 hGK hGp0) hH1
    (fun Z => markedMarginal_nonneg k m hG0 hw0 Z) hHc hDHc hrfc
    (fun Z => norm_retField_le hEM hBK u Z) hPJ hPC hPB hHw hDw hJw hCw hBw
  have hF0 : ∀ Z, 0 ≤ expWt φ H Z := fun Z =>
    mul_nonneg (Real.exp_pos _).le (markedMarginal_nonneg k m hG0 hw0 Z)
  have hS : ∀ Z, Real.exp (φ Z) * (srcS1 ψ ζ a k m (fun z => G (castPS rfl z)) w Z +
        srcS2 ψ ζ a k m (fun z => G (castPS rfl z)) w Z +
        omSource (fun z => G (castPS rfl z)) w
          (fun j y => clipTerm ψ ξ a b E (k + m) u y.1 (Fin.natAdd k j)) Z) =
      retWeight (k + m) Gp Z * srcS1 ψ ζ a k m (fun z => G (castPS rfl z)) w Z +
        retWeight (k + m) Gp Z * srcS2 ψ ζ a k m (fun z => G (castPS rfl z)) w Z +
        retWeight (k + m) Gp Z * omSource (fun z => G (castPS rfl z)) w
          (fun j y => clipTerm ψ ξ a b E (k + m) u y.1 (Fin.natAdd k j)) Z := fun Z => by
    rw [hee]; ring
  have hI4' : Integrable fun Z => expWt φ H Z ^ (q - 1) *
      (retWeight (k + m) Gp Z * srcS1 ψ ζ a k m (fun z => G (castPS rfl z)) w Z +
        retWeight (k + m) Gp Z * srcS2 ψ ζ a k m (fun z => G (castPS rfl z)) w Z +
        retWeight (k + m) Gp Z * omSource (fun z => G (castPS rfl z)) w
          (fun j y => clipTerm ψ ξ a b E (k + m) u y.1 (Fin.natAdd k j)) Z) :=
    hI4.congr (ae_of_all _ fun Z => by simp only [hS Z])
  have hbr := integral_lqRHSDens (μ := volume) (ν := ν) hI1 hI2 hI3 hI4'
  have hbr' := (integral_congr_ae (μ := volume) (ae_of_all _ fun Z => lqA'_eq_q_lqRHSDens (ν := ν) hq2
      φ H (retField ψ ζ a (k + m) E u) (fluxJ ψ ζ a k m (fun z => G (castPS rfl z)) w)
      (fluxC ψ ξ a b E u (fun z => G (castPS rfl z)) w)
      (fun Z => srcS1 ψ ζ a k m (fun z => G (castPS rfl z)) w Z +
        srcS2 ψ ζ a k m (fun z => G (castPS rfl z)) w Z +
        omSource (fun z => G (castPS rfl z)) w
          (fun j y => clipTerm ψ ξ a b E (k + m) u y.1 (Fin.natAdd k j)) Z)
      (fun Z => retWeight (k + m) Gp Z * srcS1 ψ ζ a k m (fun z => G (castPS rfl z)) w Z)
      (fun Z => retWeight (k + m) Gp Z * srcS2 ψ ζ a k m (fun z => G (castPS rfl z)) w Z)
      (fun Z => retWeight (k + m) Gp Z * omSource (fun z => G (castPS rfl z)) w
          (fun j y => clipTerm ψ ξ a b E (k + m) u y.1 (Fin.natAdd k j)) Z)
      Z (hF0 Z) (hS Z))).trans ((integral_const_mul q _).trans (congrArg (q * ·) hbr))
  rw [hbr']
  rw [hFe] at hI1 hI2 hI3 hI4' ⊢
  simp only [hee] at hI3 ⊢
  have hβ : ∀ Z, lqBracket ν q φ (retField ψ ζ a (k + m) E u) Z ≤
      (8 * (2 + ME ^ 2) + 64 * ν) * k := fun Z => by
    simpa only [lqBracket, velSlot, LinearIsometryEquiv.norm_map, velBasis] using
      weightBracket_le (N := k + m) hGp2 hGK hGp0 hodd (hEM u) hν.le hq2 Z
  have hcp : ∀ Z, ∑ i, ‖velSlot (fderiv ℝ φ Z) i‖ ^ 2 ≤ 64 * k := fun Z => by
    simpa only [velSlot, LinearIsometryEquiv.norm_map] using
      sum_norm_sq_velGrad_logWeight_le (N := k + m) hGp2 hGK hGp0 Z
  exact lqAbsorbedData_level_cast (ME := ME) hψ hξ hζ hζa hb hbpos hEc hGp0 hGpm hpq hq hν hν1 rfl
    hG hGi hG0 hsym hwc hDwc hw0 hw hDwB hDw' hD (velLpD_nonneg p w) u hMk hM1 hM2 hβ hcp
    hI1 hI2 hI3 hI4'

end Concrete

section System

open TerminalFieldCoulomb.Potential TerminalFieldCoulomb.Existence TerminalFieldCoulomb.Glassey
open scoped NNReal ENNReal

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ mΩ}
  {ψ : Space → ℝ} {ξ : ℝ → ℝ} {ζ a : ℝ} {b : ℝ → ℝ} {E : ℝ → Space → Space} {ν ME : ℝ}

/-- The `L^q` integrability `‖P_j H_j(r)‖^q ∈ L¹` at every split `j + m' = N`, `r ∈ [0, T]`
(the `hMk`, `hM1`, `hM2` of `lqAbsorbedData_level_cast`), weight `G_L`. -/
theorem integrable_levelWeight_rpow_GL [IsProbabilityMeasure P] {N : ℕ}
    {W W' : ℝ≥0 → Ω → Fin N × Fin 3 → ℝ}
    (hW' : HRS.IsBrownianFiltration P ℱ W') (hae : ∀ᵐ ω ∂P, ∀ t, W' t ω = W t ω)
    (hψ : IsRadialMollifier ψ) (hξ : IsClipProfile ξ) (hζ : 0 < ζ) (hζa : ζ < a)
    (hb : Continuous b) (hbpos : ∀ s, 0 < b s) {DE : ℝ → Space → Space →L[ℝ] Space}
    (hE : IsC1SpaceField E DE) (hEM : ∀ s x, ‖E s x‖ ≤ ME)
    {D2E : ℝ → Space → Space →L[ℝ] (Space →L[ℝ] Space)}
    (hE2 : ∀ t x, HasFDerivAt (DE t) (D2E t x) x)
    (hD2Ec : Continuous (uncurry D2E)) {BE₁ BE₂ : ℝ} (hBE₁ : ∀ t x, ‖DE t x‖ ≤ BE₁)
    (hBE₂ : ∀ t x, ‖D2E t x‖ ≤ BE₂)
    {Y₀ : Ω → PS N} (hY₀ : ∀ t : ℝ, Measurable[ℱ t] Y₀) {Y : ℝ → Ω → PS N}
    (hY : HRS.IsAdditiveSDESolution P ℱ W (zetaAuxDrift ψ ξ ζ a b E N)
      (noiseVec N ν) Y₀ (fun _ => ⊤) Y)
    {G₀ : PS N → ℝ} (hG₀ : ContDiff ℝ 2 G₀) (hG₀s : HasCompactSupport G₀)
    (hlaw : P.map Y₀ = volume.withDensity fun y => ENNReal.ofReal (G₀ y))
    (hG₀σ : ∀ (σ : Equiv.Perm (Fin N)) y, G₀ (relabel σ y) = G₀ y) {T : ℝ} (hT : 0 < T)
    (Ψ : ℝ → Ω → PS N ≃ₜ PS N)
    (hΨ : ∀ t, 0 ≤ t → ∀ ω y, Ψ t ω (HRS.picardLim (zetaAuxDrift ψ ξ ζ a b E N)
        (noiseVec N ν) (fun s => W' s ω) y t) = y)
    (hjm : ∀ t, 0 ≤ t → Measurable fun p : Ω × PS N => Ψ t p.1 p.2)
    (h0 : ∀ s z, 0 ≤ auxDens P G₀ Ψ s z)
    (hmass : ∀ s, 0 ≤ s → Measurable (auxDens P G₀ Ψ s) ∧ Integrable (auxDens P G₀ Ψ s) ∧
        ∫ z, auxDens P G₀ Ψ s z = 1)
    (hdens : ∀ s, 0 ≤ s → ∀ h : PS N → ℝ, Measurable h → (∃ c, ∀ y, |h y| ≤ c) →
        ∫ ω, h (Y s ω) ∂P = ∫ z, auxDens P G₀ Ψ s z * h z)
    {w : ℝ → Phase1 → ℝ} (hw : HRS.IsC12On T univ w)
    (hw0 : ∀ s ∈ Icc 0 T, ∀ z, 0 ≤ w s z) {B : ℝ} (hwB : ∀ s ∈ Icc 0 T, ∀ z, |w s z| ≤ B)
    (hDwB : ∀ s ∈ Icc 0 T, ∀ z, ‖fderiv ℝ (w s) z‖ ≤ B)
    {q : ℝ} (hq : 1 ≤ q) {r : ℝ} (hr : r ∈ Icc 0 T) (j m' : ℕ) (h' : j + m' = N) :
    Integrable fun Z => ‖retWeight N (fun x => potentialSmooth ψ ζ x - potentialSmooth ψ a x) Z *
      markedMarginalCast j m' h' (auxDens P G₀ Ψ r) (w r) Z‖ ^ q := by
  have ha : 0 < a := hζ.trans hζa
  obtain ⟨hGp2, -, hGp0, -⟩ := zetaPotential_weight_hyp hψ hζ hζa
  obtain ⟨BG, hGB⟩ := exists_pairPot_le hψ hζ ha
  have hwm : ∀ s ∈ Icc 0 T, Measurable (w s) := fun s hs =>
    (isC12On_continuous_slice hw hs).measurable
  obtain ⟨c₀, c₁, c₂, d₀, d₁, d₂, hH⟩ := markedMarginal_unif_clamped (P := P) j m' h' hW' hψ hξ hζ ha
    hb hbpos hE hE2 hD2Ec hBE₁ hBE₂ hEM ν hG₀ hG₀s hT.le Ψ hΨ hjm hwm hwB
    (⌈16 * (j : ℝ) * q⌉₊ + 0)
  obtain ⟨h1, h2, -, -, h5, -, -⟩ := hH r
  rw [tclamp_eq hr] at h1 h2 h5
  have hH0 : ∀ Z, 0 ≤ markedMarginalCast j m' h' (auxDens P G₀ Ψ r) (w r) Z := fun Z =>
    markedMarginal_nonneg j m' (fun _ => h0 _ _) (hw0 r hr) Z
  have hc0 : 0 ≤ c₀ := (norm_nonneg _).trans (h2 0)
  have hI := integrable_retWeight_mul_rpow (N := N) hGp0 hGB hGp2.continuous.measurable hc0 hq
    h1.continuous.measurable hH0 (fun Z => (le_abs_self _).trans (by
      rw [← Real.norm_eq_abs]; exact h2 Z)) (le_max_right d₀ 0)
    (h5.trans (ENNReal.ofReal_le_ofReal (le_max_left _ _)))
  refine hI.congr (ae_of_all _ fun Z => ?_)
  have hP : 0 ≤ retWeight N (fun x => potentialSmooth ψ ζ x - potentialSmooth ψ a x) Z *
      markedMarginalCast j m' h' (auxDens P G₀ Ψ r) (w r) Z :=
    mul_nonneg (Comparison.weightP_pos (N := N) hGp0 _).le (hH0 Z)
  beta_reduce
  rw [Real.norm_of_nonneg hP]

/-- **`hdat` of `cmp_barrier_of_absorbed_GL` at one time** (the corresponding source passage): for `r ∈ [0, T]` and every
`k ≤ N`, the bulk rate `lqLevelRate` satisfies the absorbed data with `A₁ = velSupA1 (w r)`,
`D = velLpD p (w r)` and the constants `C_d = 8(2 + M_E²) + 104`, `C_J = C_{S2} = C_flux B`,
`C_{S1} = C_flux` (independent of `R, k, N, ζ, t, x`). -/
theorem lqAbsorbedData_levelRate_GL [IsProbabilityMeasure P] {N : ℕ}
    {W W' : ℝ≥0 → Ω → Fin N × Fin 3 → ℝ}
    (hW' : HRS.IsBrownianFiltration P ℱ W') (hae : ∀ᵐ ω ∂P, ∀ t, W' t ω = W t ω)
    (hψ : IsRadialMollifier ψ) (hξ : IsClipProfile ξ) (hζ : 0 < ζ) (hζa : ζ < a)
    (hb : Continuous b) (hbpos : ∀ s, 0 < b s) {DE : ℝ → Space → Space →L[ℝ] Space}
    (hE : IsC1SpaceField E DE) (hEM : ∀ s x, ‖E s x‖ ≤ ME)
    {D2E : ℝ → Space → Space →L[ℝ] (Space →L[ℝ] Space)}
    (hE2 : ∀ t x, HasFDerivAt (DE t) (D2E t x) x)
    (hD2Ec : Continuous (uncurry D2E)) {BE₁ BE₂ : ℝ} (hBE₁ : ∀ t x, ‖DE t x‖ ≤ BE₁)
    (hBE₂ : ∀ t x, ‖D2E t x‖ ≤ BE₂)
    {Y₀ : Ω → PS N} (hY₀ : ∀ t : ℝ, Measurable[ℱ t] Y₀) {Y : ℝ → Ω → PS N}
    (hY : HRS.IsAdditiveSDESolution P ℱ W (zetaAuxDrift ψ ξ ζ a b E N)
      (noiseVec N ν) Y₀ (fun _ => ⊤) Y)
    {G₀ : PS N → ℝ} (hG₀ : ContDiff ℝ 2 G₀) (hG₀s : HasCompactSupport G₀)
    (hlaw : P.map Y₀ = volume.withDensity fun y => ENNReal.ofReal (G₀ y))
    (hG₀σ : ∀ (σ : Equiv.Perm (Fin N)) y, G₀ (relabel σ y) = G₀ y) {T : ℝ} (hT : 0 < T)
    (Ψ : ℝ → Ω → PS N ≃ₜ PS N)
    (hΨ : ∀ t, 0 ≤ t → ∀ ω y, Ψ t ω (HRS.picardLim (zetaAuxDrift ψ ξ ζ a b E N)
        (noiseVec N ν) (fun s => W' s ω) y t) = y)
    (hjm : ∀ t, 0 ≤ t → Measurable fun p : Ω × PS N => Ψ t p.1 p.2)
    (h0 : ∀ s z, 0 ≤ auxDens P G₀ Ψ s z)
    (hmass : ∀ s, 0 ≤ s → Measurable (auxDens P G₀ Ψ s) ∧ Integrable (auxDens P G₀ Ψ s) ∧
        ∫ z, auxDens P G₀ Ψ s z = 1)
    (hdens : ∀ s, 0 ≤ s → ∀ h : PS N → ℝ, Measurable h → (∃ c, ∀ y, |h y| ≤ c) →
        ∫ ω, h (Y s ω) ∂P = ∫ z, auxDens P G₀ Ψ s z * h z)
    {w : ℝ → Phase1 → ℝ} (hw : HRS.IsC12On T univ w)
    (hw0 : ∀ s ∈ Icc 0 T, ∀ z, 0 ≤ w s z) {B : ℝ} (hwB : ∀ s ∈ Icc 0 T, ∀ z, |w s z| ≤ B)
    (hDwB : ∀ s ∈ Icc 0 T, ∀ z, ‖fderiv ℝ (w s) z‖ ≤ B)
    {p q : ℝ} (hpq : p.HolderConjugate q) (hq : 4 ≤ q) (hν : 0 < ν) (hν1 : ν ≤ 1)
    {k : ℕ} (hk : k ≤ N) {r : ℝ} (hr : r ∈ Icc 0 T) :
    LqAbsorbedData k N q ν (Comparison.kappa a q) (8 * (2 + ME ^ 2) + 104)
      (Comparison.fluxConst * B) Comparison.fluxConst (Comparison.fluxConst * B) (b r)
      (velSupA1 (w r)) (velLpD p (w r))
      (lqLevelRate P G₀ Ψ T w q ν ψ ξ ζ a b E k r)
      (levelNormQ N (fun x => potentialSmooth ψ ζ x - potentialSmooth ψ a x) q
        (auxDens P G₀ Ψ r) (w r) k ^ (1 / q))
      (levelNormQ N (fun x => potentialSmooth ψ ζ x - potentialSmooth ψ a x) q
        (auxDens P G₀ Ψ r) (w r) (k + 1) ^ (1 / q))
      (levelNormQ N (fun x => potentialSmooth ψ ζ x - potentialSmooth ψ a x) q
        (auxDens P G₀ Ψ r) (w r) (k + 2) ^ (1 / q)) := by
  have ha : 0 < a := hζ.trans hζa
  have hq1 : (1 : ℝ) ≤ q := by linarith
  have hkm : k + (N - k) = N := Nat.add_sub_cancel' hk
  have hwm : ∀ s ∈ Icc 0 T, Measurable (w s) := fun s hs =>
    (isC12On_continuous_slice hw hs).measurable
  have hrate : lqLevelRate P G₀ Ψ T w q ν ψ ξ ζ a b E k r =
      ∫ x, lqACast k (N - k) hkm P G₀ Ψ T w (fun x => potentialSmooth ψ ζ x - potentialSmooth ψ a x)
        q ν ψ ξ ζ a b E r x := by
    simp only [lqLevelRate, hk, ↓reduceDIte]
  rw [hrate]
  simp only [lqACast, tclamp_eq hr]
  set pw := 16 * k * ⌈q⌉₊ + 2 * (16 * k) + 2
  obtain ⟨c₀, c₁, c₂, d₀, d₁, d₂, hH⟩ := markedMarginal_unif_clamped (P := P) k (N - k) hkm hW' hψ hξ hζ ha
    hb hbpos hE hE2 hD2Ec hBE₁ hBE₂ hEM ν hG₀ hG₀s hT.le Ψ hΨ hjm hwm hwB pw
  obtain ⟨dJ, dC, dB, hF⟩ := flux_polyWeight_unif_cast k (N - k) hkm hW' hae hψ hξ hζ ha hb hbpos hE hEM
    ν hY₀ hY hG₀ hG₀s hlaw hG₀σ hT.le Ψ hΨ hjm h0 hmass hdens hw hw0 hwB hDwB pw
  obtain ⟨h1, h2, h3, -, h5, h6, -⟩ := hH r
  obtain ⟨hJ, hC, hBs⟩ := hF r
  rw [tclamp_eq hr] at h1 h2 h3 h5 h6 hJ hC hBs
  have hHw := integrable_polyWeight_of_lintegral_le h1.continuous.aestronglyMeasurable
    (le_max_right d₀ 0) (h5.trans (ENNReal.ofReal_le_ofReal (le_max_left _ _)))
  have hDw := integrable_polyWeight_of_lintegral_le
    (h1.continuous_fderiv (by norm_num)).aestronglyMeasurable
    (le_max_right d₁ 0) (h6.trans (ENNReal.ofReal_le_ofReal (le_max_left _ _)))
  have hsym : ∀ (σ : Equiv.Perm (Fin N)) {f : PS N → ℝ}, Measurable f →
      (∃ c, ∀ y, |f y| ≤ c) → ∫ y, auxDens P G₀ Ψ r y * f (relabel σ y) =
        ∫ y, auxDens P G₀ Ψ r y * f y := fun σ f hf ⟨c, hc⟩ =>
    zetaAux_density_relabel hW' hae hψ hξ hζ ha hb hbpos hE.toIsLipSpaceField (hY₀ 0) hY
      hG₀.continuous.measurable hlaw hG₀σ hr.1 (hdens r hr.1) σ hf hc
  have hM := integrable_levelWeight_rpow_GL hW' hae hψ hξ hζ hζa hb hbpos hE hEM hE2 hD2Ec hBE₁
    hBE₂ hY₀ hY hG₀ hG₀s hlaw hG₀σ hT Ψ hΨ hjm h0 hmass hdens hw hw0 hwB hDwB hq1 hr
  exact lqAbsorbedData_rate_GL hψ hξ hζ hζa hb hbpos hE.continuous hEM hpq hq hν hν1 hkm
    (hmass r hr.1).1 (hmass r hr.1).2.1 (h0 r) hsym (isC12On_continuous_slice hw hr)
    (isC12On_continuous_fderiv_slice hw hr) (hw0 r hr) (hwB r hr) (hDwB r hr) r
    (h1.of_le (by norm_num)) h2 h3 hHw.1 hDw.1 (fun i => (hJ i).1) (fun i => (hC i).1) hBs.1
    (hM k (N - k) hkm) (hM (k + 1)) (hM (k + 2))

end System

section Compose

open TerminalFieldCoulomb.Potential TerminalFieldCoulomb.Existence TerminalFieldCoulomb.Glassey
open scoped NNReal ENNReal

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ mΩ}
  {ψ : Space → ℝ} {ξ : ℝ → ℝ} {ζ a : ℝ} {b : ℝ → ℝ} {E : ℝ → Space → Space} {ν : ℝ}

/-- The diagonal-plus-flux constant `C` of eq:normineq for the concrete data at `G_L`:
`normineq_const C_d C_J C_{S1} C_{S2}` with `C_d = 8(2 + M_E²) + 104`, `C_J = C_{S2} = C_flux B`,
`C_{S1} = C_flux` (`B` bounds `|w|, ‖Dw‖`; `M_E` bounds the field). -/
noncomputable def barrierConstGL (ME B : ℝ) : ℝ :=
  normineq_const (8 * (2 + ME ^ 2) + 104) (Comparison.fluxConst * B) Comparison.fluxConst
    (Comparison.fluxConst * B)

theorem velSupA1_nonneg_of_le {w : Phase1 → ℝ} {B : ℝ} (hB : ∀ z, velDerivNorm w z ≤ B) :
    0 ≤ velSupA1 w :=
  (norm_nonneg _).trans (velDerivNorm_le_velSupA1 hB 0)

set_option maxHeartbeats 1600000 in
/-- **eq:barrier for one concrete system at `G_L`, data discharged** (the corresponding source passage). The constant
`C₀ = C₀(f₀, q, L)` is chosen first (`levelNormQ_prepared_init_le_GL`). For a system launched from
the prepared density with `p ≥ 1/2` and a positive bounded mark `w` solving the prescribed backward
equation with `∫ f₀ w(0) = 1`, with `D(s) = velLpD (q/(q−1)) (w s)`, `A₁(s) = velSupA1 (w s)`,
`C = normineq_const C_d C_J C_{S1} C_{S2}` (`C_d = 8(2 + M_E²) + 104`, `C_J = C_{S2} = C_flux B`,
`C_{S1} = C_flux`) and `B_* = barB C₀ C T`: if `q b² ≤ ν`, the smallness
`C(q/ν)κ²B_*² + CκA₁B_* ≤ 1` holds on `[0, t]` and `C(B_* + B_*²) ≤ C_*`, then
`M_k(s) ≤ 2e^{16R} B_*^k exp(C_* N ∫₀ˢ D(κ + b))` for all `k ≤ N`, `s ∈ [0, t]`. -/
theorem cmp_barrier_GL {f₀ : Phase → ℝ} (hf₀ : IsAdmissibleDatum f₀) (hf₀2 : ContDiff ℝ 2 f₀)
    {q : ℝ} (hq : 4 ≤ q) {L : ℝ} (hL : 0 ≤ L) :
    ∃ C0 : ℝ, 0 ≤ C0 ∧ ∀ [IsProbabilityMeasure P] {N : ℕ} (hN : 1 ≤ N)
    {W W' : ℝ≥0 → Ω → Fin N × Fin 3 → ℝ}
    (hW' : HRS.IsBrownianFiltration P ℱ W') (hae : ∀ᵐ ω ∂P, ∀ t, W' t ω = W t ω)
    (hψ : IsRadialMollifier ψ) (hξ : IsClipProfile ξ) (hζ : 0 < ζ) (hζa : ζ < a)
    (hb : Continuous b) (hbpos : ∀ s, 0 < b s) {DE : ℝ → Space → Space →L[ℝ] Space}
    (hE : IsC1SpaceField E DE) {ME : ℝ} (hEM : ∀ s x, ‖E s x‖ ≤ ME)
    {D2E : ℝ → Space → Space →L[ℝ] (Space →L[ℝ] Space)}
    (hE2 : ∀ t x, HasFDerivAt (DE t) (D2E t x) x)
    (hD2Ec : Continuous (uncurry D2E)) {BE₁ BE₂ : ℝ} (hBE₁ : ∀ t x, ‖DE t x‖ ≤ BE₁)
    (hBE₂ : ∀ t x, ‖D2E t x‖ ≤ BE₂)
    {η χ : ℝ → ℝ} {R p : ℝ} (hη : IsExcessCut η L) (hη2 : ContDiff ℝ 2 η) (hχ : IsAcceptCut χ)
    (hχ2 : ContDiff ℝ 2 χ) (hR : 0 < R) (hp : 1 / 2 ≤ p)
    {Y₀ : Ω → PS N} (hY₀ : ∀ t : ℝ, Measurable[ℱ t] Y₀) {Y : ℝ → Ω → PS N}
    (hY : HRS.IsAdditiveSDESolution P ℱ W (zetaAuxDrift ψ ξ ζ a b E N)
      (noiseVec N ν) Y₀ (fun _ => ⊤) Y)
    (hlaw : P.map Y₀ = volume.withDensity fun y => ENNReal.ofReal (preparedDensityPS χ η R p f₀ y))
    {T : ℝ} (hT : 0 < T)
    {w : ℝ → Phase1 → ℝ} (hw : HRS.IsC12On T univ w) (hbw : IsBackwardSol T ν E w)
    (hw0 : ∀ s ∈ Icc 0 T, ∀ z, 0 ≤ w s z) {B : ℝ} (hwB : ∀ s ∈ Icc 0 T, ∀ z, |w s z| ≤ B)
    (hDwB : ∀ s ∈ Icc 0 T, ∀ z, ‖fderiv ℝ (w s) z‖ ≤ B)
    (hwint : Integrable (fun z : Phase1 => f₀ (toPhaseL z) * w 0 z))
    (hwnorm : ∫ z : Phase1, f₀ (toPhaseL z) * w 0 z = 1)
    (hν : 0 < ν) (hν1 : ν ≤ 1) {t : ℝ} (ht : 0 ≤ t) (htT : t ≤ T),
    ∃ Ψ : ℝ → Ω → PS N ≃ₜ PS N,
      (∀ t, 0 ≤ t → ∀ ω y, Ψ t ω (HRS.picardLim (zetaAuxDrift ψ ξ ζ a b E N)
        (noiseVec N ν) (fun s => W' s ω) y t) = y) ∧
      ∀ {Cs : ℝ}, (∀ s ∈ Icc 0 t, q * b s ^ 2 ≤ ν) →
      (∀ s ∈ Icc 0 t,
        barrierConstGL ME B * (q / ν) * Comparison.kappa a q ^ 2 *
            barB C0 (barrierConstGL ME B) T ^ 2 +
          barrierConstGL ME B * Comparison.kappa a q * velSupA1 (w s) *
            barB C0 (barrierConstGL ME B) T ≤ 1) →
      barrierConstGL ME B *
        (barB C0 (barrierConstGL ME B) T +
          barB C0 (barrierConstGL ME B) T ^ 2) ≤ Cs →
      ∀ k ≤ N, ∀ s ∈ Icc 0 t,
        levelNormQ N (fun x => potentialSmooth ψ ζ x - potentialSmooth ψ a x) q
            (auxDens P (preparedDensityPS χ η R p f₀) Ψ s) (w s) k ^ (1 / q) ≤
          2 * Real.exp (16 * R) * barB C0 (barrierConstGL ME B) T ^ k *
            Real.exp (Cs * N * ∫ u in (0 : ℝ)..s,
              velLpD (q / (q - 1)) (w u) * (Comparison.kappa a q + b u)) := by
  have hq0 : 0 < q := by linarith
  obtain ⟨C0, hC0, hinit⟩ := levelNormQ_prepared_init_le_GL hf₀ hq0 hL
  refine ⟨C0, hC0, ?_⟩
  intro _ N hN W W' hW' hae hψ hξ hζ hζa hb hbpos DE hE ME hEM D2E hE2 hD2Ec BE₁ BE₂ hBE₁ hBE₂
    η χ R p hη hη2 hχ hχ2 hR hp Y₀ hY₀ Y hY hlaw T hT w hw hbw hw0 B hwB hDwB hwint hwnorm hν hν1
    t ht htT
  have ha : 0 < a := hζ.trans hζa
  have hpq : (q / (q - 1)).HolderConjugate q :=
    (Real.HolderConjugate.conjExponent (by linarith : (1 : ℝ) < q)).symm
  have hp0 : 0 < q / (q - 1) := hpq.pos
  have hq2 : 2 ≤ q := by linarith
  obtain ⟨hG₀, hG₀s⟩ := preparedDensityPS_C2c (N := N) (p := p) hf₀ hf₀2 hη hη2 hL hχ hχ2 hR hN
  have hpp : 0 < p := by linarith
  have hG₀0 := preparedDensityPS_nonneg (N := N) (η := η) (R := R) hf₀ hχ hpp.le
  obtain ⟨Ψ, hΨ, hjm, h0, hmass, hdens, hGcont, -⟩ := aux_density_regular (k := N) (m := 0)
    hW' hae hψ hξ hζ ha hb hbpos hE hE2 hD2Ec hBE₁ hBE₂ hEM hY₀ hY hG₀ hG₀s hG₀0 hlaw hT
  refine ⟨Ψ, hΨ, ?_⟩
  intro Cs hqb hsmall hCs
  obtain ⟨hNc, hgi, hrep⟩ := lq_level_identity_GL hW' hae hψ hξ hζ ha hb hbpos hE hEM hν.le hE2
    hD2Ec hBE₁ hBE₂ hY₀ hY hG₀ hG₀s hG₀0 hlaw (preparedDensityPS_relabel χ η R p f₀) hT Ψ hΨ hjm h0
    hmass hdens hGcont hw hbw hw0 hwB hDwB hζa hq2 ht htT
  have hG0eq : auxDens P (preparedDensityPS χ η R p f₀) Ψ 0 = preparedDensityPS χ η R p f₀ :=
    auxDens_zero hW' hψ hξ hζ ha hb hbpos hE.toIsLipSpaceField hΨ
  have hκ : 0 ≤ Comparison.kappa a q := by unfold Comparison.kappa; positivity
  have hsub : ∀ s ∈ Icc 0 t, s ∈ Icc 0 T := fun s hs => ⟨hs.1, hs.2.trans htT⟩
  have hvB : ∀ s ∈ Icc 0 T, ∀ z, velDerivNorm (w s) z ≤ B := fun s hs z =>
    (velDerivNorm_le _ _).trans (hDwB s hs z)
  have hDi : IntervalIntegrable (fun u => velLpD (q / (q - 1)) (w u)) volume 0 t :=
    intervalIntegrable_velLpD hp0 ht
      (hw.cont_fderiv.mono (prod_mono (Icc_subset_Icc le_rfl htT) subset_rfl))
      (fun s hs z => hvB s (hsub s hs) z)
  have h0T : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, hT.le⟩
  refine eq_barrier_of_absorbed hq2 hν hν1 hκ hC0 (nonneg_of_normineq_barB_le hCs) ht htT hDi hb
    (fun s => velLpD_nonneg _ _) (fun s => (hbpos s).le) hqb
    (fun s hs => velSupA1_nonneg_of_le (hvB s (hsub s hs))) levelNormQ_hnn levelNormQ_htop hNc hgi
    hrep (fun k hk => ae_of_all _ fun r hr _ => lqAbsorbedData_levelRate_GL hW' hae hψ hξ hζ hζa
      hb hbpos hE hEM hE2 hD2Ec hBE₁ hBE₂ hY₀ hY hG₀ hG₀s hlaw
      (preparedDensityPS_relabel χ η R p f₀) hT Ψ hΨ hjm h0 hmass hdens hw hw0 hwB hDwB hpq hq hν
      hν1 hk ⟨hr.1.le, hr.2.trans htT⟩)
    (fun k hk => ?_) hsmall hCs
  rw [hG0eq]
  exact (hinit ψ ζ a hψ hζ hζa η χ R p N (w 0) hη hχ hR hN hp
    (isC12On_continuous_slice hw h0T).measurable (hw0 0 h0T) hwint hwnorm k hk).1

end Compose

end TerminalFieldCoulomb.Hierarchy
