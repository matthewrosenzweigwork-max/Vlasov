import Mathlib
import TerminalFieldCoulomb.Cube.SignedEstimate
import TerminalFieldCoulomb.Potential.PresKernelIntegrals

/-!
# `D_s ∈ L^p` for `p ≥ 2` (A118 item (1))

`D = (K * φ_a) * (μ^x - ρ)` (`cubeSignedD`, the corresponding source passage) is continuous, and since
`|K * φ_a (z)| ≤ C max(|z|, a)⁻²` (`exists_bound_kernelSmooth_zero`) while the atoms `xⱼ` and the
support of `ρ` lie in a ball, `|D(y)| ≤ M (1 + |y|)⁻²`.  As `2p > 3` for `p ≥ 2`, `D ∈ L^p`.
In particular `‖D_s‖_p < ∞`, needed for the Gronwall step at the corresponding source passage.

* `inv_sq_max_le_of_norm_le`: `max(|y - w|, a)⁻² ≤ (2(R+1)/min(a,1))² (1 + |y|)⁻²` for `|w| ≤ R`;
* `memLp_of_norm_le_inv_one_add_sq`: the `L^p` criterion on `Space`;
* `norm_cubeSignedD_le`: the pointwise decay of `D`;
* `memLp_cubeSignedD`, `memLp_cubeSignedD_spatialDensity`, `eLpNorm_cubeSignedD_lt_top`.
-/

namespace TerminalFieldCoulomb.Cube

open MeasureTheory Set Metric
open scoped ENNReal
open TerminalFieldCoulomb TerminalFieldCoulomb.Potential TerminalFieldCoulomb.Hierarchy

/-- For `‖w‖ ≤ R`: `(max ‖y - w‖ a)⁻² ≤ (2(R+1)/min a 1)² (1 + ‖y‖)⁻²`. -/
theorem inv_sq_max_le_of_norm_le {a R : ℝ} (ha : 0 < a) (hR : 0 ≤ R) {w : Space} (hw : ‖w‖ ≤ R)
    (y : Space) :
    ((max ‖y - w‖ a) ^ 2)⁻¹ ≤ (2 * (R + 1) / min a 1) ^ 2 * ((1 + ‖y‖) ^ 2)⁻¹ := by
  set m := min a 1 with hm
  set M := max ‖y - w‖ a with hM
  have hm0 : 0 < m := lt_min ha one_pos
  have hma : m ≤ a := min_le_left _ _
  have hm1 : m ≤ 1 := min_le_right _ _
  have hMa : a ≤ M := le_max_right _ _
  have hMy : ‖y - w‖ ≤ M := le_max_left _ _
  have hM0 : 0 < M := ha.trans_le hMa
  have hy : ‖y‖ ≤ ‖y - w‖ + R := by
    calc ‖y‖ = ‖(y - w) + w‖ := by rw [sub_add_cancel]
      _ ≤ ‖y - w‖ + ‖w‖ := norm_add_le _ _
      _ ≤ ‖y - w‖ + R := by linarith
  have hkey : m * (1 + ‖y‖) ≤ 2 * (R + 1) * M := by
    have h1 : m * ‖y - w‖ ≤ M := (mul_le_of_le_one_left (norm_nonneg _) hm1).trans hMy
    have h2 : m * R ≤ M * R := mul_le_mul_of_nonneg_right (hma.trans hMa) hR
    nlinarith
  have hpos : 0 < (1 + ‖y‖) / (2 * (R + 1) / m) := by positivity
  have hle : (1 + ‖y‖) / (2 * (R + 1) / m) ≤ M := by
    rw [div_div_eq_mul_div, div_le_iff₀ (by positivity)]
    linarith
  calc ((max ‖y - w‖ a) ^ 2)⁻¹ ≤ (((1 + ‖y‖) / (2 * (R + 1) / m)) ^ 2)⁻¹ :=
        inv_anti₀ (by positivity) (pow_le_pow_left₀ hpos.le hle 2)
    _ = (2 * (R + 1) / m) ^ 2 * ((1 + ‖y‖) ^ 2)⁻¹ := by
        rw [div_pow, inv_div, div_eq_mul_inv]

/-- An a.e.-strongly measurable `g` on `Space` with `‖g y‖ ≤ M (1 + ‖y‖)⁻²` lies in `L^p`,
`p ≥ 2`. -/
theorem memLp_of_norm_le_inv_one_add_sq {E : Type*} [NormedAddCommGroup E] {g : Space → E}
    (hg : AEStronglyMeasurable g volume) {M : ℝ} (hM : ∀ y, ‖g y‖ ≤ M * ((1 + ‖y‖) ^ 2)⁻¹)
    {p : ℝ} (hp : 2 ≤ p) : MemLp g (ENNReal.ofReal p) volume := by
  have hp0 : 0 < p := by linarith
  have hb : ∀ y : Space, 0 < 1 + ‖y‖ := fun y => by positivity
  have h0 : MemLp (fun y : Space => (1 + ‖y‖) ^ (-2 : ℝ)) (ENNReal.ofReal p) volume := by
    rw [← integrable_norm_rpow_iff (Measurable.aestronglyMeasurable (by fun_prop)) (by simp [hp0]) ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal hp0.le]
    have hfin : (Module.finrank ℝ Space : ℝ) < 2 * p := by
      have : Module.finrank ℝ Space = 3 := by simp [Space]
      rw [this]; push_cast; linarith
    refine (integrable_one_add_norm (μ := (volume : Measure Space)) hfin).congr
      (Filter.Eventually.of_forall fun y => ?_)
    simp only
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (hb y).le _), ← Real.rpow_mul (hb y).le]
    congr 1; ring
  refine h0.of_le_mul (c := M) hg (Filter.Eventually.of_forall fun y => ?_)
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (hb y).le _), Real.rpow_neg (hb y).le,
    Real.rpow_two]
  exact hM y

variable {φ : Space → ℝ}

/-- **Decay of `D`**: if the support of `ρ` is bounded, then `‖D(y)‖ ≤ M (1 + ‖y‖)⁻²`. -/
theorem norm_cubeSignedD_le (hφ : IsRadialMollifier φ) {a : ℝ} (ha : 0 < a) (N : ℕ)
    (x : Existence.Cfg N) {ρ : Space → ℝ} (hρ : Integrable ρ) {Rρ : ℝ}
    (hRρ : ∀ w, ρ w ≠ 0 → ‖w‖ ≤ Rρ) :
    ∃ M : ℝ, ∀ y, ‖cubeSignedD φ a N x ρ y‖ ≤ M * ((1 + ‖y‖) ^ 2)⁻¹ := by
  obtain ⟨C, hC0, hC⟩ := hφ.exists_bound_kernelSmooth_zero
  set R : ℝ := max (max Rρ (∑ j, ‖x j‖)) 0 with hRdef
  have hR0 : 0 ≤ R := le_max_right _ _
  set k : ℝ := (2 * (R + 1) / min a 1) ^ 2 with hk
  have hk0 : 0 ≤ k := sq_nonneg _
  have hK : ∀ w : Space, ‖w‖ ≤ R → ∀ y : Space,
      ‖kernelSmooth φ a (y - w)‖ ≤ C * k * ((1 + ‖y‖) ^ 2)⁻¹ := fun w hw y => by
    refine (hC a ha (y - w)).trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (inv_sq_max_le_of_norm_le ha hR0 hw y) hC0
  have hxR : ∀ j, ‖x j‖ ≤ R := fun j =>
    ((Finset.single_le_sum (fun i _ => norm_nonneg (x i)) (Finset.mem_univ j)).trans
      (le_max_right _ _)).trans (le_max_left _ _)
  have hρR : ∀ w, ρ w ≠ 0 → ‖w‖ ≤ R := fun w hw =>
    ((hRρ w hw).trans (le_max_left _ _)).trans (le_max_left _ _)
  refine ⟨C * k * (1 + ∫ w, ‖ρ w‖), fun y => ?_⟩
  set B : ℝ := C * k * ((1 + ‖y‖) ^ 2)⁻¹ with hB
  have hB0 : 0 ≤ B := by positivity
  have h1 : ‖empSmoothField φ a N x y‖ ≤ B := by
    unfold empSmoothField
    rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    calc (N : ℝ)⁻¹ * ‖∑ j, kernelSmooth φ a (y - x j)‖
        ≤ (N : ℝ)⁻¹ * ∑ _j : Fin N, B :=
          mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans
            (Finset.sum_le_sum fun j _ => hK (x j) (hxR j) y)) (by positivity)
      _ = ((N : ℝ)⁻¹ * N) * B := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
      _ ≤ 1 * B := by
          refine mul_le_mul_of_nonneg_right ?_ hB0
          rcases Nat.eq_zero_or_pos N with h | h
          · simp [h]
          · rw [inv_mul_cancel₀ (by positivity)]
      _ = B := one_mul _
  have h2 : ‖∫ w, ρ w • kernelSmooth φ a (y - w)‖ ≤ (∫ w, ‖ρ w‖) * B := by
    rw [← integral_mul_const]
    refine norm_integral_le_of_norm_le (hρ.norm.mul_const _)
      (Filter.Eventually.of_forall fun w => ?_)
    rw [norm_smul]
    by_cases hw : ρ w = 0
    · simp [hw]
    · exact mul_le_mul_of_nonneg_left (hK w (hρR w hw) y) (norm_nonneg _)
  unfold cubeSignedD
  calc _ ≤ ‖empSmoothField φ a N x y‖ + ‖∫ w, ρ w • kernelSmooth φ a (y - w)‖ := norm_sub_le _ _
    _ ≤ B + (∫ w, ‖ρ w‖) * B := add_le_add h1 h2
    _ = _ := by rw [hB]; ring

/-- **`D ∈ L^p`** for `p ≥ 2`, when `ρ ∈ L¹` has bounded support. -/
theorem memLp_cubeSignedD (hφ : IsRadialMollifier φ) {a : ℝ} (ha : 0 < a) (N : ℕ)
    (x : Existence.Cfg N) {ρ : Space → ℝ} (hρ : Integrable ρ) {Rρ : ℝ}
    (hRρ : ∀ w, ρ w ≠ 0 → ‖w‖ ≤ Rρ) {p : ℝ} (hp : 2 ≤ p) :
    MemLp (cubeSignedD φ a N x ρ) (ENNReal.ofReal p) volume := by
  obtain ⟨M, hM⟩ := norm_cubeSignedD_le hφ ha N x hρ hRρ
  exact memLp_of_norm_le_inv_one_add_sq
    (continuous_cubeSignedD hφ ha N x hρ).aestronglyMeasurable hM hp

/-- **`D_s ∈ L^p`** (`p ≥ 2`) for `ρ_s = spatialDensity f s` of the VP solution, `s ∈ [0, T]`. -/
theorem memLp_cubeSignedD_spatialDensity {f₀ : Phase → ℝ} {f : ℝ → Phase → ℝ}
    (hf : IsC1VlasovPoissonSolution 1 f₀ f) (hfs : HasLocallyBoundedSupport f)
    (hφ : IsRadialMollifier φ) {a : ℝ} (ha : 0 < a) {T s : ℝ} (hs : s ∈ Icc 0 T) (N : ℕ)
    (x : Existence.Cfg N) {p : ℝ} (hp : 2 ≤ p) :
    MemLp (cubeSignedD φ a N x (spatialDensity f s)) (ENNReal.ofReal p) volume := by
  obtain ⟨-, hcs⟩ := continuous_hasCompactSupport_spatialDensity_of_vp hf hfs hs
  obtain ⟨R, hR⟩ := isBounded_iff_forall_norm_le.1 hcs.isCompact.isBounded
  exact memLp_cubeSignedD hφ ha N x (integrable_spatialDensity_of_vp hf hfs hs)
    (fun w hw => hR w (subset_tsupport _ hw)) hp

/-- `‖D_s‖_p < ∞` for `p ≥ 2`, `s ∈ [0, T]`. -/
theorem eLpNorm_cubeSignedD_lt_top {f₀ : Phase → ℝ} {f : ℝ → Phase → ℝ}
    (hf : IsC1VlasovPoissonSolution 1 f₀ f) (hfs : HasLocallyBoundedSupport f)
    (hφ : IsRadialMollifier φ) {a : ℝ} (ha : 0 < a) {T s : ℝ} (hs : s ∈ Icc 0 T) (N : ℕ)
    (x : Existence.Cfg N) {p : ℝ} (hp : 2 ≤ p) :
    eLpNorm (cubeSignedD φ a N x (spatialDensity f s)) (ENNReal.ofReal p) volume < ⊤ :=
  (memLp_cubeSignedD_spatialDensity hf hfs hφ ha hs N x hp).eLpNorm_lt_top

end TerminalFieldCoulomb.Cube
