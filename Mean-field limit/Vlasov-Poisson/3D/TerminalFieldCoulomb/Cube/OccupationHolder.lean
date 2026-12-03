import Mathlib
import TerminalFieldCoulomb.Hierarchy.ZetaLimitOrdinary
import TerminalFieldCoulomb.Comparison.OperatorBound

/-!
# Occupation bound, density layer (supporting estimate `cube_occupation`, the corresponding source passage--the corresponding source passage)

Source (the corresponding source passage--the corresponding source passage): for every nonnegative `G` and `k` distinct labels,
`E ∏ G(Z_i(s)) ≤ 2 e^{16R} [C ‖G‖_{L^{q'}(σ)}]^k`, "by Hölder with the `k`-particle weight and by
discarding the nonnegative potentials in the dual weight".

This file is the deterministic half: for a density `H` of a `k`-particle law,
`∫ H ∏ G(z_i) ≤ ‖P_k H‖_{L^q} · ‖G‖_{L^{q'}(σ)}^k`, where `P_k = retWeight` (the weight of
`Comparison.weightP` with the nonnegative potential `Gp`), `σ(z) = (1+|z|²)^{-8}` and `1/q+1/q'=1`.
The `L^{q'}(σ)` seminorm is `occNorm`.  Also `ordWeight R k ≤ e^{16 R}`.
-/

namespace TerminalFieldCoulomb.Cube

open MeasureTheory Finset
open scoped ENNReal
open TerminalFieldCoulomb.Hierarchy

/-- `∫ ∏_i f(x_i) = (∫ f)^n` for the product measure, in `ℝ≥0∞`. -/
theorem occ_lintegral_pi_prod_pow {α : Type*} [MeasurableSpace α] (μ : Measure α) [SigmaFinite μ]
    (n : ℕ) {f : α → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ x : Fin n → α, ∏ i, f (x i) ∂(Measure.pi fun _ => μ) = (∫⁻ x, f x ∂μ) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hmp := (measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => μ) 0).symm
    have hF : Measurable fun x : Fin (n + 1) → α => ∏ i, f (x i) :=
      Finset.measurable_prod _ fun i _ => hf.comp (measurable_pi_apply i)
    rw [← hmp.lintegral_comp hF]
    simp_rw [MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv, Fin.prod_univ_succ]
    simp only [Equiv.coe_fn_mk, Fin.insertNth_zero, Fin.cons_zero, Fin.cons_succ]
    rw [lintegral_prod _ (by
      refine Measurable.aemeasurable ?_
      refine (hf.comp measurable_fst).mul ?_
      exact Finset.measurable_prod _ fun i _ => hf.comp ((measurable_pi_apply i).comp measurable_snd))]
    change ∫⁻ x, ∫⁻ y : Fin n → α, f x * ∏ i, f (y i) ∂(Measure.pi fun _ => μ) ∂μ = _
    have h2 : ∀ x, ∫⁻ y : Fin n → α, f x * ∏ i, f (y i) ∂(Measure.pi fun _ => μ) =
        f x * (∫⁻ x, f x ∂μ) ^ n := fun x => by
      have hm : Measurable fun y : Fin n → α => ∏ i, f (y i) :=
        Finset.measurable_prod _ fun i _ => hf.comp (measurable_pi_apply i)
      rw [lintegral_const_mul _ hm, ih]
    simp_rw [h2]
    rw [lintegral_mul_const _ hf, pow_succ, mul_comm]

/-- The weight `σ(z) = (1+|z|²)^{-8}` on the marked phase carrier `Phase1 = Space × Space`. -/
noncomputable def occSigma (z : Phase1) : ℝ := Comparison.sigmaW (WithLp.toLp 2 z)

theorem occSigma_pos (z : Phase1) : 0 < occSigma z := Comparison.sigmaW_pos _

theorem occSigma_le_one (z : Phase1) : occSigma z ≤ 1 := Comparison.sigmaW_le_one _

theorem measurable_occSigma : Measurable occSigma := by
  unfold occSigma Comparison.sigmaW
  fun_prop

/-- The `L^p(σ)` seminorm `(∫ G^p σ dz)^{1/p}` on `Phase1` (Lebesgue measure). -/
noncomputable def occNorm (p : ℝ) (G : Phase1 → ℝ≥0∞) : ℝ≥0∞ :=
  (∫⁻ z, G z ^ p * ENNReal.ofReal (occSigma z)) ^ (1 / p)

/-- Transport of `weightP` along a cast of the index type. -/
theorem weightP_cast {N : ℕ} {Gp : Space → ℝ} {m n : ℕ} (h : m = n) (W : Fin n → Phase) :
    Comparison.weightP N Gp (fun i : Fin m => W (Fin.cast h i)) = Comparison.weightP N Gp W := by
  subst h; rfl

/-- `1 ≤ P_k(Z) ∏ σ(z_i)`: the lower bound `P_k ≥ ∏ σ(z_i)^{-1}` (`weightP_append_ge` with `k = 0`). -/
theorem occ_one_le_weight_mul_sigma {N k : ℕ} {Gp : Space → ℝ} (hGp : ∀ x, 0 ≤ Gp x)
    (Z : Fin k → Phase1) : 1 ≤ retWeight N Gp Z * ∏ i, occSigma (Z i) := by
  set W : Fin k → Phase := fun i => WithLp.toLp 2 (Z i) with hW
  have h := Comparison.weightP_le_mul_sigma (N := N) hGp (k := 0) (j := k) (fun i => i.elim0) W
  have h0 : Comparison.weightP N Gp (fun i : Fin 0 => (i.elim0 : Phase)) = 1 := by
    unfold Comparison.weightP; simp
  have hap : Fin.append (fun i : Fin 0 => (i.elim0 : Phase)) W =
      fun i : Fin (0 + k) => W (Fin.cast (Nat.zero_add k) i) := by
    rw [Fin.append_left_nil _ _ rfl]; rfl
  rw [h0, hap, weightP_cast (Nat.zero_add k) W] at h
  unfold retWeight
  exact h

theorem ordWeight_le_exp {R : ℝ} (hR : 0 ≤ R) {k : ℕ} (hk : 1 ≤ k) :
    ordWeight R k ≤ Real.exp (16 * R) := by
  unfold ordWeight
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have h1 : 1 + 2 * R / k ≤ Real.exp (2 * R / k) := by
    simpa [add_comm] using Real.add_one_le_exp (2 * R / k)
  calc (1 + 2 * R / k) ^ (8 * k) ≤ (Real.exp (2 * R / k)) ^ (8 * k) :=
        pow_le_pow_left₀ (by positivity) h1 _
    _ = Real.exp (16 * R) := by
        rw [← Real.exp_nat_mul]
        congr 1
        push_cast
        field_simp
        ring

/-- **Hölder with the `k`-particle weight** (density layer of the corresponding source passage--the corresponding source passage). -/
theorem occ_holder_density {N k : ℕ} {Gp : Space → ℝ} (hGp : ∀ x, 0 ≤ Gp x) {q : ℝ} (hq : 1 < q)
    {H : (Fin k → Phase1) → ℝ} (hHm : Measurable H) (hH0 : ∀ Z, 0 ≤ H Z)
    (hPm : Measurable fun Z : Fin k → Phase1 => retWeight N Gp Z)
    {G : Phase1 → ℝ≥0∞} (hG : Measurable G) :
    ∫⁻ Z, ENNReal.ofReal (H Z) * ∏ i, G (Z i) ≤
      (∫⁻ Z, ‖retWeight N Gp Z * H Z‖ₑ ^ q) ^ (1 / q) * (occNorm q.conjExponent G) ^ k := by
  have hpq : q.conjExponent.HolderConjugate q := (Real.HolderConjugate.conjExponent hq).symm
  have hp1 : 1 ≤ q.conjExponent := (Real.HolderConjugate.conjExponent hq).symm.lt.le
  set p := q.conjExponent with hp
  have hsig : Measurable fun z : Phase1 => ENNReal.ofReal (occSigma z) :=
    ENNReal.measurable_ofReal.comp measurable_occSigma
  have hGσ : Measurable fun z : Phase1 => G z * ENNReal.ofReal (occSigma z) := hG.mul hsig
  set F : (Fin k → Phase1) → ℝ≥0∞ := fun Z => ∏ i, (G (Z i) * ENNReal.ofReal (occSigma (Z i)))
    with hF
  have hFm : Measurable F :=
    Finset.measurable_prod _ fun i _ => hGσ.comp (measurable_pi_apply i)
  set g : (Fin k → Phase1) → ℝ≥0∞ := fun Z => ‖retWeight N Gp Z * H Z‖ₑ with hg
  have hgm : Measurable g := (hPm.mul hHm).enorm
  have hpt : ∀ Z, ENNReal.ofReal (H Z) * ∏ i, G (Z i) ≤ (F * g) Z := by
    intro Z
    have h1 := occ_one_le_weight_mul_sigma (N := N) hGp (fun i => Z i)
    have hP0 : 0 ≤ retWeight N Gp Z := (Comparison.weightP_pos hGp _).le
    have hS0 : 0 ≤ ∏ i, occSigma (Z i) := Finset.prod_nonneg fun i _ => (occSigma_pos _).le
    have e1 : F Z = (∏ i, G (Z i)) * ENNReal.ofReal (∏ i, occSigma (Z i)) := by
      simp only [hF, Finset.prod_mul_distrib]
      rw [ENNReal.ofReal_prod_of_nonneg fun i _ => (occSigma_pos _).le]
    have e2 : g Z = ENNReal.ofReal (retWeight N Gp Z) * ENNReal.ofReal (H Z) := by
      simp only [hg]
      rw [Real.enorm_of_nonneg (mul_nonneg hP0 (hH0 Z)), ENNReal.ofReal_mul hP0]
    show _ ≤ F Z * g Z
    rw [e1, e2]
    have h3 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (retWeight N Gp Z) * ENNReal.ofReal (∏ i, occSigma (Z i)) := by
      rw [← ENNReal.ofReal_mul hP0, ← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal h1
    calc ENNReal.ofReal (H Z) * ∏ i, G (Z i)
        = 1 * (ENNReal.ofReal (H Z) * ∏ i, G (Z i)) := (one_mul _).symm
      _ ≤ (ENNReal.ofReal (retWeight N Gp Z) * ENNReal.ofReal (∏ i, occSigma (Z i))) *
          (ENNReal.ofReal (H Z) * ∏ i, G (Z i)) := by gcongr
      _ = ((∏ i, G (Z i)) * ENNReal.ofReal (∏ i, occSigma (Z i))) *
          (ENNReal.ofReal (retWeight N Gp Z) * ENNReal.ofReal (H Z)) := by ring
  calc ∫⁻ Z, ENNReal.ofReal (H Z) * ∏ i, G (Z i)
      ≤ ∫⁻ Z, (F * g) Z := lintegral_mono hpt
    _ ≤ (∫⁻ Z, F Z ^ p) ^ (1 / p) * (∫⁻ Z, g Z ^ q) ^ (1 / q) :=
        ENNReal.lintegral_mul_le_Lp_mul_Lq volume hpq hFm.aemeasurable hgm.aemeasurable
    _ ≤ (occNorm p G) ^ k * (∫⁻ Z, ‖retWeight N Gp Z * H Z‖ₑ ^ q) ^ (1 / q) := by
        gcongr
        have hFp : ∀ Z, F Z ^ p = ∏ i, (G (Z i) * ENNReal.ofReal (occSigma (Z i))) ^ p := by
          intro Z; simp only [hF]; rw [ENNReal.prod_rpow_of_nonneg (by linarith)]
        have hμ : (volume : Measure (Fin k → Phase1)) = Measure.pi fun _ => volume := rfl
        have hGp' : Measurable fun z : Phase1 => (G z * ENNReal.ofReal (occSigma z)) ^ p :=
          hGσ.pow_const p
        have e3 : ∫⁻ Z : Fin k → Phase1, F Z ^ p = (∫⁻ z : Phase1, (G z * ENNReal.ofReal (occSigma z)) ^ p) ^ k := by
          simp_rw [hFp]
          rw [hμ]
          exact occ_lintegral_pi_prod_pow volume k hGp'
        rw [e3]
        have hle : ∫⁻ z : Phase1, (G z * ENNReal.ofReal (occSigma z)) ^ p ≤
            ∫⁻ z, G z ^ p * ENNReal.ofReal (occSigma z) := by
          refine lintegral_mono fun z => ?_
          rw [ENNReal.mul_rpow_of_nonneg _ _ (by linarith)]
          gcongr
          refine ENNReal.rpow_le_self_of_le_one ?_ hp1
          rw [← ENNReal.ofReal_one]
          exact ENNReal.ofReal_le_ofReal (occSigma_le_one z)
        calc ((∫⁻ z : Phase1, (G z * ENNReal.ofReal (occSigma z)) ^ p) ^ k) ^ (1 / p)
            ≤ ((∫⁻ z, G z ^ p * ENNReal.ofReal (occSigma z)) ^ k) ^ (1 / p) := by gcongr
          _ = (occNorm p G) ^ k := by
            unfold occNorm
            rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul,
              ← ENNReal.rpow_mul, mul_comm]
    _ = _ := mul_comm _ _

end TerminalFieldCoulomb.Cube
