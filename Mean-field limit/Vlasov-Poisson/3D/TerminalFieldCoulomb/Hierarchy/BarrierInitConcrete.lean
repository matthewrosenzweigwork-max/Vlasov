import Mathlib
import TerminalFieldCoulomb.Hierarchy.BarrierLevelData
import TerminalFieldCoulomb.Hierarchy.BarrierInduction
import TerminalFieldCoulomb.Hierarchy.PreparedSymm
import TerminalFieldCoulomb.Hierarchy.MarkedCast
import TerminalFieldCoulomb.Hierarchy.MarkedEqExists

/-!
# The concrete initial bound `M_k(0) ≤ 2C₀^k e^{16R}` (`cmp_barrier`; the corresponding source passage; A51(a),(b))

* `markedMarginalCast_prepared_le`: `H_k(0) ≤ p⁻¹ f₀^{⊗k}` for the prepared launch density and a
  mark with `∫ f₀ w = 1`.
* `retEnergy_le_of_prepared_ne_zero`, `retEnergy_le_of_markedMarginalCast_ne_zero`: on the support,
  `e_k ≤ (2 + V² + L + X²)k + 2R` (from `initial_bound`, `G_p ≤` Coulomb, bounded positions).
* `integral_retWeight_rpow_init_le_of_weight`, `retWeight_le_ord_of_retEnergy_le`,
  `init_const_bridge`: the general-weight initial bound, the ordinary weight `(1 + 2R/k)^{8k}`,
  and `c(1 + C)^{8k}‖f₀‖_q^k ≤ 2C₀^k` (`c ≤ 2`, `C₀ = (1 + C)^8‖f₀‖_q`).
* `levelNormQ_prepared_init_le`: `hinit` for both eq:barrier and eq:ordinary, all `k ≤ N`, with
  `C₀` depending only on `f₀`, `q`, `L`.
-/

namespace TerminalFieldCoulomb.Hierarchy

section S1

open Set Function Filter Topology MeasureTheory
open TerminalFieldCoulomb.Existence

variable {N k m : ℕ}

/-- The full product of the prepared density splits along `markSplit` and `castPS`. -/
theorem prod_castPS_markSplit_symm (f : Phase1 → ℝ) (h : k + m = N) (Z : Fin k → Phase1)
    (Z' : Fin m → Phase1) :
    ∏ i, f (((castPS h ((markSplit k m).symm (Z, Z'))).1 i,
      (castPS h ((markSplit k m).symm (Z, Z'))).2 i)) =
      (∏ i, f (Z i)) * ∏ j, f (Z' j) := by
  subst h
  simp only [castPS_rfl]
  rw [Fin.prod_univ_add]
  congr 1
  · exact Finset.prod_congr rfl fun i _ => by rw [markSplit_symm_castAdd]
  · exact Finset.prod_congr rfl fun j _ => by rw [markSplit_symm_natAdd]

/-- **`H_k(0) ≤ p⁻¹ f₀^{⊗k}`** (the corresponding source passage): for the prepared density `p⁻¹ f₀^{⊗N} · acc` with
`0 ≤ acc ≤ 1` and a mark `w ≥ 0` with `∫ f₀ w = 1`. -/
theorem markedMarginalCast_prepared_le {χ η : ℝ → ℝ} {R p : ℝ} (hχ : IsAcceptCut χ) (hp : 0 < p)
    {f₀ : Phase → ℝ} (hf₀0 : ∀ z, 0 ≤ f₀ z) {w : Phase1 → ℝ} (hw0 : ∀ z, 0 ≤ w z)
    (hint : Integrable fun z : Phase1 => f₀ (toPhaseL z) * w z)
    (hnorm : ∫ z : Phase1, f₀ (toPhaseL z) * w z = 1) (h : k + m = N) (Z : Fin k → Phase1) :
    markedMarginalCast k m h (preparedDensityPS χ η R p f₀) w Z ≤
      p⁻¹ * ∏ i, f₀ (toPhaseL (Z i)) := by
  unfold markedMarginalCast markedMarginal
  set A : ℝ := p⁻¹ * ∏ i, f₀ (toPhaseL (Z i)) with hA
  have hA0 : 0 ≤ A := mul_nonneg (inv_nonneg.2 hp.le) (Finset.prod_nonneg fun _ _ => hf₀0 _)
  have hup : Integrable (fun Z' : Fin m → Phase1 => A * ∏ j, (f₀ (toPhaseL (Z' j)) * w (Z' j))) :=
    (Integrable.fintype_prod (f := fun _ : Fin m => fun z : Phase1 => f₀ (toPhaseL z) * w z)
      fun _ => hint).const_mul A
  have hval : ∫ Z' : Fin m → Phase1, A * ∏ j, (f₀ (toPhaseL (Z' j)) * w (Z' j)) = A := by
    have e := integral_fintype_prod_eq_pow (ι := Fin m) (μ := (volume : Measure Phase1))
      (fun z : Phase1 => f₀ (toPhaseL z) * w z)
    rw [← volume_pi, hnorm, one_pow] at e
    rw [integral_const_mul, e, mul_one]
  rw [← hval]
  refine integral_mono_of_nonneg (Eventually.of_forall fun Z' => ?_) hup
    (Eventually.of_forall fun Z' => ?_)
  · exact mul_nonneg (mul_nonneg (mul_nonneg (inv_nonneg.2 hp.le)
      (Finset.prod_nonneg fun _ _ => hf₀0 _)) (acceptFactor_mem hχ _).1)
      (Finset.prod_nonneg fun _ _ => hw0 _)
  · simp only [preparedDensityPS]
    have hprod := prod_castPS_markSplit_symm (fun z : Phase1 => f₀ (toPhaseL z)) h Z Z'
    simp only [toPhaseL_apply] at hprod
    rw [hprod]
    have hacc := acceptFactor_mem (η := η) (R := R) hχ
      (castPS h ((markSplit k m).symm (Z, Z'))).1
    have hP0 : 0 ≤ (∏ j, f₀ (phase (Z' j).1 (Z' j).2)) * ∏ j, w (Z' j) :=
      mul_nonneg (Finset.prod_nonneg fun _ _ => hf₀0 _) (Finset.prod_nonneg fun _ _ => hw0 _)
    have hK0 : 0 ≤ p⁻¹ * ∏ i, f₀ (phase (Z i).1 (Z i).2) :=
      mul_nonneg (inv_nonneg.2 hp.le) (Finset.prod_nonneg fun _ _ => hf₀0 _)
    rw [hA, Finset.prod_mul_distrib]
    simp only [toPhaseL_apply]
    calc p⁻¹ * ((∏ i, f₀ (phase (Z i).1 (Z i).2)) * ∏ j, f₀ (phase (Z' j).1 (Z' j).2)) *
          acceptFactor χ η R N (castPS h ((markSplit k m).symm (Z, Z'))).1 * ∏ j, w (Z' j)
        = (p⁻¹ * ∏ i, f₀ (phase (Z i).1 (Z i).2)) *
            ((∏ j, f₀ (phase (Z' j).1 (Z' j).2)) * ∏ j, w (Z' j)) *
            acceptFactor χ η R N (castPS h ((markSplit k m).symm (Z, Z'))).1 := by ring
      _ ≤ (p⁻¹ * ∏ i, f₀ (phase (Z i).1 (Z i).2)) *
            ((∏ j, f₀ (phase (Z' j).1 (Z' j).2)) * ∏ j, w (Z' j)) * 1 :=
          mul_le_mul_of_nonneg_left hacc.2 (mul_nonneg hK0 hP0)
      _ = _ := by ring

end S1

section S2

open Set Function Filter Topology MeasureTheory
open TerminalFieldCoulomb.Existence TerminalFieldCoulomb.Potential

variable {k m : ℕ}

theorem sum_filter_lt_castAdd (g : Fin (k + m) → ℝ) :
    ∑ i ∈ Finset.univ.filter (fun i : Fin (k + m) => (i : ℕ) < k), g i =
      ∑ i : Fin k, g (Fin.castAdd m i) := by
  rw [Finset.sum_filter, Fin.sum_univ_add]
  simp

theorem sum_sum_ite_lt_castAdd (c : Fin (k + m) → Fin (k + m) → ℝ) :
    ∑ i : Fin (k + m), ∑ j : Fin (k + m), (if i < j ∧ (j : ℕ) < k then c i j else 0) =
      ∑ p ∈ Finset.univ.filter (fun p : Fin k × Fin k => p.1 < p.2),
        c (Fin.castAdd m p.1) (Fin.castAdd m p.2) := by
  rw [Finset.sum_filter, Fintype.sum_prod_type, Fin.sum_univ_add]
  have h2 : ∀ i : Fin (k + m), ∑ j : Fin m,
      (if i < Fin.natAdd k j ∧ ((Fin.natAdd k j : Fin (k + m)) : ℕ) < k then c i (Fin.natAdd k j) else 0) = 0 :=
    fun i => Finset.sum_eq_zero fun j _ => by simp
  have h3 : ∑ i : Fin m, ∑ j : Fin (k + m),
      (if Fin.natAdd k i < j ∧ (j : ℕ) < k then c (Fin.natAdd k i) j else 0) = 0 := by
    refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
    refine ite_eq_right_iff.2 fun ⟨h1, h2⟩ => absurd h1 ?_
    rw [Fin.lt_def, Fin.val_natAdd]
    omega
  rw [h3, add_zero]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Fin.sum_univ_add, h2, add_zero]
  refine Finset.sum_congr rfl fun j _ => ?_
  have : (Fin.castAdd m i < Fin.castAdd m j) ↔ i < j := by
    simp only [Fin.lt_def, Fin.val_castAdd]
  simp only [this, Fin.val_castAdd, j.isLt, and_true]

theorem markSplit_symm_castAdd_fst_snd (A : Fin k → Phase1) (B : Fin m → Phase1) (i : Fin k) :
    ((markSplit k m).symm (A, B)).1 (Fin.castAdd m i) = (A i).1 ∧
      ((markSplit k m).symm (A, B)).2 (Fin.castAdd m i) = (A i).2 := by
  have h := markSplit_symm_castAdd A B i
  exact ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩

/-- **Support of the prepared density** (the corresponding source passage, eq:initialbound): where
`p⁻¹ f₀^{⊗N} acc ≠ 0`, the retained energy of the first `k` particles obeys
`e_k ≤ (2 + V² + L + X²) k + 2R`, for `G_p ≤` the Coulomb potential and `supp f₀` inside
`{|x| ≤ X, |v| ≤ V}`. -/
theorem retEnergy_le_of_prepared_ne_zero {η χ : ℝ → ℝ} {L R X V p : ℝ} (hη : IsExcessCut η L)
    (hL : 0 ≤ L) (hχ : IsAcceptCut χ) (hR : 0 < R) (hN : 1 ≤ k + m) {Gp : Space → ℝ}
    (hGp : ∀ x, Gp x ≤ coulombPotential x) {f₀ : Phase → ℝ}
    (hsupp : ∀ z, f₀ z ≠ 0 → ‖z.pos‖ ≤ X ∧ ‖z.vel‖ ≤ V) (Z : Fin k → Phase1)
    (Z' : Fin m → Phase1)
    (hne : preparedDensityPS χ η R p f₀ ((markSplit k m).symm (Z, Z')) ≠ 0) :
    retEnergy (k + m) Gp Z ≤ (2 + V ^ 2 + L + X ^ 2) * k + 2 * R := by
  set y := (markSplit k m).symm (Z, Z') with hy
  unfold preparedDensityPS at hne
  have hacc : 0 < acceptFactor χ η R (k + m) y.1 :=
    lt_of_le_of_ne (acceptFactor_mem hχ _).1 (fun h => hne (by rw [← h, mul_zero]))
  have hf : ∀ i, f₀ (phase (y.1 i) (y.2 i)) ≠ 0 := by
    intro i hi
    apply hne
    rw [Finset.prod_eq_zero (Finset.mem_univ i) hi, mul_zero, zero_mul]
  have hv : ∀ i, ‖y.2 i‖ ≤ V := fun i => (hsupp _ (hf i)).2
  have hx : ∀ i, ‖y.1 i‖ ≤ X := fun i => (hsupp _ (hf i)).1
  have hib := initial_bound hη hL hχ hR hN hv hacc k
  rw [sum_filter_lt_castAdd (fun i => ‖y.2 i‖ ^ 2),
    sum_sum_ite_lt_castAdd (fun i j => coulombPotential (y.1 i - y.1 j))] at hib
  have hc := fun i => markSplit_symm_castAdd_fst_snd Z Z' i
  simp only [← hy] at hc
  simp only [(hc _).1, (hc _).2] at hib
  have hX : ∑ i : Fin k, ‖(Z i).1‖ ^ 2 ≤ X ^ 2 * k := by
    have h0 : 0 ≤ X := (norm_nonneg _).trans (hx ⟨0, by omega⟩)
    calc ∑ i : Fin k, ‖(Z i).1‖ ^ 2 ≤ ∑ _i : Fin k, X ^ 2 :=
          Finset.sum_le_sum fun i _ => by
            have := hx (Fin.castAdd m i); rw [(hc i).1] at this
            exact pow_le_pow_left₀ (norm_nonneg _) this 2
      _ = X ^ 2 * k := by simp [mul_comm]
  have hG : ∑ p ∈ Finset.univ.filter (fun p : Fin k × Fin k => p.1 < p.2),
      Gp ((Z p.1).1 - (Z p.2).1) ≤ ∑ p ∈ Finset.univ.filter (fun p : Fin k × Fin k => p.1 < p.2),
      coulombPotential ((Z p.1).1 - (Z p.2).1) := Finset.sum_le_sum fun p _ => hGp _
  have hN0 : (0 : ℝ) ≤ 2 / ((k + m : ℕ) : ℝ) := by positivity
  unfold retEnergy Comparison.energyE
  simp only [Phase.pos, Phase.vel]
  have e1 : ∑ i : Fin k, (1 + ‖(Z i).1‖ ^ 2 + ‖(Z i).2‖ ^ 2) =
      (k : ℝ) + ∑ i : Fin k, ‖(Z i).1‖ ^ 2 + ∑ i : Fin k, ‖(Z i).2‖ ^ 2 := by
    simp [Finset.sum_add_distrib]
  rw [e1]
  have := mul_le_mul_of_nonneg_left hG hN0
  nlinarith

end S2

section S3

open Set Function Filter Topology MeasureTheory
open TerminalFieldCoulomb.Existence

variable {N k : ℕ} {Gp : Space → ℝ}

/-- `integral_retWeight_rpow_init_le` for a general weight majorant `K` on `{H ≠ 0}`. -/
theorem integral_retWeight_rpow_init_le_of_weight (hGp0 : ∀ x, 0 ≤ Gp x) (hGpm : Measurable Gp)
    {q : ℝ} (hq : 0 < q) {K c : ℝ} (hK : 0 ≤ K) (hc : 0 ≤ c)
    {f₀ : Phase1 → ℝ} (hf₀0 : ∀ z, 0 ≤ f₀ z)
    (hf₀q : Integrable fun z => f₀ z ^ q)
    {H : (Fin k → Phase1) → ℝ} (hHm : Measurable H) (hH0 : ∀ Z, 0 ≤ H Z)
    (hHf : ∀ Z, H Z ≤ c * ∏ i, f₀ (Z i))
    (hsupp : ∀ Z, H Z ≠ 0 → retWeight N Gp Z ≤ K) :
    (∫ Z, (retWeight N Gp Z * H Z) ^ q) ^ (1 / q) ≤
        c * K * (∫ z, f₀ z ^ q) ^ ((k : ℝ) / q) := by
  set A : ℝ := c * K with hA
  have hA0 : 0 ≤ A := by positivity
  have hP0 : ∀ Z : Fin k → Phase1, 0 ≤ retWeight N Gp Z := fun Z =>
    (Comparison.weightP_pos hGp0 _).le
  have hpt : ∀ Z, retWeight N Gp Z * H Z ≤ A * ∏ i, f₀ (Z i) := fun Z => by
    by_cases hZ : H Z = 0
    · rw [hZ, mul_zero]; exact mul_nonneg hA0 (Finset.prod_nonneg fun i _ => hf₀0 _)
    · calc retWeight N Gp Z * H Z ≤ K * (c * ∏ i, f₀ (Z i)) :=
            mul_le_mul (hsupp Z hZ) (hHf Z) (hH0 Z) hK
        _ = A * ∏ i, f₀ (Z i) := by rw [hA]; ring
  have hptq : ∀ Z, (retWeight N Gp Z * H Z) ^ q ≤ A ^ q * ∏ i, f₀ (Z i) ^ q := fun Z => by
    calc (retWeight N Gp Z * H Z) ^ q ≤ (A * ∏ i, f₀ (Z i)) ^ q :=
          Real.rpow_le_rpow (mul_nonneg (hP0 Z) (hH0 Z)) (hpt Z) hq.le
      _ = A ^ q * ∏ i, f₀ (Z i) ^ q := by
          rw [Real.mul_rpow hA0 (Finset.prod_nonneg fun i _ => hf₀0 _),
            Real.finsetProd_rpow _ _ fun i _ => hf₀0 _]
  have hprod : Integrable (fun Z : Fin k → Phase1 => ∏ i, f₀ (Z i) ^ q) :=
    Integrable.fintype_prod (f := fun _ z => f₀ z ^ q) fun _ => hf₀q
  have hm : AEStronglyMeasurable (fun Z => (retWeight N Gp Z * H Z) ^ q) :=
    (((measurable_retWeight hGpm).mul hHm).pow_const q).aestronglyMeasurable
  have hnn : ∀ Z, 0 ≤ (retWeight N Gp Z * H Z) ^ q := fun Z =>
    Real.rpow_nonneg (mul_nonneg (hP0 Z) (hH0 Z)) _
  have hI : Integrable (fun Z => (retWeight N Gp Z * H Z) ^ q) :=
    (hprod.const_mul (A ^ q)).mono' hm (ae_of_all _ fun Z => by
      rw [Real.norm_of_nonneg (hnn Z)]; exact hptq Z)
  have hint : ∫ Z, (retWeight N Gp Z * H Z) ^ q ≤ A ^ q * (∫ z, f₀ z ^ q) ^ k := by
    refine (integral_mono hI (hprod.const_mul _) hptq).trans_eq ?_
    rw [integral_const_mul, integral_fintype_prod_volume_eq_pow (fun z => f₀ z ^ q)]
    simp
  have hJ0 : 0 ≤ ∫ z, f₀ z ^ q := integral_nonneg fun z => Real.rpow_nonneg (hf₀0 z) _
  calc (∫ Z, (retWeight N Gp Z * H Z) ^ q) ^ (1 / q) ≤
        (A ^ q * (∫ z, f₀ z ^ q) ^ k) ^ (1 / q) :=
        Real.rpow_le_rpow (integral_nonneg hnn) hint (by positivity)
    _ = A * (∫ z, f₀ z ^ q) ^ ((k : ℝ) / q) := by
        rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hA0,
          mul_one_div_cancel hq.ne', Real.rpow_one, ← Real.rpow_natCast,
          ← Real.rpow_mul hJ0]
        congr 2; ring

/-- On `{e_k ≤ Ck + 2R}`, `P_k ≤ (1 + C)^{8k}(1 + 2R/k)^{8k}` (the corresponding source passage, the ordinary form; A51(a)),
from `1 + C + 2R/k ≤ (1 + C)(1 + 2R/k)`. -/
theorem retWeight_le_ord_of_retEnergy_le (hGp0 : ∀ x, 0 ≤ Gp x) {C R : ℝ} (hC : 0 ≤ C)
    (hR : 0 ≤ R) {Z : Fin k → Phase1} (hZ : retEnergy N Gp Z ≤ C * k + 2 * R) :
    retWeight N Gp Z ≤ (1 + C) ^ (8 * k) * ordWeight R k := by
  rw [retWeight_eq_pow, ordWeight, ← mul_pow]
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have he0 := retEnergy_nonneg (N := N) hGp0 Z
  refine pow_le_pow_left₀ (by positivity) ?_ _
  have h1 : retEnergy N Gp Z / k ≤ C + 2 * R / k := by
    rw [div_le_iff₀ hk', add_mul, div_mul_cancel₀ _ hk'.ne']; linarith
  have h2 : 0 ≤ C * (2 * R / k) := by positivity
  nlinarith

/-- **A51(b) bridge**: `c(1 + C)^{8k} e^{16R}‖f₀‖_q^k ≤ 2 C₀^k e^{16R}` with `c ≤ 2` and
`C₀ = (1 + C)^8 ‖f₀‖_q`, `‖f₀‖_q = (∫ f₀^q)^{1/q}`. -/
theorem init_const_bridge {q c C J W : ℝ} (hc : c ≤ 2) (hC : 0 ≤ C) (hJ : 0 ≤ J)
    (hW : 0 ≤ W) (k : ℕ) :
    c * (1 + C) ^ (8 * k) * W * J ^ ((k : ℝ) / q) ≤
      2 * ((1 + C) ^ 8 * J ^ (1 / q)) ^ k * W := by
  have e : J ^ ((k : ℝ) / q) = (J ^ (1 / q)) ^ k := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hJ]; congr 1; ring
  rw [e, mul_pow, ← pow_mul]
  have h0 : 0 ≤ (1 + C) ^ (8 * k) * W * (J ^ (1 / q)) ^ k := by positivity
  calc c * (1 + C) ^ (8 * k) * W * (J ^ (1 / q)) ^ k =
        c * ((1 + C) ^ (8 * k) * W * (J ^ (1 / q)) ^ k) := by ring
    _ ≤ 2 * ((1 + C) ^ (8 * k) * W * (J ^ (1 / q)) ^ k) := mul_le_mul_of_nonneg_right hc h0
    _ = _ := by ring

end S3

section Concrete

open Set Function Filter Topology MeasureTheory
open TerminalFieldCoulomb.Existence TerminalFieldCoulomb.Potential

theorem integrable_comp_toPhaseL_rpow {f₀ : Phase → ℝ} (hf₀ : IsAdmissibleDatum f₀) {q : ℝ}
    (hq : 0 < q) : Integrable fun z : Phase1 => f₀ (toPhaseL z) ^ q := by
  set e : Phase1 ≃L[ℝ] Phase := (WithLp.prodContinuousLinearEquiv 2 ℝ Space Space).symm
  have hc : Continuous fun z : Phase1 => f₀ (toPhaseL z) ^ q :=
    (hf₀.2.1.continuous.comp toPhaseL.continuous).rpow_const fun _ => Or.inr hq.le
  have hs : HasCompactSupport fun z : Phase1 => f₀ (toPhaseL z) :=
    hf₀.2.2.1.comp_homeomorph e.toHomeomorph
  exact hc.integrable_of_hasCompactSupport
    (hs.comp_left (g := fun x : ℝ => x ^ q) (Real.zero_rpow hq.ne'))

/-- `H_k(0) ≠ 0` forces `e_k ≤ Ck + 2R` (cast level `k + m = N`). -/
theorem retEnergy_le_of_markedMarginalCast_ne_zero {N k m : ℕ} {η χ : ℝ → ℝ} {L R X V p : ℝ}
    (hη : IsExcessCut η L) (hL : 0 ≤ L) (hχ : IsAcceptCut χ) (hR : 0 < R) (hN : 1 ≤ N)
    {Gp : Space → ℝ} (hGp : ∀ x, Gp x ≤ coulombPotential x) {f₀ : Phase → ℝ}
    (hsupp : ∀ z, f₀ z ≠ 0 → ‖z.pos‖ ≤ X ∧ ‖z.vel‖ ≤ V) {w : Phase1 → ℝ} (h : k + m = N)
    (Z : Fin k → Phase1) (hne : markedMarginalCast k m h (preparedDensityPS χ η R p f₀) w Z ≠ 0) :
    retEnergy N Gp Z ≤ (2 + V ^ 2 + L + X ^ 2) * k + 2 * R := by
  subst h
  unfold markedMarginalCast markedMarginal at hne
  simp only [castPS_rfl] at hne
  by_contra hcon
  apply hne
  refine integral_eq_zero_of_ae (Eventually.of_forall fun Z' => ?_)
  by_cases hG : preparedDensityPS χ η R p f₀ ((markSplit k m).symm (Z, Z')) = 0
  · simp [hG]
  · exact absurd (retEnergy_le_of_prepared_ne_zero hη hL hχ hR hN hGp hsupp Z Z' hG) hcon

/-- **Concrete initial bound** (the corresponding source passage): for the prepared launch `G_N(0) = p⁻¹ f₀^{⊗N} acc` with
`p ≥ 1/2` and a mark `w(0) ≥ 0` with `∫ f₀ w(0) = 1`, at every level `k ≤ N`,
`M_k(0) ≤ 2 C₀^k e^{16R}` and `M_k(0) ≤ 2 C₀^k (1 + 2R/k)^{8k}`, where `C₀` depends only on
`f₀`, `q`, `L` (not on `R`, `N`, `k`, `p`, `w`, `G_p`). -/
theorem levelNormQ_prepared_init_le {f₀ : Phase → ℝ} (hf₀ : IsAdmissibleDatum f₀) {q : ℝ}
    (hq : 0 < q) {L : ℝ} (hL : 0 ≤ L) :
    ∃ C0 : ℝ, 0 ≤ C0 ∧ ∀ (η χ : ℝ → ℝ) (R p : ℝ) (N : ℕ) (Gp : Space → ℝ) (w : Phase1 → ℝ),
      IsExcessCut η L → IsAcceptCut χ → 0 < R → 1 ≤ N → 1 / 2 ≤ p →
      (∀ x, 0 ≤ Gp x) → Measurable Gp → (∀ x, Gp x ≤ coulombPotential x) →
      Measurable w → (∀ z, 0 ≤ w z) → Integrable (fun z : Phase1 => f₀ (toPhaseL z) * w z) →
      ∫ z : Phase1, f₀ (toPhaseL z) * w z = 1 → ∀ k ≤ N,
        levelNormQ N Gp q (preparedDensityPS χ η R p f₀) w k ^ (1 / q) ≤
            2 * C0 ^ k * Real.exp (16 * R) ∧
          levelNormQ N Gp q (preparedDensityPS χ η R p f₀) w k ^ (1 / q) ≤
            2 * C0 ^ k * ordWeight R k := by
  obtain ⟨r, hr⟩ : ∃ r, ∀ z, f₀ z ≠ 0 → ‖z‖ ≤ r := by
    obtain ⟨r, hr⟩ := hf₀.2.2.1.isCompact.isBounded.subset_closedBall 0
    exact ⟨r, fun z hz => by
      simpa using hr (subset_tsupport f₀ (Function.mem_support.2 hz))⟩
  have hsupp : ∀ z, f₀ z ≠ 0 → ‖z.pos‖ ≤ r ∧ ‖z.vel‖ ≤ r := fun z hz =>
    ⟨(WithLp.norm_fst_le (x := z)).trans (hr z hz), (WithLp.norm_snd_le (x := z)).trans (hr z hz)⟩
  set J : ℝ := ∫ z : Phase1, f₀ (toPhaseL z) ^ q
  have hJ : 0 ≤ J := integral_nonneg fun z => Real.rpow_nonneg (hf₀.1 _) _
  set C : ℝ := 2 + r ^ 2 + L + r ^ 2
  have hC : 0 ≤ C := by positivity
  refine ⟨(1 + C) ^ 8 * J ^ (1 / q), by positivity, ?_⟩
  intro η χ R p N Gp w hη hχ hR hN hp hGp0 hGpm hGp hwm hw0 hint hnorm k hk
  have hp0 : 0 < p := by linarith
  have hc2 : p⁻¹ ≤ 2 := by rw [inv_le_comm₀ hp0 two_pos]; linarith
  have h : k + (N - k) = N := Nat.add_sub_cancel' hk
  have hG0 := preparedDensityPS_nonneg (N := N) (η := η) (R := R) hf₀ hχ hp0.le
  have hGm : Measurable (preparedDensityPS (N := N) χ η R p f₀) :=
    (continuous_preparedDensityPS hf₀ hη hL hχ hR hN).measurable
  have hHm := measurable_markedMarginal k (N - k) (hGm.comp (measurable_castPS h)) hwm
  have hH0 : ∀ Z, 0 ≤ markedMarginalCast k (N - k) h (preparedDensityPS χ η R p f₀) w Z :=
    markedMarginal_nonneg k (N - k) (fun _ => hG0 _) hw0
  have hHf := markedMarginalCast_prepared_le (η := η) (R := R) hχ hp0 hf₀.1 hw0 hint hnorm h
  have hen := fun Z => retEnergy_le_of_markedMarginalCast_ne_zero (Gp := Gp) (w := w) (p := p) hη hL hχ
    hR hN hGp hsupp h Z
  have hfq := integrable_comp_toPhaseL_rpow hf₀ hq
  rw [levelNormQ_eq_rpow hGp0 hG0 hw0 h]
  constructor
  · have := integral_retWeight_rpow_init_le_of_weight (N := N) (k := k) hGp0 hGpm hq
      (K := (1 + C) ^ (8 * k) * Real.exp (16 * R)) (by positivity) (inv_nonneg.2 hp0.le)
      (fun z => hf₀.1 (toPhaseL z)) hfq hHm hH0 hHf
      (fun Z hZ => retWeight_le_of_retEnergy_le hGp0 hC hR.le
        (by have := hen Z hZ; linarith))
    refine this.trans ?_
    rw [← mul_assoc]
    exact init_const_bridge hc2 hC hJ (Real.exp_pos _).le k
  · have := integral_retWeight_rpow_init_le_of_weight (N := N) (k := k) hGp0 hGpm hq
      (K := (1 + C) ^ (8 * k) * ordWeight R k) (by have := ordWeight_pos hR.le k; positivity)
      (inv_nonneg.2 hp0.le)
      (fun z => hf₀.1 (toPhaseL z)) hfq hHm hH0 hHf
      (fun Z hZ => retWeight_le_ord_of_retEnergy_le hGp0 hC hR.le
        (by have := hen Z hZ; linarith))
    refine this.trans ?_
    rw [← mul_assoc]
    exact init_const_bridge hc2 hC hJ (ordWeight_pos hR.le k).le k

end Concrete

end TerminalFieldCoulomb.Hierarchy
