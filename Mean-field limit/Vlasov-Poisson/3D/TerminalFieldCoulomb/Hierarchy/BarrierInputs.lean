import Mathlib
import TerminalFieldCoulomb.Hierarchy.MarginalWeightUnif
import TerminalFieldCoulomb.Hierarchy.LqBounds
import TerminalFieldCoulomb.Hierarchy.LqAbsorbGlue
import TerminalFieldCoulomb.Hierarchy.NormClose

/-!
# Inputs for the exhaustion and the barrier composition (nodes `hier_smooth_regularity`,
`cmp_barrier`, `lem_comparison`; the corresponding source passage, A43(a), A45, A46)

* Polynomial control of the weight: `retEnergy_le_poly`, `retWeight_le_poly`
  (`P_k ≤ (2 + 2kB_G)^{8k}(1 + ‖Z‖)^{16k}` for `0 ≤ G_L ≤ B_G`), `retWeight_rpow_le_poly`
  (`P_k^s ≤ C(1 + ‖Z‖)^{⌈16ks⌉}`).
* Domination for the exhaustion bounds `K`, `h` of `exhaustion_limit`:
  `integrable_retWeight_rpow_mul` (`F^s (1 + ‖Z‖)^j ‖Y‖`, `F = P_k H`, `0 ≤ H ≤ C_H`) and
  `integrable_retWeight_rpow` (`F^s (1 + ‖Z‖)^j`, `s ≥ 1`), with integral `≤ C c` from a
  polynomial-weight bound `c` (`zetaAux_markedMarginal_polyWeight_unif`, the flux layer of
  `MarginalWeightUnif`), `C` uniform in `H`.
* `zetaAux_markedMarginal_bounded_unif`: `sup |H_k|` uniform in `t ∈ [0, T]` for time-dependent
  marks.
* `velLpD_le_const`, `intervalIntegrable_velLpD`: `D(u) = ‖∇_u w(u)‖_{L^p(σ)}` is bounded and
  interval integrable on `[0, t]` when `∇w` is jointly continuous on `[0, t] × Phase1` (the
  `cont_fderiv` field of `HRS.IsC12On`, as exported by `testW_mark_backward`); `velSupA1_nonneg`.
  (`A₁` needs no measurability in the barrier layer: only `0 ≤ A₁(s)` and the smallness bound.)
* `levelNormQ_eq_rpow`, `levelNormQ_pos`: the cast `N_k = ∫ (P_k H_k)^q` and `N_k > 0`.
-/

namespace TerminalFieldCoulomb.Hierarchy

open Set Function Filter Topology MeasureTheory
open scoped NNReal ENNReal
open TerminalFieldCoulomb.Potential TerminalFieldCoulomb.Existence TerminalFieldCoulomb.Glassey

section Weight

variable {N k : ℕ} {G : Space → ℝ}

theorem retWeight_eq_pow (Z : Fin k → Phase1) :
    retWeight N G Z = (1 + retEnergy N G Z / k) ^ (8 * k) := rfl

theorem retEnergy_le_poly {BG : ℝ} (hG0 : ∀ x, 0 ≤ G x) (hGB : ∀ x, G x ≤ BG)
    (Z : Fin k → Phase1) :
    retEnergy N G Z ≤ k * (1 + 2 * ‖Z‖ ^ 2) + 2 * (k : ℝ) ^ 2 * BG := by
  have hBG : 0 ≤ BG := (hG0 0).trans (hGB 0)
  rw [retEnergy_eq]
  have h1 : ∑ i, (1 + ‖(Z i).1‖ ^ 2 + ‖(Z i).2‖ ^ 2) ≤ k * (1 + 2 * ‖Z‖ ^ 2) := by
    have : ∀ i, 1 + ‖(Z i).1‖ ^ 2 + ‖(Z i).2‖ ^ 2 ≤ 1 + 2 * ‖Z‖ ^ 2 := fun i => by
      have a1 : ‖(Z i).1‖ ≤ ‖Z‖ := (norm_fst_le _).trans (norm_le_pi_norm Z i)
      have a2 : ‖(Z i).2‖ ≤ ‖Z‖ := (norm_snd_le _).trans (norm_le_pi_norm Z i)
      have b1 := pow_le_pow_left₀ (norm_nonneg _) a1 2
      have b2 := pow_le_pow_left₀ (norm_nonneg _) a2 2
      linarith
    calc ∑ i, (1 + ‖(Z i).1‖ ^ 2 + ‖(Z i).2‖ ^ 2) ≤ ∑ _i : Fin k, (1 + 2 * ‖Z‖ ^ 2) :=
          Finset.sum_le_sum fun i _ => this i
      _ = k * (1 + 2 * ‖Z‖ ^ 2) := by simp; ring
  have hN : (2 / (N : ℝ)) ≤ 2 := by
    rcases Nat.eq_zero_or_pos N with h | h
    · simp [h]
    · rw [div_le_iff₀ (by exact_mod_cast h)]
      have : (1 : ℝ) ≤ N := by exact_mod_cast h
      linarith
  have hN0 : 0 ≤ (2 / (N : ℝ)) := by positivity
  have h2 : ∑ i, ∑ j ∈ Finset.Ioi i, G ((Z i).1 - (Z j).1) ≤ (k : ℝ) ^ 2 * BG := by
    calc ∑ i, ∑ j ∈ Finset.Ioi i, G ((Z i).1 - (Z j).1) ≤ ∑ _i : Fin k, ∑ _j : Fin k, BG := by
          refine Finset.sum_le_sum fun i _ => ?_
          calc ∑ j ∈ Finset.Ioi i, G ((Z i).1 - (Z j).1) ≤ ∑ j ∈ Finset.Ioi i, BG :=
                Finset.sum_le_sum fun j _ => hGB _
            _ ≤ ∑ _j : Fin k, BG :=
                Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => hBG
      _ = (k : ℝ) ^ 2 * BG := by simp; ring
  have h3 : 0 ≤ ∑ i, ∑ j ∈ Finset.Ioi i, G ((Z i).1 - (Z j).1) :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => hG0 _
  have h4 : (2 / (N : ℝ)) * ∑ i, ∑ j ∈ Finset.Ioi i, G ((Z i).1 - (Z j).1) ≤ 2 * ((k : ℝ) ^ 2 * BG) :=
    mul_le_mul hN h2 h3 (by norm_num)
  linarith

/-- **Polynomial control of the weight** `P_k ≤ (2 + 2k B_G)^{8k} (1 + ‖Z‖)^{16k}` for a
bounded nonnegative pair potential `0 ≤ G ≤ B_G`. -/
theorem retWeight_le_poly {BG : ℝ} (hG0 : ∀ x, 0 ≤ G x) (hGB : ∀ x, G x ≤ BG)
    (Z : Fin k → Phase1) :
    retWeight N G Z ≤ (2 + 2 * k * BG) ^ (8 * k) * (1 + ‖Z‖) ^ (16 * k) := by
  have hBG : 0 ≤ BG := (hG0 0).trans (hGB 0)
  have he := retEnergy_le_poly (N := N) hG0 hGB Z
  have he0 := retEnergy_nonneg (N := N) hG0 Z
  have hx := norm_nonneg Z
  have hbase : 1 + retEnergy N G Z / k ≤ (2 + 2 * k * BG) * (1 + ‖Z‖) ^ 2 := by
    rcases Nat.eq_zero_or_pos k with hk | hk
    · subst hk; simp; nlinarith
    · have hk' : (0 : ℝ) < k := by exact_mod_cast hk
      have : retEnergy N G Z / k ≤ (1 + 2 * ‖Z‖ ^ 2) + 2 * k * BG := by
        rw [div_le_iff₀ hk']; nlinarith
      nlinarith [mul_nonneg (mul_nonneg hk'.le hBG) (mul_nonneg hx hx), mul_nonneg hk'.le hBG]
  have hpow : (2 + 2 * (k : ℝ) * BG) ^ (8 * k) * (1 + ‖Z‖) ^ (16 * k) =
      ((2 + 2 * k * BG) * (1 + ‖Z‖) ^ 2) ^ (8 * k) := by
    rw [mul_pow, ← pow_mul]; ring_nf
  rw [retWeight_eq_pow, hpow]
  exact pow_le_pow_left₀ (by positivity) hbase _

/-- `P_k^s ≤ C (1 + ‖Z‖)^{⌈16 k s⌉}` for real `s ≥ 0`. -/
theorem retWeight_rpow_le_poly {BG : ℝ} (hG0 : ∀ x, 0 ≤ G x) (hGB : ∀ x, G x ≤ BG) {s : ℝ}
    (hs : 0 ≤ s) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ Z : Fin k → Phase1,
      retWeight N G Z ^ s ≤ C * (1 + ‖Z‖) ^ ⌈16 * (k : ℝ) * s⌉₊ := by
  have hBG : 0 ≤ BG := (hG0 0).trans (hGB 0)
  set A : ℝ := (2 + 2 * k * BG) ^ (8 * k) with hA
  have hA0 : 0 ≤ A := by positivity
  refine ⟨A ^ s, Real.rpow_nonneg hA0 _, fun Z => ?_⟩
  have h1 : 1 ≤ 1 + ‖Z‖ := le_add_of_nonneg_right (norm_nonneg _)
  have hP0 : 0 ≤ retWeight N G Z := (Comparison.weightP_pos hG0 _).le
  calc retWeight N G Z ^ s ≤ (A * (1 + ‖Z‖) ^ (16 * k)) ^ s :=
        Real.rpow_le_rpow hP0 (retWeight_le_poly hG0 hGB Z) hs
    _ = A ^ s * (1 + ‖Z‖) ^ (16 * (k : ℝ) * s) := by
        rw [Real.mul_rpow hA0 (by positivity), ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
        push_cast; ring_nf
    _ ≤ A ^ s * (1 + ‖Z‖) ^ ⌈16 * (k : ℝ) * s⌉₊ := by
        gcongr
        rw [← Real.rpow_natCast]
        exact Real.rpow_le_rpow_of_exponent_le h1 (Nat.le_ceil _)

/-- **Polynomial domination of `F^s`-weighted integrands**, `F = P_k H`, uniformly in `H` with
`0 ≤ H ≤ C_H`: if `∫ (1 + ‖Z‖)^{⌈16ks⌉ + j} ‖Y‖ ≤ c`, then `F^s (1 + ‖Z‖)^j ‖Y‖` is integrable
with integral at most `C c`, with `C` depending only on `k, s, B_G, C_H`. -/
theorem integrable_retWeight_rpow_mul {BG CH : ℝ} (hG0 : ∀ x, 0 ≤ G x) (hGB : ∀ x, G x ≤ BG)
    (hGm : Measurable G) (hCH : 0 ≤ CH) {s : ℝ} (hs : 0 ≤ s) (j : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {H : (Fin k → Phase1) → ℝ}, Measurable H → (∀ Z, 0 ≤ H Z) →
      (∀ Z, H Z ≤ CH) → ∀ {V : Type*} [NormedAddCommGroup V] {Y : (Fin k → Phase1) → V}
      {c : ℝ}, AEStronglyMeasurable Y → 0 ≤ c →
      ∫⁻ Z, ENNReal.ofReal ((1 + ‖Z‖) ^ (⌈16 * (k : ℝ) * s⌉₊ + j)) * ‖Y Z‖ₑ ≤ ENNReal.ofReal c →
      Integrable (fun Z => (retWeight N G Z * H Z) ^ s * (1 + ‖Z‖) ^ j * ‖Y Z‖) ∧
        ∫ Z, (retWeight N G Z * H Z) ^ s * (1 + ‖Z‖) ^ j * ‖Y Z‖ ≤ C * c := by
  obtain ⟨A, hA0, hA⟩ := retWeight_rpow_le_poly (N := N) (k := k) hG0 hGB hs
  refine ⟨A * CH ^ s, by positivity, fun {H} hHm hH0 hHB V _ Y c hY hc hYc => ?_⟩
  set n := ⌈16 * (k : ℝ) * s⌉₊
  obtain ⟨hI, hIle⟩ := integrable_polyWeight_of_lintegral_le hY hc hYc
  have hP0 : ∀ Z : Fin k → Phase1, 0 ≤ retWeight N G Z := fun Z =>
    (Comparison.weightP_pos hG0 _).le
  have hpt : ∀ Z, (retWeight N G Z * H Z) ^ s * (1 + ‖Z‖) ^ j * ‖Y Z‖ ≤
      A * CH ^ s * ((1 + ‖Z‖) ^ (n + j) * ‖Y Z‖) := fun Z => by
    have h1 : (retWeight N G Z * H Z) ^ s ≤ A * (1 + ‖Z‖) ^ n * CH ^ s := by
      rw [Real.mul_rpow (hP0 Z) (hH0 Z)]
      exact mul_le_mul (hA Z) (Real.rpow_le_rpow (hH0 Z) (hHB Z) hs)
        (Real.rpow_nonneg (hH0 Z) _) (by positivity)
    calc (retWeight N G Z * H Z) ^ s * (1 + ‖Z‖) ^ j * ‖Y Z‖ ≤
        A * (1 + ‖Z‖) ^ n * CH ^ s * (1 + ‖Z‖) ^ j * ‖Y Z‖ := by gcongr
      _ = A * CH ^ s * ((1 + ‖Z‖) ^ (n + j) * ‖Y Z‖) := by rw [pow_add]; ring
  have hm : AEStronglyMeasurable
      (fun Z => (retWeight N G Z * H Z) ^ s * (1 + ‖Z‖) ^ j * ‖Y Z‖) :=
    ((((measurable_retWeight hGm).mul hHm).pow_const s).aestronglyMeasurable.mul
      ((continuous_const.add continuous_norm).pow j).aestronglyMeasurable).mul hY.norm
  have hnn : ∀ Z, 0 ≤ (retWeight N G Z * H Z) ^ s * (1 + ‖Z‖) ^ j * ‖Y Z‖ := fun Z =>
    mul_nonneg (mul_nonneg (Real.rpow_nonneg (mul_nonneg (hP0 Z) (hH0 Z)) _) (by positivity))
      (norm_nonneg _)
  have hI' : Integrable (fun Z => (retWeight N G Z * H Z) ^ s * (1 + ‖Z‖) ^ j * ‖Y Z‖) :=
    (hI.const_mul (A * CH ^ s)).mono' hm (ae_of_all _ fun Z => by
      rw [Real.norm_of_nonneg (hnn Z)]; exact hpt Z)
  refine ⟨hI', (integral_mono hI' (hI.const_mul _) hpt).trans ?_⟩
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left hIle (by positivity)

/-- **Polynomial domination of `F^s`**, `F = P_k H`, `s ≥ 1`, uniformly in `0 ≤ H ≤ C_H`: if
`∫ (1 + ‖Z‖)^{⌈16ks⌉ + j} |H| ≤ c`, then `F^s (1 + ‖Z‖)^j` is integrable with integral at most
`C c`. -/
theorem integrable_retWeight_rpow {BG CH : ℝ} (hG0 : ∀ x, 0 ≤ G x) (hGB : ∀ x, G x ≤ BG)
    (hGm : Measurable G) (hCH : 0 ≤ CH) {s : ℝ} (hs : 1 ≤ s) (j : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {H : (Fin k → Phase1) → ℝ}, Measurable H → (∀ Z, 0 ≤ H Z) →
      (∀ Z, H Z ≤ CH) → ∀ {c : ℝ}, 0 ≤ c →
      ∫⁻ Z, ENNReal.ofReal ((1 + ‖Z‖) ^ (⌈16 * (k : ℝ) * s⌉₊ + j)) * ‖H Z‖ₑ ≤ ENNReal.ofReal c →
      Integrable (fun Z => (retWeight N G Z * H Z) ^ s * (1 + ‖Z‖) ^ j) ∧
        ∫ Z, (retWeight N G Z * H Z) ^ s * (1 + ‖Z‖) ^ j ≤ C * c := by
  have hs0 : 0 ≤ s := zero_le_one.trans hs
  obtain ⟨A, hA0, hA⟩ := retWeight_rpow_le_poly (N := N) (k := k) hG0 hGB hs0
  refine ⟨A * CH ^ (s - 1), by positivity, fun {H} hHm hH0 hHB c hc hYc => ?_⟩
  set n := ⌈16 * (k : ℝ) * s⌉₊
  obtain ⟨hI, hIle⟩ := integrable_polyWeight_of_lintegral_le hHm.aestronglyMeasurable hc hYc
  have hP0 : ∀ Z : Fin k → Phase1, 0 ≤ retWeight N G Z := fun Z =>
    (Comparison.weightP_pos hG0 _).le
  have hpt : ∀ Z, (retWeight N G Z * H Z) ^ s * (1 + ‖Z‖) ^ j ≤
      A * CH ^ (s - 1) * ((1 + ‖Z‖) ^ (n + j) * ‖H Z‖) := fun Z => by
    have hHs : H Z ^ s ≤ CH ^ (s - 1) * H Z := by
      calc H Z ^ s = H Z ^ (s - 1) * H Z := by
            rw [← Real.rpow_add_one' (hH0 Z) (by linarith)]; ring_nf
        _ ≤ CH ^ (s - 1) * H Z := mul_le_mul_of_nonneg_right
            (Real.rpow_le_rpow (hH0 Z) (hHB Z) (by linarith)) (hH0 Z)
    have h1 : (retWeight N G Z * H Z) ^ s ≤ A * (1 + ‖Z‖) ^ n * (CH ^ (s - 1) * H Z) := by
      rw [Real.mul_rpow (hP0 Z) (hH0 Z)]
      exact mul_le_mul (hA Z) hHs (Real.rpow_nonneg (hH0 Z) _) (by positivity)
    rw [Real.norm_of_nonneg (hH0 Z)]
    calc (retWeight N G Z * H Z) ^ s * (1 + ‖Z‖) ^ j ≤
        A * (1 + ‖Z‖) ^ n * (CH ^ (s - 1) * H Z) * (1 + ‖Z‖) ^ j := by gcongr
      _ = A * CH ^ (s - 1) * ((1 + ‖Z‖) ^ (n + j) * H Z) := by rw [pow_add]; ring
  have hm : AEStronglyMeasurable (fun Z => (retWeight N G Z * H Z) ^ s * (1 + ‖Z‖) ^ j) :=
    (((measurable_retWeight hGm).mul hHm).pow_const s).aestronglyMeasurable.mul
      ((continuous_const.add continuous_norm).pow j).aestronglyMeasurable
  have hnn : ∀ Z, 0 ≤ (retWeight N G Z * H Z) ^ s * (1 + ‖Z‖) ^ j := fun Z =>
    mul_nonneg (Real.rpow_nonneg (mul_nonneg (hP0 Z) (hH0 Z)) _) (by positivity)
  have hI' : Integrable (fun Z => (retWeight N G Z * H Z) ^ s * (1 + ‖Z‖) ^ j) :=
    (hI.const_mul (A * CH ^ (s - 1))).mono' hm (ae_of_all _ fun Z => by
      rw [Real.norm_of_nonneg (hnn Z)]; exact hpt Z)
  refine ⟨hI', (integral_mono hI' (hI.const_mul _) hpt).trans ?_⟩
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left hIle (by positivity)

end Weight

section Bounded

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ mΩ}
  {ψ : Space → ℝ} {ξ : ℝ → ℝ} {ζ a : ℝ} {b : ℝ → ℝ} {E : ℝ → Space → Space} {ν : ℝ}

/-- **`H_k` is bounded uniformly in `t ∈ [0, T]`** (the corresponding source passage) for time-dependent marks
`|w(t)| ≤ B`: the specialisation of `zetaAux_obsMarginal_bounded_unif` to the mark product. -/
theorem zetaAux_markedMarginal_bounded_unif [IsProbabilityMeasure P] (k m : ℕ)
    {W' : ℝ≥0 → Ω → Fin (k + m) × Fin 3 → ℝ} (hW' : HRS.IsBrownianFiltration P ℱ W')
    (hψ : IsRadialMollifier ψ) (hξ : IsClipProfile ξ) (hζ : 0 < ζ) (ha : 0 < a)
    (hb : Continuous b) (hbpos : ∀ s, 0 < b s) (hE : IsLipSpaceField E) {ME : ℝ}
    (hEM : ∀ s x, ‖E s x‖ ≤ ME) (ν : ℝ)
    {G₀ : PS (k + m) → ℝ} (hG₀m : Measurable G₀) (hG₀0 : ∀ y, 0 ≤ G₀ y) {M₀ : ℝ}
    (hG₀M : ∀ y, G₀ y ≤ M₀) {R : ℝ} (hR : 0 ≤ R) (hsupp : ∀ y, G₀ y ≠ 0 → ‖y‖ ≤ R)
    {T : ℝ} (hT : 0 ≤ T) (Ψ : ℝ → Ω → PS (k + m) ≃ₜ PS (k + m))
    (hΨ : ∀ t ∈ Icc 0 T, ∀ ω y, Ψ t ω (HRS.picardLim (zetaAuxDrift ψ ξ ζ a b E (k + m))
      (noiseVec (k + m) ν) (fun s => W' s ω) y t) = y)
    (hjm : ∀ t ∈ Icc 0 T, Measurable fun p : Ω × PS (k + m) => Ψ t p.1 p.2)
    {w : ℝ → Phase1 → ℝ} (hwm : ∀ t ∈ Icc 0 T, Measurable (w t)) {B : ℝ}
    (hwB : ∀ t ∈ Icc 0 T, ∀ z, |w t z| ≤ B) :
    ∃ C : ℝ, ∀ t ∈ Icc 0 T, ∀ Zk,
      |markedMarginal k m (fun z => ∫ ω, G₀ (Ψ t ω z) ∂P) (w t) Zk| ≤ C :=
  zetaAux_obsMarginal_bounded_unif k m hW' hψ hξ hζ ha hb hbpos hE hEM ν hG₀m hG₀0 hG₀M hR hsupp
    hT Ψ hΨ hjm (u := fun t q => ∏ j, w t (q.2 j))
    (fun t ht => Finset.measurable_prod _ fun j _ =>
      (hwm t ht).comp ((measurable_pi_apply j).comp measurable_snd))
    (cu := B ^ m) (fun t ht q => abs_prod_mark_le (hwB t ht) q.2)

end Bounded

section VelD

theorem continuous_velGradVec_map :
    Continuous fun L : Phase1 →L[ℝ] ℝ =>
      (InnerProductSpace.toDual ℝ Space).symm (L.comp (ContinuousLinearMap.inr ℝ Space Space)) :=
  (InnerProductSpace.toDual ℝ Space).symm.continuous.comp
    ((ContinuousLinearMap.compL ℝ Space Phase1 ℝ).flip
      (ContinuousLinearMap.inr ℝ Space Space)).continuous

/-- The `velLpD` integral is bounded by a constant depending only on `p` and a bound `B` on
`|∇_u w|`. -/
theorem velLpD_le_const {p : ℝ} (hp : 0 < p) {B : ℝ} :
    ∃ CD : ℝ, ∀ w : Phase1 → ℝ, (∀ z, velDerivNorm w z ≤ B) → velLpD p w ≤ CD := by
  set K : ℝ≥0∞ := ENNReal.ofReal B ^ p * ∫⁻ z : Phase, ENNReal.ofReal (Comparison.sigmaW z)
  have hK : K ≠ ⊤ := ENNReal.mul_ne_top
    (ENNReal.rpow_lt_top_of_nonneg hp.le ENNReal.ofReal_ne_top).ne
    integrable_sigmaW.lintegral_lt_top.ne
  refine ⟨K.toReal ^ (1 / p), fun w hB => ?_⟩
  have h1 : ∫⁻ z : Phase, ‖velGradVec w (WithLp.ofLp z)‖ₑ ^ p *
      ENNReal.ofReal (Comparison.sigmaW z) ≤ K := by
    refine le_of_le_of_eq (lintegral_mono fun z => ?_)
      (lintegral_const_mul _ Comparison.measurable_sigmaW.ennreal_ofReal)
    gcongr
    rw [← ofReal_norm, norm_velGradVec]
    exact ENNReal.ofReal_le_ofReal (hB _)
  unfold velLpD
  exact Real.rpow_le_rpow ENNReal.toReal_nonneg (ENNReal.toReal_mono hK h1) (by positivity)

/-- **Interval integrability of `D(u) = ‖∇_u w(u)‖_{L^p(σ)}`** (A43(a)) for a time-dependent mark
whose phase derivative is jointly continuous on `[0, t] × Phase1` (the `cont_fderiv` field of
`HRS.IsC12On`, e.g. `testW_mark_backward`) with `|∇_u w(s)| ≤ B`. -/
theorem intervalIntegrable_velLpD {p : ℝ} (hp : 0 < p) {t : ℝ} (ht : 0 ≤ t)
    {w : ℝ → Phase1 → ℝ}
    (hc : ContinuousOn (fun q : ℝ × Phase1 => fderiv ℝ (w q.1) q.2) (Icc 0 t ×ˢ univ))
    {B : ℝ} (hB : ∀ s ∈ Icc 0 t, ∀ z, velDerivNorm (w s) z ≤ B) :
    IntervalIntegrable (fun u => velLpD p (w u)) volume 0 t := by
  set π : ℝ → ℝ := fun u => (projIcc 0 t ht u : ℝ) with hπ
  have hπc : Continuous π := continuous_subtype_val.comp continuous_projIcc
  have hπm : ∀ u, π u ∈ Icc 0 t := fun u => (projIcc 0 t ht u).2
  have hfc : Continuous fun q : ℝ × Phase1 => fderiv ℝ (w (π q.1)) q.2 :=
    hc.comp_continuous ((hπc.comp continuous_fst).prodMk continuous_snd)
      fun q => ⟨hπm q.1, mem_univ _⟩
  have hgm : Measurable fun q : ℝ × Phase =>
      ‖velGradVec (w (π q.1)) (WithLp.ofLp q.2)‖ₑ ^ p *
        ENNReal.ofReal (Comparison.sigmaW q.2) := by
    refine Measurable.mul ?_ (Comparison.measurable_sigmaW.ennreal_ofReal.comp measurable_snd)
    refine (Measurable.enorm ?_).pow_const p
    have : Continuous fun q : ℝ × Phase => velGradVec (w (π q.1)) (WithLp.ofLp q.2) :=
      continuous_velGradVec_map.comp (hfc.comp (continuous_fst.prodMk
        ((WithLp.prod_continuous_ofLp (p := 2) (α := Space) (β := Space)).comp continuous_snd)))
    exact this.measurable
  have hDm : Measurable fun u => velLpD p (w (π u)) := by
    unfold velLpD
    exact (hgm.lintegral_prod_right'.ennreal_toReal).pow_const _
  obtain ⟨CD, hCD⟩ := velLpD_le_const hp (B := B)
  have hI : IntegrableOn (fun u => velLpD p (w (π u))) (Icc 0 t) :=
    Measure.integrableOn_of_bounded (M := CD) (by simp) hDm.aestronglyMeasurable
      (ae_of_all _ fun u => by
        rw [Real.norm_of_nonneg (velLpD_nonneg _ _)]
        exact hCD _ (hB _ (hπm u)))
  refine (intervalIntegrable_iff_integrableOn_Icc_of_le ht).2
    (hI.congr_fun (fun u hu => ?_) measurableSet_Icc)
  simp only [hπ, projIcc_of_mem ht hu]

theorem velSupA1_nonneg {w : Phase1 → ℝ} {B : ℝ} (hB : ∀ z, velDerivNorm w z ≤ B) :
    0 ≤ velSupA1 w :=
  (norm_nonneg _).trans (velDerivNorm_le_velSupA1 hB 0)

end VelD

section Levels

variable {N : ℕ} {Gp : Space → ℝ} {q : ℝ} {G : Existence.PS N → ℝ} {w : Phase1 → ℝ}

/-- `N_k = ∫ (P_k H_k)^q` at a level `k + m = N` (the `‖·‖` of `levelNormQ` dropped). -/
theorem levelNormQ_eq_rpow (hGp0 : ∀ x, 0 ≤ Gp x) (hG0 : ∀ z, 0 ≤ G z) (hw0 : ∀ z, 0 ≤ w z)
    {k m : ℕ} (h : k + m = N) :
    levelNormQ N Gp q G w k =
      ∫ Z, (retWeight N Gp Z * markedMarginalCast k m h G w Z) ^ q := by
  rw [levelNormQ_eq h]
  refine integral_congr_ae (ae_of_all _ fun Z => ?_)
  have h0 : 0 ≤ retWeight N Gp Z * markedMarginalCast k m h G w Z :=
    mul_nonneg (Comparison.weightP_pos hGp0 _).le
      (markedMarginal_nonneg k m (fun _ => hG0 _) hw0 Z)
  simp only [Real.norm_of_nonneg h0]

/-- **`N_k > 0`** (the corresponding source passage) at a level `k + m = N` with positive marks. -/
theorem levelNormQ_pos (hGp0 : ∀ x, 0 ≤ Gp x) {k m : ℕ} (h : k + m = N) (hG : Measurable G)
    (hGi : Integrable G) (hG0 : ∀ z, 0 ≤ G z) (hGpos : 0 < ∫ z, G z) (hw : Measurable w)
    (hwpos : ∀ z, 0 < w z) {B : ℝ} (hwB : ∀ z, |w z| ≤ B) (hq : 0 < q)
    (hint : Integrable fun Z => (retWeight N Gp Z * markedMarginalCast k m h G w Z) ^ q) :
    0 < levelNormQ N Gp q G w k := by
  rw [levelNormQ_eq_rpow hGp0 hG0 (fun z => (hwpos z).le) h]
  exact normN_pos hGp0 k m h hG hGi hG0 hGpos hw hwpos hwB hq hint

end Levels

end TerminalFieldCoulomb.Hierarchy
