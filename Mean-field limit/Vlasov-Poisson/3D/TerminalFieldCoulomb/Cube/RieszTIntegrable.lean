import Mathlib
import TerminalFieldCoulomb.Cube.RieszTJointMeas

/-!
# Time integrability of the signed response at a fixed point (for `cube_volterra`, the corresponding source passage)

The residual of `cube_residual_uniform` is per component, `D_t^ℓ(x) - ∫₀ᵗ (T_{s,t}c)^ℓ(x) ds`, while
`volterra_core` takes the vector residual.  The two agree once `s ↦ T_{s,t}[c(s)](x)` is interval
integrable, which holds at **every** `x`:

* `abs_rieszT_le`: `|(T_{s,t}c)^ℓ(x)| ≤ 3 Cd (t-s) e^{(1+B)(t-s)} N⁻¹ ∑ᵢ |cᵢ|` with `Cd` depending
  only on `(φ, a)` (from `fderiv_presTransition_testH_vel`, the prescribed first variation and
  the bounded `(∂_jK^ℓ) ∗ φ_a`);
* `intervalIntegrable_rieszTVec`: for measurable `Z`, `c` with `|cᵢ(s)| ≤ Bc` on `(0, t]`,
  `s ↦ T_{s,t}[c(s)](x)` is interval integrable on `[0, t]` for every `x`;
* `intervalIntegral_rieszTVec_apply`: `(∫₀ᵗ T c ds)^ℓ = ∫₀ᵗ (T c)^ℓ ds`.
-/

namespace TerminalFieldCoulomb.Cube

open MeasureTheory Set Filter Function
open scoped ENNReal NNReal
open TerminalFieldCoulomb TerminalFieldCoulomb.Potential TerminalFieldCoulomb.Prescribed
  TerminalFieldCoulomb.Glassey TerminalFieldCoulomb.Hierarchy

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {Bm : ℝ≥0 → Ω → Space} {ν : ℝ} {E : ℝ → Space → Space}
  {DE : ℝ → Space → Space →L[ℝ] Space} {φ : Space → ℝ}

/-- **Pointwise bound for `T_{s,t}c`**: `Cd` depends only on `(φ, a)`. -/
theorem abs_rieszT_le (hφ : IsRadialMollifier φ) {a : ℝ} (ha : 0 < a) :
    ∃ Cd : ℝ, 0 ≤ Cd ∧ ∀ (_hE : IsC1SpaceField E DE) {B : ℝ} (_hB : 0 ≤ B)
      (_hDE : ∀ r x, ‖DE r x‖ ≤ B) (_hBm : ∀ r, Measurable (Bm r))
      (_hBc : ∀ᵐ ω ∂P, Continuous fun r => Bm r ω) {s t : ℝ} (_hst : s ≤ t) (N : ℕ)
      (Z : Fin N → Phase) (c : Fin N → Space) (x : Space) (ℓ : Fin 3),
      |rieszT P Bm ν E φ a s t N Z c x ℓ| ≤
        3 * Cd * ((t - s) * Real.exp ((1 + B) * (t - s))) * ((N : ℝ)⁻¹ * ∑ i, ‖c i‖) := by
  choose C hC using fun j ℓ => (dKconv_mollScale_facts hφ ha j ℓ).2
  refine ⟨∑ j, ∑ ℓ, |C j ℓ|, by positivity, ?_⟩
  intro hE B hB hDE hBm hBc s t hst N Z c x ℓ
  set Cd : ℝ := ∑ j, ∑ ℓ, |C j ℓ|
  have hCd : ∀ j ℓ w, |dKconv j ℓ (mollScale φ a) w| ≤ Cd := fun j ℓ w =>
    ((hC j ℓ w).trans (le_abs_self _)).trans
      ((Finset.single_le_sum (f := fun ℓ' => |C j ℓ'|) (fun _ _ => abs_nonneg _)
        (Finset.mem_univ ℓ)).trans
        (Finset.single_le_sum (f := fun j' => ∑ ℓ', |C j' ℓ'|)
          (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ j)))
  have hCd0 : 0 ≤ Cd := by positivity
  set K0 : ℝ := (t - s) * Real.exp ((1 + B) * (t - s))
  have hK0 : 0 ≤ K0 := mul_nonneg (by linarith) (Real.exp_pos _).le
  obtain ⟨gp, hgp, hgpe⟩ := exists_measurable_path (P := P) hBm hBc ν
  have hi : ∀ i, |fderiv ℝ (presTransition P Bm ν E s t (testH φ a x ℓ)) (Z i)
      (velIn (c i))| ≤ 3 * Cd * K0 * ‖c i‖ := fun i => by
    rw [fderiv_presTransition_testH_vel hE hB hDE hgp hgpe hφ ha hst x ℓ (Z i) (c i),
      ← Real.norm_eq_abs]
    refine (norm_integral_le_of_norm_le_const (C := 3 * Cd * K0 * ‖c i‖)
      (Eventually.of_forall fun ω => ?_)).trans (le_of_eq (by simp))
    rw [norm_neg]
    refine (norm_sum_le _ _).trans ?_
    calc ∑ j, ‖posL (fderiv ℝ (fun z => presFlow E (gp ω) s z t) (Z i) (velIn (c i))) j *
          dKconv j ℓ (mollScale φ a) (x - (presFlow E (gp ω) s (Z i) t).pos)‖
        ≤ ∑ _j : Fin 3, K0 * ‖c i‖ * Cd := by
          refine Finset.sum_le_sum fun j _ => ?_
          rw [norm_mul]
          have h := (PiLp.norm_apply_le
            (posL (fderiv ℝ (fun z => presFlow E (gp ω) s z t) (Z i) (velIn (c i)))) j).trans
            (norm_flowVelDeriv_le hE (gp ω).continuous hB hDE hst (Z i) (c i))
          exact mul_le_mul h (by rw [Real.norm_eq_abs]; exact hCd j ℓ _) (norm_nonneg _)
            (by positivity)
      _ = 3 * Cd * K0 * ‖c i‖ := by simp; ring
  unfold rieszT
  rw [abs_mul, abs_of_nonneg (by positivity)]
  calc (N : ℝ)⁻¹ * |∑ i, fderiv ℝ (presTransition P Bm ν E s t (testH φ a x ℓ)) (Z i)
        (velIn (c i))|
      ≤ (N : ℝ)⁻¹ * ∑ i, 3 * Cd * K0 * ‖c i‖ :=
        mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
          (Finset.sum_le_sum fun i _ => hi i)) (by positivity)
    _ = _ := by rw [← Finset.mul_sum]; ring

/-- **Time integrability at every point**: for measurable `Z`, `c` with `|cᵢ(s)| ≤ Bc` on
`(0, t]`, `s ↦ T_{s,t}[c(s)](x)` is interval integrable on `[0, t]`, for every `x`. -/
theorem intervalIntegrable_rieszTVec (hE : IsC1SpaceField E DE) {B : ℝ} (hB : 0 ≤ B)
    (hDE : ∀ r x, ‖DE r x‖ ≤ B) (hBm : ∀ r, Measurable (Bm r))
    (hBc : ∀ᵐ ω ∂P, Continuous fun r => Bm r ω) (hφ : IsRadialMollifier φ) {a : ℝ}
    (ha : 0 < a) {t : ℝ} (ht : 0 ≤ t) (N : ℕ) {Z : ℝ → Fin N → Phase} (hZ : Measurable Z)
    {c : ℝ → Fin N → Space} (hc : Measurable c) {Bc : ℝ}
    (hcb : ∀ s ∈ Ioc 0 t, ∀ i, ‖c s i‖ ≤ Bc) (x : Space) :
    IntervalIntegrable (fun s => rieszTVec P Bm ν E φ a s t N (Z s) (c s) x) volume 0 t := by
  obtain ⟨Cd, hCd0, hCd⟩ := abs_rieszT_le (P := P) (Bm := Bm) (ν := ν) (E := E) (DE := DE) hφ ha
  obtain ⟨gp, hgp, hgpe⟩ := exists_measurable_path (P := P) hBm hBc ν
  set G : Fin 3 → ℝ × Phase × Space × Space → ℝ := fun ℓ q => ∫ ω,
      -∑ j, posL (fderiv ℝ (fun z => presFlow E (gp ω) q.1 z t) q.2.1 (velIn q.2.2.1)) j *
        dKconv j ℓ (mollScale φ a) (q.2.2.2 - (presFlow E (gp ω) q.1 q.2.1 t).pos) ∂P with hG
  have hGm : ∀ ℓ, Measurable (G ℓ) := fun ℓ =>
    (stronglyMeasurable_rieszT_gp hE hgp P hφ ha t ℓ).measurable
  have hFm : Measurable fun s : ℝ =>
      (WithLp.toLp 2 (fun ℓ => (N : ℝ)⁻¹ * ∑ i, G ℓ (s, Z s i, c s i, x)) : Space) := by
    refine (PiLp.continuous_toLp 2 _).measurable.comp (measurable_pi_iff.2 fun ℓ => ?_)
    refine (Finset.measurable_sum _ fun i _ => (hGm ℓ).comp ?_).const_mul _
    exact measurable_id.prodMk (((measurable_pi_apply i).comp hZ).prodMk
      (((measurable_pi_apply i).comp hc).prodMk measurable_const))
  have heq : ∀ s ∈ Ioc 0 t, (WithLp.toLp 2 (fun ℓ => (N : ℝ)⁻¹ * ∑ i, G ℓ (s, Z s i, c s i, x))
      : Space) = rieszTVec P Bm ν E φ a s t N (Z s) (c s) x := fun s hs => by
    show (WithLp.toLp 2 _ : Space) = WithLp.toLp 2 _
    congr 1
    funext ℓ
    unfold rieszT
    simp only [hG, fderiv_presTransition_testH_vel hE hB hDE hgp hgpe hφ ha hs.2]
  set K : ℝ := 3 * (3 * Cd * (t * Real.exp ((1 + B) * t)) * max Bc 0)
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ht]
  refine Integrable.mono' (integrable_const K)
    (hFm.aestronglyMeasurable.congr (ae_restrict_of_forall_mem measurableSet_Ioc heq))
    (ae_restrict_of_forall_mem measurableSet_Ioc fun s hs => ?_)
  have hav : (N : ℝ)⁻¹ * ∑ i, ‖c s i‖ ≤ max Bc 0 := by
    calc (N : ℝ)⁻¹ * ∑ i, ‖c s i‖ ≤ (N : ℝ)⁻¹ * ∑ _i : Fin N, max Bc 0 :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ =>
            (hcb s hs i).trans (le_max_left _ _)) (by positivity)
      _ = ((N : ℝ)⁻¹ * N) * max Bc 0 := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
      _ ≤ 1 * max Bc 0 := by
          refine mul_le_mul_of_nonneg_right ?_ (le_max_right _ _)
          rcases Nat.eq_zero_or_pos N with h | h
          · simp [h]
          · rw [inv_mul_cancel₀ (by positivity)]
      _ = max Bc 0 := one_mul _
  have hK0 : (t - s) * Real.exp ((1 + B) * (t - s)) ≤ t * Real.exp ((1 + B) * t) :=
    mul_le_mul (by linarith [hs.1]) (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left
      (by linarith [hs.1]) (by linarith))) (Real.exp_pos _).le ht
  have hℓ : ∀ ℓ, |rieszT P Bm ν E φ a s t N (Z s) (c s) x ℓ| ≤
      3 * Cd * (t * Real.exp ((1 + B) * t)) * max Bc 0 := fun ℓ =>
    (hCd hE hB hDE hBm hBc hs.2 N (Z s) (c s) x ℓ).trans
      (mul_le_mul (mul_le_mul_of_nonneg_left hK0 (by positivity)) hav
        (by positivity) (by positivity))
  refine (norm_le_sum_abs_apply _).trans ?_
  calc ∑ ℓ, |rieszTVec P Bm ν E φ a s t N (Z s) (c s) x ℓ|
      ≤ ∑ _ℓ : Fin 3, 3 * Cd * (t * Real.exp ((1 + B) * t)) * max Bc 0 :=
        Finset.sum_le_sum fun ℓ _ => by simpa [rieszTVec] using hℓ ℓ
    _ = K := by simp; ring

omit [IsProbabilityMeasure P] in
/-- **Component of the time integral**: `(∫₀ᵗ T c ds)^ℓ = ∫₀ᵗ (T c)^ℓ ds` under interval
integrability. -/
theorem intervalIntegral_rieszTVec_apply {a t : ℝ} (N : ℕ) {Z : ℝ → Fin N → Phase}
    {c : ℝ → Fin N → Space} (x : Space)
    (hI : IntervalIntegrable (fun s => rieszTVec P Bm ν E φ a s t N (Z s) (c s) x) volume 0 t)
    (ℓ : Fin 3) :
    (∫ s in (0 : ℝ)..t, rieszTVec P Bm ν E φ a s t N (Z s) (c s) x) ℓ =
      ∫ s in (0 : ℝ)..t, rieszT P Bm ν E φ a s t N (Z s) (c s) x ℓ := by
  have h := (EuclideanSpace.proj ℓ : Space →L[ℝ] ℝ).intervalIntegral_comp_comm hI
  simpa [rieszTVec] using h.symm

end TerminalFieldCoulomb.Cube
