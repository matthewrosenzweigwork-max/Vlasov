module

public import KineticRiesz.Impl.LaneD.LocalKappaFdB
public import KineticRiesz.Impl.LaneD.ParamInt
public import KineticRiesz.Impl.LaneD.JointCont

/-!
# lem:local, node L6 (κ → 0), part F: derivatives of the backward map versus `freeFlow (-t)` (lane F)

Source: proof of lem:local, l.9807-9811. Route PRD-21 (RD-L6), G's conditions (c) and (d).

Let `K` be the global flow of the reflected kinetic field `reflF (kinF κ F) t`. Then `K t` is the
backward map, and `f t = f₀ ∘ K t`. With `W u z = -κ F(t - u)((K u z).1)`,

* `(K t z).2 - z.2 = ∫_0^t W u z du`;
* `(K t z).1 - (z.1 - t z.2) = -∫_0^t ((K u z).2 - z.2) du`.

Differentiating under the integral (D's `ParamInt`), the Faà di Bruno bound on `W` and A's
`gflow_bounds` (uniform in `|κ| ≤ κ₀` through `kinF_hasDerivBounds`) give `inv_deriv_close`:
`‖D^i (K t) z - D^i (freeFlow (-t)) z‖ ≤ |κ| c`, where `c` depends only on
`(i, κ₀, T, Cs)`.

Proof-internal helpers; no frozen statement.
-/

set_option autoImplicit false

public section

namespace KineticRiesz.Impl.LaneD.LocalKappa

open Set MeasureTheory Filter Topology
open KineticRiesz KineticRiesz.LaneA.LocalFlow KineticRiesz.Impl.LaneD.JointCont

variable {d : ℕ}

theorem le_sum_range_abs (C : ℕ → ℝ) {i l : ℕ} (hl : l ≤ i) :
    C l ≤ ∑ m ∈ Finset.range (i + 1), |C m| :=
  (le_abs_self _).trans (Finset.single_le_sum (f := fun m => |C m|) (fun _ _ => abs_nonneg _)
    (Finset.mem_range.2 (by omega)))

/-- The backward map is `C^i`-close to `freeFlow (-t)`, with a rate linear in `|κ|`. -/
theorem inv_deriv_close {κ₀ T : ℝ} (hT : 0 ≤ T) (Cs : ℕ → ℝ) (i : ℕ) :
    ∃ c : ℝ, ∀ (κ : ℝ) (F : ℝ → Pos d → Pos d), IsJC F →
      (∀ j t x, ‖iteratedFDeriv ℝ j (F t) x‖ ≤ Cs j) → |κ| ≤ κ₀ →
      ∀ t : ℝ, |t| ≤ T → ∀ K : ℝ → Phase d → Phase d, IsGFlow (reflF (kinF κ F) t) K →
        ∀ z, ‖iteratedFDeriv ℝ i (K t) z - iteratedFDeriv ℝ i (freeFlow (-t)) z‖ ≤ |κ| * c := by
  obtain ⟨Ck, hCk⟩ := gflow_bounds (B := Phase d) T hT (fun j => 1 + κ₀ * Cs j)
  set Dm := ∑ m ∈ Finset.range (i + 1), |Ck m| with hDm
  set Fm := ∑ m ∈ Finset.range (i + 1), |Cs m| with hFm
  have hDm0 : 0 ≤ Dm := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hFm0 : 0 ≤ Fm := Finset.sum_nonneg fun _ _ => abs_nonneg _
  set w := (i.factorial : ℝ) * Fm * (Dm + 1) ^ i with hw
  have hw0 : 0 ≤ w := mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hFm0) (pow_nonneg (by linarith) _)
  refine ⟨w * (T + T ^ 2), fun κ F hF hCs hκ t ht K hK z => ?_⟩
  have hN : ((i : ℕ∞) : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := WithTop.coe_le_coe.2 le_top
  have hH : IsJC (kinF κ F) := (kinF_bdd hF (fun j => ⟨Cs j, hCs j⟩) κ).isJC
  have hb := kinF_hasDerivBounds hF hCs hκ
  have hG := isJC_reflF hH t
  have hbG := hasDerivBounds_reflF hb t
  have hKJ : IsJC K := gflow_isJC hG hbG hK
  have hKb := hCk _ K hG hbG hK
  let π₁ : Phase d →L[ℝ] Pos d := ContinuousLinearMap.fst ℝ (Pos d) (Pos d)
  let π₂ : Phase d →L[ℝ] Pos d := ContinuousLinearMap.snd ℝ (Pos d) (Pos d)
  let L : Pos d →L[ℝ] Pos d := (-κ) • ContinuousLinearMap.id ℝ (Pos d)
  have hFs : IsJC (fun u => F (t - u)) := ⟨fun u => hF.1 (t - u), fun j =>
    (hF.2 j).comp ((continuous_const.sub continuous_fst).prodMk continuous_snd)⟩
  have hgJ : IsJC (fun u x => L (F (t - u) x)) := isJC_clm_comp L hFs
  have hfJ : IsJC (fun u z => π₁ (K u z)) := isJC_clm_comp π₁ hKJ
  let W : ℝ → Phase d → Pos d := fun u => (fun x => L (F (t - u) x)) ∘ (fun z => π₁ (K u z))
  have hWJ : JC W := JC.comp (g := fun u x => L (F (t - u) x)) (f := fun u z => π₁ (K u z))
    ⟨hgJ.1, hgJ.2⟩ ⟨hfJ.1, hfJ.2⟩
  -- integral identities
  have hint : ∀ r z', IntervalIntegrable (fun u => reflF (kinF κ F) t u (K u z')) volume 0 r :=
    fun r z' => (hG.continuous.comp (continuous_id.prodMk (hK.1 z'))).intervalIntegrable 0 r
  have hvel : ∀ r z', π₂ (K r z') - π₂ z' = ∫ u in (0 : ℝ)..r, W u z' := fun r z' => by
    have h := congrArg π₂ (hK.2 r z')
    rw [map_add, ← ContinuousLinearMap.intervalIntegral_comp_comm _ (hint r z')] at h
    rw [h, add_sub_cancel_left]
    refine intervalIntegral.integral_congr fun u _ => ?_
    simp [W, L, π₁, π₂, reflF, kinF]
  have hpos : ∀ z', π₁ (K t z') - (π₁ z' + (-t) • π₂ z') =
      ∫ u in (0 : ℝ)..t, -(π₂ (K u z') - π₂ z') := fun z' => by
    have h := congrArg π₁ (hK.2 t z')
    rw [map_add, ← ContinuousLinearMap.intervalIntegral_comp_comm _ (hint t z')] at h
    have hi1 : IntervalIntegrable (fun u => -π₂ (K u z')) volume 0 t :=
      ((π₂.continuous.comp (hK.1 z')).neg).intervalIntegrable 0 t
    have hi2 : IntervalIntegrable (fun _ : ℝ => π₂ z') volume 0 t := intervalIntegrable_const
    have e : (fun u => -(π₂ (K u z') - π₂ z')) = fun u => -π₂ (K u z') + π₂ z' := by
      funext u; abel
    rw [e, intervalIntegral.integral_add hi1 hi2, intervalIntegral.integral_const, h, sub_zero]
    have e2 : ∫ u in (0 : ℝ)..t, π₁ (reflF (kinF κ F) t u (K u z')) =
        ∫ u in (0 : ℝ)..t, -π₂ (K u z') :=
      intervalIntegral.integral_congr fun u _ => by simp [π₁, π₂, reflF, kinF]
    rw [e2, neg_smul]
    abel
  -- the deviation as a pair of integrals
  let P : Phase d → Pos d := fun z' => π₁ (K t z') - (π₁ z' + (-t) • π₂ z')
  let V : Phase d → Pos d := fun z' => π₂ (K t z') - π₂ z'
  have hPc : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) P :=
    (π₁.contDiff.comp (hKJ.1 t)).sub (π₁.contDiff.add (π₂.contDiff.const_smul _))
  have hVc : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) V := (π₂.contDiff.comp (hKJ.1 t)).sub π₂.contDiff
  have hfree : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (freeFlow (d := d) (-t)) :=
    (π₁.contDiff.add (π₂.contDiff.const_smul _)).prodMk π₂.contDiff
  have hEq : K t - freeFlow (-t) = fun z' => (P z', V z') := by
    funext z'
    refine Prod.ext ?_ ?_ <;> simp [P, V, π₁, π₂, freeFlow]
  rw [← iteratedFDeriv_sub_apply ((hKJ.1 t).contDiffAt.of_le hN) (hfree.contDiffAt.of_le hN), hEq,
    iteratedFDeriv_prodMk (hPc.contDiffAt.of_le hN) (hVc.contDiffAt.of_le hN) le_rfl,
    ContinuousMultilinearMap.opNorm_prod]
  -- bound on `W`
  have hWb : ∀ u, |u| ≤ T → ∀ z', ‖iteratedFDeriv ℝ i (W u) z'‖ ≤ |κ| * w := fun u hu z' => by
    have hL : ‖L‖ ≤ |κ| := by
      refine (norm_smul_le (-κ) (ContinuousLinearMap.id ℝ (Pos d))).trans ?_
      rw [Real.norm_eq_abs, abs_neg]
      calc |κ| * ‖ContinuousLinearMap.id ℝ (Pos d)‖ ≤ |κ| * 1 :=
            mul_le_mul_of_nonneg_left ContinuousLinearMap.norm_id_le (abs_nonneg κ)
        _ = |κ| := mul_one _
    have h := norm_iteratedFDeriv_comp_le (hgJ.1 u) (hfJ.1 u) hN z' (C := |κ| * Fm) (D := Dm + 1)
      (fun l hl => by
        refine (L.norm_iteratedFDeriv_comp_left (f := F (t - u))
          ((hF.1 (t - u)).contDiffAt) (WithTop.coe_le_coe.2 le_top)).trans ?_
        exact mul_le_mul hL ((hCs l _ _).trans (le_sum_range_abs Cs hl)) (norm_nonneg _)
          (abs_nonneg κ))
      (fun l hl1 hl => by
        refine (π₁.norm_iteratedFDeriv_comp_left (f := K u) ((hKJ.1 u).contDiffAt)
          (WithTop.coe_le_coe.2 le_top)).trans ?_
        have h1 : ‖iteratedFDeriv ℝ l (K u) z'‖ ≤ Dm :=
          (hKb l hl1 u (abs_le.1 hu) z').trans (le_sum_range_abs Ck hl)
        calc ‖π₁‖ * ‖iteratedFDeriv ℝ l (K u) z'‖ ≤ 1 * Dm :=
              mul_le_mul (ContinuousLinearMap.norm_fst_le ℝ _ _) h1 (norm_nonneg _) zero_le_one
          _ ≤ Dm + 1 := by linarith
          _ ≤ (Dm + 1) ^ l := le_self_pow₀ (by linarith) (by omega))
    calc _ ≤ (i.factorial : ℝ) * (|κ| * Fm) * (Dm + 1) ^ i := h
      _ = |κ| * w := by rw [hw]; ring
  -- velocity part
  have hVint : ∀ r, (fun z' => π₂ (K r z') - π₂ z') = fun z' => ∫ u in (0 : ℝ)..r, W u z' :=
    fun r => funext fun z' => hvel r z'
  have hVb : ∀ r, |r| ≤ T → ∀ z',
      ‖iteratedFDeriv ℝ i (fun z' => π₂ (K r z') - π₂ z') z'‖ ≤ |κ| * w * |r| := fun r hr z' => by
    rw [hVint r, KineticRiesz.Impl.LaneD.ParamInt.iteratedFDeriv_integral_param 0 r i hWJ.1 hWJ.2]
    have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := r)
      (C := |κ| * w) (f := fun u => iteratedFDeriv ℝ i (W u) z')
      (fun u hu => hWb u ((abs_le_of_mem_uIoc hu).trans hr) z')
    rwa [sub_zero] at h
  -- position part
  have hUJ : JC (fun u z' => -(π₂ (K u z') - π₂ z')) := by
    have h1 : IsJC (fun u z' => (-π₂) (K u z')) := isJC_clm_comp (-π₂) hKJ
    have h2 : IsJC (fun (_ : ℝ) (z' : Phase d) => π₂ z') := isJC_const π₂.contDiff
    have h3 := isJC_add h1 h2
    have e : (fun u z' => -(π₂ (K u z') - π₂ z')) = fun u z' => (-π₂) (K u z') + π₂ z' := by
      funext u z'
      simp only [neg_apply]
      abel
    rw [e]
    exact ⟨h3.1, h3.2⟩
  have hPint : P = fun z' => ∫ u in (0 : ℝ)..t, -(π₂ (K u z') - π₂ z') := funext hpos
  have hPb : ‖iteratedFDeriv ℝ i P z‖ ≤ |κ| * w * T * |t| := by
    rw [hPint, KineticRiesz.Impl.LaneD.ParamInt.iteratedFDeriv_integral_param 0 t i hUJ.1 hUJ.2]
    have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := t)
      (C := |κ| * w * T)
      (f := fun u => iteratedFDeriv ℝ i (fun z' => -(π₂ (K u z') - π₂ z')) z)
      (fun u hu => by
        have hu' : |u| ≤ T := (abs_le_of_mem_uIoc hu).trans ht
        have e : (fun z' => -(π₂ (K u z') - π₂ z')) = -(fun z' => π₂ (K u z') - π₂ z') := rfl
        rw [e, iteratedFDeriv_neg_apply, norm_neg]
        exact (hVb u hu' z).trans (mul_le_mul_of_nonneg_left hu'
          (mul_nonneg (abs_nonneg κ) hw0)))
    rwa [sub_zero] at h
  have hκw : 0 ≤ |κ| * w := mul_nonneg (abs_nonneg κ) hw0
  refine max_le ?_ ?_
  · calc ‖iteratedFDeriv ℝ i P z‖ ≤ |κ| * w * T * |t| := hPb
      _ ≤ |κ| * w * T * T := mul_le_mul_of_nonneg_left ht (mul_nonneg hκw hT)
      _ ≤ |κ| * (w * (T + T ^ 2)) := by nlinarith [mul_nonneg hκw hT]
  · calc ‖iteratedFDeriv ℝ i V z‖ ≤ |κ| * w * |t| := hVb t ht z
      _ ≤ |κ| * w * T := mul_le_mul_of_nonneg_left ht hκw
      _ ≤ |κ| * (w * (T + T ^ 2)) := by nlinarith [mul_nonneg hκw (sq_nonneg T)]

end KineticRiesz.Impl.LaneD.LocalKappa
