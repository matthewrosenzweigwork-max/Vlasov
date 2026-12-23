module

public import KineticRiesz.Impl.LaneC.PropGradientRemove
public import KineticRiesz.Impl.LaneC.LemPairVar
public import KineticRiesz.Impl.LaneC.ShiftsEDVal
public import KineticRiesz.Impl.LaneC.LemFieldderEshiftI
public import KineticRiesz.Impl.LaneC.LemFieldderVelJac

/-!
# prop:gradient, node G6 (part d): pointwise removal error (source l.2552-2566)

Author B. "By the mean value theorem and support, the change in the bound for a summand uses the sum of the
hit indicators before and after removal and the additional factor eq:remove ... both `∂_v X_{u,t}` and the
matrix in eq:pos cost `C h`."
* `Kr_sub_le_hit`: `|K_r(a) - K_r(b)| ≤ C r^{-(2+s)} |a - b| (1{|a| ≤ 2r} + 1{|b| ≤ 2r})` (mean value + support).
* `Eshift_sub_sdiff`, `Eshift_sub_sdiff_le`: removing the labels `S` from the sources changes `E_i^{ij}(u)` by
  `-∫_u^t ∂_vX_{u,w} (N-1)⁻¹ Σ_{k ∈ src ∩ S} L♮_w(z_i(w), z_k(w)) dw`, of size
  `≤ C_q (t-u) ∫_u^t (N-1)⁻¹ Σ_k |L♮_w(z_i(w), z_k(w))| dw`.
* `tIntegrand_intervalIntegrable`, `tPair_sub_le_hit`: the pair term of `T_ξ` changes by at most
  `(N-1)⁻¹ h⁻¹ C r^{-(2+s)} ∫_{u₀}^t σ_u[b](z_i(u)) |ΔŶ(u)| (1{hit before} + 1{hit after}) du`.
-/

set_option autoImplicit false

public section
noncomputable section

namespace KineticRiesz.Impl.LaneC.PropGradientAux

open MeasureTheory Set KineticRiesz KineticRiesz.LaneC.Sec2
open scoped ENNReal NNReal

variable {d : ℕ}

theorem ofReal_indicator_one_gen {β : Type*} (S : Set β) (x : β) :
    ENNReal.ofReal (S.indicator (1 : β → ℝ) x) = S.indicator (1 : β → ℝ≥0∞) x := by
  by_cases hx : x ∈ S <;> simp [hx]

/-- **G6d-1 (mean value and support of `K_r`).** -/
theorem Kr_sub_le_hit (hd : 2 ≤ d) {K : Pos d → Pos d} {χ : Pos d → ℝ} {s CK : ℝ} (hs : 0 ≤ s)
    (hK2 : ContDiffOn ℝ 2 K {0}ᶜ) (hKb : KernelBounds s CK K) (hχ : IsRadialCutoff χ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ r : ℝ, 0 < r → r ≤ 1 / 2 → ∀ a b : Pos d,
      ‖Kr K χ r a - Kr K χ r b‖ ≤ C * r ^ (-(2 + s)) * ‖a - b‖ *
        ((Metric.closedBall (0 : Pos d) (2 * r)).indicator 1 a +
          (Metric.closedBall (0 : Pos d) (2 * r)).indicator 1 b) := by
  obtain ⟨C, hC0, hL⟩ := LemPairAux.lipschitz_Kr hd hs hK2 hKb hχ
  refine ⟨C, hC0, fun r hr hr2 a b => ?_⟩
  have hc0 : 0 ≤ C * r ^ (-(2 + s)) := mul_nonneg hC0 (Real.rpow_nonneg hr.le _)
  have hlip : ‖Kr K χ r a - Kr K χ r b‖ ≤ C * r ^ (-(2 + s)) * ‖a - b‖ := by
    have := (hL r hr hr2).norm_sub_le a b
    rwa [Real.coe_toNNReal _ hc0] at this
  have hia : 0 ≤ (Metric.closedBall (0 : Pos d) (2 * r)).indicator (1 : Pos d → ℝ) a :=
    indicator_nonneg (fun _ _ => zero_le_one) _
  have hib : 0 ≤ (Metric.closedBall (0 : Pos d) (2 * r)).indicator (1 : Pos d → ℝ) b :=
    indicator_nonneg (fun _ _ => zero_le_one) _
  have hX0 : 0 ≤ C * r ^ (-(2 + s)) * ‖a - b‖ := mul_nonneg hc0 (norm_nonneg _)
  by_cases ha : a ∈ Metric.closedBall (0 : Pos d) (2 * r)
  · rw [indicator_of_mem ha, Pi.one_apply]
    exact hlip.trans (le_mul_of_one_le_right hX0 (by linarith))
  · by_cases hb : b ∈ Metric.closedBall (0 : Pos d) (2 * r)
    · rw [indicator_of_mem hb, Pi.one_apply]
      exact hlip.trans (le_mul_of_one_le_right hX0 (by linarith))
    · have hfa : 2 * r < ‖a‖ := by
        rw [Metric.mem_closedBall, dist_zero_right, not_le] at ha; exact ha
      have hfb : 2 * r < ‖b‖ := by
        rw [Metric.mem_closedBall, dist_zero_right, not_le] at hb; exact hb
      rw [LemPairAux.Kr_eq_zero_of_far hχ hr a hfa, LemPairAux.Kr_eq_zero_of_far hχ hr b hfb, sub_zero,
        norm_zero]
      exact mul_nonneg hX0 (add_nonneg hia hib)

section Regular

open Filter Topology KineticRiesz.Exponents KineticRiesz.Impl.LaneC.LemFieldderAux
  KineticRiesz.Impl.LaneC.ShiftsAux

variable (hd : 2 ≤ d) {K : Pos d → Pos d} {χ : Pos d → ℝ} {s CK : ℝ}
    (hs : 0 ≤ s) (hK2 : ContDiffOn ℝ 2 K {0}ᶜ) (hKb : KernelBounds s CK K) (hr : EqRange d s)
    (hχ : IsRadialCutoff χ) {w f₀ : Phase d → ℝ} (hw : IsAdmissibleWeight w) {T : ℝ≥0}
    {f : ℝ → Phase d → ℝ} {Φ : ℝ → Phase d → Phase d}
    (hf₀ : IsLengthAdmissible w f₀) (hsol : IsWeightedCharSol K w f₀ T f Φ)
    {Zf : Icc (0 : ℝ) T → Icc (0 : ℝ) T → Phase d → Phase d}
    (hZ : IsVlasovTwoTimeFlowOn K T (fun t : Icc (0 : ℝ) T => f t) Zf)
    {r₀ M : ℝ} (hr₀ : 0 < r₀) (hM : 0 < M)

include hd hs hK2 hKb hr hχ hw hf₀ hsol hZ hr₀ hM in
/-- The `E`-integrand `w ↦ ∂_vX_{u,w}(z_i(w)) B(w)` is continuous on `[0,T]`. -/
theorem velJac_Bfield_continuousOn (δ H α : ℝ) {N : ℕ} (src : Finset (Fin N)) (Z : Config d N)
    (i j : Fin N) (t u : ℝ) :
    ContinuousOn (fun w' => velJacAt Zf u w' (flowAt Zf w' t (Z i))
      (Bfield K χ r₀ M δ H α f Zf src Z i j t w')) (Icc 0 (T : ℝ)) := by
  obtain ⟨-, hfc, hJ, -⟩ := flowAt_regular hd hK2 hs hKb hr hw hsol hZ
  have hz : Continuous fun w' : ℝ => flowAt Zf w' t (Z i) :=
    hfc.comp (continuous_id.prodMk (continuous_const.prodMk continuous_const))
  have hD : Continuous fun w' : ℝ => fderiv ℝ (flowAt Zf u w') (flowAt Zf w' t (Z i)) :=
    hJ.comp (continuous_const.prodMk (continuous_id.prodMk hz))
  have hV : Continuous fun w' : ℝ => velJacAt Zf u w' (flowAt Zf w' t (Z i)) :=
    continuous_const.clm_comp (hD.clm_comp continuous_const)
  have hB := continuousOn_section
    (Bfield_continuousOn hd hs hK2 hKb hr hχ hw hf₀ hsol hZ hr₀ hM δ H α src i j t) Z
  exact hV.continuousOn.clm_apply hB

include hd hs hK2 hKb hr hχ hw hf₀ hsol hZ hr₀ hM in
/-- **G6d-2 (l.2556-2560).** Removing the labels `S` from the sources changes `E_i^{ij}(u)` by the
`E`-integral of the removed summands of `B`. -/
theorem Eshift_sub_sdiff (δ H α : ℝ) {N : ℕ} (src S : Finset (Fin N)) (Z : Config d N) (i j : Fin N)
    {t u : ℝ} (ht : t ∈ Icc (0 : ℝ) T) (hu : u ∈ Icc (0 : ℝ) t) :
    Eshift K χ r₀ M δ H α f Zf src Z i j t u - Eshift K χ r₀ M δ H α f Zf (src \ S) Z i j t u =
      -∫ w' in u..t, velJacAt Zf u w' (flowAt Zf w' t (Z i))
        (((N : ℝ) - 1)⁻¹ • ∑ k ∈ (src ∩ S).filter (fun k => k ≠ i ∧ k ≠ j),
          Lsharp K χ r₀ M N δ H α (f w') (flowAt Zf w' t (Z i)) (flowAt Zf w' t (Z k))) := by
  have hsub : uIcc u t ⊆ Icc 0 (T : ℝ) := by
    rw [uIcc_of_le hu.2]; exact Icc_subset_Icc hu.1 ht.2
  have hI : ∀ X : Finset (Fin N), IntervalIntegrable (fun w' => velJacAt Zf u w' (flowAt Zf w' t (Z i))
      (Bfield K χ r₀ M δ H α f Zf X Z i j t w')) volume u t := fun X =>
    ((velJac_Bfield_continuousOn hd hs hK2 hKb hr hχ hw hf₀ hsol hZ hr₀ hM δ H α X Z i j t u).mono
      hsub).intervalIntegrable
  rw [Eshift_eq_velJac hd hK2 hs hKb hr hw hsol hZ χ r₀ M δ H α src Z i j t u,
    Eshift_eq_velJac hd hK2 hs hKb hr hw hsol hZ χ r₀ M δ H α (src \ S) Z i j t u]
  have key : (∫ w' in u..t, velJacAt Zf u w' (flowAt Zf w' t (Z i))
        (Bfield K χ r₀ M δ H α f Zf src Z i j t w')) -
      (∫ w' in u..t, velJacAt Zf u w' (flowAt Zf w' t (Z i))
        (Bfield K χ r₀ M δ H α f Zf (src \ S) Z i j t w')) =
      ∫ w' in u..t, velJacAt Zf u w' (flowAt Zf w' t (Z i))
        (((N : ℝ) - 1)⁻¹ • ∑ k ∈ (src ∩ S).filter (fun k => k ≠ i ∧ k ≠ j),
          Lsharp K χ r₀ M N δ H α (f w') (flowAt Zf w' t (Z i)) (flowAt Zf w' t (Z k))) := by
    rw [← intervalIntegral.integral_sub (hI src) (hI (src \ S))]
    refine intervalIntegral.integral_congr fun w' _ => ?_
    rw [Bfield_sdiff_add K χ r₀ M δ H α f Zf src S Z i j t w', map_add, add_sub_cancel_left]
  rw [← key]
  abel

include hd hs hK2 hKb hr hχ hw hf₀ hsol hZ hr₀ in
/-- **G6d-3 (l.2556-2560, `∂_vX` costs `C h`).** Size of the removal change of `E` (`C_q` is independent of `M`). -/
theorem Eshift_sub_sdiff_le :
    ∃ Cq : ℝ, 0 ≤ Cq ∧ ∀ (M : ℝ), 0 < M → ∀ (δ H α : ℝ) (N : ℕ) (src S : Finset (Fin N)) (Z : Config d N) (i j : Fin N)
      (t u : ℝ), t ∈ Icc (0 : ℝ) T → u ∈ Icc (0 : ℝ) t → 1 < (N : ℝ) →
      ‖Eshift K χ r₀ M δ H α f Zf src Z i j t u - Eshift K χ r₀ M δ H α f Zf (src \ S) Z i j t u‖ ≤
        Cq * (t - u) * ∫ w' in u..t, ((N : ℝ) - 1)⁻¹ *
          ∑ k ∈ (src ∩ S).filter (fun k => k ≠ i ∧ k ≠ j),
            ‖Lsharp K χ r₀ M N δ H α (f w') (flowAt Zf w' t (Z i)) (flowAt Zf w' t (Z k))‖ := by
  obtain ⟨Cq, hCq, hq⟩ := flowAt_velJac_quant hd hK2 hs hKb hr hw hsol hZ
  refine ⟨Cq, hCq, fun M hM δ H α N src S Z i j t u ht hu hN => ?_⟩
  have hut : u ≤ t := hu.2
  have hN0 : (0 : ℝ) ≤ ((N : ℝ) - 1)⁻¹ := inv_nonneg.2 (by linarith)
  have hsub : uIcc u t ⊆ Icc 0 (T : ℝ) := by
    rw [uIcc_of_le hut]; exact Icc_subset_Icc hu.1 ht.2
  have hfl := flow_param hd hK2 hs hKb hr hw hsol hZ (Icc 0 (T : ℝ)) t
  have hlab : ∀ m : Fin N, IsParamC1On (Icc 0 (T : ℝ)) fun w (Z : Config d N) =>
      flowAt Zf w t (Z m) := fun m =>
    hfl.comp (IsParamC1On.of_contDiff
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N => Phase d) m).contDiff)
  have hLc : ∀ k : Fin N, ContinuousOn (fun w' =>
      ‖Lsharp K χ r₀ M N δ H α (f w') (flowAt Zf w' t (Z i)) (flowAt Zf w' t (Z k))‖) (Icc 0 (T : ℝ)) :=
    fun k => (continuousOn_section
      (Lsharp_param hd hs hK2 hKb hχ hf₀ hsol hr₀ hM (N : ℝ) δ H α (hlab i) (hlab k)).1 Z).norm
  have hGc : ContinuousOn (fun w' => ((N : ℝ) - 1)⁻¹ *
      ∑ k ∈ (src ∩ S).filter (fun k => k ≠ i ∧ k ≠ j),
        ‖Lsharp K χ r₀ M N δ H α (f w') (flowAt Zf w' t (Z i)) (flowAt Zf w' t (Z k))‖)
      (Icc 0 (T : ℝ)) :=
    continuousOn_const.mul (continuousOn_finsetSum _ fun k _ => hLc k)
  rw [Eshift_sub_sdiff hd hs hK2 hKb hr hχ hw hf₀ hsol hZ hr₀ hM δ H α src S Z i j ht hu, norm_neg,
    ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.norm_integral_le_of_norm_le hut (ae_of_all _ fun w' hw' => ?_)
    ((hGc.mono hsub).intervalIntegrable.const_mul _)
  have huT : u ∈ Icc (0 : ℝ) T := ⟨hu.1, hut.trans ht.2⟩
  have hwT : w' ∈ Icc (0 : ℝ) T := ⟨hu.1.trans hw'.1.le, hw'.2.trans ht.2⟩
  have hP := velJacAt_norm_le (Zf := Zf) (flowAt Zf w' t (Z i))
    (hq u huT w' hwT (flowAt Zf w' t (Z i)) (flowAt Zf w' t (Z i))).1
  have huw : |u - w'| ≤ t - u := by
    rw [abs_le]; constructor <;> linarith [hw'.1, hw'.2]
  refine ((velJacAt Zf u w' (flowAt Zf w' t (Z i))).le_opNorm _).trans ?_
  refine mul_le_mul (hP.trans (mul_le_mul_of_nonneg_left huw hCq)) ?_ (norm_nonneg _)
    (mul_nonneg hCq (by linarith))
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hN0]
  exact mul_le_mul_of_nonneg_left (norm_sum_le _ _) hN0

include hd hs hK2 hKb hr hχ hw hf₀ hsol hZ hr₀ hM in
/-- The `u`-integrand of a pair term of `T_ξ` is interval integrable on `[u₀, t]`. -/
theorem tIntegrand_intervalIntegrable {a₀ : Phase d → ℝ} {C₀ : ℝ}
    (ha₀ : KineticRiesz.Impl.LaneB.Vacuum.IsLengthWitness w f₀ a₀ C₀)
    (hT : ENNReal.ofReal T < vlasovTStar K w f₀) {ψ : ℝ → ℝ} (hψ : IsScoreCutoff ψ) {b : ℝ}
    (hb : 0 < b) (δ H α : ℝ) {r : ℝ} (hrpos : 0 < r) {t u₀ : ℝ} (ht : t ∈ Icc (0 : ℝ) T)
    (hu₀ : 0 ≤ u₀) (hu₀t : u₀ ≤ t) {N : ℕ} (src : Finset (Fin N)) {ξ : ℝ → ℝ} (hξ : Measurable ξ)
    (hξ1 : ∀ u, |ξ u| ≤ 1) (Z : Config d N) (i j : Fin N) :
    IntervalIntegrable (fun u => ξ u *
      inner ℝ (ψ (aAt a₀ Zf u (flowAt Zf u t (Z i)) / b) • velScore (f u) (flowAt Zf u t (Z i)))
        (Kr K χ r (Xhat K χ r₀ M δ H α f Zf src Z i j t u - Xhat K χ r₀ M δ H α f Zf src Z j i t u)))
      volume u₀ t := by
  obtain ⟨-, hfc, -, -⟩ := flowAt_regular hd hK2 hs hKb hr hw hsol hZ
  have hS := regScore_proj_measurable hd hs hK2 hKb hr hw hf₀ hsol hZ ha₀.1 ha₀.2.1 hψ hb
  have hKr : Continuous (Kr K χ r) := (Kr_contDiff hχ hK2 hrpos).continuous
  obtain ⟨Ei, hEic, hEi⟩ := Eshift_eq_continuous hd hs hK2 hKb hr hχ hw hf₀ hsol hZ hr₀ hM δ H α src
    i j ht
  obtain ⟨Ej, hEjc, hEj⟩ := Eshift_eq_continuous hd hs hK2 hKb hr hχ hw hf₀ hsol hZ hr₀ hM δ H α src
    j i ht
  have hfl : ∀ m : Fin N, Continuous fun u : ℝ => flowAt Zf u t (Z m) := fun m =>
    hfc.comp (continuous_id.prodMk (continuous_const.prodMk continuous_const))
  have hXd : Continuous fun u : ℝ =>
      ((flowAt Zf u t (Z i)).1 + Ei (u, Z)) - ((flowAt Zf u t (Z j)).1 + Ej (u, Z)) :=
    (((hfl i).fst).add (hEic.comp (continuous_id.prodMk continuous_const))).sub
      (((hfl j).fst).add (hEjc.comp (continuous_id.prodMk continuous_const)))
  have hG : Measurable fun u : ℝ => ξ u *
      inner ℝ (ψ (aAt a₀ Zf u (flowAt Zf u t (Z i)) / b) •
          velScore (f (projIcc 0 (T : ℝ) T.2 u)) (flowAt Zf u t (Z i)))
        (Kr K χ r (((flowAt Zf u t (Z i)).1 + Ei (u, Z)) - ((flowAt Zf u t (Z j)).1 + Ej (u, Z)))) :=
    hξ.mul (Measurable.inner (hS.comp (measurable_id.prodMk (hfl i).measurable))
      (hKr.comp hXd).measurable)
  obtain ⟨Cs, hCs0, hCs⟩ := regScore_bdd hd hs hK2 hKb hr hw hf₀ hsol hZ ha₀ hT hψ hb
  obtain ⟨B, hB0, hB⟩ := Kr_bdd_lip hK2 hχ hrpos (K := K)
  have : IsFiniteMeasure (volume.restrict (Ioc u₀ t)) := ⟨by simp⟩
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hu₀t]
  refine Integrable.of_bound (C := Cs * B) ?_ ?_
  · refine hG.aestronglyMeasurable.congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
    have huT : u ∈ Icc (0 : ℝ) T := ⟨hu₀.trans hu.1.le, hu.2.trans ht.2⟩
    have e : ((projIcc 0 (T : ℝ) T.2 u : Icc (0 : ℝ) T) : ℝ) = u :=
      congrArg Subtype.val (projIcc_of_mem _ huT)
    simp only [Xhat, e, hEi u huT Z, hEj u huT Z]
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
    have huT : u ∈ Icc (0 : ℝ) T := ⟨hu₀.trans hu.1.le, hu.2.trans ht.2⟩
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
    calc |ξ u| * |inner ℝ _ _| ≤ 1 * (Cs * B) := by
          refine mul_le_mul (hξ1 u) ((abs_real_inner_le_norm _ _).trans ?_) (abs_nonneg _) zero_le_one
          exact mul_le_mul (hCs u huT _) (hB _ 0).1 (norm_nonneg _) hCs0
      _ = Cs * B := one_mul _

/-- The position-shift hit difference changes only through the two `E`-shifts. -/
theorem hitDiff_pos_sub (K : Pos d → Pos d) (χ : Pos d → ℝ) (r₀ M δ H α : ℝ) (f : ℝ → Phase d → ℝ)
    (Zf : Icc (0 : ℝ) T → Icc (0 : ℝ) T → Phase d → Phase d) {N : ℕ} (src src' : Finset (Fin N))
    (Z : Config d N) (i j : Fin N) (t u : ℝ) :
    hitDiff K χ r₀ M δ H α f Zf src (Sum.inr (Sum.inr ())) Z i j t u -
        hitDiff K χ r₀ M δ H α f Zf src' (Sum.inr (Sum.inr ())) Z i j t u =
      (Eshift K χ r₀ M δ H α f Zf src Z i j t u - Eshift K χ r₀ M δ H α f Zf src' Z i j t u) -
        (Eshift K χ r₀ M δ H α f Zf src Z j i t u - Eshift K χ r₀ M δ H α f Zf src' Z j i t u) := by
  simp only [hitDiff, Xhat]
  abel

include hd hs hK2 hKb hr hχ hw hf₀ hsol hZ hr₀ in
/-- **G6d-4 (l.2556-2558).** Mean value and support: the pair term of `T_ξ` changes, when the shift sources
change from `src` to `src'`, by at most the hit majorant with the extra factor `|ΔŶ|`, using the hit
indicators before and after (the constants are independent of `M`). -/
theorem tPair_sub_le_hit {a₀ : Phase d → ℝ} {C₀ : ℝ}
    (ha₀ : KineticRiesz.Impl.LaneB.Vacuum.IsLengthWitness w f₀ a₀ C₀)
    (hT : ENNReal.ofReal T < vlasovTStar K w f₀) {ψ : ℝ → ℝ} (hψ : IsScoreCutoff ψ) :
    ∃ Cσ : ℝ, 0 ≤ Cσ ∧ ∃ CL : ℝ, 0 ≤ CL ∧ ∀ (M : ℝ), 0 < M → ∀ (δ H α r b h u₀ t : ℝ) (N : ℕ)
      (src src' : Finset (Fin N)) (ξ : ℝ → ℝ) (Z : Config d N) (i j : Fin N), 0 < r → r ≤ 1 / 2 →
      0 < b → 0 < h → 1 < (N : ℝ) → Measurable ξ → (∀ u, |ξ u| ≤ 1) → t ∈ Icc (0 : ℝ) T →
      0 ≤ u₀ → u₀ ≤ t →
      ENNReal.ofReal |tPair K χ ψ r₀ M δ H α r b h u₀ t f a₀ Zf src ξ Z i j -
          tPair K χ ψ r₀ M δ H α r b h u₀ t f a₀ Zf src' ξ Z i j| ≤
        ENNReal.ofReal (((N : ℝ) - 1)⁻¹ * h⁻¹ * (Cσ * (CL * r ^ (-(2 + s))))) *
          ∫⁻ u in Ioc u₀ t,
            ENNReal.ofReal (KineticRiesz.Impl.LaneB.Vacuum.regSigma b (aAt a₀ Zf u)
                (flowAt Zf u t (Z i))) *
              ENNReal.ofReal ‖hitDiff K χ r₀ M δ H α f Zf src (Sum.inr (Sum.inr ())) Z i j t u -
                hitDiff K χ r₀ M δ H α f Zf src' (Sum.inr (Sum.inr ())) Z i j t u‖ *
              ((Metric.closedBall (0 : Pos d) (2 * r)).indicator 1
                  (hitDiff K χ r₀ M δ H α f Zf src (Sum.inr (Sum.inr ())) Z i j t u) +
                (Metric.closedBall (0 : Pos d) (2 * r)).indicator 1
                  (hitDiff K χ r₀ M δ H α f Zf src' (Sum.inr (Sum.inr ())) Z i j t u)) := by
  have ha01 : ∀ u z, aAt a₀ Zf u z ∈ Icc (0 : ℝ) 1 := fun u z => ha₀.2.1 _
  obtain ⟨C, hC⟩ := KineticRiesz.Impl.LaneB.Vacuum.scorebounds hd hK2 hs hKb hr hw hf₀ ha₀ hT hsol
    hZ hψ
  obtain ⟨CL, hCL0, hKd⟩ := Kr_sub_le_hit hd hs hK2 hKb hχ
  refine ⟨max C 0, le_max_right _ _, CL, hCL0, fun M hM δ H α r b h u₀ t N src src' ξ Z i j hrpos hr1 hb hh
    hN hξm hξ1 ht hu₀ hu₀t => ?_⟩
  set Kc : ℝ := CL * r ^ (-(2 + s)) with hKc
  have hKc0 : 0 ≤ Kc := mul_nonneg hCL0 (Real.rpow_nonneg hrpos.le _)
  have hN0 : (0 : ℝ) ≤ ((N : ℝ) - 1)⁻¹ := inv_nonneg.2 (by linarith)
  have hc0 : 0 ≤ ((N : ℝ) - 1)⁻¹ * h⁻¹ := mul_nonneg hN0 (inv_nonneg.2 hh.le)
  have hsc : ∀ u ∈ Icc (0 : ℝ) T, ∀ z,
      ‖ψ (aAt a₀ Zf u z / b) • velScore (f u) z‖ ≤
        max C 0 * KineticRiesz.Impl.LaneB.Vacuum.regSigma b (aAt a₀ Zf u) z := by
    intro u hu z
    have hσ0 : 0 ≤ KineticRiesz.Impl.LaneB.Vacuum.regSigma b (aAt a₀ Zf u) z := by
      unfold KineticRiesz.Impl.LaneB.Vacuum.regSigma
      exact inv_nonneg.2 (by linarith [(ha01 u z).1])
    rcases le_or_gt 1 b with hb1 | hb1
    · have h0 : ψ (aAt a₀ Zf u z / b) = 0 := hψ.2.2.1 _
        ⟨div_nonneg (ha01 u z).1 hb.le, (div_le_one hb).2 ((ha01 u z).2.trans hb1)⟩
      rw [h0, zero_smul, norm_zero]
      exact mul_nonneg (le_max_right _ _) hσ0
    · have h2 := (hC b ⟨hb, hb1.le⟩ u hu).2.1 z
      simp only [KineticRiesz.Impl.LaneB.Vacuum.regScore] at h2
      exact h2.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hσ0)
  unfold tPair
  have e : ∀ A B : ℝ, ((N : ℝ) - 1)⁻¹ * (h⁻¹ * A) - ((N : ℝ) - 1)⁻¹ * (h⁻¹ * B) =
      ((N : ℝ) - 1)⁻¹ * h⁻¹ * (A - B) := fun A B => by ring
  rw [e, ← intervalIntegral.integral_sub
      (tIntegrand_intervalIntegrable hd hs hK2 hKb hr hχ hw hf₀ hsol hZ hr₀ hM ha₀ hT hψ hb δ H α hrpos
        ht hu₀ hu₀t src hξm hξ1 Z i j)
      (tIntegrand_intervalIntegrable hd hs hK2 hKb hr hχ hw hf₀ hsol hZ hr₀ hM ha₀ hT hψ hb δ H α hrpos
        ht hu₀ hu₀t src' hξm hξ1 Z i j),
    abs_mul, abs_of_nonneg hc0, ENNReal.ofReal_mul hc0, intervalIntegral.integral_of_le hu₀t,
    ENNReal.ofReal_mul hc0, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ zero_le
  rw [← Real.enorm_eq_ofReal_abs, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine (enorm_integral_le_lintegral_enorm _).trans (lintegral_mono_ae ?_)
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
  have huT : u ∈ Icc (0 : ℝ) T := ⟨hu₀.trans hu.1.le, hu.2.trans ht.2⟩
  set σ := KineticRiesz.Impl.LaneB.Vacuum.regSigma b (aAt a₀ Zf u) (flowAt Zf u t (Z i)) with hσ
  set Y := hitDiff K χ r₀ M δ H α f Zf src (Sum.inr (Sum.inr ())) Z i j t u with hY
  set Y' := hitDiff K χ r₀ M δ H α f Zf src' (Sum.inr (Sum.inr ())) Z i j t u with hY'
  have hYe : Xhat K χ r₀ M δ H α f Zf src Z i j t u - Xhat K χ r₀ M δ H α f Zf src Z j i t u = Y := rfl
  have hYe' : Xhat K χ r₀ M δ H α f Zf src' Z i j t u - Xhat K χ r₀ M δ H α f Zf src' Z j i t u = Y' :=
    rfl
  have hσ0 : 0 ≤ σ := by
    rw [hσ]; unfold KineticRiesz.Impl.LaneB.Vacuum.regSigma
    exact inv_nonneg.2 (by linarith [(ha01 u (flowAt Zf u t (Z i))).1])
  have hi0 : ∀ y : Pos d, 0 ≤ (Metric.closedBall (0 : Pos d) (2 * r)).indicator (1 : Pos d → ℝ) y :=
    fun y => indicator_nonneg (fun _ _ => zero_le_one) _
  rw [hYe, hYe', ← mul_sub, ← inner_sub_right, Real.enorm_eq_ofReal_abs]
  have hreal : |ξ u * inner ℝ (ψ (aAt a₀ Zf u (flowAt Zf u t (Z i)) / b) •
        velScore (f u) (flowAt Zf u t (Z i))) (Kr K χ r Y - Kr K χ r Y')| ≤
      max C 0 * σ * (Kc * ‖Y - Y'‖ * ((Metric.closedBall (0 : Pos d) (2 * r)).indicator 1 Y +
        (Metric.closedBall (0 : Pos d) (2 * r)).indicator 1 Y')) := by
    rw [abs_mul]
    refine (mul_le_mul (hξ1 u) ((abs_real_inner_le_norm _ _).trans ?_) (abs_nonneg _)
      zero_le_one).trans (le_of_eq (one_mul _))
    exact mul_le_mul (hsc u huT _) (hKd r hrpos hr1 Y Y') (norm_nonneg _)
      (mul_nonneg (le_max_right _ _) hσ0)
  refine (ENNReal.ofReal_le_ofReal hreal).trans (le_of_eq ?_)
  rw [← ofReal_indicator_one_gen, ← ofReal_indicator_one_gen, ← ENNReal.ofReal_add (hi0 _) (hi0 _),
    ← ENNReal.ofReal_mul hσ0, ← ENNReal.ofReal_mul (mul_nonneg hσ0 (norm_nonneg _)),
    ← ENNReal.ofReal_mul (mul_nonneg (le_max_right _ _) hKc0)]
  congr 1
  ring

end Regular

end KineticRiesz.Impl.LaneC.PropGradientAux
