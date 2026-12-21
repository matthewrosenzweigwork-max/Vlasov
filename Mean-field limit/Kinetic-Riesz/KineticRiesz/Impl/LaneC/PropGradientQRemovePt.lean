module

public import KineticRiesz.Impl.LaneC.PropGradientQKr
public import KineticRiesz.Impl.LaneC.PropGradientRemoveA
public import KineticRiesz.Impl.LaneC.PropGradientMeas
public import KineticRiesz.Impl.LaneC.PropGradientPairs

/-!
# prop:gradient, node G6-Q (part 1): pointwise removal error of a `Q`-pair (source l.2552-2566, velocity kind)

Author B. Velocity-shift analogue of `PropGradientRemovePt`: removing the labels `S` from the sources `keep` of the shifts changes
`U_i^{ij}(t)` by the `L♮`-integral of the removed summands (`Ushift_sub_sdiff_le`); the position flow is `C (t-u)`-Lipschitz in the
initial velocity (`flowPos_vel_lip`), so `X̃_i^{ij}(u)` changes by at most `C (t-u) ∫ (N-1)⁻¹ Σ_k ‖L♮‖` (`Xtilde_sub_sdiff_le`).
The pair term `Q_{ij}` changes by the hit majorant with the extra factor `|ΔỸ|` (`qPair_sub_le_hit`, via `Kr_grad_sub_le_hit`).
The displayed field `A_i^{ij}` (sources `I₂`) does not change.
-/

set_option autoImplicit false

public section
noncomputable section

namespace KineticRiesz.Impl.LaneC.PropGradientAux

open MeasureTheory Set KineticRiesz KineticRiesz.LaneC.Sec2 KineticRiesz.Impl.LaneC.LemFieldderAux
open KineticRiesz.Impl.LaneC.ShiftsAux KineticRiesz.Exponents
open scoped ENNReal NNReal

variable {d : ℕ}

/-- Orientation flips the sign of the displayed vector but not its norm or the ball indicator. -/
theorem orient_norm (orient : Bool) (a b a' b' : Pos d) :
    ‖(if orient then a - b else b - a) - (if orient then a' - b' else b' - a')‖ =
      ‖(a - b) - (a' - b')‖ := by
  cases orient
  · simp only [Bool.false_eq_true, ite_false]
    rw [← norm_neg]; congr 1; abel
  · simp only [ite_true]

theorem orient_ind (orient : Bool) (R : ℝ) (a b : Pos d) :
    (Metric.closedBall (0 : Pos d) R).indicator (1 : Pos d → ℝ) (if orient then a - b else b - a) =
      (Metric.closedBall (0 : Pos d) R).indicator 1 (a - b) := by
  cases orient
  · simp only [Bool.false_eq_true, ite_false]
    have h : ‖b - a‖ = ‖a - b‖ := norm_sub_rev _ _
    by_cases hm : a - b ∈ Metric.closedBall (0 : Pos d) R
    · have hm' : b - a ∈ Metric.closedBall (0 : Pos d) R := by
        rw [Metric.mem_closedBall, dist_zero_right, h]
        rwa [Metric.mem_closedBall, dist_zero_right] at hm
      rw [indicator_of_mem hm, indicator_of_mem hm']
      simp only [Pi.one_apply]
    · have hm' : b - a ∉ Metric.closedBall (0 : Pos d) R := by
        rw [Metric.mem_closedBall, dist_zero_right, h]
        rwa [Metric.mem_closedBall, dist_zero_right] at hm
      rw [indicator_of_notMem hm, indicator_of_notMem hm']
  · simp only [ite_true]


/-- The `D K_r` bound with orientation: both sides are in terms of the unoriented differences. -/
theorem qdiff_bound {D : Pos d → (Pos d →L[ℝ] Pos d)} {Kc R : ℝ}
    (hD : ∀ a b : Pos d, ‖D a - D b‖ ≤ Kc * ‖a - b‖ *
      ((Metric.closedBall (0 : Pos d) R).indicator 1 a + (Metric.closedBall (0 : Pos d) R).indicator 1 b))
    (orient : Bool) (a b a' b' : Pos d) :
    ‖D (if orient then a - b else b - a) - D (if orient then a' - b' else b' - a')‖ ≤
      Kc * ‖(a - b) - (a' - b')‖ *
        ((Metric.closedBall (0 : Pos d) R).indicator 1 (a - b) +
          (Metric.closedBall (0 : Pos d) R).indicator 1 (a' - b')) := by
  have h := hD (if orient then a - b else b - a) (if orient then a' - b' else b' - a')
  rwa [orient_norm, orient_ind, orient_ind] at h

/-- The difference of two `q`-integrands with the same score and field. -/
theorem inner_clm_sub_le (ξ : ℝ) (S p : Pos d) (D₁ D₂ : Pos d →L[ℝ] Pos d) :
    |ξ * inner ℝ S (D₁ p) - ξ * inner ℝ S (D₂ p)| ≤ |ξ| * (‖S‖ * (‖D₁ - D₂‖ * ‖p‖)) := by
  rw [← mul_sub, ← inner_sub_right, ← sub_apply, abs_mul]
  refine mul_le_mul_of_nonneg_left ((abs_real_inner_le_norm _ _).trans ?_) (abs_nonneg _)
  exact mul_le_mul_of_nonneg_left ((ContinuousLinearMap.le_opNorm _ _)) (norm_nonneg _)

section Regular

variable (hd : 2 ≤ d) {K : Pos d → Pos d} {χ : Pos d → ℝ} {s CK : ℝ}
    (hs : 0 ≤ s) (hK2 : ContDiffOn ℝ 2 K {0}ᶜ) (hKb : KernelBounds s CK K) (hr : EqRange d s)
    (hχ : IsRadialCutoff χ) {w f₀ : Phase d → ℝ} (hw : IsAdmissibleWeight w) {T : ℝ≥0}
    {f : ℝ → Phase d → ℝ} {Φ : ℝ → Phase d → Phase d}
    (hf₀ : IsLengthAdmissible w f₀) (hsol : IsWeightedCharSol K w f₀ T f Φ)
    {Zf : Icc (0 : ℝ) T → Icc (0 : ℝ) T → Phase d → Phase d}
    (hZ : IsVlasovTwoTimeFlowOn K T (fun t : Icc (0 : ℝ) T => f t) Zf)
    {r₀ : ℝ} (hr₀ : 0 < r₀)

include hd hs hK2 hKb hr hχ hw hf₀ hsol hZ hr₀ in
/-- **G6-Q-1 (l.2556-2560, `U` shift).** Removing the labels `S` from the sources changes `U_i^{ij}(t)` by at most the
`[max (t-H) 0, t]`-integral of the removed summands of `B` (the weight `1 - (t-w)/H ∈ [0,1]`). -/
theorem Ushift_sub_sdiff_le (M : ℝ) (hM : 0 < M) (δ H α : ℝ) (hH : 0 < H) {N : ℕ} (src S : Finset (Fin N))
    (Z : Config d N) (i j : Fin N) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T) (hN : 1 < (N : ℝ)) :
    ‖Ushift K χ r₀ M δ H α f Zf src Z i j t - Ushift K χ r₀ M δ H α f Zf (src \ S) Z i j t‖ ≤
      ∫ w' in (max (t - H) 0)..t, ((N : ℝ) - 1)⁻¹ *
        ∑ k ∈ (src ∩ S).filter (fun k => k ≠ i ∧ k ≠ j),
          ‖Lsharp K χ r₀ M N δ H α (f w') (flowAt Zf w' t (Z i)) (flowAt Zf w' t (Z k))‖ := by
  have hle : max (t - H) 0 ≤ t := max_le (by linarith) ht.1
  have hsub : uIcc (max (t - H) 0) t ⊆ Icc 0 (T : ℝ) := by
    rw [uIcc_of_le hle]; exact Icc_subset_Icc (le_max_right _ _) ht.2
  have hN0 : (0 : ℝ) ≤ ((N : ℝ) - 1)⁻¹ := inv_nonneg.2 (by linarith)
  have hc : ContinuousOn (fun w' : ℝ => 1 - (t - w') / H) (Icc 0 (T : ℝ)) :=
    continuousOn_const.sub ((continuousOn_const.sub continuousOn_id).div_const H)
  have hI : ∀ X : Finset (Fin N), IntervalIntegrable (fun w' => (1 - (t - w') / H) •
      Bfield K χ r₀ M δ H α f Zf X Z i j t w') volume (max (t - H) 0) t := fun X =>
    ((hc.smul (continuousOn_section
      (Bfield_continuousOn hd hs hK2 hKb hr hχ hw hf₀ hsol hZ hr₀ hM δ H α X i j t) Z)).mono hsub).intervalIntegrable
  have key : Ushift K χ r₀ M δ H α f Zf src Z i j t - Ushift K χ r₀ M δ H α f Zf (src \ S) Z i j t =
      ∫ w' in (max (t - H) 0)..t, (1 - (t - w') / H) • (((N : ℝ) - 1)⁻¹ •
        ∑ k ∈ (src ∩ S).filter (fun k => k ≠ i ∧ k ≠ j),
          Lsharp K χ r₀ M N δ H α (f w') (flowAt Zf w' t (Z i)) (flowAt Zf w' t (Z k))) := by
    unfold Ushift
    rw [← intervalIntegral.integral_sub (hI src) (hI (src \ S))]
    refine intervalIntegral.integral_congr fun w' _ => ?_
    rw [← smul_sub, Bfield_sdiff_add K χ r₀ M δ H α f Zf src S Z i j t w', add_sub_cancel_left]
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
  rw [key]
  refine intervalIntegral.norm_integral_le_of_norm_le hle (ae_of_all _ fun w' hw' => ?_)
    ((hGc.mono hsub).intervalIntegrable)
  have hw1 : 0 ≤ 1 - (t - w') / H := by
    rw [sub_nonneg, div_le_one hH]; linarith [hw'.1, le_max_left (t - H) 0]
  have hw2 : 1 - (t - w') / H ≤ 1 := by
    have : 0 ≤ (t - w') / H := div_nonneg (by linarith [hw'.2]) hH.le
    linarith
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hw1, norm_smul, Real.norm_eq_abs, abs_of_nonneg hN0]
  calc (1 - (t - w') / H) * (((N : ℝ) - 1)⁻¹ * ‖∑ k ∈ (src ∩ S).filter (fun k => k ≠ i ∧ k ≠ j),
          Lsharp K χ r₀ M N δ H α (f w') (flowAt Zf w' t (Z i)) (flowAt Zf w' t (Z k))‖)
      ≤ 1 * (((N : ℝ) - 1)⁻¹ * ∑ k ∈ (src ∩ S).filter (fun k => k ≠ i ∧ k ≠ j),
          ‖Lsharp K χ r₀ M N δ H α (f w') (flowAt Zf w' t (Z i)) (flowAt Zf w' t (Z k))‖) :=
        mul_le_mul hw2 (mul_le_mul_of_nonneg_left (norm_sum_le _ _) hN0)
          (mul_nonneg hN0 (norm_nonneg _)) zero_le_one
    _ = _ := one_mul _

include hd hs hK2 hKb hr hw hsol hZ hr₀ hχ hf₀ in
/-- **G6-Q-2 (l.2556-2560, `∂_vX` costs `C (t-u)`).** Size of the removal change of the velocity-shifted position `X̃_i^{ij}(u)`;
the constant is independent of `M`. -/
theorem Xtilde_sub_sdiff_le :
    ∃ Cq : ℝ, 0 ≤ Cq ∧ ∀ (M : ℝ), 0 < M → ∀ (δ H α : ℝ), 0 < H → ∀ (N : ℕ) (src S : Finset (Fin N))
      (Z : Config d N) (i j : Fin N) (ζ t u : ℝ), ζ ∈ Icc (0 : ℝ) 1 → t ∈ Icc (0 : ℝ) T → u ∈ Icc (0 : ℝ) t →
      1 < (N : ℝ) →
      ‖Xtilde K χ r₀ M δ H α f Zf src Z i j ζ t u - Xtilde K χ r₀ M δ H α f Zf (src \ S) Z i j ζ t u‖ ≤
        Cq * (t - u) * ∫ w' in (max (t - H) 0)..t, ((N : ℝ) - 1)⁻¹ *
          ∑ k ∈ (src ∩ S).filter (fun k => k ≠ i ∧ k ≠ j),
            ‖Lsharp K χ r₀ M N δ H α (f w') (flowAt Zf w' t (Z i)) (flowAt Zf w' t (Z k))‖ := by
  obtain ⟨Cq, hCq, hlip⟩ := flowPos_vel_lip hd hs hK2 hKb hr hw hsol hZ
  refine ⟨Cq, hCq, fun M hM δ H α hH N src S Z i j ζ t u hζ ht hu hN => ?_⟩
  have huT : u ∈ Icc (0 : ℝ) T := ⟨hu.1, hu.2.trans ht.2⟩
  have h1 := hlip u huT t ht (Z i).1 ((Z i).2 - ζ • Ushift K χ r₀ M δ H α f Zf src Z i j t)
    ((Z i).2 - ζ • Ushift K χ r₀ M δ H α f Zf (src \ S) Z i j t)
  have hv : ‖((Z i).2 - ζ • Ushift K χ r₀ M δ H α f Zf src Z i j t) -
      ((Z i).2 - ζ • Ushift K χ r₀ M δ H α f Zf (src \ S) Z i j t)‖ ≤
      ‖Ushift K χ r₀ M δ H α f Zf src Z i j t - Ushift K χ r₀ M δ H α f Zf (src \ S) Z i j t‖ := by
    have e : ((Z i).2 - ζ • Ushift K χ r₀ M δ H α f Zf src Z i j t) -
        ((Z i).2 - ζ • Ushift K χ r₀ M δ H α f Zf (src \ S) Z i j t) =
        -(ζ • (Ushift K χ r₀ M δ H α f Zf src Z i j t - Ushift K χ r₀ M δ H α f Zf (src \ S) Z i j t)) := by
      rw [smul_sub]; abel
    rw [e, norm_neg, norm_smul, Real.norm_eq_abs, abs_of_nonneg hζ.1]
    exact mul_le_of_le_one_left (norm_nonneg _) hζ.2
  have hut : |u - t| = t - u := by rw [abs_sub_comm, abs_of_nonneg (by linarith [hu.2])]
  have h2 := Ushift_sub_sdiff_le hd hs hK2 hKb hr hχ hw hf₀ hsol hZ hr₀ M hM δ H α hH src S Z i j ht hN
  calc ‖Xtilde K χ r₀ M δ H α f Zf src Z i j ζ t u - Xtilde K χ r₀ M δ H α f Zf (src \ S) Z i j ζ t u‖
      ≤ Cq * |u - t| * ‖((Z i).2 - ζ • Ushift K χ r₀ M δ H α f Zf src Z i j t) -
        ((Z i).2 - ζ • Ushift K χ r₀ M δ H α f Zf (src \ S) Z i j t)‖ := h1
    _ ≤ Cq * (t - u) * ‖Ushift K χ r₀ M δ H α f Zf src Z i j t -
        Ushift K χ r₀ M δ H α f Zf (src \ S) Z i j t‖ := by
        rw [hut]
        exact mul_le_mul_of_nonneg_left hv (mul_nonneg hCq (by linarith [hu.2]))
    _ ≤ _ := mul_le_mul_of_nonneg_left h2 (mul_nonneg hCq (by linarith [hu.2]))


include hd hs hK2 hKb hr hχ hw hf₀ hsol hZ hr₀ in
/-- **G6-Q-3 (l.2556-2558).** Mean value and support: the pair term of `Q^{col}` changes, when the shift sources change from
`keep` to `keep'`, by at most the hit majorant with the extra factor `|ΔỸ|`, using the hit indicators before and after; the
displayed field `A_i^{ij}` (sources `I₂`) is untouched; the constants are independent of `M`. -/
theorem qPair_sub_le_hit {a₀ : Phase d → ℝ} {C₀ : ℝ}
    (ha₀ : KineticRiesz.Impl.LaneB.Vacuum.IsLengthWitness w f₀ a₀ C₀)
    (hT : ENNReal.ofReal T < vlasovTStar K w f₀) {ψ : ℝ → ℝ} (hψ : IsScoreCutoff ψ) :
    ∃ Cσ : ℝ, 0 ≤ Cσ ∧ ∃ CL : ℝ, 0 ≤ CL ∧ ∀ (M : ℝ), 0 < M → ∀ (δ H α r b h u₀ t ζ : ℝ) (N : ℕ)
      (keep keep' I₂ : Finset (Fin N)) (ξ : ℝ → ℝ) (P : ℝ → Phase d → Pos d →L[ℝ] Pos d)
      (Achoice scoreAt orient : Bool) (Z : Config d N) (i j : Fin N), 0 < r → r ≤ 1 / 2 → 0 < b → 0 < H →
      0 ≤ h → 1 < (N : ℝ) → Measurable ξ → (∀ u, |ξ u| ≤ 1) → StronglyMeasurable (Function.uncurry P) →
      (∀ u z, ‖P u z‖ ≤ 1) → t ∈ Icc (0 : ℝ) T → 0 ≤ u₀ → u₀ ≤ t →
      ENNReal.ofReal |qPair K χ ψ r₀ M δ H α r b h u₀ t ζ f a₀ Zf keep ξ P Achoice scoreAt orient I₂ Z i j -
          qPair K χ ψ r₀ M δ H α r b h u₀ t ζ f a₀ Zf keep' ξ P Achoice scoreAt orient I₂ Z i j| ≤
        ENNReal.ofReal (h / ((N : ℝ) - 1) * (Cσ * (CL * r ^ (-(3 + s)))) *
            ‖Afield K χ r₀ M δ H α f Zf I₂ Z i j t Achoice‖) *
          ∫⁻ u in Ioc u₀ t,
            ENNReal.ofReal (KineticRiesz.Impl.LaneB.Vacuum.regSigma b (aAt a₀ Zf u)
                (flowAt Zf u t (Z (if scoreAt then i else j)))) *
              ENNReal.ofReal ‖hitDiff K χ r₀ M δ H α f Zf keep (Sum.inr (Sum.inl ζ)) Z i j t u -
                  hitDiff K χ r₀ M δ H α f Zf keep' (Sum.inr (Sum.inl ζ)) Z i j t u‖ *
              ((Metric.closedBall (0 : Pos d) (2 * r)).indicator 1
                  (hitDiff K χ r₀ M δ H α f Zf keep (Sum.inr (Sum.inl ζ)) Z i j t u) +
                (Metric.closedBall (0 : Pos d) (2 * r)).indicator 1
                  (hitDiff K χ r₀ M δ H α f Zf keep' (Sum.inr (Sum.inl ζ)) Z i j t u)) := by
  have ha01 : ∀ u z, aAt a₀ Zf u z ∈ Icc (0 : ℝ) 1 := fun u z => ha₀.2.1 _
  obtain ⟨C, hC⟩ := KineticRiesz.Impl.LaneB.Vacuum.scorebounds hd hK2 hs hKb hr hw hf₀ ha₀ hT hsol hZ hψ
  obtain ⟨CL, hCL0, hKd⟩ := Kr_grad_sub_le_hit hd hs hK2 hKb hχ
  refine ⟨max C 0, le_max_right _ _, CL, hCL0, fun M hM δ H α r b h u₀ t ζ N keep keep' I₂ ξ P Achoice scoreAt orient
    Z i j hrp hr1 hb hH hh hN hξm hξ1 hPm hP1 ht hu₀ hu₀t => ?_⟩
  set v := Afield K χ r₀ M δ H α f Zf I₂ Z i j t Achoice with hv
  set Kc : ℝ := CL * r ^ (-(3 + s)) with hKc
  have hKc0 : 0 ≤ Kc := mul_nonneg hCL0 (Real.rpow_nonneg hrp.le _)
  have hN0 : (0 : ℝ) ≤ h / ((N : ℝ) - 1) := div_nonneg hh (by linarith)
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
  have hint : ∀ kp : Finset (Fin N), IntervalIntegrable
      (qIntegrand K χ ψ r₀ M δ H α r b t ζ f a₀ Zf kp ξ P scoreAt orient Z i j v) volume u₀ t := fun kp =>
    qIntegrand_intervalIntegrable hd hs hK2 hKb hr hχ hw hf₀ hsol hZ hr₀ hM ha₀ hT hψ hb δ hH α hrp ζ ht hu₀ hu₀t
      kp hξm hξ1 hPm hP1 scoreAt orient Z i j v
  set F := qIntegrand K χ ψ r₀ M δ H α r b t ζ f a₀ Zf keep ξ P scoreAt orient Z i j v with hF
  set F' := qIntegrand K χ ψ r₀ M δ H α r b t ζ f a₀ Zf keep' ξ P scoreAt orient Z i j v with hF'
  unfold qPair
  have e : ∀ A B : ℝ, h / ((N : ℝ) - 1) * A - h / ((N : ℝ) - 1) * B = h / ((N : ℝ) - 1) * (A - B) :=
    fun A B => by ring
  rw [e, ← intervalIntegral.integral_sub (hint keep) (hint keep'), abs_mul, abs_of_nonneg hN0,
    ENNReal.ofReal_mul hN0, intervalIntegral.integral_of_le hu₀t]
  have e2 : h / ((N : ℝ) - 1) * (max C 0 * Kc) * ‖v‖ = h / ((N : ℝ) - 1) * (max C 0 * Kc * ‖v‖) := by ring
  rw [e2, ENNReal.ofReal_mul hN0, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ zero_le
  rw [← Real.enorm_eq_ofReal_abs, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine (enorm_integral_le_lintegral_enorm _).trans (lintegral_mono_ae ?_)
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
  have huT : u ∈ Icc (0 : ℝ) T := ⟨hu₀.trans hu.1.le, hu.2.trans ht.2⟩
  set σ := KineticRiesz.Impl.LaneB.Vacuum.regSigma b (aAt a₀ Zf u)
    (flowAt Zf u t (Z (if scoreAt then i else j))) with hσ
  set Y := hitDiff K χ r₀ M δ H α f Zf keep (Sum.inr (Sum.inl ζ)) Z i j t u with hY
  set Y' := hitDiff K χ r₀ M δ H α f Zf keep' (Sum.inr (Sum.inl ζ)) Z i j t u with hY'
  have hσ0 : 0 ≤ σ := by
    rw [hσ]; unfold KineticRiesz.Impl.LaneB.Vacuum.regSigma
    exact inv_nonneg.2 (by linarith [(ha01 u (flowAt Zf u t (Z (if scoreAt then i else j)))).1])
  have hi0 : ∀ y : Pos d, 0 ≤ (Metric.closedBall (0 : Pos d) (2 * r)).indicator (1 : Pos d → ℝ) y :=
    fun y => indicator_nonneg (fun _ _ => zero_le_one) _
  have hΔ := qdiff_bound (D := fderiv ℝ (Kr K χ r)) (Kc := Kc) (R := 2 * r)
    (fun a b => hKd r hrp hr1 a b) orient
    (Xtilde K χ r₀ M δ H α f Zf keep Z i j ζ t u) (Xtilde K χ r₀ M δ H α f Zf keep Z j i ζ t u)
    (Xtilde K χ r₀ M δ H α f Zf keep' Z i j ζ t u) (Xtilde K χ r₀ M δ H α f Zf keep' Z j i ζ t u)
  have hYe : Xtilde K χ r₀ M δ H α f Zf keep Z i j ζ t u - Xtilde K χ r₀ M δ H α f Zf keep Z j i ζ t u = Y := rfl
  have hYe' : Xtilde K χ r₀ M δ H α f Zf keep' Z i j ζ t u - Xtilde K χ r₀ M δ H α f Zf keep' Z j i ζ t u = Y' := rfl
  rw [hYe, hYe'] at hΔ
  have hreal : |F u - F' u| ≤ max C 0 * σ *
      (Kc * ‖Y - Y'‖ * ((Metric.closedBall (0 : Pos d) (2 * r)).indicator 1 Y +
        (Metric.closedBall (0 : Pos d) (2 * r)).indicator 1 Y') * ‖v‖) := by
    simp only [hF, hF', qIntegrand]
    refine (inner_clm_sub_le _ _ _ _ _).trans ?_
    refine (mul_le_mul (hξ1 u) ?_ (mul_nonneg (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _)))
      zero_le_one).trans (le_of_eq (one_mul _))
    refine mul_le_mul (hsc u huT _) ?_ (mul_nonneg (norm_nonneg _) (norm_nonneg _))
      (mul_nonneg (le_max_right _ _) hσ0)
    exact mul_le_mul hΔ (((P u (Z i)).le_opNorm v).trans
      ((mul_le_mul_of_nonneg_right (hP1 u (Z i)) (norm_nonneg v)).trans (by rw [one_mul]))) (norm_nonneg _)
      (mul_nonneg (mul_nonneg hKc0 (norm_nonneg _)) (add_nonneg (hi0 _) (hi0 _)))
  rw [Real.enorm_eq_ofReal_abs]
  refine (ENNReal.ofReal_le_ofReal hreal).trans (le_of_eq ?_)
  rw [← ofReal_indicator_one_gen, ← ofReal_indicator_one_gen, ← ENNReal.ofReal_add (hi0 _) (hi0 _),
    ← ENNReal.ofReal_mul hσ0, ← ENNReal.ofReal_mul (mul_nonneg hσ0 (norm_nonneg _)),
    ← ENNReal.ofReal_mul (mul_nonneg (mul_nonneg (le_max_right _ _) hKc0) (norm_nonneg _))]
  congr 1
  ring

end Regular

end KineticRiesz.Impl.LaneC.PropGradientAux
