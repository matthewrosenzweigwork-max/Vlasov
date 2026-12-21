module
public import KineticRiesz.Pro.MainCDeleteVelD
public import KineticRiesz.Impl.LaneC.PropGradientQRemovePt
public import KineticRiesz.Impl.LaneC.PropGradientRemoveA

/-! Fixed-time removal estimate for the velocity displacement. Adapted from
author B's PropGradientRemoveE.rem_fixed_pi by changing the outer two hits
to the velocity kind and keeping the force time in the original H-window.
The weighted tag will use the second outer time equal to t. -/

set_option autoImplicit false

@[expose] public section
noncomputable section

namespace KineticRiesz.Pro.MainC
open KineticRiesz.Impl.LaneC.PropGradientAux

open MeasureTheory Set Metric KineticRiesz KineticRiesz.LaneC.Sec2 KineticRiesz.Exponents
open KineticRiesz.Impl.LaneC.ShiftsAux KineticRiesz.Impl.LaneC.LemFieldderAux KineticRiesz.Impl.LaneM.Grad
open scoped ENNReal NNReal

variable {d : ℕ}

section Regular

variable (hd : 2 ≤ d) {K : Pos d → Pos d} {χ : Pos d → ℝ} {s CK : ℝ}
    (hs : 0 ≤ s) (hK2 : ContDiffOn ℝ 2 K {0}ᶜ) (hKb : KernelBounds s CK K) (hr : EqRange d s)
    (hχ : IsRadialCutoff χ) {w f₀ : Phase d → ℝ} (hw : IsAdmissibleWeight w) {T : ℝ≥0}
    {f : ℝ → Phase d → ℝ} {Φ : ℝ → Phase d → Phase d}
    (hf₀ : IsLengthAdmissible w f₀) (hsol : IsWeightedCharSol K w f₀ T f Φ)
    {Zf : Icc (0 : ℝ) T → Icc (0 : ℝ) T → Phase d → Phase d}
    (hZ : IsVlasovTwoTimeFlowOn K T (fun t : Icc (0 : ℝ) T => f t) Zf)
    {r₀ M : ℝ} (hr₀ : 0 < r₀) (hM : 0 < M)

include hd hs hK2 hKb hr hχ hw hf₀ hsol hZ hr₀ in
/-- **G6e-6 (removal integrand at fixed times).** -/
theorem mid_rem_fixed_pi (hd35 : 3 ≤ d ∧ d ≤ 5) (hr₀d : ∃ n₀ : ℕ, r₀ = (2 : ℝ) ^ (-(n₀ : ℝ)))
    {e κ K₀ : ℝ} (hκ : 0 < κ) (hαs : 1 + s ≤ alpha d e) {a₀ : Phase d → ℝ} {C₀ : ℝ}
    (ha₀ : KineticRiesz.Impl.LaneB.Vacuum.IsLengthWitness w f₀ a₀ C₀)
    (hT : ENNReal.ofReal T < vlasovTStar K w f₀) (δ : ℝ) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    ∃ τ > 0, ∃ Cd Cb : ℝ, 0 ≤ Cd ∧ 0 ≤ Cb ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∀ H M : ℝ, ShiftRegime d e κ K₀ r₀ δ N H M →
      ∀ t ∈ Icc (0 : ℝ) T, ∀ b : ℝ, 0 < b → ∀ ext : Finset (Fin N),
      ∀ del : Finset (Fin N), (∀ k ∈ ext, k ∉ del) → ∀ Zfix : Config d N,
      ∀ i j k l : Fin N, i ≠ j → k ≠ l → i ≠ k → i ≠ l → j ≠ k → j ≠ l →
      i ∉ ext → j ∉ ext → k ∉ ext → l ∉ ext → i ∉ del → j ∉ del → k ∉ del → l ∉ del →
      ∀ src src' src2 : Finset (Fin N), (src \ ext).card ≤ 10 → (src' \ ext).card ≤ 10 → (src2 \ ext).card ≤ 10 →
      ∀ r : ℝ, 0 < r → r ≤ 1 / 2 →
      ∀ u ∈ Icc (max (t - τ) 0) t, ∀ u' ∈ Icc (max (t - τ) 0) t, ∀ v ∈ Icc (max (t - H) 0) t,
      ∀ (R : Finset ℕ) (B : ℝ≥0∞) (c : ℕ → ℝ≥0∞),
      ∫⁻ Y, (ENNReal.ofReal (KineticRiesz.Impl.LaneB.Vacuum.regSigma b (aAt a₀ Zf t) (zdMap del Zfix Y i) ^ 2) +
            ENNReal.ofReal (KineticRiesz.Impl.LaneB.Vacuum.regSigma b (aAt a₀ Zf t) (zdMap del Zfix Y k) ^ 2)) *
          (((closedBall (0 : Pos d) (2 * r)).indicator 1
                (hitDiff K χ r₀ M δ H (alpha d e) f Zf src (Sum.inr (Sum.inl (1:ℝ))) (zdMap del Zfix Y) i j t u) +
              (closedBall (0 : Pos d) (2 * r)).indicator 1
                (hitDiff K χ r₀ M δ H (alpha d e) f Zf src' (Sum.inr (Sum.inl (1:ℝ))) (zdMap del Zfix Y) i j t u)) *
            (closedBall (0 : Pos d) (2 * r)).indicator 1
              (hitDiff K χ r₀ M δ H (alpha d e) f Zf src2 (Sum.inr (Sum.inl (1:ℝ))) (zdMap del Zfix Y) k l t u') *
            ∑ a ∈ ({i, j} : Finset (Fin N)), ∑ m ∈ ({k, l} : Finset (Fin N)),
              (B + ∑ mm ∈ R, c mm * (closedBall (0 : Pos d) (2 * (2 : ℝ) ^ (-(mm : ℝ)))).indicator 1
                (hitDiff K χ r₀ M δ H (alpha d e) f Zf (∅ : Finset (Fin N)) (Sum.inl ()) (zdMap del Zfix Y) a m t v)))
        ∂densAtN f t N ≤
      4 * ((2 * 2 : ℝ≥0∞) *
        ((ENNReal.ofReal (Cd * ((2 * r) ^ d * (2 * r) ^ d)) +
            ENNReal.ofReal (b⁻¹ ^ 2) * densAtN f t N {Y | ¬ GoodEvent 1 e r₀ δ H M Zf t ext Y}) * B +
          ∑ mm ∈ R, c mm *
            (ENNReal.ofReal (Cb * ((2 * r) ^ d * (2 * (2 : ℝ) ^ (-(mm : ℝ))) ^ d * (2 * r) ^ d)) +
              ENNReal.ofReal (b⁻¹ ^ 2) * densAtN f t N {Y | ¬ GoodEvent 1 e r₀ δ H M Zf t ext Y}))) := by
  obtain ⟨τd,hτd,Cd, hCd, N₁, hdis⟩ := mid_disj_pi_zd_nat hd hs hK2 hKb hr hχ hw hf₀ hsol hZ hr₀ hd35 hr₀d hκ hαs ha₀ hT δ hδ0 hδ1
  obtain ⟨τb,hτb,Cb, hCb, N₂, hbr⟩ := mid_bridge_pi_zd hd hs hK2 hKb hr hχ hw hf₀ hsol hZ hr₀ hd35 hr₀d hκ hαs ha₀ hT δ hδ0 hδ1
  refine ⟨min τd τb,lt_min hτd hτb,Cd, Cb, hCd, hCb, max N₁ N₂, fun N hN H M hR t ht b hb ext del hed Zfix i j k l hij hkl hik hil hjk hjl
    hiE hjE hkE hlE hiD hjD hkD hlD src src' src2 hs1 hs1' hs2 r hrp hr1 u hu u' hu' v hv R B c => ?_⟩
  have hN₁ : N₁ ≤ N := (le_max_left _ _).trans hN
  have hN₂ : N₂ ≤ N := (le_max_right _ _).trans hN
  have := isProbabilityMeasure_densAt hf₀ hsol ht
  have hH := KineticRiesz.Impl.LaneC.PropGradientAux.shiftRegime_H_pos hR
  have hdw : Icc (max (t - min τd τb) 0) t ⊆ Icc (max (t - τd) 0) t :=
    Icc_subset_Icc (max_le_max (sub_le_sub_left (min_le_left _ _) _) le_rfl) le_rfl
  have hbw : Icc (max (t - min τd τb) 0) t ⊆ Icc (max (t - τb) 0) t :=
    Icc_subset_Icc (max_le_max (sub_le_sub_left (min_le_right _ _) _) le_rfl) le_rfl
  have hM := shiftRegime_M_pos hR
  have hr2 : 0 < 2 * r := by linarith
  have hr3 : 2 * r ≤ 3 := by linarith
  obtain ⟨CG, LG, hG⟩ := KineticRiesz.Impl.LaneB.Vacuum.glaeser hd hK2 hs hKb hr hw hf₀ ha₀ hT hsol hZ
  obtain ⟨hLa, -⟩ := hG t ht
  set σ : Phase d → ℝ := fun z => KineticRiesz.Impl.LaneB.Vacuum.regSigma b (aAt a₀ Zf t) z with hσd
  have hσm : Measurable σ := by
    simp only [hσd, KineticRiesz.Impl.LaneB.Vacuum.regSigma]
    exact (hLa.continuous.measurable.add_const b).inv
  have hzd : Measurable (zdMap del Zfix : Config d N → Config d N) := measurable_zdMap del Zfix
  have hσY : ∀ q : Fin N, Measurable fun Y : Config d N => ENNReal.ofReal (σ (zdMap del Zfix Y q) ^ 2) :=
    fun q => ENNReal.measurable_ofReal.comp
      ((hσm.comp ((measurable_pi_apply q).comp hzd)).pow_const 2)
  have hpos : ∀ (sr : Finset (Fin N)) (p q : Fin N) (x : ℝ), x ∈ Icc (max (t - min τd τb) 0) t →
      Measurable fun Y : Config d N => (closedBall (0 : Pos d) (2 * r)).indicator (1 : Pos d → ℝ≥0∞)
        (hitDiff K χ r₀ M δ H (alpha d e) f Zf sr (Sum.inr (Sum.inl (1:ℝ))) (zdMap del Zfix Y) p q t x) :=
    fun sr p q x _ =>
      (measurable_hitVel hd hs hK2 hKb hr hχ hw hf₀ hsol hZ hr₀ hM δ hH (alpha d e) (2 * r) sr p q 1 ht x).comp hzd
  have hinl : ∀ (a m : Fin N) (mm : ℕ),
      Measurable fun Y : Config d N => (closedBall (0 : Pos d) (2 * (2 : ℝ) ^ (-(mm : ℝ)))).indicator
        (1 : Pos d → ℝ≥0∞)
        (hitDiff K χ r₀ M δ H (alpha d e) f Zf (∅ : Finset (Fin N)) (Sum.inl ()) (zdMap del Zfix Y) a m t v) :=
    fun a m mm => (measurable_hitInl hd hs hK2 hKb hr hw hsol hZ δ H (alpha d e)
      (2 * (2 : ℝ) ^ (-(mm : ℝ))) (∅ : Finset (Fin N)) a m t v).comp hzd
  set Pb : ℝ≥0∞ := ENNReal.ofReal (b⁻¹ ^ 2) * densAtN f t N {Y | ¬ GoodEvent 1 e r₀ δ H M Zf t ext Y} with hPb
  have hρle : ∀ mm : ℕ, (2 : ℝ) ^ (-(mm : ℝ)) ≤ 1 := fun mm =>
    Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (neg_nonpos.2 (Nat.cast_nonneg mm))
  have hρ2 : ∀ mm : ℕ, 0 < 2 * (2 : ℝ) ^ (-(mm : ℝ)) := fun mm => by positivity
  have hρ3 : ∀ mm : ℕ, 2 * (2 : ℝ) ^ (-(mm : ℝ)) ≤ 3 := fun mm => by linarith [hρle mm]
  -- disconnected terms, root `i`
  have hD₀i : ∀ sq : Finset (Fin N), (sq \ ext).card ≤ 10 →
      ∫⁻ Y, ENNReal.ofReal (σ (zdMap del Zfix Y i) ^ 2) *
          ((closedBall (0 : Pos d) (2 * r)).indicator 1
              (hitDiff K χ r₀ M δ H (alpha d e) f Zf sq (Sum.inr (Sum.inl (1:ℝ))) (zdMap del Zfix Y) i j t u) *
            (closedBall (0 : Pos d) (2 * r)).indicator 1
              (hitDiff K χ r₀ M δ H (alpha d e) f Zf src2 (Sum.inr (Sum.inl (1:ℝ))) (zdMap del Zfix Y) k l t u'))
        ∂densAtN f t N ≤ ENNReal.ofReal (Cd * ((2 * r) ^ d * (2 * r) ^ d)) + Pb := fun sq hsq =>
    hdis N hN₁ H M hR t ht b hb ext del hed Zfix i j k l hik.symm hij.symm hjk hil.symm hkl.symm hjl.symm hiE hkE hjE
      hlE hiD hkD hjD hlD sq src2 hsq hs2 (2 * r) (2 * r) hr2 hr3 hr2 hr3 u (hdw hu) u' (hdw hu')
  -- disconnected terms, root `k`
  have hD₀k : ∀ sq : Finset (Fin N), (sq \ ext).card ≤ 10 →
      ∫⁻ Y, ENNReal.ofReal (σ (zdMap del Zfix Y k) ^ 2) *
          ((closedBall (0 : Pos d) (2 * r)).indicator 1
              (hitDiff K χ r₀ M δ H (alpha d e) f Zf sq (Sum.inr (Sum.inl (1:ℝ))) (zdMap del Zfix Y) i j t u) *
            (closedBall (0 : Pos d) (2 * r)).indicator 1
              (hitDiff K χ r₀ M δ H (alpha d e) f Zf src2 (Sum.inr (Sum.inl (1:ℝ))) (zdMap del Zfix Y) k l t u'))
        ∂densAtN f t N ≤ ENNReal.ofReal (Cd * ((2 * r) ^ d * (2 * r) ^ d)) + Pb := fun sq hsq => by
    have h := hdis N hN₁ H M hR t ht b hb ext del hed Zfix k l i j hik hkl.symm hil.symm hjk hij.symm hjl hkE hiE hlE
      hjE hkD hiD hlD hjD src2 sq hs2 hsq (2 * r) (2 * r) hr2 hr3 hr2 hr3 u' (hdw hu') u (hdw hu)
    refine le_trans (le_of_eq ?_) h
    refine lintegral_congr fun Y => ?_
    ring
  -- bridge terms, root `i`
  have hBi : ∀ sq : Finset (Fin N), (sq \ ext).card ≤ 10 → ∀ (a m : Fin N) (mm : ℕ), (a = i ∨ a = j) →
      (m = k ∨ m = l) →
      ∫⁻ Y, ENNReal.ofReal (σ (zdMap del Zfix Y i) ^ 2) *
          ((closedBall (0 : Pos d) (2 * r)).indicator 1
              (hitDiff K χ r₀ M δ H (alpha d e) f Zf sq (Sum.inr (Sum.inl (1:ℝ))) (zdMap del Zfix Y) i j t u) *
            (closedBall (0 : Pos d) (2 * r)).indicator 1
              (hitDiff K χ r₀ M δ H (alpha d e) f Zf src2 (Sum.inr (Sum.inl (1:ℝ))) (zdMap del Zfix Y) k l t u')) *
          (closedBall (0 : Pos d) (2 * (2 : ℝ) ^ (-(mm : ℝ)))).indicator 1
            (hitDiff K χ r₀ M δ H (alpha d e) f Zf (∅ : Finset (Fin N)) (Sum.inl ()) (zdMap del Zfix Y) a m t v)
        ∂densAtN f t N ≤
        ENNReal.ofReal (Cb * ((2 * r) ^ d * (2 * (2 : ℝ) ^ (-(mm : ℝ))) ^ d * (2 * r) ^ d)) + Pb :=
    fun sq hsq a m mm ha hm => by
    have h := hbr N hN₂ H M hR t ht b hb ext del hed Zfix i j k l a m hij.symm hik.symm hil.symm hjk.symm hjl.symm
      hkl.symm ha hm hiE hjE hkE hlE hiD hjD hkD hlD sq src2 hsq hs2 (2 * r) (2 * (2 : ℝ) ^ (-(mm : ℝ))) (2 * r) hr2
      hr3 (hρ2 mm) (hρ3 mm) hr2 hr3 u (hbw hu) v hv u' (hbw hu')
    refine le_trans (le_of_eq ?_) h
    refine lintegral_congr fun Y => ?_
    ring
  -- bridge terms, root `k`
  have hBk : ∀ sq : Finset (Fin N), (sq \ ext).card ≤ 10 → ∀ (a m : Fin N) (mm : ℕ), (a = i ∨ a = j) →
      (m = k ∨ m = l) →
      ∫⁻ Y, ENNReal.ofReal (σ (zdMap del Zfix Y k) ^ 2) *
          ((closedBall (0 : Pos d) (2 * r)).indicator 1
              (hitDiff K χ r₀ M δ H (alpha d e) f Zf sq (Sum.inr (Sum.inl (1:ℝ))) (zdMap del Zfix Y) i j t u) *
            (closedBall (0 : Pos d) (2 * r)).indicator 1
              (hitDiff K χ r₀ M δ H (alpha d e) f Zf src2 (Sum.inr (Sum.inl (1:ℝ))) (zdMap del Zfix Y) k l t u')) *
          (closedBall (0 : Pos d) (2 * (2 : ℝ) ^ (-(mm : ℝ)))).indicator 1
            (hitDiff K χ r₀ M δ H (alpha d e) f Zf (∅ : Finset (Fin N)) (Sum.inl ()) (zdMap del Zfix Y) a m t v)
        ∂densAtN f t N ≤
        ENNReal.ofReal (Cb * ((2 * r) ^ d * (2 * (2 : ℝ) ^ (-(mm : ℝ))) ^ d * (2 * r) ^ d)) + Pb :=
    fun sq hsq a m mm ha hm => by
    have h := hbr N hN₂ H M hR t ht b hb ext del hed Zfix k l i j m a hkl.symm hik hjk hil hjl hij.symm hm ha hkE
      hlE hiE hjE hkD hlD hiD hjD src2 sq hs2 hsq (2 * r) (2 * (2 : ℝ) ^ (-(mm : ℝ))) (2 * r) hr2 hr3 (hρ2 mm)
      (hρ3 mm) hr2 hr3 u' (hbw hu') v hv u (hbw hu)
    refine le_trans (le_of_eq ?_) h
    refine lintegral_congr fun Y => ?_
    rw [ind_hitDiff_swap (∅ : Finset (Fin N)) (Sum.inl () : HitKind) (zdMap del Zfix Y) m a t v
      (2 * (2 : ℝ) ^ (-(mm : ℝ)))]
    ring
  refine le_trans (rem_sum_abstract (densAtN f t N) ({i, j} : Finset (Fin N)) ({k, l} : Finset (Fin N)) R B c
    (fun Y : Config d N => ENNReal.ofReal (σ (zdMap del Zfix Y i) ^ 2))
    (fun Y : Config d N => ENNReal.ofReal (σ (zdMap del Zfix Y k) ^ 2))
    (fun Y : Config d N => (closedBall (0 : Pos d) (2 * r)).indicator (1 : Pos d → ℝ≥0∞)
      (hitDiff K χ r₀ M δ H (alpha d e) f Zf src (Sum.inr (Sum.inl (1:ℝ))) (zdMap del Zfix Y) i j t u))
    (fun Y : Config d N => (closedBall (0 : Pos d) (2 * r)).indicator (1 : Pos d → ℝ≥0∞)
      (hitDiff K χ r₀ M δ H (alpha d e) f Zf src' (Sum.inr (Sum.inl (1:ℝ))) (zdMap del Zfix Y) i j t u))
    (fun Y : Config d N => (closedBall (0 : Pos d) (2 * r)).indicator (1 : Pos d → ℝ≥0∞)
      (hitDiff K χ r₀ M δ H (alpha d e) f Zf src2 (Sum.inr (Sum.inl (1:ℝ))) (zdMap del Zfix Y) k l t u'))
    (fun a m mm (Y : Config d N) => (closedBall (0 : Pos d) (2 * (2 : ℝ) ^ (-(mm : ℝ)))).indicator
      (1 : Pos d → ℝ≥0∞)
      (hitDiff K χ r₀ M δ H (alpha d e) f Zf (∅ : Finset (Fin N)) (Sum.inl ()) (zdMap del Zfix Y) a m t v))
    (hσY i) (hσY k) (hpos src i j u hu) (hpos src' i j u hu) (hpos src2 k l u' hu')
    (fun a m mm => hinl a m mm)
    (ENNReal.ofReal (Cd * ((2 * r) ^ d * (2 * r) ^ d)) + Pb)
    (fun mm => ENNReal.ofReal (Cb * ((2 * r) ^ d * (2 * (2 : ℝ) ^ (-(mm : ℝ))) ^ d * (2 * r) ^ d)) + Pb)
    ?_ ?_) (le_of_eq ?_)
  · intro X P hX hP
    rcases hX with rfl | rfl <;> rcases hP with rfl | rfl
    · exact hD₀i src hs1
    · exact hD₀i src' hs1'
    · exact hD₀k src hs1
    · exact hD₀k src' hs1'
  · intro X P hX hP a ha m hmS mm hmm
    have ha' : a = i ∨ a = j := by simpa using ha
    have hm' : m = k ∨ m = l := by simpa using hmS
    rcases hX with rfl | rfl <;> rcases hP with rfl | rfl
    · exact hBi src hs1 a m mm ha' hm'
    · exact hBi src' hs1' a m mm ha' hm'
    · exact hBk src hs1 a m mm ha' hm'
    · exact hBk src' hs1' a m mm ha' hm'
  · rw [Finset.card_pair hij, Finset.card_pair hkl]
    simp only [Nat.cast_ofNat]

include hd hs hK2 hKb hr hχ hw hf₀ hsol hZ hr₀ in
/-- Velocity analogue of PropGradientRemoveA.hitDiff_pos_sub_le, using
PropGradientQRemovePt.Xtilde_sub_sdiff_le for the smaller force window. -/
theorem mid_hitDiff_sub_le {e : ℝ} (hαs : 1 + s ≤ alpha d e) :
    ∃ Cq : ℝ, 0 ≤ Cq ∧ ∃ B A : ℝ, 0 ≤ B ∧ 0 ≤ A ∧ ∀ (M : ℝ), 0 < M → ∀ (κ K₀ δ H : ℝ) (N : ℕ),
      ShiftRegime d e κ K₀ r₀ δ (N : ℝ) H M →
      ∀ n : ℕ, (∀ m : ℕ, n ≤ m → (2 : ℝ) ^ (-(m : ℝ)) < M) →
      ∀ (src S : Finset (Fin N)) (Z : Config d N) (i j : Fin N), i ≠ j →
      ∀ t u₀ u : ℝ, t ∈ Icc (0 : ℝ) T → 0 ≤ u₀ → u₀ ≤ u → u ≤ t →
      ENNReal.ofReal ‖hitDiff K χ r₀ M δ H (alpha d e) f Zf src (Sum.inr (Sum.inl (1:ℝ))) Z i j t u -
          hitDiff K χ r₀ M δ H (alpha d e) f Zf (src \ S) (Sum.inr (Sum.inl (1:ℝ))) Z i j t u‖ ≤
        ENNReal.ofReal (Cq * (t - u₀) * ((N : ℝ) - 1)⁻¹) *
          ∫⁻ w in Ioc (max (t-H) 0) t, ∑ a ∈ ({i, j} : Finset (Fin N)), ∑ m ∈ S,
            (ENNReal.ofReal B +
              ∑ mm ∈ (Finset.range n).filter
                  (fun mm : ℕ => M ≤ (2 : ℝ) ^ (-(mm : ℝ)) ∧ (2 : ℝ) ^ (-(mm : ℝ)) ≤ r₀),
                ENNReal.ofReal (A * ((2 : ℝ) ^ (-(mm : ℝ))) ^ (-(alpha d e))) *
                  (Metric.closedBall (0 : Pos d) (2 * (2 : ℝ) ^ (-(mm : ℝ)))).indicator 1
                    (hitDiff K χ r₀ M δ H (alpha d e) f Zf (∅ : Finset (Fin N)) (Sum.inl ()) Z a m t w)) := by
  obtain ⟨Cq, hCq, hq⟩ := Xtilde_sub_sdiff_le hd hs hK2 hKb hr hχ hw hf₀ hsol hZ hr₀
  obtain ⟨B, A, hB, hA, hL⟩ := Lsharp_norm_scales hd hs hK2 hKb hχ hαs hr₀ hw hsol
  refine ⟨Cq, hCq, B, A, hB, hA, fun M hM κ K₀ δ H N hR n hn src S Z i j hij t u₀ u ht hu₀ hu₀u hut => ?_⟩
  have hu : u ∈ Icc (0 : ℝ) t := ⟨hu₀.trans hu₀u, hut⟩
  have hN1 : 1 < (N : ℝ) := by have := hR.1; linarith
  have hN0 : (0 : ℝ) ≤ ((N : ℝ) - 1)⁻¹ := inv_nonneg.2 (by linarith)
  set sc : ℝ → Fin N → Fin N → ℝ≥0∞ := fun w a m => ENNReal.ofReal B +
    ∑ mm ∈ (Finset.range n).filter
        (fun mm : ℕ => M ≤ (2 : ℝ) ^ (-(mm : ℝ)) ∧ (2 : ℝ) ^ (-(mm : ℝ)) ≤ r₀),
      ENNReal.ofReal (A * ((2 : ℝ) ^ (-(mm : ℝ))) ^ (-(alpha d e))) *
        (Metric.closedBall (0 : Pos d) (2 * (2 : ℝ) ^ (-(mm : ℝ)))).indicator 1
          (hitDiff K χ r₀ M δ H (alpha d e) f Zf (∅ : Finset (Fin N)) (Sum.inl ()) Z a m t w) with hsc
  -- pointwise scale bound
  have hscale : ∀ w ∈ Icc (0 : ℝ) T, ∀ a m : Fin N,
      ENNReal.ofReal ‖Lsharp K χ r₀ M (N : ℝ) δ H (alpha d e) (f w) (flowAt Zf w t (Z a))
        (flowAt Zf w t (Z m))‖ ≤ sc w a m := by
    intro w hw' a m
    have h0 := hL κ K₀ δ (N : ℝ) H M hR n hn w hw' (flowAt Zf w t (Z a)) (flowAt Zf w t (Z m))
    refine (ENNReal.ofReal_le_ofReal h0).trans (le_of_eq ?_)
    have hnn : ∀ mm ∈ (Finset.range n).filter
        (fun mm : ℕ => M ≤ (2 : ℝ) ^ (-(mm : ℝ)) ∧ (2 : ℝ) ^ (-(mm : ℝ)) ≤ r₀),
        0 ≤ A * ((2 : ℝ) ^ (-(mm : ℝ))) ^ (-(alpha d e)) *
          (Metric.closedBall (flowAt Zf w t (Z m)).1 (2 * (2 : ℝ) ^ (-(mm : ℝ)))).indicator
            (1 : Pos d → ℝ) (flowAt Zf w t (Z a)).1 := fun mm _ =>
      mul_nonneg (mul_nonneg hA (Real.rpow_nonneg (by positivity) _)) (indicator_nonneg (fun _ _ => zero_le_one) _)
    rw [ENNReal.ofReal_add hB (Finset.sum_nonneg hnn), ENNReal.ofReal_sum_of_nonneg hnn]
    congr 1
    refine Finset.sum_congr rfl fun mm hmm => ?_
    rw [ENNReal.ofReal_mul (mul_nonneg hA (Real.rpow_nonneg (by positivity) _)), ofReal_indicator_one_gen]
    congr 1
    have hh : hitDiff K χ r₀ M δ H (alpha d e) f Zf (∅ : Finset (Fin N)) (Sum.inl ()) Z a m t w =
        (flowAt Zf w t (Z a)).1 - (flowAt Zf w t (Z m)).1 := rfl
    rw [hh]
    simp only [Set.indicator, Metric.mem_closedBall, dist_eq_norm, sub_zero, Pi.one_apply]
  have hH := KineticRiesz.Impl.LaneC.PropGradientAux.shiftRegime_H_pos hR
  have hHt := max_le (show t-H ≤ t by linarith) ht.1
  -- A single velocity shift with the terminal factor (t-u).
  have hE : ∀ a b : Fin N,
      ENNReal.ofReal ‖Xtilde K χ r₀ M δ H (alpha d e) f Zf src Z a b 1 t u -
          Xtilde K χ r₀ M δ H (alpha d e) f Zf (src \ S) Z a b 1 t u‖ ≤
        ENNReal.ofReal (Cq * (t - u₀) * ((N : ℝ) - 1)⁻¹) *
          ∫⁻ w in Ioc (max (t-H) 0) t, ∑ m ∈ S, sc w a m := by
    intro a b
    have h1 := hq M hM δ H (alpha d e) hH N src S Z a b 1 t u (right_mem_Icc.mpr zero_le_one) ht hu hN1
    set g : ℝ → ℝ := fun w => ((N : ℝ) - 1)⁻¹ *
      ∑ k ∈ (src ∩ S).filter (fun k => k ≠ a ∧ k ≠ b),
        ‖Lsharp K χ r₀ M (N : ℝ) δ H (alpha d e) (f w) (flowAt Zf w t (Z a)) (flowAt Zf w t (Z k))‖ with hg
    have hg0 : ∀ w, 0 ≤ g w := fun w => mul_nonneg hN0 (Finset.sum_nonneg fun k _ => norm_nonneg _)
    have hCt : 0 ≤ Cq * (t - u) := mul_nonneg hCq (by linarith)
    have hCtu : Cq * (t - u) ≤ Cq * (t - u₀) := mul_le_mul_of_nonneg_left (by linarith) hCq
    have hwin : ∀ w ∈ Ioc (max (t-H) 0) t, w ∈ Icc (0 : ℝ) T := fun w hw' => ⟨(le_max_right _ _).trans hw'.1.le, hw'.2.trans ht.2⟩
    calc ENNReal.ofReal ‖Xtilde K χ r₀ M δ H (alpha d e) f Zf src Z a b 1 t u -
          Xtilde K χ r₀ M δ H (alpha d e) f Zf (src \ S) Z a b 1 t u‖
        ≤ ENNReal.ofReal (Cq * (t - u) * ∫ w in (max (t-H) 0)..t, g w) := ENNReal.ofReal_le_ofReal h1
      _ = ENNReal.ofReal (Cq * (t - u)) * ENNReal.ofReal (∫ w in (max (t-H) 0)..t, g w) := ENNReal.ofReal_mul hCt
      _ ≤ ENNReal.ofReal (Cq * (t - u₀)) * ∫⁻ w in Ioc (max (t-H) 0) t, ENNReal.ofReal (g w) :=
          mul_le_mul' (ENNReal.ofReal_le_ofReal hCtu) (ofReal_intervalIntegral_le_lintegral hg0 hHt)
      _ ≤ ENNReal.ofReal (Cq * (t - u₀)) * ∫⁻ w in Ioc (max (t-H) 0) t,
            ENNReal.ofReal (((N : ℝ) - 1)⁻¹) * ∑ m ∈ S, sc w a m := by
          refine mul_le_mul' le_rfl (setLIntegral_mono' measurableSet_Ioc fun w hw' => ?_)
          have hn0 : ∀ k ∈ (src ∩ S).filter (fun k => k ≠ a ∧ k ≠ b),
              0 ≤ ‖Lsharp K χ r₀ M (N : ℝ) δ H (alpha d e) (f w) (flowAt Zf w t (Z a))
                (flowAt Zf w t (Z k))‖ := fun k _ => norm_nonneg _
          simp only [hg]
          rw [ENNReal.ofReal_mul hN0, ENNReal.ofReal_sum_of_nonneg hn0]
          refine mul_le_mul' le_rfl ?_
          refine (Finset.sum_le_sum_of_subset (f := fun k => ENNReal.ofReal
            ‖Lsharp K χ r₀ M (N : ℝ) δ H (alpha d e) (f w) (flowAt Zf w t (Z a)) (flowAt Zf w t (Z k))‖)
            ((Finset.filter_subset _ _).trans Finset.inter_subset_right)).trans ?_
          exact Finset.sum_le_sum fun m _ => hscale w (hwin w hw') a m
      _ = ENNReal.ofReal (Cq * (t - u₀) * ((N : ℝ) - 1)⁻¹) * ∫⁻ w in Ioc (max (t-H) 0) t, ∑ m ∈ S, sc w a m := by
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← mul_assoc, ← ENNReal.ofReal_mul (mul_nonneg hCq
            (by linarith : 0 ≤ t - u₀))]
  have hsub : hitDiff K χ r₀ M δ H (alpha d e) f Zf src (Sum.inr (Sum.inl (1:ℝ))) Z i j t u -
      hitDiff K χ r₀ M δ H (alpha d e) f Zf (src \ S) (Sum.inr (Sum.inl (1:ℝ))) Z i j t u =
      (Xtilde K χ r₀ M δ H (alpha d e) f Zf src Z i j 1 t u -
          Xtilde K χ r₀ M δ H (alpha d e) f Zf (src \ S) Z i j 1 t u) -
        (Xtilde K χ r₀ M δ H (alpha d e) f Zf src Z j i 1 t u -
          Xtilde K χ r₀ M δ H (alpha d e) f Zf (src \ S) Z j i 1 t u) :=
    by simp only [hitDiff]; abel
  change _ ≤ ENNReal.ofReal (Cq * (t - u₀) * ((N : ℝ) - 1)⁻¹) *
    ∫⁻ w in Ioc (max (t-H) 0) t, ∑ a ∈ ({i, j} : Finset (Fin N)), ∑ m ∈ S, sc w a m
  rw [hsub]
  refine (ENNReal.ofReal_le_ofReal (norm_sub_le _ _)).trans ?_
  rw [ENNReal.ofReal_add (norm_nonneg _) (norm_nonneg _)]
  refine (add_le_add (hE i j) (hE j i)).trans ?_
  rw [← mul_add]
  refine mul_le_mul' le_rfl ?_
  calc _ ≤ ∫⁻ w in Ioc (max (t-H) 0) t, ((∑ m ∈ S, sc w i m) + ∑ m ∈ S, sc w j m) :=
        le_lintegral_add (fun w => ∑ m ∈ S, sc w i m) (fun w => ∑ m ∈ S, sc w j m)
    _ = _ := lintegral_congr fun w => (Finset.sum_pair (f := fun a => ∑ m ∈ S, sc w a m) hij).symm

end Regular
#print axioms mid_hitDiff_sub_le

#print axioms mid_rem_fixed_pi
end KineticRiesz.Pro.MainC
