module

public import KineticRiesz.Pro.GradSixBridge
public import KineticRiesz.Impl.LaneC.PropGradientRemoveSum

/-! # G6-Q. Integral of the removal bound for fixed times

Combine the weighted connected and disconnected estimates by
PropGradientRemoveSum.rem_sum_abstract. As in PropGradientRemoveE,
use both choices of the root and both choices of the first hit. The
velocity time window is chosen before the outer cutoff radius.
-/

set_option autoImplicit false

public section
noncomputable section

namespace KineticRiesz.Impl.LaneC.PropGradientAux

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

include hd hs hK2 hKb hr hχ hw hf₀ hsol hZ in
theorem q_rem_fixed_pi (hd35 : 3 ≤ d ∧ d ≤ 5) {a₀ : Phase d → ℝ} {C₀ : ℝ}
    (ha₀ : KineticRiesz.Impl.LaneB.Vacuum.IsLengthWitness w f₀ a₀ C₀)
    (hT : ENNReal.ofReal T < vlasovTStar K w f₀) :
    ∃ τ₀ : ℝ, 0 < τ₀ ∧ ∀ (r₀ : ℝ), 0 < r₀ → (∃ n₀ : ℕ, r₀ = (2 : ℝ) ^ (-(n₀ : ℝ))) →
      ∀ (e κ K₀ : ℝ), 0 < κ → 1 + s ≤ alpha d e → 0 < e → e < 1 / 2 → ∀ δ : ℝ, 0 < δ → δ < 1 →
      ∃ Cd Cb : ℝ, 0 ≤ Cd ∧ 0 ≤ Cb ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∀ H M : ℝ, ShiftRegime d e κ K₀ r₀ δ N H M →
      ∀ t ∈ Icc (0 : ℝ) T, ∀ b : ℝ, 0 < b → ∀ ext : Finset (Fin N),
      ∀ del : Finset (Fin N), (∀ k ∈ ext, k ∉ del) → ∀ Zfix : Config d N,
      ∀ (I₂ : Finset (Fin N)) (Achoice : Bool) (Ab : ℝ),
      (∀ (Z : Config d N) (m n : Fin N), ‖Afield K χ r₀ M δ H (alpha d e) f Zf I₂ Z m n t Achoice‖ ≤ Ab) →
      (∀ k ∈ I₂, k ∉ del) →
      ∀ i j k l : Fin N, i ≠ j → k ≠ l → i ≠ k → i ≠ l → j ≠ k → j ≠ l →
      i ∉ ext → j ∉ ext → k ∉ ext → l ∉ ext → i ∉ del → j ∉ del → k ∉ del → l ∉ del →
      i ∉ I₂ → j ∉ I₂ → k ∉ I₂ → l ∉ I₂ →
      ∀ ζ ∈ Icc (0 : ℝ) 1, ∀ scoreAt : Bool,
      ∀ src src' src2 : Finset (Fin N), (src \ ext).card ≤ 10 → (src' \ ext).card ≤ 10 → (src2 \ ext).card ≤ 10 →
      ∀ r : ℝ, 0 < r → r ≤ 1 / 2 →
      ∀ u ∈ Icc (max (t - τ₀) 0) t, ∀ u' ∈ Icc (max (t - τ₀) 0) t, ∀ v ∈ Icc (max (t - H) 0) t,
      ∀ (R : Finset ℕ) (B : ℝ≥0∞) (c : ℕ → ℝ≥0∞),
      ∫⁻ Y, ((ENNReal.ofReal (KineticRiesz.Impl.LaneB.Vacuum.regSigma b (aAt a₀ Zf t) (zdMap del Zfix Y (if scoreAt then i else j)) ^ 2) *
            ‖Afield K χ r₀ M δ H (alpha d e) f Zf I₂ (zdMap del Zfix Y) i j t Achoice‖ₑ ^ 2) +
            (ENNReal.ofReal (KineticRiesz.Impl.LaneB.Vacuum.regSigma b (aAt a₀ Zf t) (zdMap del Zfix Y (if scoreAt then k else l)) ^ 2) *
            ‖Afield K χ r₀ M δ H (alpha d e) f Zf I₂ (zdMap del Zfix Y) k l t Achoice‖ₑ ^ 2)) *
          (((closedBall (0 : Pos d) (2 * r)).indicator 1
                (hitDiff K χ r₀ M δ H (alpha d e) f Zf src (Sum.inr (Sum.inl ζ)) (zdMap del Zfix Y) i j t u) +
              (closedBall (0 : Pos d) (2 * r)).indicator 1
                (hitDiff K χ r₀ M δ H (alpha d e) f Zf src' (Sum.inr (Sum.inl ζ)) (zdMap del Zfix Y) i j t u)) *
            (closedBall (0 : Pos d) (2 * r)).indicator 1
              (hitDiff K χ r₀ M δ H (alpha d e) f Zf src2 (Sum.inr (Sum.inl ζ)) (zdMap del Zfix Y) k l t u') *
            ∑ a ∈ ({i, j} : Finset (Fin N)), ∑ m ∈ ({k, l} : Finset (Fin N)),
              (B + ∑ mm ∈ R, c mm * (closedBall (0 : Pos d) (2 * (2 : ℝ) ^ (-(mm : ℝ)))).indicator 1
                (hitDiff K χ r₀ M δ H (alpha d e) f Zf (∅ : Finset (Fin N)) (Sum.inl ()) (zdMap del Zfix Y) a m t v)))
        ∂densAtN f t N ≤
      4 * ((2 * 2 : ℝ≥0∞) *
        ((ENNReal.ofReal (Cd * ((2 * r) ^ d * (2 * r) ^ d) * ((N : ℝ) ^ (-(1 / 2 : ℝ)) * H ^ (-e)) ^ 2) +
            ENNReal.ofReal (b⁻¹ ^ 2 * Ab ^ 2) * densAtN f t N {Y | ¬ GoodEvent 1 e r₀ δ H M Zf t ext Y}) * B +
          ∑ mm ∈ R, c mm *
            (ENNReal.ofReal (Cb * ((2 * r) ^ d * (2 * (2 : ℝ) ^ (-(mm : ℝ))) ^ d * (2 * r) ^ d) * ((N : ℝ) ^ (-(1 / 2 : ℝ)) * H ^ (-e)) ^ 2) +
              ENNReal.ofReal (b⁻¹ ^ 2 * Ab ^ 2) * densAtN f t N {Y | ¬ GoodEvent 1 e r₀ δ H M Zf t ext Y}))) := by
  obtain ⟨τd,hd₀,hd'⟩ := q_disj_pi_zd_nat hd hs hK2 hKb hr hχ hw hf₀ hsol hZ hd35 ha₀ hT
  obtain ⟨τb,hb₀,hb'⟩ := q_bridge_pi_zd hd hs hK2 hKb hr hχ hw hf₀ hsol hZ hd35 ha₀ hT
  let τ₀ := min τd τb
  refine ⟨τ₀,lt_min hd₀ hb₀,?_⟩
  intro r₀ hr₀ hr₀d e κ K₀ hκ hαs he he2 δ hδ0 hδ1
  obtain ⟨Cd,hCd,N₁,hdis⟩ := hd' r₀ hr₀ hr₀d e κ K₀ hκ hαs he he2 δ hδ0 hδ1
  obtain ⟨Cb,hCb,N₂,hbr⟩ := hb' r₀ hr₀ hr₀d e κ K₀ hκ hαs he he2 δ hδ0 hδ1
  refine ⟨Cd, Cb, hCd, hCb, max N₁ N₂, fun N hN H M hR t ht b hb ext del hed Zfix I₂ Achoice Ab hAb hI₂D i j k l hij hkl hik hil hjk hjl
    hiE hjE hkE hlE hiD hjD hkD hlD hiI hjI hkI hlI ζ hζ scoreAt src src' src2 hs1 hs1' hs2 r hrp hr1 u hu u' hu' v hv R B c => ?_⟩
  have hN₁ : N₁ ≤ N := (le_max_left _ _).trans hN
  have hN₂ : N₂ ≤ N := (le_max_right _ _).trans hN
  have := isProbabilityMeasure_densAt hf₀ hsol ht
  have widen {v a : ℝ} (ha : τ₀ ≤ a) (hv : v ∈ Icc (max (t-τ₀) 0) t) :
      v ∈ Icc (max (t-a) 0) t := ⟨(max_le_max (sub_le_sub_left ha t) le_rfl).trans hv.1,hv.2⟩
  have hud := widen (min_le_left τd τb) hu
  have hud' := widen (min_le_left τd τb) hu'
  have hub := widen (min_le_right τd τb) hu
  have hub' := widen (min_le_right τd τb) hu'
  have hH := shiftRegime_H_pos hR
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
  have hAw : ∀ a c : Fin N, Measurable fun Y : Config d N =>
      ‖Afield K χ r₀ M δ H (alpha d e) f Zf I₂ (zdMap del Zfix Y) a c t Achoice‖ₑ ^ 2 :=
    fun a c => ((Afield_continuous hd hs hK2 hKb hr hχ hw hf₀ hsol hZ hr₀ hM δ hH
      (alpha d e) I₂ a c ht Achoice).measurable.comp hzd).enorm.pow_const 2
  have hpos : ∀ (sr : Finset (Fin N)) (p q : Fin N) (x : ℝ), x ∈ Icc (max (t - τ₀) 0) t →
      Measurable fun Y : Config d N => (closedBall (0 : Pos d) (2 * r)).indicator (1 : Pos d → ℝ≥0∞)
        (hitDiff K χ r₀ M δ H (alpha d e) f Zf sr (Sum.inr (Sum.inl ζ)) (zdMap del Zfix Y) p q t x) :=
    fun sr p q x _ =>
      (measurable_hitVel hd hs hK2 hKb hr hχ hw hf₀ hsol hZ hr₀ hM δ hH (alpha d e) (2 * r)
        sr p q ζ ht x).comp hzd
  have hinl : ∀ (a m : Fin N) (mm : ℕ),
      Measurable fun Y : Config d N => (closedBall (0 : Pos d) (2 * (2 : ℝ) ^ (-(mm : ℝ)))).indicator
        (1 : Pos d → ℝ≥0∞)
        (hitDiff K χ r₀ M δ H (alpha d e) f Zf (∅ : Finset (Fin N)) (Sum.inl ()) (zdMap del Zfix Y) a m t v) :=
    fun a m mm => (measurable_hitInl hd hs hK2 hKb hr hw hsol hZ δ H (alpha d e)
      (2 * (2 : ℝ) ^ (-(mm : ℝ))) (∅ : Finset (Fin N)) a m t v).comp hzd
  set Pb : ℝ≥0∞ := ENNReal.ofReal (b⁻¹ ^ 2 * Ab ^ 2) * densAtN f t N {Y | ¬ GoodEvent 1 e r₀ δ H M Zf t ext Y} with hPb
  have hρle : ∀ mm : ℕ, (2 : ℝ) ^ (-(mm : ℝ)) ≤ 1 := fun mm =>
    Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (neg_nonpos.2 (Nat.cast_nonneg mm))
  have hρ2 : ∀ mm : ℕ, 0 < 2 * (2 : ℝ) ^ (-(mm : ℝ)) := fun mm => by positivity
  have hρ3 : ∀ mm : ℕ, 2 * (2 : ℝ) ^ (-(mm : ℝ)) ≤ 3 := fun mm => by linarith [hρle mm]
  -- disconnected terms, root `i`
  have hD₀i : ∀ sq : Finset (Fin N), (sq \ ext).card ≤ 10 →
      ∫⁻ Y, (ENNReal.ofReal (σ (zdMap del Zfix Y (if scoreAt then i else j)) ^ 2) *
            ‖Afield K χ r₀ M δ H (alpha d e) f Zf I₂ (zdMap del Zfix Y) i j t Achoice‖ₑ ^ 2) *
          ((closedBall (0 : Pos d) (2 * r)).indicator 1
              (hitDiff K χ r₀ M δ H (alpha d e) f Zf sq (Sum.inr (Sum.inl ζ)) (zdMap del Zfix Y) i j t u) *
            (closedBall (0 : Pos d) (2 * r)).indicator 1
              (hitDiff K χ r₀ M δ H (alpha d e) f Zf src2 (Sum.inr (Sum.inl ζ)) (zdMap del Zfix Y) k l t u'))
        ∂densAtN f t N ≤ ENNReal.ofReal (Cd * ((2 * r) ^ d * (2 * r) ^ d) * ((N : ℝ) ^ (-(1 / 2 : ℝ)) * H ^ (-e)) ^ 2) + Pb := fun sq hsq =>
    hdis N hN₁ H M hR t ht b hb ext del hed Zfix I₂ Achoice Ab hAb hI₂D i j k l
      hij.symm hik.symm hil.symm hjk.symm hjl.symm hkl.symm hiE hjE hkE hlE hiD hjD hkD hlD
      hiI hjI hkI hlI sq src2 hsq hs2 ζ hζ (2 * r) (2 * r) hr2 hr3 hr2 hr3 u hud u' hud' scoreAt
  -- disconnected terms, root `k`
  have hD₀k : ∀ sq : Finset (Fin N), (sq \ ext).card ≤ 10 →
      ∫⁻ Y, (ENNReal.ofReal (σ (zdMap del Zfix Y (if scoreAt then k else l)) ^ 2) *
            ‖Afield K χ r₀ M δ H (alpha d e) f Zf I₂ (zdMap del Zfix Y) k l t Achoice‖ₑ ^ 2) *
          ((closedBall (0 : Pos d) (2 * r)).indicator 1
              (hitDiff K χ r₀ M δ H (alpha d e) f Zf sq (Sum.inr (Sum.inl ζ)) (zdMap del Zfix Y) i j t u) *
            (closedBall (0 : Pos d) (2 * r)).indicator 1
              (hitDiff K χ r₀ M δ H (alpha d e) f Zf src2 (Sum.inr (Sum.inl ζ)) (zdMap del Zfix Y) k l t u'))
        ∂densAtN f t N ≤ ENNReal.ofReal (Cd * ((2 * r) ^ d * (2 * r) ^ d) * ((N : ℝ) ^ (-(1 / 2 : ℝ)) * H ^ (-e)) ^ 2) + Pb := fun sq hsq => by
    have h := hdis N hN₁ H M hR t ht b hb ext del hed Zfix I₂ Achoice Ab hAb hI₂D k l i j
      hkl.symm hik hjk hil hjl hij.symm hkE hlE hiE hjE hkD hlD hiD hjD
      hkI hlI hiI hjI src2 sq hs2 hsq ζ hζ (2 * r) (2 * r) hr2 hr3 hr2 hr3 u' hud' u hud scoreAt
    refine le_trans (le_of_eq ?_) h
    refine lintegral_congr fun Y => ?_
    ring
  -- bridge terms, root `i`
  have hBi : ∀ sq : Finset (Fin N), (sq \ ext).card ≤ 10 → ∀ (a m : Fin N) (mm : ℕ), (a = i ∨ a = j) →
      (m = k ∨ m = l) →
      ∫⁻ Y, (ENNReal.ofReal (σ (zdMap del Zfix Y (if scoreAt then i else j)) ^ 2) *
            ‖Afield K χ r₀ M δ H (alpha d e) f Zf I₂ (zdMap del Zfix Y) i j t Achoice‖ₑ ^ 2) *
          ((closedBall (0 : Pos d) (2 * r)).indicator 1
              (hitDiff K χ r₀ M δ H (alpha d e) f Zf sq (Sum.inr (Sum.inl ζ)) (zdMap del Zfix Y) i j t u) *
            (closedBall (0 : Pos d) (2 * r)).indicator 1
              (hitDiff K χ r₀ M δ H (alpha d e) f Zf src2 (Sum.inr (Sum.inl ζ)) (zdMap del Zfix Y) k l t u')) *
          (closedBall (0 : Pos d) (2 * (2 : ℝ) ^ (-(mm : ℝ)))).indicator 1
            (hitDiff K χ r₀ M δ H (alpha d e) f Zf (∅ : Finset (Fin N)) (Sum.inl ()) (zdMap del Zfix Y) a m t v)
        ∂densAtN f t N ≤
        ENNReal.ofReal (Cb * ((2 * r) ^ d * (2 * (2 : ℝ) ^ (-(mm : ℝ))) ^ d * (2 * r) ^ d) * ((N : ℝ) ^ (-(1 / 2 : ℝ)) * H ^ (-e)) ^ 2) + Pb :=
    fun sq hsq a m mm ha hm => by
    have h := hbr N hN₂ H M hR t ht b hb ext del hed Zfix I₂ Achoice Ab hAb hI₂D i j k l a m hij.symm hik.symm hil.symm hjk.symm hjl.symm
      hkl.symm ha hm hiE hjE hkE hlE hiD hjD hkD hlD hiI hjI hkI hlI sq src2 hsq hs2 ζ hζ (2 * r) (2 * (2 : ℝ) ^ (-(mm : ℝ))) (2 * r) hr2
      hr3 (hρ2 mm) (hρ3 mm) hr2 hr3 u hub v hv u' hub' scoreAt
    refine le_trans (le_of_eq ?_) h
    refine lintegral_congr fun Y => ?_
    ring
  -- bridge terms, root `k`
  have hBk : ∀ sq : Finset (Fin N), (sq \ ext).card ≤ 10 → ∀ (a m : Fin N) (mm : ℕ), (a = i ∨ a = j) →
      (m = k ∨ m = l) →
      ∫⁻ Y, (ENNReal.ofReal (σ (zdMap del Zfix Y (if scoreAt then k else l)) ^ 2) *
            ‖Afield K χ r₀ M δ H (alpha d e) f Zf I₂ (zdMap del Zfix Y) k l t Achoice‖ₑ ^ 2) *
          ((closedBall (0 : Pos d) (2 * r)).indicator 1
              (hitDiff K χ r₀ M δ H (alpha d e) f Zf sq (Sum.inr (Sum.inl ζ)) (zdMap del Zfix Y) i j t u) *
            (closedBall (0 : Pos d) (2 * r)).indicator 1
              (hitDiff K χ r₀ M δ H (alpha d e) f Zf src2 (Sum.inr (Sum.inl ζ)) (zdMap del Zfix Y) k l t u')) *
          (closedBall (0 : Pos d) (2 * (2 : ℝ) ^ (-(mm : ℝ)))).indicator 1
            (hitDiff K χ r₀ M δ H (alpha d e) f Zf (∅ : Finset (Fin N)) (Sum.inl ()) (zdMap del Zfix Y) a m t v)
        ∂densAtN f t N ≤
        ENNReal.ofReal (Cb * ((2 * r) ^ d * (2 * (2 : ℝ) ^ (-(mm : ℝ))) ^ d * (2 * r) ^ d) * ((N : ℝ) ^ (-(1 / 2 : ℝ)) * H ^ (-e)) ^ 2) + Pb :=
    fun sq hsq a m mm ha hm => by
    have h := hbr N hN₂ H M hR t ht b hb ext del hed Zfix I₂ Achoice Ab hAb hI₂D k l i j m a hkl.symm hik hjk hil hjl hij.symm hm ha hkE
      hlE hiE hjE hkD hlD hiD hjD hkI hlI hiI hjI src2 sq hs2 hsq ζ hζ (2 * r) (2 * (2 : ℝ) ^ (-(mm : ℝ))) (2 * r) hr2 hr3 (hρ2 mm)
      (hρ3 mm) hr2 hr3 u' hub' v hv u hub scoreAt
    refine le_trans (le_of_eq ?_) h
    refine lintegral_congr fun Y => ?_
    rw [ind_hitDiff_swap (∅ : Finset (Fin N)) (Sum.inl () : HitKind) (zdMap del Zfix Y) m a t v
      (2 * (2 : ℝ) ^ (-(mm : ℝ)))]
    ring
  refine le_trans (rem_sum_abstract (densAtN f t N) ({i, j} : Finset (Fin N)) ({k, l} : Finset (Fin N)) R B c
    (fun Y : Config d N => (ENNReal.ofReal (σ (zdMap del Zfix Y (if scoreAt then i else j)) ^ 2) *
            ‖Afield K χ r₀ M δ H (alpha d e) f Zf I₂ (zdMap del Zfix Y) i j t Achoice‖ₑ ^ 2))
    (fun Y : Config d N => (ENNReal.ofReal (σ (zdMap del Zfix Y (if scoreAt then k else l)) ^ 2) *
            ‖Afield K χ r₀ M δ H (alpha d e) f Zf I₂ (zdMap del Zfix Y) k l t Achoice‖ₑ ^ 2))
    (fun Y : Config d N => (closedBall (0 : Pos d) (2 * r)).indicator (1 : Pos d → ℝ≥0∞)
      (hitDiff K χ r₀ M δ H (alpha d e) f Zf src (Sum.inr (Sum.inl ζ)) (zdMap del Zfix Y) i j t u))
    (fun Y : Config d N => (closedBall (0 : Pos d) (2 * r)).indicator (1 : Pos d → ℝ≥0∞)
      (hitDiff K χ r₀ M δ H (alpha d e) f Zf src' (Sum.inr (Sum.inl ζ)) (zdMap del Zfix Y) i j t u))
    (fun Y : Config d N => (closedBall (0 : Pos d) (2 * r)).indicator (1 : Pos d → ℝ≥0∞)
      (hitDiff K χ r₀ M δ H (alpha d e) f Zf src2 (Sum.inr (Sum.inl ζ)) (zdMap del Zfix Y) k l t u'))
    (fun a m mm (Y : Config d N) => (closedBall (0 : Pos d) (2 * (2 : ℝ) ^ (-(mm : ℝ)))).indicator
      (1 : Pos d → ℝ≥0∞)
      (hitDiff K χ r₀ M δ H (alpha d e) f Zf (∅ : Finset (Fin N)) (Sum.inl ()) (zdMap del Zfix Y) a m t v))
    ((hσY (if scoreAt then i else j)).mul (hAw i j)) ((hσY (if scoreAt then k else l)).mul (hAw k l)) (hpos src i j u hu) (hpos src' i j u hu) (hpos src2 k l u' hu')
    (fun a m mm => hinl a m mm)
    (ENNReal.ofReal (Cd * ((2 * r) ^ d * (2 * r) ^ d) * ((N : ℝ) ^ (-(1 / 2 : ℝ)) * H ^ (-e)) ^ 2) + Pb)
    (fun mm => ENNReal.ofReal (Cb * ((2 * r) ^ d * (2 * (2 : ℝ) ^ (-(mm : ℝ))) ^ d * (2 * r) ^ d) * ((N : ℝ) ^ (-(1 / 2 : ℝ)) * H ^ (-e)) ^ 2) + Pb)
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

#print axioms q_rem_fixed_pi

end Regular

end KineticRiesz.Impl.LaneC.PropGradientAux
