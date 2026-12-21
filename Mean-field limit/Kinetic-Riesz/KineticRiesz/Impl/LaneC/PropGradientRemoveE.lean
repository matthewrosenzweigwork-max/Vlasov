module

public import KineticRiesz.Impl.LaneC.PropGradientRemoveD
public import KineticRiesz.Impl.LaneC.PropGradientRemoveSum

/-!
# prop:gradient, node G6e (part 7): the removal integrand at fixed times (`Zdel` form)

Author B. For fixed times `u, u', w` the integrand of the removal estimate is
`(σ_i² + σ_k²) ((1_before + 1_after) 1_{kl} Σ_{a ∈ {i,j}} Σ_{m ∈ {k,l}} (B + Σ_mm c_mm 1_{|hit_{am}(w)| ≤ 2·2^{-mm}}))`;
its integral against `f_t^{⊗N} ∘ Zdel` is bounded by `16 (D₀ B + Σ_mm c_mm D_mm)` from the disconnected estimate (`disj_pi_zd_nat`,
`D₀ = C (2r)^{2d} + b⁻² P(bad)`) and the bridge estimate (`bridge_pi_zd`, `D_mm = C (2r)^{2d} (2·2^{-mm})^d + b⁻² P(bad)`).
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
    {r₀ M : ℝ} (hr₀ : 0 < r₀) (hM : 0 < M)

include hd hs hK2 hKb hr hχ hw hf₀ hsol hZ hr₀ in
/-- **G6e-6 (removal integrand at fixed times).** -/
theorem rem_fixed_pi (hd35 : 3 ≤ d ∧ d ≤ 5) (hr₀d : ∃ n₀ : ℕ, r₀ = (2 : ℝ) ^ (-(n₀ : ℝ)))
    {e κ K₀ : ℝ} (hκ : 0 < κ) (hαs : 1 + s ≤ alpha d e) {a₀ : Phase d → ℝ} {C₀ : ℝ}
    (ha₀ : KineticRiesz.Impl.LaneB.Vacuum.IsLengthWitness w f₀ a₀ C₀)
    (hT : ENNReal.ofReal T < vlasovTStar K w f₀) (δ : ℝ) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    ∃ Cd Cb : ℝ, 0 ≤ Cd ∧ 0 ≤ Cb ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∀ H M : ℝ, ShiftRegime d e κ K₀ r₀ δ N H M →
      ∀ t ∈ Icc (0 : ℝ) T, ∀ b : ℝ, 0 < b → ∀ ext : Finset (Fin N),
      ∀ del : Finset (Fin N), (∀ k ∈ ext, k ∉ del) → ∀ Zfix : Config d N,
      ∀ i j k l : Fin N, i ≠ j → k ≠ l → i ≠ k → i ≠ l → j ≠ k → j ≠ l →
      i ∉ ext → j ∉ ext → k ∉ ext → l ∉ ext → i ∉ del → j ∉ del → k ∉ del → l ∉ del →
      ∀ src src' src2 : Finset (Fin N), (src \ ext).card ≤ 10 → (src' \ ext).card ≤ 10 → (src2 \ ext).card ≤ 10 →
      ∀ r : ℝ, 0 < r → r ≤ 1 / 2 →
      ∀ u ∈ Icc (max (t - H) 0) t, ∀ u' ∈ Icc (max (t - H) 0) t, ∀ v ∈ Icc (max (t - H) 0) t,
      ∀ (R : Finset ℕ) (B : ℝ≥0∞) (c : ℕ → ℝ≥0∞),
      ∫⁻ Y, (ENNReal.ofReal (KineticRiesz.Impl.LaneB.Vacuum.regSigma b (aAt a₀ Zf t) (zdMap del Zfix Y i) ^ 2) +
            ENNReal.ofReal (KineticRiesz.Impl.LaneB.Vacuum.regSigma b (aAt a₀ Zf t) (zdMap del Zfix Y k) ^ 2)) *
          (((closedBall (0 : Pos d) (2 * r)).indicator 1
                (hitDiff K χ r₀ M δ H (alpha d e) f Zf src (Sum.inr (Sum.inr ())) (zdMap del Zfix Y) i j t u) +
              (closedBall (0 : Pos d) (2 * r)).indicator 1
                (hitDiff K χ r₀ M δ H (alpha d e) f Zf src' (Sum.inr (Sum.inr ())) (zdMap del Zfix Y) i j t u)) *
            (closedBall (0 : Pos d) (2 * r)).indicator 1
              (hitDiff K χ r₀ M δ H (alpha d e) f Zf src2 (Sum.inr (Sum.inr ())) (zdMap del Zfix Y) k l t u') *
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
  obtain ⟨Cd, hCd, N₁, hdis⟩ := disj_pi_zd_nat hd hs hK2 hKb hr hχ hw hf₀ hsol hZ hr₀ hd35 hr₀d hκ hαs ha₀ hT δ hδ0 hδ1
  obtain ⟨Cb, hCb, N₂, hbr⟩ := bridge_pi_zd hd hs hK2 hKb hr hχ hw hf₀ hsol hZ hr₀ hd35 hr₀d hκ hαs ha₀ hT δ hδ0 hδ1
  refine ⟨Cd, Cb, hCd, hCb, max N₁ N₂, fun N hN H M hR t ht b hb ext del hed Zfix i j k l hij hkl hik hil hjk hjl
    hiE hjE hkE hlE hiD hjD hkD hlD src src' src2 hs1 hs1' hs2 r hrp hr1 u hu u' hu' v hv R B c => ?_⟩
  have hN₁ : N₁ ≤ N := (le_max_left _ _).trans hN
  have hN₂ : N₂ ≤ N := (le_max_right _ _).trans hN
  have := isProbabilityMeasure_densAt hf₀ hsol ht
  have hwin : ∀ x ∈ Icc (max (t - H) 0) t, x ∈ Icc (0 : ℝ) T := fun x hx =>
    ⟨(le_max_right _ _).trans hx.1, hx.2.trans ht.2⟩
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
  have hpos : ∀ (sr : Finset (Fin N)) (p q : Fin N) (x : ℝ), x ∈ Icc (max (t - H) 0) t →
      Measurable fun Y : Config d N => (closedBall (0 : Pos d) (2 * r)).indicator (1 : Pos d → ℝ≥0∞)
        (hitDiff K χ r₀ M δ H (alpha d e) f Zf sr (Sum.inr (Sum.inr ())) (zdMap del Zfix Y) p q t x) :=
    fun sr p q x hx =>
      (measurable_hitPos hd hs hK2 hKb hr hχ hw hf₀ hsol hZ hr₀ hM δ H (alpha d e) (2 * r) sr p q ht
        (hwin x hx)).comp hzd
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
              (hitDiff K χ r₀ M δ H (alpha d e) f Zf sq (Sum.inr (Sum.inr ())) (zdMap del Zfix Y) i j t u) *
            (closedBall (0 : Pos d) (2 * r)).indicator 1
              (hitDiff K χ r₀ M δ H (alpha d e) f Zf src2 (Sum.inr (Sum.inr ())) (zdMap del Zfix Y) k l t u'))
        ∂densAtN f t N ≤ ENNReal.ofReal (Cd * ((2 * r) ^ d * (2 * r) ^ d)) + Pb := fun sq hsq =>
    hdis N hN₁ H M hR t ht b hb ext del hed Zfix i j k l hik.symm hij.symm hjk hil.symm hkl.symm hjl.symm hiE hkE hjE
      hlE hiD hkD hjD hlD sq src2 hsq hs2 (2 * r) (2 * r) hr2 hr3 hr2 hr3 u hu u' hu'
  -- disconnected terms, root `k`
  have hD₀k : ∀ sq : Finset (Fin N), (sq \ ext).card ≤ 10 →
      ∫⁻ Y, ENNReal.ofReal (σ (zdMap del Zfix Y k) ^ 2) *
          ((closedBall (0 : Pos d) (2 * r)).indicator 1
              (hitDiff K χ r₀ M δ H (alpha d e) f Zf sq (Sum.inr (Sum.inr ())) (zdMap del Zfix Y) i j t u) *
            (closedBall (0 : Pos d) (2 * r)).indicator 1
              (hitDiff K χ r₀ M δ H (alpha d e) f Zf src2 (Sum.inr (Sum.inr ())) (zdMap del Zfix Y) k l t u'))
        ∂densAtN f t N ≤ ENNReal.ofReal (Cd * ((2 * r) ^ d * (2 * r) ^ d)) + Pb := fun sq hsq => by
    have h := hdis N hN₁ H M hR t ht b hb ext del hed Zfix k l i j hik hkl.symm hil.symm hjk hij.symm hjl hkE hiE hlE
      hjE hkD hiD hlD hjD src2 sq hs2 hsq (2 * r) (2 * r) hr2 hr3 hr2 hr3 u' hu' u hu
    refine le_trans (le_of_eq ?_) h
    refine lintegral_congr fun Y => ?_
    ring
  -- bridge terms, root `i`
  have hBi : ∀ sq : Finset (Fin N), (sq \ ext).card ≤ 10 → ∀ (a m : Fin N) (mm : ℕ), (a = i ∨ a = j) →
      (m = k ∨ m = l) →
      ∫⁻ Y, ENNReal.ofReal (σ (zdMap del Zfix Y i) ^ 2) *
          ((closedBall (0 : Pos d) (2 * r)).indicator 1
              (hitDiff K χ r₀ M δ H (alpha d e) f Zf sq (Sum.inr (Sum.inr ())) (zdMap del Zfix Y) i j t u) *
            (closedBall (0 : Pos d) (2 * r)).indicator 1
              (hitDiff K χ r₀ M δ H (alpha d e) f Zf src2 (Sum.inr (Sum.inr ())) (zdMap del Zfix Y) k l t u')) *
          (closedBall (0 : Pos d) (2 * (2 : ℝ) ^ (-(mm : ℝ)))).indicator 1
            (hitDiff K χ r₀ M δ H (alpha d e) f Zf (∅ : Finset (Fin N)) (Sum.inl ()) (zdMap del Zfix Y) a m t v)
        ∂densAtN f t N ≤
        ENNReal.ofReal (Cb * ((2 * r) ^ d * (2 * (2 : ℝ) ^ (-(mm : ℝ))) ^ d * (2 * r) ^ d)) + Pb :=
    fun sq hsq a m mm ha hm => by
    have h := hbr N hN₂ H M hR t ht b hb ext del hed Zfix i j k l a m hij.symm hik.symm hil.symm hjk.symm hjl.symm
      hkl.symm ha hm hiE hjE hkE hlE hiD hjD hkD hlD sq src2 hsq hs2 (2 * r) (2 * (2 : ℝ) ^ (-(mm : ℝ))) (2 * r) hr2
      hr3 (hρ2 mm) (hρ3 mm) hr2 hr3 u hu v hv u' hu'
    refine le_trans (le_of_eq ?_) h
    refine lintegral_congr fun Y => ?_
    ring
  -- bridge terms, root `k`
  have hBk : ∀ sq : Finset (Fin N), (sq \ ext).card ≤ 10 → ∀ (a m : Fin N) (mm : ℕ), (a = i ∨ a = j) →
      (m = k ∨ m = l) →
      ∫⁻ Y, ENNReal.ofReal (σ (zdMap del Zfix Y k) ^ 2) *
          ((closedBall (0 : Pos d) (2 * r)).indicator 1
              (hitDiff K χ r₀ M δ H (alpha d e) f Zf sq (Sum.inr (Sum.inr ())) (zdMap del Zfix Y) i j t u) *
            (closedBall (0 : Pos d) (2 * r)).indicator 1
              (hitDiff K χ r₀ M δ H (alpha d e) f Zf src2 (Sum.inr (Sum.inr ())) (zdMap del Zfix Y) k l t u')) *
          (closedBall (0 : Pos d) (2 * (2 : ℝ) ^ (-(mm : ℝ)))).indicator 1
            (hitDiff K χ r₀ M δ H (alpha d e) f Zf (∅ : Finset (Fin N)) (Sum.inl ()) (zdMap del Zfix Y) a m t v)
        ∂densAtN f t N ≤
        ENNReal.ofReal (Cb * ((2 * r) ^ d * (2 * (2 : ℝ) ^ (-(mm : ℝ))) ^ d * (2 * r) ^ d)) + Pb :=
    fun sq hsq a m mm ha hm => by
    have h := hbr N hN₂ H M hR t ht b hb ext del hed Zfix k l i j m a hkl.symm hik hjk hil hjl hij.symm hm ha hkE
      hlE hiE hjE hkD hlD hiD hjD src2 sq hs2 hsq (2 * r) (2 * (2 : ℝ) ^ (-(mm : ℝ))) (2 * r) hr2 hr3 (hρ2 mm)
      (hρ3 mm) hr2 hr3 u' hu' v hv u hu
    refine le_trans (le_of_eq ?_) h
    refine lintegral_congr fun Y => ?_
    rw [ind_hitDiff_swap (∅ : Finset (Fin N)) (Sum.inl () : HitKind) (zdMap del Zfix Y) m a t v
      (2 * (2 : ℝ) ^ (-(mm : ℝ)))]
    ring
  refine le_trans (rem_sum_abstract (densAtN f t N) ({i, j} : Finset (Fin N)) ({k, l} : Finset (Fin N)) R B c
    (fun Y : Config d N => ENNReal.ofReal (σ (zdMap del Zfix Y i) ^ 2))
    (fun Y : Config d N => ENNReal.ofReal (σ (zdMap del Zfix Y k) ^ 2))
    (fun Y : Config d N => (closedBall (0 : Pos d) (2 * r)).indicator (1 : Pos d → ℝ≥0∞)
      (hitDiff K χ r₀ M δ H (alpha d e) f Zf src (Sum.inr (Sum.inr ())) (zdMap del Zfix Y) i j t u))
    (fun Y : Config d N => (closedBall (0 : Pos d) (2 * r)).indicator (1 : Pos d → ℝ≥0∞)
      (hitDiff K χ r₀ M δ H (alpha d e) f Zf src' (Sum.inr (Sum.inr ())) (zdMap del Zfix Y) i j t u))
    (fun Y : Config d N => (closedBall (0 : Pos d) (2 * r)).indicator (1 : Pos d → ℝ≥0∞)
      (hitDiff K χ r₀ M δ H (alpha d e) f Zf src2 (Sum.inr (Sum.inr ())) (zdMap del Zfix Y) k l t u'))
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

end Regular

end KineticRiesz.Impl.LaneC.PropGradientAux
