module

public import KineticRiesz.Impl.LaneC.PropGradientRemoveF
public import KineticRiesz.Impl.LaneC.PropGradientRemoveE

/-!
# prop:gradient, node G6e (part 9): the integrated removal term for two disjoint pairs (`Zdel` form)

Author B. The pointwise majorant of `rem_pointwise` is integrated against `f_t^{⊗N} ∘ Zdel`: Tonelli in `(Y, u, u', v)` through the measurable
versions of the hit indicators (`hitPos_meas_version`, `hitInl_meas_version`; three time integrals over `(u₀, t]`), then the fixed-time bound `rem_fixed_pi`.
All constants are independent of `N, H, M, t, b, r, h, u₀` (source l.2552-2585).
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
    {r₀ : ℝ} (hr₀ : 0 < r₀)

include hd hs hK2 hKb hr hχ hw hf₀ hsol hZ hr₀ in
/-- **G6e-8 (integrated removal term, raw form).** -/
theorem rem_term_pi_raw (hd35 : 3 ≤ d ∧ d ≤ 5) (hr₀d : ∃ n₀ : ℕ, r₀ = (2 : ℝ) ^ (-(n₀ : ℝ)))
    {e κ K₀ : ℝ} (hκ : 0 < κ) (hαs : 1 + s ≤ alpha d e) {a₀ : Phase d → ℝ} {C₀ : ℝ}
    (ha₀ : KineticRiesz.Impl.LaneB.Vacuum.IsLengthWitness w f₀ a₀ C₀)
    (hT : ENNReal.ofReal T < vlasovTStar K w f₀) {ψ : ℝ → ℝ} (hψ : IsScoreCutoff ψ)
    (δ : ℝ) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    ∃ Cσ₁ CL Cσ₂ Cq B A Cd Cb : ℝ, 0 ≤ Cσ₁ ∧ 0 ≤ CL ∧ 0 ≤ Cσ₂ ∧ 0 ≤ Cq ∧ 0 ≤ B ∧ 0 ≤ A ∧ 0 ≤ Cd ∧ 0 ≤ Cb ∧
      ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∀ H M : ℝ, ShiftRegime d e κ K₀ r₀ δ N H M →
      ∀ n : ℕ, (∀ m : ℕ, n ≤ m → (2 : ℝ) ^ (-(m : ℝ)) < M) →
      ∀ t ∈ Icc (0 : ℝ) T, ∀ b : ℝ, 0 < b → ∀ ext : Finset (Fin N),
      ∀ del : Finset (Fin N), (∀ k ∈ ext, k ∉ del) → ∀ Zfix : Config d N,
      ∀ i j k l : Fin N, i ≠ j → k ≠ l → i ≠ k → i ≠ l → j ≠ k → j ≠ l →
      i ∉ ext → j ∉ ext → k ∉ ext → l ∉ ext → i ∉ del → j ∉ del → k ∉ del → l ∉ del →
      ∀ src src2 : Finset (Fin N), (src \ ext).card ≤ 10 → (src2 \ ext).card ≤ 10 →
      ∀ r : ℝ, 0 < r → r ≤ 1 / 2 → ∀ h : ℝ, 0 < h → ∀ ξ : ℝ → ℝ, Measurable ξ → (∀ u, |ξ u| ≤ 1) →
      ∀ u₀ : ℝ, max (t - H) 0 ≤ u₀ → u₀ ≤ t →
      ∫⁻ Y, ENNReal.ofReal |tPair K χ ψ r₀ M δ H (alpha d e) r b h u₀ t f a₀ Zf src ξ (zdMap del Zfix Y) i j -
            tPair K χ ψ r₀ M δ H (alpha d e) r b h u₀ t f a₀ Zf (src \ {k, l}) ξ (zdMap del Zfix Y) i j| *
          ENNReal.ofReal |tPair K χ ψ r₀ M δ H (alpha d e) r b h u₀ t f a₀ Zf src2 ξ (zdMap del Zfix Y) k l|
        ∂densAtN f t N ≤
      ENNReal.ofReal ((((N : ℝ) - 1)⁻¹ * h⁻¹ * (Cσ₁ * (CL * r ^ (-(2 + s))))) *
          (((N : ℝ) - 1)⁻¹ * h⁻¹ * (Cσ₂ * (CK * 2 ^ (1 + s) * r ^ (-(1 + s)))))) *
        ENNReal.ofReal (Cq * (t - u₀) * ((N : ℝ) - 1)⁻¹) *
        (ENNReal.ofReal (t - u₀) ^ 3 * (4 * ((2 * 2 : ℝ≥0∞) *
          ((ENNReal.ofReal (Cd * ((2 * r) ^ d * (2 * r) ^ d)) +
              ENNReal.ofReal (b⁻¹ ^ 2) * densAtN f t N {Y | ¬ GoodEvent 1 e r₀ δ H M Zf t ext Y}) *
              ENNReal.ofReal B +
            ∑ mm ∈ (Finset.range n).filter
                (fun mm : ℕ => M ≤ (2 : ℝ) ^ (-(mm : ℝ)) ∧ (2 : ℝ) ^ (-(mm : ℝ)) ≤ r₀),
              ENNReal.ofReal (A * ((2 : ℝ) ^ (-(mm : ℝ))) ^ (-(alpha d e))) *
                (ENNReal.ofReal (Cb * ((2 * r) ^ d * (2 * (2 : ℝ) ^ (-(mm : ℝ))) ^ d * (2 * r) ^ d)) +
                  ENNReal.ofReal (b⁻¹ ^ 2) *
                    densAtN f t N {Y | ¬ GoodEvent 1 e r₀ δ H M Zf t ext Y}))))) := by
  obtain ⟨Cσ₁, CL, Cσ₂, Cq, B, A, hCσ₁, hCL, hCσ₂, hCq, hB, hA, hpt⟩ :=
    rem_pointwise hd hs hK2 hKb hr hχ hw hf₀ hsol hZ hr₀ ha₀ hT hψ hαs
  obtain ⟨Cd, Cb, hCd, hCb, N₀, hfix⟩ := rem_fixed_pi hd hs hK2 hKb hr hχ hw hf₀ hsol hZ hr₀ hd35 hr₀d hκ hαs
    ha₀ hT δ hδ0 hδ1
  refine ⟨Cσ₁, CL, Cσ₂, Cq, B, A, Cd, Cb, hCσ₁, hCL, hCσ₂, hCq, hB, hA, hCd, hCb, N₀, fun N hN H M hR n hn t ht b
    hb ext del hed Zfix i j k l hij hkl hik hil hjk hjl hiE hjE hkE hlE hiD hjD hkD hlD src src2 hs1 hs2 r hrp hr1
    h hh ξ hξm hξ u₀ hu₀ hu₀t => ?_⟩
  have hM : 0 < M := shiftRegime_M_pos hR
  have hu₀0 : 0 ≤ u₀ := (le_max_right _ _).trans hu₀
  have := isProbabilityMeasure_densAt hf₀ hsol ht
  have hSF : SFinite (densAtN f t N) := by unfold densAtN; infer_instance
  set W : Set ℝ := Ioc u₀ t with hWd
  have hW : ∀ x ∈ W, x ∈ Icc (max (t - H) 0) t := fun x hx => ⟨hu₀.trans hx.1.le, hx.2⟩
  have hW0 : ∀ x ∈ W, x ∈ Icc (0 : ℝ) T := fun x hx =>
    ⟨(le_max_right _ _).trans (hW x hx).1, hx.2.trans ht.2⟩
  have hs1' : ((src \ {k, l}) \ ext).card ≤ 10 := by
    refine le_trans (Finset.card_le_card ?_) hs1
    intro x hx
    simp only [Finset.mem_sdiff] at hx ⊢
    exact ⟨hx.1.1, hx.2⟩
  set R : Finset ℕ := (Finset.range n).filter
    (fun mm : ℕ => M ≤ (2 : ℝ) ^ (-(mm : ℝ)) ∧ (2 : ℝ) ^ (-(mm : ℝ)) ≤ r₀) with hRd
  set Pb : ℝ≥0∞ := ENNReal.ofReal (b⁻¹ ^ 2) * densAtN f t N {Y | ¬ GoodEvent 1 e r₀ δ H M Zf t ext Y} with hPb
  -- measurable versions
  obtain ⟨G₁, hG₁m, hG₁⟩ := hitPos_meas_version hd hs hK2 hKb hr hχ hw hf₀ hsol hZ hr₀ hM δ H (alpha d e) (2 * r)
    src i j ht
  obtain ⟨G₁', hG₁'m, hG₁'⟩ := hitPos_meas_version hd hs hK2 hKb hr hχ hw hf₀ hsol hZ hr₀ hM δ H (alpha d e) (2 * r)
    (src \ {k, l}) i j ht
  obtain ⟨G₂, hG₂m, hG₂⟩ := hitPos_meas_version hd hs hK2 hKb hr hχ hw hf₀ hsol hZ hr₀ hM δ H (alpha d e) (2 * r)
    src2 k l ht
  have hver : ∀ (a m : Fin N) (mm : ℕ), ∃ G : ℝ × Config d N → ℝ≥0∞, Measurable G ∧ ∀ (v : ℝ) (Y : Config d N),
      (closedBall (0 : Pos d) (2 * (2 : ℝ) ^ (-(mm : ℝ)))).indicator (1 : Pos d → ℝ≥0∞)
        (hitDiff K χ r₀ M δ H (alpha d e) f Zf (∅ : Finset (Fin N)) (Sum.inl ()) Y a m t v) = G (v, Y) :=
    fun a m mm => hitInl_meas_version hd hs hK2 hKb hr hw hsol hZ δ H (alpha d e) (2 * (2 : ℝ) ^ (-(mm : ℝ)))
      (∅ : Finset (Fin N)) a m t
  choose Gb hGbm hGb using hver
  obtain ⟨CG, LG, hG⟩ := KineticRiesz.Impl.LaneB.Vacuum.glaeser hd hK2 hs hKb hr hw hf₀ ha₀ hT hsol hZ
  obtain ⟨hLa, -⟩ := hG t ht
  set σ : Phase d → ℝ := fun z => KineticRiesz.Impl.LaneB.Vacuum.regSigma b (aAt a₀ Zf t) z with hσd
  have hσm : Measurable σ := by
    simp only [hσd, KineticRiesz.Impl.LaneB.Vacuum.regSigma]
    exact (hLa.continuous.measurable.add_const b).inv
  have hzd : Measurable (zdMap del Zfix : Config d N → Config d N) := measurable_zdMap del Zfix
  obtain ⟨Fv, hFv⟩ : ∃ Fv : Config d N → ℝ → ℝ → ℝ → ℝ≥0∞, ∀ Y u u' v, Fv Y u u' v =
      (ENNReal.ofReal (σ (zdMap del Zfix Y i) ^ 2) + ENNReal.ofReal (σ (zdMap del Zfix Y k) ^ 2)) *
        ((G₁ (u, zdMap del Zfix Y) + G₁' (u, zdMap del Zfix Y)) * G₂ (u', zdMap del Zfix Y) *
          ∑ a ∈ ({i, j} : Finset (Fin N)), ∑ m ∈ ({k, l} : Finset (Fin N)),
            (ENNReal.ofReal B + ∑ mm ∈ R, ENNReal.ofReal (A * ((2 : ℝ) ^ (-(mm : ℝ))) ^ (-(alpha d e))) *
              Gb a m mm (v, zdMap del Zfix Y))) := ⟨_, fun _ _ _ _ => rfl⟩
  have hY : Measurable fun q : ((Config d N × ℝ) × ℝ) × ℝ => zdMap del Zfix q.1.1.1 :=
    hzd.comp (measurable_fst.comp (measurable_fst.comp measurable_fst))
  have hu : Measurable fun q : ((Config d N × ℝ) × ℝ) × ℝ => q.1.1.2 :=
    measurable_snd.comp (measurable_fst.comp measurable_fst)
  have hu' : Measurable fun q : ((Config d N × ℝ) × ℝ) × ℝ => q.1.2 := measurable_snd.comp measurable_fst
  have hv : Measurable fun q : ((Config d N × ℝ) × ℝ) × ℝ => q.2 := measurable_snd
  have hσq : ∀ q' : Fin N, Measurable fun q : ((Config d N × ℝ) × ℝ) × ℝ =>
      ENNReal.ofReal (σ (zdMap del Zfix q.1.1.1 q') ^ 2) := fun q' =>
    ENNReal.measurable_ofReal.comp ((hσm.comp ((measurable_pi_apply q').comp hY)).pow_const 2)
  have hF : Measurable fun q : ((Config d N × ℝ) × ℝ) × ℝ => Fv q.1.1.1 q.1.1.2 q.1.2 q.2 := by
    simp only [hFv]
    exact ((hσq i).add (hσq k)).mul
      ((((hG₁m.comp (hu.prodMk hY)).add (hG₁'m.comp (hu.prodMk hY))).mul (hG₂m.comp (hu'.prodMk hY))).mul
        (Finset.measurable_sum _ fun a _ => Finset.measurable_sum _ fun m _ => measurable_const.add
          (Finset.measurable_sum _ fun mm _ => measurable_const.mul ((hGbm a m mm).comp (hv.prodMk hY)))))
  -- the constant in front
  set K1 : ℝ≥0∞ := ENNReal.ofReal ((((N : ℝ) - 1)⁻¹ * h⁻¹ * (Cσ₁ * (CL * r ^ (-(2 + s))))) *
          (((N : ℝ) - 1)⁻¹ * h⁻¹ * (Cσ₂ * (CK * 2 ^ (1 + s) * r ^ (-(1 + s)))))) *
        ENNReal.ofReal (Cq * (t - u₀) * ((N : ℝ) - 1)⁻¹) with hK1
  have hK1t : K1 ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
  -- pointwise bound by the measurable version
  have hptY : ∀ Y : Config d N,
      ENNReal.ofReal |tPair K χ ψ r₀ M δ H (alpha d e) r b h u₀ t f a₀ Zf src ξ (zdMap del Zfix Y) i j -
            tPair K χ ψ r₀ M δ H (alpha d e) r b h u₀ t f a₀ Zf (src \ {k, l}) ξ (zdMap del Zfix Y) i j| *
          ENNReal.ofReal |tPair K χ ψ r₀ M δ H (alpha d e) r b h u₀ t f a₀ Zf src2 ξ (zdMap del Zfix Y) k l| ≤
        K1 * ∫⁻ u in W, ∫⁻ u' in W, ∫⁻ v in W, Fv Y u u' v := by
    intro Y
    refine (hpt M hM κ K₀ δ H N hR n hn r b h u₀ t src src2 ξ (zdMap del Zfix Y) i j k l hij hrp hr1 hb hh hξm hξ
      ht hu₀0 hu₀t).trans ?_
    refine le_of_eq ?_
    congr 1
    refine setLIntegral_congr_fun measurableSet_Ioc fun u hu => ?_
    refine setLIntegral_congr_fun measurableSet_Ioc fun u' hu' => ?_
    refine setLIntegral_congr_fun measurableSet_Ioc fun v hv => ?_
    rw [hFv]
    simp only [hG₁ u (hW0 u hu), hG₁' u (hW0 u hu), hG₂ u' (hW0 u' hu'), hGb]
    try rfl
  -- Tonelli
  have hswap : ∫⁻ Y, (∫⁻ u in W, ∫⁻ u' in W, ∫⁻ v in W, Fv Y u u' v) ∂densAtN f t N =
      ∫⁻ u in W, ∫⁻ u' in W, ∫⁻ v in W, (∫⁻ Y, Fv Y u u' v ∂densAtN f t N) :=
    lintegral_swap_three (densAtN f t N) (volume.restrict W) Fv hF
  -- the fixed-time bound
  set bound : ℝ≥0∞ := 4 * ((2 * 2 : ℝ≥0∞) *
          ((ENNReal.ofReal (Cd * ((2 * r) ^ d * (2 * r) ^ d)) + Pb) * ENNReal.ofReal B +
            ∑ mm ∈ R, ENNReal.ofReal (A * ((2 : ℝ) ^ (-(mm : ℝ))) ^ (-(alpha d e))) *
              (ENNReal.ofReal (Cb * ((2 * r) ^ d * (2 * (2 : ℝ) ^ (-(mm : ℝ))) ^ d * (2 * r) ^ d)) + Pb))) with hbound
  have hfixed : ∀ u ∈ W, ∀ u' ∈ W, ∀ v ∈ W, ∫⁻ Y, Fv Y u u' v ∂densAtN f t N ≤ bound := by
    intro u hu u' hu' v hv
    have h0 := hfix N hN H M hR t ht b hb ext del hed Zfix i j k l hij hkl hik hil hjk hjl hiE hjE hkE hlE hiD hjD
      hkD hlD src (src \ {k, l}) src2 hs1 hs1' hs2 r hrp hr1 u (hW u hu) u' (hW u' hu') v (hW v hv) R
      (ENNReal.ofReal B) (fun mm => ENNReal.ofReal (A * ((2 : ℝ) ^ (-(mm : ℝ))) ^ (-(alpha d e))))
    refine le_trans (le_of_eq ?_) h0
    refine lintegral_congr fun Y => ?_
    rw [hFv]
    simp only [hG₁ u (hW0 u hu), hG₁' u (hW0 u hu), hG₂ u' (hW0 u' hu'), hGb]
    try rfl
  have hconst : ∫⁻ u in W, ∫⁻ u' in W, ∫⁻ v in W, bound = ENNReal.ofReal (t - u₀) ^ 3 * bound := by
    simp only [setLIntegral_const, hWd, Real.volume_Ioc]
    ring
  calc _ ≤ ∫⁻ Y, K1 * (∫⁻ u in W, ∫⁻ u' in W, ∫⁻ v in W, Fv Y u u' v) ∂densAtN f t N := lintegral_mono hptY
    _ = K1 * ∫⁻ Y, (∫⁻ u in W, ∫⁻ u' in W, ∫⁻ v in W, Fv Y u u' v) ∂densAtN f t N :=
        lintegral_const_mul' _ _ hK1t
    _ = K1 * ∫⁻ u in W, ∫⁻ u' in W, ∫⁻ v in W, (∫⁻ Y, Fv Y u u' v ∂densAtN f t N) := by rw [hswap]
    _ ≤ K1 * ∫⁻ u in W, ∫⁻ u' in W, ∫⁻ v in W, bound := by
        refine mul_le_mul' le_rfl (setLIntegral_mono' measurableSet_Ioc fun u hu => ?_)
        refine setLIntegral_mono' measurableSet_Ioc fun u' hu' => ?_
        exact setLIntegral_mono' measurableSet_Ioc fun v hv => hfixed u hu u' hu' v hv
    _ = K1 * (ENNReal.ofReal (t - u₀) ^ 3 * bound) := by rw [hconst]

end Regular

end KineticRiesz.Impl.LaneC.PropGradientAux
