module
public import KineticRiesz.Pro.GradSixMajorant
public import KineticRiesz.Pro.GradSixFixed

/-! # G6-Q. The integrated estimate before summation of the scales.

Use separate measures on the windows of the first two hits and the
unshifted joining edge. This extends the Tonelli argument of
PropGradientRemoveSum and PropGradientRemoveG.
-/

set_option autoImplicit false

public section
noncomputable section

namespace KineticRiesz.Impl.LaneC.PropGradientAux

open MeasureTheory Set Metric KineticRiesz KineticRiesz.LaneC.Sec2 KineticRiesz.Exponents
open KineticRiesz.Impl.LaneC.ShiftsAux KineticRiesz.Impl.LaneC.LemFieldderAux KineticRiesz.Impl.LaneM.Grad
open scoped ENNReal NNReal

theorem lintegral_swap_windows {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [SFinite μ] (ν ν₃ : Measure ℝ)
    [SFinite ν] [SFinite ν₃] (F : Ω → ℝ → ℝ → ℝ → ℝ≥0∞)
    (hF : Measurable fun q : ((Ω × ℝ) × ℝ) × ℝ => F q.1.1.1 q.1.1.2 q.1.2 q.2) :
    ∫⁻ Y, ∫⁻ u, ∫⁻ u', ∫⁻ v, F Y u u' v ∂ν₃ ∂ν ∂ν ∂μ =
      ∫⁻ u, ∫⁻ u', ∫⁻ v, ∫⁻ Y, F Y u u' v ∂μ ∂ν₃ ∂ν ∂ν := by
  -- measurability of the partial integrals
  have h1 : Measurable fun q : (Ω × ℝ) × ℝ => ∫⁻ v, F q.1.1 q.1.2 q.2 v ∂ν₃ :=
    hF.lintegral_prod_right'
  have h2 : Measurable fun q : Ω × ℝ => ∫⁻ u', ∫⁻ v, F q.1 q.2 u' v ∂ν₃ ∂ν := h1.lintegral_prod_right'
  have e1 : ∫⁻ Y, ∫⁻ u, ∫⁻ u', ∫⁻ v, F Y u u' v ∂ν₃ ∂ν ∂ν ∂μ =
      ∫⁻ u, ∫⁻ Y, ∫⁻ u', ∫⁻ v, F Y u u' v ∂ν₃ ∂ν ∂μ ∂ν :=
    lintegral_lintegral_swap h2.aemeasurable
  rw [e1]
  refine lintegral_congr fun u => ?_
  have h1u : Measurable fun q : Ω × ℝ => ∫⁻ v, F q.1 u q.2 v ∂ν₃ :=
    h1.comp ((measurable_fst.prodMk measurable_const).prodMk measurable_snd)
  have e2 : ∫⁻ Y, ∫⁻ u', ∫⁻ v, F Y u u' v ∂ν₃ ∂ν ∂μ = ∫⁻ u', ∫⁻ Y, ∫⁻ v, F Y u u' v ∂ν₃ ∂μ ∂ν :=
    lintegral_lintegral_swap h1u.aemeasurable
  rw [e2]
  refine lintegral_congr fun u' => ?_
  have hFu : Measurable fun q : Ω × ℝ => F q.1 u u' q.2 :=
    hF.comp (((measurable_fst.prodMk measurable_const).prodMk measurable_const).prodMk measurable_snd)
  exact lintegral_lintegral_swap hFu.aemeasurable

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
theorem q_rem_term_pi_raw (hd35 : 3 ≤ d ∧ d ≤ 5) {a₀ : Phase d → ℝ} {C₀ : ℝ}
    (ha₀ : KineticRiesz.Impl.LaneB.Vacuum.IsLengthWitness w f₀ a₀ C₀)
    (hT : ENNReal.ofReal T < vlasovTStar K w f₀) {ψ : ℝ → ℝ} (hψ : IsScoreCutoff ψ) :
    ∃ τ₀ : ℝ, 0 < τ₀ ∧ ∀ (r₀ : ℝ), 0 < r₀ → (∃ n₀ : ℕ, r₀ = (2 : ℝ) ^ (-(n₀ : ℝ))) →
      ∀ (e κ K₀ : ℝ), 0 < κ → 1 + s ≤ alpha d e → 0 < e → e < 1 / 2 → ∀ δ : ℝ, 0 < δ → δ < 1 →
      ∃ Cσ₁ CL Cσ₂ A₂ Cq B A Cd Cb : ℝ,
      0 ≤ Cσ₁ ∧ 0 ≤ CL ∧ 0 ≤ Cσ₂ ∧ 0 ≤ A₂ ∧ 0 ≤ Cq ∧ 0 ≤ B ∧ 0 ≤ A ∧ 0 ≤ Cd ∧ 0 ≤ Cb ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∀ H M : ℝ, ShiftRegime d e κ K₀ r₀ δ N H M →
      ∀ n : ℕ, (∀ m : ℕ, n ≤ m → (2 : ℝ) ^ (-(m : ℝ)) < M) →
      ∀ t ∈ Icc (0 : ℝ) T, ∀ b : ℝ, 0 < b → ∀ ext : Finset (Fin N),
      ∀ del : Finset (Fin N), (∀ k ∈ ext, k ∉ del) → ∀ Zfix : Config d N,
      ∀ (I₂ : Finset (Fin N)) (Achoice : Bool) (Ab : ℝ),
      (∀ (Z : Config d N) (m n : Fin N), ‖Afield K χ r₀ M δ H (alpha d e) f Zf I₂ Z m n t Achoice‖ ≤ Ab) →
      (∀ k ∈ I₂, k ∉ del) →
      ∀ i j k l : Fin N, i ≠ j → k ≠ l → i ≠ k → i ≠ l → j ≠ k → j ≠ l →
      i ∉ ext → j ∉ ext → k ∉ ext → l ∉ ext → i ∉ del → j ∉ del → k ∉ del → l ∉ del →
      i ∉ I₂ → j ∉ I₂ → k ∉ I₂ → l ∉ I₂ →
      ∀ ζ ∈ Icc (0 : ℝ) 1, ∀ scoreAt : Bool,
      ∀ src src2 : Finset (Fin N), (src \ ext).card ≤ 10 → (src2 \ ext).card ≤ 10 →
      ∀ r : ℝ, 0 < r → r ≤ 1 / 2 → ∀ h : ℝ, 0 < h → ∀ ξ : ℝ → ℝ, Measurable ξ → (∀ u, |ξ u| ≤ 1) →
      ∀ P : ℝ → Phase d → Pos d →L[ℝ] Pos d, StronglyMeasurable (Function.uncurry P) →
        (∀ u z, ‖P u z‖ ≤ 1) → ∀ orient : Bool,
      ∀ u₀ : ℝ, max (t - τ₀) 0 ≤ u₀ → u₀ ≤ t →
      ∫⁻ Y, ENNReal.ofReal |qPair K χ ψ r₀ M δ H (alpha d e) r b h u₀ t ζ f a₀ Zf src ξ P Achoice scoreAt orient I₂ (zdMap del Zfix Y) i j -
            qPair K χ ψ r₀ M δ H (alpha d e) r b h u₀ t ζ f a₀ Zf (src \ {k, l}) ξ P Achoice scoreAt orient I₂ (zdMap del Zfix Y) i j| *
          ENNReal.ofReal |qPair K χ ψ r₀ M δ H (alpha d e) r b h u₀ t ζ f a₀ Zf src2 ξ P Achoice scoreAt orient I₂ (zdMap del Zfix Y) k l|
        ∂densAtN f t N ≤
      ENNReal.ofReal ((h / ((N : ℝ) - 1) * (Cσ₁ * (CL * r ^ (-(3 + s))))) *
          (h / ((N : ℝ) - 1) * (Cσ₂ * (A₂ * r ^ (-(1 + s + 1)))))) *
        ENNReal.ofReal (Cq * (t - u₀) * ((N : ℝ) - 1)⁻¹) *
        (ENNReal.ofReal (t - u₀) ^ 2 * ENNReal.ofReal (t - max (t-H) 0) * (4 * ((2 * 2 : ℝ≥0∞) *
          ((ENNReal.ofReal (Cd * ((2 * r) ^ d * (2 * r) ^ d) * ((N : ℝ) ^ (-(1 / 2 : ℝ)) * H ^ (-e)) ^ 2) +
              ENNReal.ofReal (b⁻¹ ^ 2 * Ab ^ 2) * densAtN f t N {Y | ¬ GoodEvent 1 e r₀ δ H M Zf t ext Y}) *
              ENNReal.ofReal B +
            ∑ mm ∈ (Finset.range n).filter
                (fun mm : ℕ => M ≤ (2 : ℝ) ^ (-(mm : ℝ)) ∧ (2 : ℝ) ^ (-(mm : ℝ)) ≤ r₀),
              ENNReal.ofReal (A * ((2 : ℝ) ^ (-(mm : ℝ))) ^ (-(alpha d e))) *
                (ENNReal.ofReal (Cb * ((2 * r) ^ d * (2 * (2 : ℝ) ^ (-(mm : ℝ))) ^ d * (2 * r) ^ d) * ((N : ℝ) ^ (-(1 / 2 : ℝ)) * H ^ (-e)) ^ 2) +
                  ENNReal.ofReal (b⁻¹ ^ 2 * Ab ^ 2) *
                    densAtN f t N {Y | ¬ GoodEvent 1 e r₀ δ H M Zf t ext Y}))))) := by
  obtain ⟨τ₀,hτ₀,hfix0⟩ := q_rem_fixed_pi hd hs hK2 hKb hr hχ hw hf₀ hsol hZ hd35 ha₀ hT
  refine ⟨τ₀,hτ₀,?_⟩
  intro r₀ hr₀ hr₀d e κ K₀ hκ hαs he he2 δ hδ0 hδ1
  obtain ⟨Cσ₁,CL,Cσ₂,A₂,Cq,B,A,hCσ₁,hCL,hCσ₂,hA₂,hCq,hB,hA,hpt⟩ :=
    q_rem_pointwise hd hs hK2 hKb hr hχ hw hf₀ hsol hZ hr₀ ha₀ hT hψ hαs
  obtain ⟨Cd,Cb,hCd,hCb,N₀,hfix⟩ := hfix0 r₀ hr₀ hr₀d e κ K₀ hκ hαs he he2 δ hδ0 hδ1
  refine ⟨Cσ₁,CL,Cσ₂,A₂,Cq,B,A,Cd,Cb,hCσ₁,hCL,hCσ₂,hA₂,hCq,hB,hA,hCd,hCb,N₀,?_⟩
  intro N hN H M hR n hn t ht b hb ext del hed Zfix I₂ Achoice Ab hAb hI₂D
    i j k l hij hkl hik hil hjk hjl hiE hjE hkE hlE hiD hjD hkD hlD hiI hjI hkI hlI ζ hζ scoreAt
    src src2 hs1 hs2 r hrp hr1 h hh ξ hξm hξ P hPm hP1 orient u₀ hu₀ hu₀t
  have hH := shiftRegime_H_pos hR
  let V := Ioc (max (t-H) 0) t
  have hM : 0 < M := shiftRegime_M_pos hR
  have hu₀0 : 0 ≤ u₀ := (le_max_right _ _).trans hu₀
  have := isProbabilityMeasure_densAt hf₀ hsol ht
  have hSF : SFinite (densAtN f t N) := by unfold densAtN; infer_instance
  set W : Set ℝ := Ioc u₀ t with hWd
  have hW : ∀ x ∈ W, x ∈ Icc (max (t - τ₀) 0) t := fun x hx => ⟨hu₀.trans hx.1.le, hx.2⟩
  have hs1' : ((src \ {k, l}) \ ext).card ≤ 10 := by
    refine le_trans (Finset.card_le_card ?_) hs1
    intro x hx
    simp only [Finset.mem_sdiff] at hx ⊢
    exact ⟨hx.1.1, hx.2⟩
  set R : Finset ℕ := (Finset.range n).filter
    (fun mm : ℕ => M ≤ (2 : ℝ) ^ (-(mm : ℝ)) ∧ (2 : ℝ) ^ (-(mm : ℝ)) ≤ r₀) with hRd
  set Pb : ℝ≥0∞ := ENNReal.ofReal (b⁻¹ ^ 2 * Ab ^ 2) * densAtN f t N {Y | ¬ GoodEvent 1 e r₀ δ H M Zf t ext Y} with hPb
  let G₁ := fun q : ℝ × Config d N => (closedBall (0 : Pos d) (2*r)).indicator (1 : Pos d → ℝ≥0∞)
    (hitDiff K χ r₀ M δ H (alpha d e) f Zf src (Sum.inr (Sum.inl ζ)) q.2 i j t q.1)
  let G₁' := fun q : ℝ × Config d N => (closedBall (0 : Pos d) (2*r)).indicator (1 : Pos d → ℝ≥0∞)
    (hitDiff K χ r₀ M δ H (alpha d e) f Zf (src \ {k,l}) (Sum.inr (Sum.inl ζ)) q.2 i j t q.1)
  let G₂ := fun q : ℝ × Config d N => (closedBall (0 : Pos d) (2*r)).indicator (1 : Pos d → ℝ≥0∞)
    (hitDiff K χ r₀ M δ H (alpha d e) f Zf src2 (Sum.inr (Sum.inl ζ)) q.2 k l t q.1)
  have hG₁m : Measurable G₁ := measurable_hitVel_joint hd hs hK2 hKb hr hχ hw hf₀ hsol hZ hr₀ hM
    δ hH (alpha d e) (2*r) src i j ζ ht
  have hG₁'m : Measurable G₁' := measurable_hitVel_joint hd hs hK2 hKb hr hχ hw hf₀ hsol hZ hr₀ hM
    δ hH (alpha d e) (2*r) (src \ {k,l}) i j ζ ht
  have hG₂m : Measurable G₂ := measurable_hitVel_joint hd hs hK2 hKb hr hχ hw hf₀ hsol hZ hr₀ hM
    δ hH (alpha d e) (2*r) src2 k l ζ ht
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
      ((ENNReal.ofReal (σ (zdMap del Zfix Y (if scoreAt then i else j)) ^ 2) *
            ‖Afield K χ r₀ M δ H (alpha d e) f Zf I₂ (zdMap del Zfix Y) i j t Achoice‖ₑ ^ 2) + (ENNReal.ofReal (σ (zdMap del Zfix Y (if scoreAt then k else l)) ^ 2) *
            ‖Afield K χ r₀ M δ H (alpha d e) f Zf I₂ (zdMap del Zfix Y) k l t Achoice‖ₑ ^ 2)) *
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
  have hAw : ∀ a c : Fin N, Measurable fun q : ((Config d N × ℝ) × ℝ) × ℝ =>
      ‖Afield K χ r₀ M δ H (alpha d e) f Zf I₂ (zdMap del Zfix q.1.1.1) a c t Achoice‖ₑ ^ 2 :=
    fun a c => ((Afield_continuous hd hs hK2 hKb hr hχ hw hf₀ hsol hZ hr₀ hM δ hH
      (alpha d e) I₂ a c ht Achoice).measurable.comp hY).enorm.pow_const 2
  have hF : Measurable fun q : ((Config d N × ℝ) × ℝ) × ℝ => Fv q.1.1.1 q.1.1.2 q.1.2 q.2 := by
    simp only [hFv]
    exact (((hσq (if scoreAt then i else j)).mul (hAw i j)).add ((hσq (if scoreAt then k else l)).mul (hAw k l))).mul
      ((((hG₁m.comp (hu.prodMk hY)).add (hG₁'m.comp (hu.prodMk hY))).mul (hG₂m.comp (hu'.prodMk hY))).mul
        (Finset.measurable_sum _ fun a _ => Finset.measurable_sum _ fun m _ => measurable_const.add
          (Finset.measurable_sum _ fun mm _ => measurable_const.mul ((hGbm a m mm).comp (hv.prodMk hY)))))
  -- the constant in front
  set K1 : ℝ≥0∞ := ENNReal.ofReal ((h / ((N : ℝ) - 1) * (Cσ₁ * (CL * r ^ (-(3 + s))))) *
          (h / ((N : ℝ) - 1) * (Cσ₂ * (A₂ * r ^ (-(1 + s + 1)))))) *
        ENNReal.ofReal (Cq * (t - u₀) * ((N : ℝ) - 1)⁻¹) with hK1
  have hK1t : K1 ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
  -- pointwise bound by the measurable version
  have hptY : ∀ Y : Config d N,
      ENNReal.ofReal |qPair K χ ψ r₀ M δ H (alpha d e) r b h u₀ t ζ f a₀ Zf src ξ P Achoice scoreAt orient I₂ (zdMap del Zfix Y) i j -
            qPair K χ ψ r₀ M δ H (alpha d e) r b h u₀ t ζ f a₀ Zf (src \ {k, l}) ξ P Achoice scoreAt orient I₂ (zdMap del Zfix Y) i j| *
          ENNReal.ofReal |qPair K χ ψ r₀ M δ H (alpha d e) r b h u₀ t ζ f a₀ Zf src2 ξ P Achoice scoreAt orient I₂ (zdMap del Zfix Y) k l| ≤
        K1 * ∫⁻ u in W, ∫⁻ u' in W, ∫⁻ v in V, Fv Y u u' v := by
    intro Y
    refine (hpt M hM κ K₀ δ H N hR n hn r b h u₀ t ζ src src2 I₂ ξ P Achoice scoreAt orient
      (zdMap del Zfix Y) i j k l hζ hPm hP1 hij hrp hr1 hb hh hξm hξ
      ht hu₀0 hu₀t).trans ?_
    refine le_of_eq ?_
    congr 1
    refine setLIntegral_congr_fun measurableSet_Ioc fun u hu => ?_
    refine setLIntegral_congr_fun measurableSet_Ioc fun u' hu' => ?_
    refine setLIntegral_congr_fun measurableSet_Ioc fun v hv => ?_
    rw [hFv]
    simp only [hGb,G₁,G₁',G₂]
    try rfl
  -- Tonelli
  have hswap : ∫⁻ Y, (∫⁻ u in W, ∫⁻ u' in W, ∫⁻ v in V, Fv Y u u' v) ∂densAtN f t N =
      ∫⁻ u in W, ∫⁻ u' in W, ∫⁻ v in V, (∫⁻ Y, Fv Y u u' v ∂densAtN f t N) :=
    lintegral_swap_windows (densAtN f t N) (volume.restrict W) (volume.restrict V) Fv hF
  -- the fixed-time bound
  set bound : ℝ≥0∞ := 4 * ((2 * 2 : ℝ≥0∞) *
          ((ENNReal.ofReal (Cd * ((2 * r) ^ d * (2 * r) ^ d) * ((N : ℝ) ^ (-(1 / 2 : ℝ)) * H ^ (-e)) ^ 2) + Pb) * ENNReal.ofReal B +
            ∑ mm ∈ R, ENNReal.ofReal (A * ((2 : ℝ) ^ (-(mm : ℝ))) ^ (-(alpha d e))) *
              (ENNReal.ofReal (Cb * ((2 * r) ^ d * (2 * (2 : ℝ) ^ (-(mm : ℝ))) ^ d * (2 * r) ^ d) * ((N : ℝ) ^ (-(1 / 2 : ℝ)) * H ^ (-e)) ^ 2) + Pb))) with hbound
  have hfixed : ∀ u ∈ W, ∀ u' ∈ W, ∀ v ∈ V, ∫⁻ Y, Fv Y u u' v ∂densAtN f t N ≤ bound := by
    intro u hu u' hu' v hv
    have h0 := hfix N hN H M hR t ht b hb ext del hed Zfix I₂ Achoice Ab hAb hI₂D i j k l hij hkl hik hil hjk hjl hiE hjE hkE hlE hiD hjD
      hkD hlD hiI hjI hkI hlI ζ hζ scoreAt src (src \ {k, l}) src2 hs1 hs1' hs2 r hrp hr1 u (hW u hu) u' (hW u' hu') v ⟨hv.1.le,hv.2⟩ R
      (ENNReal.ofReal B) (fun mm => ENNReal.ofReal (A * ((2 : ℝ) ^ (-(mm : ℝ))) ^ (-(alpha d e))))
    refine le_trans (le_of_eq ?_) h0
    refine lintegral_congr fun Y => ?_
    rw [hFv]
    simp only [hGb,G₁,G₁',G₂]
    try rfl
  have hconst : ∫⁻ u in W, ∫⁻ u' in W, ∫⁻ v in V, bound = ENNReal.ofReal (t - u₀) ^ 2 * ENNReal.ofReal (t - max (t-H) 0) * bound := by
    simp only [setLIntegral_const, hWd, V, Real.volume_Ioc]
    ring
  calc _ ≤ ∫⁻ Y, K1 * (∫⁻ u in W, ∫⁻ u' in W, ∫⁻ v in V, Fv Y u u' v) ∂densAtN f t N := lintegral_mono hptY
    _ = K1 * ∫⁻ Y, (∫⁻ u in W, ∫⁻ u' in W, ∫⁻ v in V, Fv Y u u' v) ∂densAtN f t N :=
        lintegral_const_mul' _ _ hK1t
    _ = K1 * ∫⁻ u in W, ∫⁻ u' in W, ∫⁻ v in V, (∫⁻ Y, Fv Y u u' v ∂densAtN f t N) := by rw [hswap]
    _ ≤ K1 * ∫⁻ u in W, ∫⁻ u' in W, ∫⁻ v in V, bound := by
        refine mul_le_mul' le_rfl (setLIntegral_mono' measurableSet_Ioc fun u hu => ?_)
        refine setLIntegral_mono' measurableSet_Ioc fun u' hu' => ?_
        exact setLIntegral_mono' measurableSet_Ioc fun v hv => hfixed u hu u' hu' v hv
    _ = K1 * (ENNReal.ofReal (t - u₀) ^ 2 * ENNReal.ofReal (t - max (t-H) 0) * bound) := by rw [hconst]

#print axioms q_rem_term_pi_raw

end Regular

end KineticRiesz.Impl.LaneC.PropGradientAux
