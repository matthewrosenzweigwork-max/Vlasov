module
public import KineticRiesz.Pro.MainCClipVelPoint
public import KineticRiesz.Pro.MainCClipMidRemoval
public import KineticRiesz.Pro.MainCDeleteFineCost
public import KineticRiesz.Pro.MainCCommute
public import KineticRiesz.Pro.MainCDeleteClip
public import KineticRiesz.Pro.MainCClipped
public import KineticRiesz.Pro.MainCScoreScale
public import KineticRiesz.Pro.MainCScoreA
public import KineticRiesz.Pro.MainCScoreRate
public import KineticRiesz.Pro.MainCAllPowers

/-! Two successive Tonelli exchanges for the change in disjoint ordered
pairs. The force window and the pair window need not coincide. -/
set_option autoImplicit false
@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal
namespace KineticRiesz.Pro.MainC
open KineticRiesz.LaneC.Sec2 KineticRiesz.Impl.LaneC.PropGradientAux
open KineticRiesz.Impl.LaneB.Vacuum KineticRiesz.Impl.LaneM.Grad
open KineticRiesz.Impl.LaneE.Criterion KineticRiesz.Exponents
open KineticRiesz.Impl.LaneC.LemFieldderAux KineticRiesz.Impl.LaneC.LemPairAux
open KineticRiesz.Impl.LaneC.ShiftsAux

theorem mid_integrate {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [SFinite μ]
    {K C : ℝ≥0∞} (hK : K ≠ ⊤) (t h H : ℝ)
    (F : Ω → ℝ → ℝ → ℝ≥0∞)
    (hF : Measurable fun q : (Ω × ℝ) × ℝ => F q.1.1 q.1.2 q.2)
    {G : Ω → ℝ≥0∞}
    (hG : ∀ Z, G Z ≤ K * ∫⁻ u in Ioc (max (t-h) 0) t, ∫⁻ v in Ioc (max (t-H) 0) t, F Z u v)
    (hC : ∀ u ∈ Icc (max (t-h) 0) t, ∀ v ∈ Icc (max (t-H) 0) t, ∫⁻ Z, F Z u v ∂μ ≤ C) :
    ∫⁻ Z, G Z ∂μ ≤ K * (C * ENNReal.ofReal H * ENNReal.ofReal h) := by
  refine (lintegral_mono hG).trans ?_
  rw [lintegral_const_mul' _ _ hK]
  refine mul_le_mul_right ?_ _
  have h1 : Measurable fun q : Ω × ℝ => ∫⁻ v in Ioc (max (t-H) 0) t, F q.1 q.2 v :=
    hF.lintegral_prod_right'
  have e1 : (∫⁻ Z, ∫⁻ u in Ioc (max (t-h) 0) t, ∫⁻ v in Ioc (max (t-H) 0) t, F Z u v ∂volume ∂volume ∂μ) =
      ∫⁻ u in Ioc (max (t-h) 0) t, ∫⁻ Z, ∫⁻ v in Ioc (max (t-H) 0) t, F Z u v ∂volume ∂μ :=
    lintegral_lintegral_swap h1.aemeasurable
  rw [e1]
  refine le_trans (b := ∫⁻ _ in Ioc (max (t-h) 0) t, C * ENNReal.ofReal H) ?_ ?_
  · refine setLIntegral_mono' measurableSet_Ioc fun u hu => ?_
    have h2 : Measurable fun q : Ω × ℝ => F q.1 u q.2 :=
      hF.comp ((measurable_fst.prodMk measurable_const).prodMk measurable_snd)
    have e2 : (∫⁻ Z, ∫⁻ v in Ioc (max (t-H) 0) t, F Z u v ∂volume ∂μ) =
        ∫⁻ v in Ioc (max (t-H) 0) t, ∫⁻ Z, F Z u v ∂μ :=
      lintegral_lintegral_swap h2.aemeasurable
    rw [e2]
    refine le_trans (setLIntegral_mono' measurableSet_Ioc fun v hv =>
      hC u (Ioc_subset_Icc_self hu) v (Ioc_subset_Icc_self hv)) ?_
    rw [setLIntegral_const,Real.volume_Ioc]
    exact mul_le_mul_right (ENNReal.ofReal_le_ofReal (by linarith [le_max_left (t-H) 0])) _
  · rw [setLIntegral_const,Real.volume_Ioc]
    exact mul_le_mul_right (ENNReal.ofReal_le_ofReal (by linarith [le_max_left (t-h) 0])) _

variable {d N : ℕ} {K : Pos d → Pos d} {w f₀ : Phase d → ℝ}
    {f : ℝ → Phase d → ℝ} {Φ : ℝ → Phase d → Phase d}
    {χ : Pos d → ℝ} {a₀ : Phase d → ℝ} {ψ : ℝ → ℝ}
    {r₀ M δ H α r b h t u s CK Ca e ζ : ℝ} {T : ℝ≥0}
    {Zf : Icc (0 : ℝ) T → Icc (0 : ℝ) T → Phase d → Phase d}

theorem mid_source_price {C Cσ CL W Cq : ℝ} (hαs : 1+s ≤ alpha d e)
    (hC : 0 ≤ C) (hσ : 0 ≤ Cσ) (hL : 0 ≤ CL) (hq : 0 ≤ Cq)
    (hN : 1 < (N:ℝ)) (hrr : r ∈ Ioc (0:ℝ) 1) (hH : 0 < H) (hh : 0 < h)
    (_ht : 0 ≤ t) :
    ENNReal.ofReal (markScale W CK s r) *
      ENNReal.ofReal (((N:ℝ)-1)⁻¹ * (Cσ * (CL * r^(-(2+s))))) *
      ENNReal.ofReal (Cq * (t-max (t-h) 0) * ((N:ℝ)-1)⁻¹) *
      (ENNReal.ofReal (C*(r^d)^2)*ENNReal.ofReal H*ENNReal.ofReal h) ≤
      ENNReal.ofReal (markC W CK s*Cσ*CL*Cq*C * (((N:ℝ)-1)⁻¹)^2 * h^2 * H * r^(2*rho d e - 1)) := by
  have hr := hrr.1
  have hin : 0 ≤ ((N:ℝ)-1)⁻¹ := inv_nonneg.mpr (by linarith)
  have hW : 0 ≤ markC W CK s := abs_nonneg _
  have hw := ENNReal.ofReal_le_ofReal (markScale_le W CK hαs hrr)
  have hL' : r^(-(2+s)) ≤ r^(-(1+alpha d e)) :=
    Real.rpow_le_rpow_of_exponent_ge hr hrr.2 (by linarith)
  have hsh : t-max (t-h) 0 ≤ h := by linarith [le_max_left (t-h) 0]
  have h₁ := ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hL' hL) hσ) hin)
  have h₂ := ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hsh hq) hin)
  refine (mul_le_mul_left (mul_le_mul' (mul_le_mul' hw h₁) h₂) _).trans_eq ?_
  have hpow : r^(-alpha d e) * r^(-(1+alpha d e)) * (r^d)^2 = r^(2*rho d e - 1) := by
    rw [← Real.rpow_add hr, ← Real.rpow_natCast r d, ← Real.rpow_mul_natCast hr.le,← Real.rpow_add hr]
    unfold rho; push_cast; congr 1; ring
  rw [← ENNReal.ofReal_mul (by positivity),← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity),← hpow]
  congr 1
  ring

lemma mid_source_meas_aux {Ω : Type*} [MeasurableSpace Ω]
    (σ : Ω → Fin N → ℝ) (I : Finset (Fin N) → Tag N → ℝ → Ω → ℝ≥0∞)
    (J : Fin N → Fin N → ℕ → ℝ → Ω → ℝ≥0∞) (b : ℝ≥0∞) (c : ℕ → ℝ≥0∞)
    (i j k l : Fin N) (t : ℝ) (S : Finset ℕ) (η : Finset (Fin N))
    (hm : ∀ i, Measurable fun Z => σ Z i)
    (hI : ∀ src p, Measurable fun q : ℝ × Ω => I src p q.1 q.2)
    (hJ : ∀ a m mm, Measurable fun q : ℝ × Ω => J a m mm q.1 q.2) :
    Measurable fun q : (Ω × ℝ) × ℝ =>
      (ENNReal.ofReal ((σ q.1.1 i)^2) + ENNReal.ofReal ((σ q.1.1 k)^2)) *
      ((I Finset.univ (i,j) q.1.2 q.1.1 + I η (i,j) q.1.2 q.1.1) * I Finset.univ (k,l) t q.1.1 *
      ∑ a ∈ ({i,j} : Finset (Fin N)), ∑ m ∈ ({k,l} : Finset (Fin N)),
        (b + ∑ mm ∈ S, c mm * J a m mm q.2 q.1.1)) := by
  have hZm : Measurable fun q : (Ω × ℝ) × ℝ => q.1.1 := measurable_fst.comp measurable_fst
  have hum : Measurable fun q : (Ω × ℝ) × ℝ => q.1.2 := measurable_snd.comp measurable_fst
  have hσm (i : Fin N) : Measurable fun q : (Ω × ℝ) × ℝ =>
      ENNReal.ofReal ((σ q.1.1 i)^2) := ((hm i).comp hZm |>.pow_const 2).ennreal_ofReal
  have hanch : Measurable fun q : (Ω × ℝ) × ℝ => I Finset.univ (k,l) t q.1.1 :=
    (hI Finset.univ (k,l)).comp ((show Measurable (fun _ : (Ω × ℝ) × ℝ => t) from measurable_const).prodMk hZm)
  have hpos (src : Finset (Fin N)) : Measurable fun q : (Ω × ℝ) × ℝ => I src (i,j) q.1.2 q.1.1 :=
    (hI src (i,j)).comp (hum.prodMk hZm)
  refine ((hσm i).add (hσm k)).mul ((((hpos Finset.univ).add (hpos η)).mul hanch).mul ?_)
  refine Finset.measurable_fun_sum _ fun a _ => Finset.measurable_fun_sum _ fun m _ =>
    measurable_const.add (Finset.measurable_fun_sum _ fun mm _ => measurable_const.mul ?_)
  exact (hJ a m mm).comp (measurable_snd.prodMk hZm)

theorem mid_source_meas (hd : 2 ≤ d) (hK2 : ContDiffOn ℝ 2 K {0}ᶜ)
    (hs : 0 ≤ s) (hKb : KernelBounds s CK K) (hr : EqRange d s)
    (hw : IsAdmissibleWeight w) (hf₀ : IsLengthAdmissible w f₀)
    (ha₀ : IsLengthWitness w f₀ a₀ Ca)
    (hT : ENNReal.ofReal T < vlasovTStar K w f₀)
    (hsol : IsWeightedCharSol K w f₀ T f Φ)
    (hZ : IsVlasovTwoTimeFlowOn K T (fun t : Icc (0 : ℝ) T => f t) Zf)
    (hχ : IsRadialCutoff χ) (hr₀ : 0 < r₀)
    (hM : 0 < M) (hH : 0 < H)
    (ht : t ∈ Icc (0:ℝ) T) (A B : ℝ) (i j k l : Fin N) (S : Finset ℕ) :
  let η := (Finset.univ : Finset (Fin N)) \ {k,l}
  let σ := fun (Z : Config d N) (i : Fin N) => regSigma b (aAt a₀ Zf t) (Z i)
  let I := fun (src : Finset (Fin N)) => markedHit K χ r₀ M δ H (alpha d e) r f Zf src (Sum.inr (Sum.inl 1)) t
  let F := fun (Z : Config d N) (u v : ℝ) =>
    (ENNReal.ofReal ((σ Z i)^2) + ENNReal.ofReal ((σ Z k)^2)) *
    ((I Finset.univ (i,j) u Z + I η (i,j) u Z) * I Finset.univ (k,l) t Z *
    ∑ a ∈ ({i,j} : Finset (Fin N)), ∑ m ∈ ({k,l} : Finset (Fin N)),
      (ENNReal.ofReal B + ∑ mm ∈ S,
        ENNReal.ofReal (A*((2:ℝ)^(-(mm:ℝ)))^(-alpha d e)) *
        (Metric.closedBall (0 : Pos d) (2*(2:ℝ)^(-(mm:ℝ)))).indicator 1
          (hitDiff K χ r₀ M δ H (alpha d e) f Zf (∅ : Finset (Fin N)) (Sum.inl ()) Z a m t v)))
  Measurable fun q : (Config d N × ℝ) × ℝ => F q.1.1 q.1.2 q.2 := by
  intro η σ I F
  obtain ⟨_,_,hGla⟩ := glaeser hd hK2 hs hKb hr hw hf₀ ha₀ hT hsol hZ
  have hmσ : Measurable (regSigma b (aAt a₀ Zf t)) :=
    ((hGla t ht).1.continuous.measurable.add_const b).inv
  let J := fun (a m : Fin N) (mm : ℕ) (v : ℝ) (Z : Config d N) =>
    (Metric.closedBall (0 : Pos d) (2*(2:ℝ)^(-(mm:ℝ)))).indicator (1 : Pos d → ℝ≥0∞)
      (hitDiff K χ r₀ M δ H (alpha d e) f Zf (∅ : Finset (Fin N)) (Sum.inl ()) Z a m t v)
  refine mid_source_meas_aux σ I J (ENNReal.ofReal B)
    (fun mm => ENNReal.ofReal (A*((2:ℝ)^(-(mm:ℝ)))^(-alpha d e))) i j k l t S η ?_ ?_ ?_
  · intro a
    exact hmσ.comp (measurable_pi_apply a)
  · intro src p
    exact measurable_hitVel_joint hd hs hK2 hKb hr hχ hw hf₀ hsol hZ hr₀ hM δ hH (alpha d e) (2*r) src p.1 p.2 1 ht
  intro a m mm
  obtain ⟨G',hG',hGe⟩ := hitInl_meas_version (r₀:=r₀) (M:=M) hd hs hK2 hKb hr hw hsol hZ
    δ H (alpha d e) (2*(2:ℝ)^(-(mm:ℝ))) (∅ : Finset (Fin N)) a m t
  have heq : (fun q : ℝ × Config d N => J a m mm q.1 q.2) = G' := by
    funext q; exact hGe q.1 q.2
  rw [heq]; exact hG'

theorem mid_source_rate (hd : 2 ≤ d) (hK2 : ContDiffOn ℝ 2 K {0}ᶜ)
    (hs : 0 ≤ s) (hKb : KernelBounds s CK K) (hr : EqRange d s)
    (hw : IsAdmissibleWeight w) (hf₀ : IsLengthAdmissible w f₀)
    (ha₀ : IsLengthWitness w f₀ a₀ Ca)
    (hT : ENNReal.ofReal T < vlasovTStar K w f₀)
    (hsol : IsWeightedCharSol K w f₀ T f Φ)
    (hZ : IsVlasovTwoTimeFlowOn K T (fun t : Icc (0 : ℝ) T => f t) Zf)
    (hχ : IsRadialCutoff χ) (hr₀ : 0 < r₀)
    (hd35 : 3 ≤ d ∧ d ≤ 5) (hr₀d : ∃ n₀ : ℕ, r₀ = (2 : ℝ) ^ (-(n₀ : ℝ)))
    {κ : ℝ} (hκ : 0 < κ) (hαs : 1 + s ≤ alpha d e)
    (δ : ℝ) (hδ0 : 0 < δ) (hδ1 : δ < 1) (hψ : IsScoreCutoff ψ) (c₂ : ℝ) :
    ∃ τ > 0, ∃ C : ℝ, 0 ≤ C ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
    ∀ H M : ℝ, ShiftRegime d e κ 1 r₀ δ N H M →
    ∀ t ∈ Icc (0:ℝ) T, ∀ b ∈ Ioc (0:ℝ) 1, ∀ r ∈ Ioc (0:ℝ) (1/2),
    (N:ℝ)^(-c₂) ≤ r → (N:ℝ)^(-(c₂ * beta e)) ≤ b → ∀ h ∈ Ioc (0:ℝ) τ,
    ∀ i j k l : Fin N, i ≠ j → k ≠ l → i ≠ k → i ≠ l → j ≠ k → j ≠ l →
    let V := fun src Z => midTerm K χ ψ r₀ M δ H (alpha d e) r b h t 1 f a₀ Zf src Z i j
    (∫⁻ Z, tagW (markedPair K χ ψ r b f a₀ Zf t) (k,l) Z *
      ‖V Finset.univ Z - V (afterTag (k,l)) Z‖ₑ ∂prodLaw (f t) N) ≤
      ENNReal.ofReal (C * (((N:ℝ)-1)⁻¹)^2 * h^2 * H * r^(2*rho d e-1)) := by
  obtain ⟨Cσ,CL,Cq,B,A,W,hσ,hL,hq,hB,hA,hW,hpt⟩ := mid_weighted_source hd hK2 hs hKb hr hw hf₀
    ha₀ hT hsol hZ hχ hψ hr₀ hαs
  obtain ⟨τ,hτ,Cd,Cb,hCd,hCb,N₁,hfix⟩ := mid_rem_fixed_pi hd hs hK2 hKb hr hχ hw hf₀ hsol hZ
    hr₀ hd35 hr₀d (K₀:=1) hκ hαs ha₀ hT δ hδ0 hδ1
  obtain ⟨G,hG,N₂,hbad⟩ := mid_bad_bound hK2 hs hKb hr hw hf₀ hT hsol hZ hr₀ hd35 hr₀d hκ hαs
    δ hδ0 hδ1 c₂
  let C := midBridgeCoef d A B Cb Cd G e r₀
  have hC : 0 ≤ C := by unfold C midBridgeCoef; positivity
  refine ⟨τ,hτ,markC W CK s*Cσ*CL*Cq*C,by unfold markC; positivity,max N₁ N₂,?_⟩
  intro N hN H M hR t ht b hb r hrr hrb hbb h hh i j k l hij hkl hik hil hjk hjl V
  have hN1 : 1 < (N:ℝ) := by linarith [hR.1]
  have hH := KineticRiesz.Impl.LaneC.PropGradientAux.shiftRegime_H_pos hR
  have hM := shiftRegime_M_pos hR
  have hM1 : M ≤ 1 := hR.2.2.2.2.2.2.1.trans (hR.2.2.2.2.2.2.2.1.trans
    (Real.rpow_le_one_of_one_le_of_nonpos hN1.le (neg_nonpos.mpr hκ.le)))
  have hMK : (N:ℝ)^(-(1:ℝ)) ≤ M := hR.2.2.2.2.2.1
  obtain ⟨n,hn,_⟩ := exists_scale_cut hM hN1.le hMK
  let S := (Finset.range n).filter (fun m : ℕ =>
    M ≤ (2:ℝ)^(-(m:ℝ)) ∧ (2:ℝ)^(-(m:ℝ)) ≤ r₀)
  let ext := (Finset.univ : Finset (Fin N)) \ (pairSet (i,j) ∪ pairSet (k,l))
  have hx (m : Fin N) (hm : m = i ∨ m = j ∨ m = k ∨ m = l) : m ∉ ext := by
    simp [ext,mem_pairSet]; tauto
  have hsx (I : Finset (Fin N)) : (I \ ext).card ≤ 10 := by
    have hc : (pairSet (i,j) ∪ pairSet (k,l)).card ≤ 10 :=
      (Finset.card_union_le _ _).trans (by linarith [card_pairSet_le (i,j),card_pairSet_le (k,l)])
    refine (Finset.card_le_card fun m hm => ?_).trans hc
    exact Classical.byContradiction fun h' => (Finset.mem_sdiff.mp hm).2 (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,h'⟩)
  let η := (Finset.univ : Finset (Fin N)) \ {k,l}
  let σ := fun (Z : Config d N) (i : Fin N) => regSigma b (aAt a₀ Zf t) (Z i)
  let I := fun (src : Finset (Fin N)) => markedHit K χ r₀ M δ H (alpha d e) r f Zf src (Sum.inr (Sum.inl 1)) t
  let F := fun (Z : Config d N) (u v : ℝ) =>
    (ENNReal.ofReal ((σ Z i)^2) + ENNReal.ofReal ((σ Z k)^2)) *
    ((I Finset.univ (i,j) u Z + I η (i,j) u Z) * I Finset.univ (k,l) t Z *
    ∑ a ∈ ({i,j} : Finset (Fin N)), ∑ m ∈ ({k,l} : Finset (Fin N)),
      (ENNReal.ofReal B + ∑ mm ∈ S,
        ENNReal.ofReal (A*((2:ℝ)^(-(mm:ℝ)))^(-alpha d e)) *
        (Metric.closedBall (0 : Pos d) (2*(2:ℝ)^(-(mm:ℝ)))).indicator 1
          (hitDiff K χ r₀ M δ H (alpha d e) f Zf (∅ : Finset (Fin N)) (Sum.inl ()) Z a m t v)))
  have hF : Measurable fun q : (Config d N × ℝ) × ℝ => F q.1.1 q.1.2 q.2 :=
    mid_source_meas (δ:=δ) (e:=e) (r:=r) (b:=b) hd hK2 hs hKb hr hw hf₀ ha₀ hT hsol hZ hχ hr₀ hM hH ht A B i j k l S
  have hprob := isProbabilityMeasure_densMeas_sol hf₀ hsol ht
  have : IsProbabilityMeasure (prodLaw (f t) N) := by unfold prodLaw; infer_instance
  refine le_trans ?_ (mid_source_price (r:=r) (N:=N) (W:=W) (CK:=CK) hαs hC hσ hL hq hN1 ⟨hrr.1,hrr.2.trans (by norm_num)⟩ hH hh.1 ht.1)
  refine mid_integrate (C:=ENNReal.ofReal (C*(r^d)^2)) (prodLaw (f t) N) ?_ t h H F hF ?_ ?_
  · finiteness
  · intro Z
    rw [show afterTag (k,l) = η by ext m; simp [afterTag,η,mem_pairSet]]
    exact hpt M hM κ δ H N hR n hn r hrr b hb h hh.1 t ht Z i j k l hij
  · intro u hu v hv
    have hut : u ∈ Icc (max (t-τ) 0) t :=
      ⟨(max_le_max (sub_le_sub_left hh.2 _) le_rfl).trans hu.1,hu.2⟩
    have htt : t ∈ Icc (max (t-τ) 0) t := right_mem_Icc.mpr (hut.1.trans hut.2)
    have hfix' := hfix N (by omega) H M hR t ht b hb.1 ext ∅ (by simp) 0 i j k l hij hkl hik hil hjk hjl
      (hx _ (by simp)) (hx _ (by simp)) (hx _ (by simp)) (hx _ (by simp))
      (by simp) (by simp) (by simp) (by simp) Finset.univ η Finset.univ (hsx _) (hsx _) (hsx _)
      r hrr.1 hrr.2 u hut t htt v hv S (ENNReal.ofReal B)
      (fun mm => ENNReal.ofReal (A*((2:ℝ)^(-(mm:ℝ)))^(-alpha d e)))
    have heq (Y : Config d N) : zdMap ∅ 0 Y = Y := by funext i; simp [zdMap]
    simp only [heq] at hfix'
    have hD := hbad N (by omega) H M hR t ht r b hrb hbb ext
    exact hfix'.trans (mid_bridge_cost (zero_lt_one.trans hR.2.1) hrr.1 hr₀ hA hB hCb hCd hG
      ⟨hM,hM1⟩ hD S (fun _ hm => (Finset.mem_filter.mp hm).2))

#print axioms mid_integrate
#print axioms mid_source_price
#print axioms mid_source_meas
#print axioms mid_source_rate
end KineticRiesz.Pro.MainC

end
end

/-! Combining pairs containing a prescribed label with the disjoint
source changes in the velocity primitive. The normalization is N−1
before and after removal. -/
set_option autoImplicit false
@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal
namespace KineticRiesz.Pro.MainC
open KineticRiesz.LaneC.Sec2 KineticRiesz.Impl.LaneC.PropGradientAux
open KineticRiesz.Impl.LaneB.Vacuum KineticRiesz.Impl.LaneM.Grad
open KineticRiesz.Impl.LaneE.Criterion KineticRiesz.Exponents
open KineticRiesz.Impl.LaneC.LemFieldderAux KineticRiesz.Impl.LaneC.LemPairAux
open KineticRiesz.Impl.LaneC.ShiftsAux

variable {d N : ℕ} {K : Pos d → Pos d} {w f₀ : Phase d → ℝ}
    {f : ℝ → Phase d → ℝ} {Φ : ℝ → Phase d → Phase d}
    {χ : Pos d → ℝ} {a₀ : Phase d → ℝ} {ψ : ℝ → ℝ}
    {r₀ M δ H α r b h t u s CK Ca e ζ : ℝ} {T : ℝ≥0}
    {Zf : Icc (0 : ℝ) T → Icc (0 : ℝ) T → Phase d → Phase d}


theorem weighted_source_sum (P : Measure (Config d N)) (p : Tag N)
    {w : Config d N → ℝ≥0∞} (hw : Measurable w)
    (V U : Config d N → Fin N → Fin N → ℝ)
    (hm : ∀ i j, Measurable (fun Z => V Z i j))
    (hm' : ∀ i j, Measurable (fun Z => U Z i j)) {B : ℝ≥0∞}
    (hB : ∀ i j : Fin N, i ≠ j → i ≠ p.1 → i ≠ p.2 → j ≠ p.1 → j ≠ p.2 →
      (∫⁻ Z, w Z * ‖V Z i j - U Z i j‖ₑ ∂P) ≤ B) :
    ∫⁻ Z, w Z * ‖orderedField V (afterTag p) Z - orderedField U (afterTag p) Z‖ₑ ∂P ≤
      (N:ℝ≥0∞)^2*B := by
  let R := tasmPairs (afterTag p)
  refine le_trans (b := ∑ q ∈ R, ∫⁻ Z, w Z * ‖V Z q.1 q.2 - U Z q.1 q.2‖ₑ ∂P) ?_ ?_
  · rw [← lintegral_finsetSum _ (fun (q : Tag N) _ =>
        show Measurable (fun Z => w Z * ‖V Z q.1 q.2 - U Z q.1 q.2‖ₑ) from
          hw.mul ((hm q.1 q.2).sub (hm' q.1 q.2)).enorm)]
    refine lintegral_mono fun Z => ?_
    rw [orderedField,orderedField,sum_tasmPairs,sum_tasmPairs,← Finset.sum_sub_distrib,← Finset.mul_sum]
    exact mul_le_mul_right (enorm_sum_le _ _) _
  refine le_trans (b := ∑ _ ∈ R, B) (Finset.sum_le_sum fun q hq => ?_) ?_
  · obtain ⟨⟨hi,hj⟩,hne⟩ := mem_tasmPairs.mp hq
    have hni := (Finset.mem_sdiff.mp hi).2
    have hnj := (Finset.mem_sdiff.mp hj).2
    simp only [mem_pairSet,not_or] at hni hnj
    exact hB q.1 q.2 hne.symm hni.1 hni.2 hnj.1 hnj.2
  rw [Finset.sum_const,nsmul_eq_mul]
  have hc : R.card ≤ N^2 := by exact_mod_cast card_tasmPairs_le (afterTag p)
  exact mul_le_mul_left (by exact_mod_cast hc) _

theorem mid_source_power {C : ℝ} (hC : 0 ≤ C)
    (hN : 2 ≤ (N:ℝ)) (hr : 0 < r) (hH : 0 < H) :
    (N:ℝ≥0∞)*((N:ℝ≥0∞)^2*
      ENNReal.ofReal (C * (((N:ℝ)-1)⁻¹)^2 * h^2 * H * r^(2*rho d e-1))) ≤
      ENNReal.ofReal (4*C*Acal d e N r*r^(rho d e-1)*h^2*H) := by
  have hin : (N:ℝ) * ((N:ℝ)-1)⁻¹ ≤ 2 := by
    rw [← div_eq_mul_inv,div_le_iff₀ (by linarith : 0 < (N:ℝ)-1)]
    linarith
  have hs : ((N:ℝ)*((N:ℝ)-1)⁻¹)^2 ≤ 4 := by
    have hi : 0 ≤ ((N:ℝ)-1)⁻¹ := inv_nonneg.mpr (by linarith)
    exact (pow_le_pow_left₀ (by positivity) hin 2).trans_eq (by norm_num)
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_pow (by positivity),
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  unfold Acal
  rw [show 2*rho d e-1 = rho d e+(rho d e-1) by ring,Real.rpow_add hr]
  exact le_trans (le_of_eq (by ring))
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hs hC) (by positivity)) (by positivity)) (sq_nonneg _)) hH.le)

theorem mid_deletion (hd : 2 ≤ d) (hK2 : ContDiffOn ℝ 2 K {0}ᶜ)
    (hs : 0 ≤ s) (hKb : KernelBounds s CK K) (hr : EqRange d s)
    (hw : IsAdmissibleWeight w) (hf₀ : IsLengthAdmissible w f₀)
    (ha₀ : IsLengthWitness w f₀ a₀ Ca)
    (hT : ENNReal.ofReal T < vlasovTStar K w f₀)
    (hsol : IsWeightedCharSol K w f₀ T f Φ)
    (hZ : IsVlasovTwoTimeFlowOn K T (fun t : Icc (0 : ℝ) T => f t) Zf)
    (hχ : IsRadialCutoff χ) (hr₀ : 0 < r₀)
    (hd35 : 3 ≤ d ∧ d ≤ 5) (hr₀d : ∃ n₀ : ℕ, r₀ = (2 : ℝ) ^ (-(n₀ : ℝ)))
    {κ : ℝ} (hκ : 0 < κ) (hαs : 1 + s ≤ alpha d e) (he : e < 1/2)
    (δ : ℝ) (hδ0 : 0 < δ) (hδ1 : δ < 1) (hψ : IsScoreCutoff ψ) (c₂ : ℝ) :
    ∃ τ > 0, ∃ C D : ℝ, 0 ≤ C ∧ 0 ≤ D ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
    ∀ H M : ℝ, ShiftRegime d e κ 1 r₀ δ N H M →
    ∀ t ∈ Icc (0:ℝ) T, ∀ b ∈ Ioc (0:ℝ) 1, ∀ r ∈ Ioc (0:ℝ) (1/2),
    (N:ℝ)^(-c₂) ≤ r → (N:ℝ)^(-(c₂ * beta e)) ≤ b → ∀ h ∈ Ioc (0:ℝ) τ,
    Acal d e N r ≤ r^(-2*e) →
    ∀ Q : ℝ → Phase d × Phase d → ℝ → Phase d × Phase d,
    (∀ p u, u ∈ Icc (max (t-h) 0) t → Q t p u = (flowAt Zf u t p.1,flowAt Zf u t p.2)) →
    ∀ l : ℝ, ∀ p : Tag N, p.1 ≠ p.2 →
    let U := B K χ ψ f (aAt a₀ Zf) r b l h false Q
    let P := fun t p => project (fun t => densMeas (f t)) U (t,p)
    let S := fun keep : Finset (Fin N) => mid K χ ψ r₀ M δ H (alpha d e) r b h f a₀ Zf keep P t
    let W := fun keep src : Finset (Fin N) => midW K χ ψ r₀ M δ H (alpha d e) r b h (max (t-h) 0) t 1
      f a₀ Zf keep src (fun u => 1-(t-u)/h)
    let V := tagW (markedPair K χ ψ r b f a₀ Zf t) p
    (N:ℝ≥0∞) * (∫⁻ Z, V Z * ‖S Finset.univ Z - S (afterTag p) Z‖ₑ ∂prodLaw (f t) N) ≤
      ENNReal.ofReal (C * r^(2*xStar e)) +
      ENNReal.ofReal (D*Acal d e N r*r^(rho d e-1)*h^2*H) := by

  obtain ⟨τ,hτ,C,hC,N₀,hc⟩ := mid_contact_deletion hd hK2 hs hKb hr hw hf₀ ha₀ hT hsol hZ hχ hr₀
    hd35 hr₀d hκ hαs he δ hδ0 hδ1 hψ c₂
  obtain ⟨τ',hτ',D,hD,N₁,hsr⟩ := mid_source_rate hd hK2 hs hKb hr hw hf₀ ha₀ hT hsol hZ hχ hr₀
    hd35 hr₀d hκ hαs δ hδ0 hδ1 hψ c₂
  obtain ⟨_,_,_,_,hpair⟩ := marked_pair_bounds hd hK2 hs hKb hr hw hf₀ ha₀ hT hsol hZ hχ hψ hαs
  refine ⟨min τ τ',lt_min hτ hτ',C,4*D,hC,by positivity,max N₀ N₁,?_⟩
  intro N hN H M hR t ht b hb r hrr hrb hbb h hh ha Q hQ l p hp U P S W V
  obtain ⟨hhτ,hhτ'⟩ := le_min_iff.mp hh.2
  refine (hc N (by omega) H M hR t ht b hb r hrr hrb hbb h ⟨hh.1,hhτ⟩ ha Q hQ l p hp).trans
    (add_le_add le_rfl ?_)
  have hH := KineticRiesz.Impl.LaneC.PropGradientAux.shiftRegime_H_pos hR
  have hM := shiftRegime_M_pos hR
  let R := midTerm (N:=N) K χ ψ r₀ M δ H (alpha d e) r b h t 1 f a₀ Zf
  have hm : ∀ src i j, Measurable (fun Z => R src Z i j) :=
    midTerm_meas hd hK2 hs hKb hr hw hf₀ ha₀ hT hsol hZ hχ hψ hr₀ hM hH hrr.1 hb.1 hh.1 ht
  have hV : Measurable V := tagW_meas (hpair r hrr b hb t ht).1 p
  have hu := weighted_source_sum (prodLaw (f t) N) p hV (R Finset.univ) (R (afterTag p))
    (hm _) (hm _) (fun i j hij =>
      hsr N (by omega) H M hR t ht b hb r hrr hrb hbb h ⟨hh.1,hhτ'⟩ i j p.1 p.2 hij hp)
  unfold R at hu
  simp_rw [midTerm_sum] at hu
  exact (mul_le_mul_right hu (N:ℝ≥0∞)).trans (mid_source_power hD hR.1 hrr.1 hH)

#print axioms weighted_source_sum
#print axioms mid_source_power
#print axioms mid_deletion
end KineticRiesz.Pro.MainC

end
end

/-! From the plain probability of clipping with two deleted labels
to the tagged bound. Middle range, smaller Acal branch. -/
set_option autoImplicit false
@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal
namespace KineticRiesz.Pro.MainC
open KineticRiesz.LaneC.Sec2 KineticRiesz.Impl.LaneC.PropGradientAux
open KineticRiesz.Impl.LaneB.Vacuum KineticRiesz.Impl.LaneM.Grad
open KineticRiesz.Impl.LaneE.Criterion KineticRiesz.Exponents
open KineticRiesz.Impl.LaneC.LemFieldderAux KineticRiesz.Impl.LaneC.LemPairAux
open KineticRiesz.Impl.LaneC.ShiftsAux

variable {d N : ℕ} {K : Pos d → Pos d} {w f₀ : Phase d → ℝ}
    {f : ℝ → Phase d → ℝ} {Φ : ℝ → Phase d → Phase d}
    {χ : Pos d → ℝ} {a₀ : Phase d → ℝ} {ψ : ℝ → ℝ}
    {r₀ M δ H α r b h t u s CK Ca e ζ : ℝ} {T : ℝ≥0}
    {Zf : Icc (0 : ℝ) T → Icc (0 : ℝ) T → Phase d → Phase d}



lemma clip_mid_fold (hN : 2 ≤ N) (μ : Measure (Phase d)) [IsProbabilityMeasure μ]
    {b : Phase d → Phase d → ℝ} (hb : Measurable (Function.uncurry b))
    {S : Finset (Fin N) → Config d N → ℝ} (hS : ∀ A, Measurable (S A))
    {L : ℝ} (hL : 0 < L) {C : ℝ} (hC : 0 ≤ C) (hr : 0 < r) {B D : ℝ≥0∞}
    (hpair : ∫⁻ t, ‖Function.uncurry b t‖ₑ ∂μ.prod μ ≤ ENNReal.ofReal (C * r^rho d e))
    (hfix : ∀ p : Tag N, ∀ x y, S (afterTag p) (zdMap (pairSet p) x y) = S (afterTag p) y)
    (hB : ∀ p : Tag N, p.1 ≠ p.2 → ENNReal.ofReal (Acal d e N r) *
      (∫⁻ Z, (if L/2 < |S (afterTag p) Z| then (1:ℝ≥0∞) else 0) ∂Measure.pi (fun _ => μ)) ≤ B)
    (hD : ∀ p : Tag N, p.1 ≠ p.2 → (N:ℝ≥0∞) *
      (∫⁻ Z, tagW b p Z * ‖S Finset.univ Z - S (afterTag p) Z‖ₑ ∂Measure.pi (fun _ => μ)) ≤ D) :
    ∫⁻ Z, clipCostAt L (S Finset.univ Z) (ustat b Z) ∂Measure.pi (fun _ => μ) ≤
      ENNReal.ofReal C * B + ENNReal.ofReal (2/L)*D := by
  have hn : 0 < N := by omega
  have ha : ENNReal.ofReal (Acal d e N r) ≠ 0 := by unfold Acal; positivity
  have hn' : (N:ℝ≥0∞) ≠ 0 := by positivity
  have he : (N:ℝ≥0∞)*ENNReal.ofReal (C*r^rho d e) =
      ENNReal.ofReal C * ENNReal.ofReal (Acal d e N r) := by
    rw [← ENNReal.ofReal_natCast,← ENNReal.ofReal_mul (by positivity),← ENNReal.ofReal_mul hC]
    unfold Acal; congr 1; ring
  refine le_trans (clip_ustat_independent (B:= (ENNReal.ofReal (Acal d e N r))⁻¹*B)
    (D:= (N:ℝ≥0∞)⁻¹*D) hN μ hb hS hL hpair hfix ?_ ?_) ?_
  · intro p hp
    apply (ENNReal.mul_le_mul_iff_right ha ENNReal.ofReal_ne_top).mp
    rw [← mul_assoc, ENNReal.mul_inv_cancel ha ENNReal.ofReal_ne_top,one_mul]
    exact hB p hp
  · intro p hp
    apply (ENNReal.mul_le_mul_iff_right hn' (by finiteness)).mp
    rw [← mul_assoc, ENNReal.mul_inv_cancel hn' (by finiteness),one_mul]
    exact hD p hp
  rw [mul_add,← mul_assoc,he,mul_assoc (ENNReal.ofReal C),
    ← mul_assoc (ENNReal.ofReal (Acal d e N r)),ENNReal.mul_inv_cancel ha ENNReal.ofReal_ne_top,one_mul,
    mul_left_comm (N:ℝ≥0∞),← mul_assoc (N:ℝ≥0∞),ENNReal.mul_inv_cancel hn' (by finiteness),one_mul]

theorem mid_clip_rate (hd : 2 ≤ d) (hK2 : ContDiffOn ℝ 2 K {0}ᶜ)
    (hs : 0 ≤ s) (hKb : KernelBounds s CK K) (hr : EqRange d s)
    (hw : IsAdmissibleWeight w) (hf₀ : IsLengthAdmissible w f₀)
    (ha₀ : IsLengthWitness w f₀ a₀ Ca)
    (hT : ENNReal.ofReal T < vlasovTStar K w f₀)
    (hsol : IsWeightedCharSol K w f₀ T f Φ)
    (hZ : IsVlasovTwoTimeFlowOn K T (fun t : Icc (0 : ℝ) T => f t) Zf)
    (hχ : IsRadialCutoff χ) (hr₀ : 0 < r₀)
    (hd35 : 3 ≤ d ∧ d ≤ 5) (hr₀d : ∃ n₀ : ℕ, r₀ = (2 : ℝ) ^ (-(n₀ : ℝ)))
    {κ : ℝ} (hκ : 0 < κ) (hαs : 1 + s ≤ alpha d e) (he : e < 1/2)
    (δ : ℝ) (hδ0 : 0 < δ) (hδ1 : δ < 1) (hψ : IsScoreCutoff ψ) (c₂ : ℝ) :
    ∃ τ > 0, ∃ C D C₀ C₁ : ℝ, 0 ≤ C ∧ 0 ≤ D ∧ 0 ≤ C₀ ∧ 0 ≤ C₁ ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
    ∀ H M : ℝ, ShiftRegime d e κ 1 r₀ δ N H M →
    ∀ t ∈ Icc (0:ℝ) T, ∀ b ∈ Ioc (0:ℝ) 1, ∀ r ∈ Ioc (0:ℝ) (1/2),
    (N:ℝ)^(-c₂) ≤ r → (N:ℝ)^(-(c₂ * beta e)) ≤ b → ∀ h ∈ Ioc (0:ℝ) τ,
    Acal d e N r ≤ r^(-2*e) →
    ∀ Q : ℝ → Phase d × Phase d → ℝ → Phase d × Phase d,
    (∀ p u, u ∈ Icc (max (t-h) 0) t → Q t p u = (flowAt Zf u t p.1,flowAt Zf u t p.2)) →
    ∀ l L : ℝ, 0 < L → ∀ E : ℝ≥0∞,
    let U := B K χ ψ f (aAt a₀ Zf) r b l h false Q
    let P := fun t p => project (fun t => densMeas (f t)) U (t,p)
    let S := fun keep : Finset (Fin N) => mid K χ ψ r₀ M δ H (alpha d e) r b h f a₀ Zf keep P t
    (∀ p : Tag N, p.1 ≠ p.2 → ENNReal.ofReal (Acal d e N r) *
      (∫⁻ Z, (if L/2 < |S (afterTag p) Z| then (1:ℝ≥0∞) else 0) ∂prodLaw (f t) N) ≤ E) →
    ∫⁻ Z, clipCostAt L (S Finset.univ Z) (ustat (fluct (Kr K χ r) (f t)) Z) ∂prodLaw (f t) N ≤
      ENNReal.ofReal (C₀ * (Real.sqrt N * r^rho d e + Acal d e N r * b^(3/2:ℝ))) +
        (ENNReal.ofReal C₁ * E + ENNReal.ofReal (2/L) *
          (ENNReal.ofReal (C * r^(2*xStar e)) + ENNReal.ofReal (D*Acal d e N r*r^(rho d e-1)*h^2*H))) := by
  obtain ⟨τ,hτ,C,D,hC,hD,N₀,hc⟩ := mid_deletion hd hK2 hs hKb hr hw hf₀ ha₀ hT hsol hZ hχ hr₀
    hd35 hr₀d hκ hαs he δ hδ0 hδ1 hψ c₂
  obtain ⟨C₀,hC₀,herr⟩ := fine_C_error hd hK2 hs hKb hr hw hf₀ ha₀ hT hsol hZ hχ hψ hαs
  obtain ⟨_,C₁,_,hC₁,hpair⟩ := marked_pair_bounds hd hK2 hs hKb hr hw hf₀ ha₀ hT hsol hZ hχ hψ hαs
  refine ⟨τ,hτ,C,D,C₀,C₁,hC,hD,hC₀,hC₁,N₀,?_⟩
  intro N hN H M hR t ht b hb r hrr hrb hbb h hh ha Q hQ l L hL E U P S hB
  have hN2 : 2 ≤ N := by exact_mod_cast hR.1
  have hH := KineticRiesz.Impl.LaneC.PropGradientAux.shiftRegime_H_pos hR
  have hM := shiftRegime_M_pos hR
  have hp := isProbabilityMeasure_densMeas_sol hf₀ hsol ht
  have hU := (mid_raw_mass hd hK2 hs hKb hr hw hf₀ ha₀ hT hsol hZ hχ hψ hrr.1 hb.1 hh.1 ht hQ
    (fun u hu => ⟨(hpair r hrr b hb u hu).1,(hpair r hrr b hb u hu).2.1⟩) l).1
  have hP : Measurable (P t) := recenter_meas (μ := densMeas (f t)) hU
  have hS : ∀ A, Measurable (S A) :=
    mid_meas hd hK2 hs hKb hr hw hf₀ ha₀ hT hsol hZ hχ hψ hr₀ hM hH hrr.1 hb.1 hh.1 ht hP
  obtain ⟨hu,hum,_⟩ := hpair r hrr b hb t ht
  have hE := herr N hN2 r hrr b hb t ht
  simp_rw [fineC_ustat] at hE
  refine clipCost_error L _ (hS _) hu hE (clip_mid_fold hN2 (densMeas (f t)) hu hS hL hC₁ hrr.1 hum
    (fun p x y => mid_unchanged p x y) hB ?_)
  exact hc N hN H M hR t ht b hb r hrr hrb hbb h hh ha Q hQ l

#print axioms clip_mid_fold
#print axioms mid_clip_rate
end KineticRiesz.Pro.MainC

end
end

/-! The three unweighted tail probabilities in the second range. -/
set_option autoImplicit false
@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal
namespace KineticRiesz.Pro.MainC
open KineticRiesz.Exponents KineticRiesz.LaneC.Sec2

section General
variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {f g h : X → ℝ}
  {N d j : ℕ} {A C D E L ξ c₀ e r γ κ : ℝ}

lemma mid_markov (hj : 1 ≤ j) (hL : 0 < L) (hm : eLpNorm f j μ ≠ ⊤) :
    μ {x | L < |f x|} ≤ (eLpNorm f j μ)^j/(ENNReal.ofReal L)^j := by
  have hmf := aestronglyMeasurable_of_eLpNorm_ne_top hm
  rw [Impl.LemMom.eLpNorm_nat_pow _ _ hmf j hj]
  refine le_trans (b := μ {x | ENNReal.ofReal L ^ j ≤ ‖f x‖ₑ^j}) (measure_mono ?_)
    (meas_ge_le_lintegral_div (hmf.aemeasurable.enorm.pow_const j) (by positivity) (by finiteness))
  intro x hx
  change ENNReal.ofReal L ^ j ≤ ‖f x‖ₑ^j
  apply pow_le_pow_left'
  rw [Real.enorm_eq_ofReal_abs]
  exact ENNReal.ofReal_le_ofReal (le_of_lt hx)

theorem mid_speed_tail (hj : 1 ≤ j) (hξ : 0 < ξ) (hγ : γ ≤ c₀*(ξ*j)-1)
    (hN : 1 ≤ (N:ℝ)) (hr : r ∈ Ioc (0:ℝ) 1) (hrt : r ≤ (N:ℝ)^(-c₀))
    (hρ : 0 < rho d e) (hC : 0 ≤ C)
    (hm : eLpNorm f j μ ≤ ENNReal.ofReal (C*r^(2*ξ))) :
    ENNReal.ofReal (Acal d e N r) * μ {x | r^ξ/8 < |f x|} ≤
      ENNReal.ofReal ((8*C)^j * (N:ℝ)^(-γ)) := by
  have hN₀ : (0:ℝ) < N := by linarith
  have hr₀ := hr.1
  have hL : 0 < r^ξ/8 := by positivity
  have ht := mid_markov hj hL (hm.trans_lt ENNReal.ofReal_lt_top).ne
  refine (mul_le_mul_right (ht.trans (ENNReal.div_le_div_right (pow_le_pow_left' hm j) _)) _).trans ?_
  rw [← ENNReal.ofReal_pow (by positivity),← ENNReal.ofReal_pow hL.le,
    ← ENNReal.ofReal_div_of_pos (by positivity),← ENNReal.ofReal_mul (by unfold Acal; positivity),
    ← div_pow]
  apply ENNReal.ofReal_le_ofReal
  have hrr : C*r^(2*ξ)/(r^ξ/8) = 8*C*r^ξ := by
    rw [two_mul,Real.rpow_add hr₀]; field_simp
  have hA : Acal d e N r ≤ N := mul_le_of_le_one_right (by positivity)
    (Real.rpow_le_one hr₀.le hr.2 hρ.le)
  rw [hrr,mul_pow,← Real.rpow_mul_natCast hr₀.le]
  have hp := Real.rpow_le_rpow hr₀.le hrt (show 0 ≤ ξ*(j:ℝ) by positivity)
  rw [← Real.rpow_mul hN₀.le] at hp
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hp (by positivity))
    (show 0 ≤ Acal d e N r by unfold Acal; positivity)).trans ?_
  rw [mul_left_comm]
  refine mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_right hA (by positivity)).trans ?_)
    (by positivity)
  nth_rw 1 [← Real.rpow_one (N:ℝ)]
  rw [← Real.rpow_add hN₀]
  exact Real.rpow_le_rpow_of_exponent_le hN (by linarith)

lemma mid_three_tails {B₁ B₂ B₃ : ℝ≥0∞} {S : X → ℝ}
    (hL : 0 < L) (hS : ∀ x, S x = f x + (g x - f x) + h x)
    (h₁ : ENNReal.ofReal A * μ {x | L/8 < |f x|} ≤ B₁)
    (h₂ : ENNReal.ofReal A * μ {x | L/8 < |g x - f x|} ≤ B₂)
    (h₃ : ENNReal.ofReal A * μ {x | L/8 < |h x|} ≤ B₃) :
    ENNReal.ofReal A * μ {x | L/2 < |S x|} ≤ B₁+B₂+B₃ := by
  refine le_trans ?_ (add_le_add (add_le_add h₁ h₂) h₃)
  rw [← mul_add,← mul_add]
  refine mul_le_mul_right (le_trans (measure_mono ?_)
    ((measure_union_le _ _).trans (add_le_add (measure_union_le _ _) le_rfl))) _
  intro x hx
  change L/2 < |S x| at hx
  rw [hS x] at hx
  by_contra! hn
  simp only [mem_union,mem_ofPred_eq,not_or,not_lt] at hn
  linarith [abs_add_le (f x) (g x-f x),abs_add_le (f x+(g x-f x)) (h x),hn.1.1,hn.1.2,hn.2]

lemma mid_clip_probability {L U : ℝ} (_hL : 0 < U) (hu : U ≤ L) :
    (∫⁻ x, (if L/2 < |f x| then (1:ℝ≥0∞) else 0) ∂μ) ≤ μ {x | U/2 < |f x|} := by
  let B := {x | U/2 < |f x|}
  refine le_trans (b := ∫⁻ x, B.indicator (fun _ => (1:ℝ≥0∞)) x ∂μ) (lintegral_mono ?_)
    ((lintegral_indicator_const_le _ _).trans_eq (one_mul _))
  intro x
  dsimp only
  split_ifs with hx
  · rw [indicator_of_mem (show x ∈ B from (by change U/2 < |f x|; linarith))]
  · exact zero_le

theorem mid_large {S V : X → ℝ} {U : ℝ} (hU : 0 < U) (hL : U ≤ L)
    (hA : r^(-2*e) ≤ A) (hr : 0 < r) (hN : 0 < (N:ℝ)) (hC : 0 ≤ C)
    (hp : ENNReal.ofReal A * μ {x | U/2 < |S x|} ≤ ENNReal.ofReal (E*(N:ℝ)^(-γ)))
    (hv : Measurable V) (hB : eLpNorm V 2 μ ≤ ENNReal.ofReal (C*r^(-e))) (hE : 0 ≤ E) :
    ∫⁻ x, clipCostAt L (S x) (V x) ∂μ ≤
      ENNReal.ofReal ((C^2+E)*(N:ℝ)^(-(γ/2))) := by
  let D := A*(N:ℝ)^(γ/2)
  have hA' : 0 < A := (Real.rpow_pos_of_pos hr _).trans_le hA
  have hd : 0 < D := by unfold D; positivity
  let B := {x | U/2 < |S x|}
  have hpt (x : X) : clipCostAt L (S x) (V x) ≤
      ENNReal.ofReal D⁻¹ * ‖V x‖ₑ^2 + B.indicator (fun _ => ENNReal.ofReal D) x := by
    rw [clipCostAt_eq]
    split_ifs with hx
    · rw [mul_one,Real.enorm_eq_ofReal_abs]
      rcases le_total |V x| D with h | h
      · rw [indicator_of_mem (show x ∈ B from (by change U/2 < |S x|; linarith))]
        exact le_add_left (ENNReal.ofReal_le_ofReal h)
      · apply le_add_right
        rw [← ENNReal.ofReal_pow (abs_nonneg _),← ENNReal.ofReal_mul (by positivity)]
        apply ENNReal.ofReal_le_ofReal
        rw [le_inv_mul_iff₀ hd,sq]
        exact mul_le_mul_of_nonneg_right h (abs_nonneg _)
    · rw [mul_zero]; exact zero_le
  refine (lintegral_mono hpt).trans ?_
  rw [lintegral_add_left (show Measurable (fun x => ENNReal.ofReal D⁻¹ * ‖V x‖ₑ^2) from measurable_const.mul (hv.enorm.pow_const 2)),
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    Impl.LemMom.lintegral_sq_eq_eLpNorm _ _ hv.aestronglyMeasurable, add_mul (C^2),
    ENNReal.ofReal_add (by positivity) (by positivity)]
  refine add_le_add ((mul_le_mul_right (pow_le_pow_left' hB 2) _).trans ?_)
    ((lintegral_indicator_const_le _ _).trans ?_)
  · rw [← ENNReal.ofReal_pow (by positivity),← ENNReal.ofReal_mul (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    rw [mul_pow,← Real.rpow_mul_natCast hr.le,show -e*↑(2:ℕ) = -2*e by push_cast;ring]
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hA (sq_nonneg C)) (by positivity)).trans_eq ?_
    unfold D
    rw [Real.rpow_neg hN.le]
    field_simp
  · change ENNReal.ofReal (A*(N:ℝ)^(γ/2))*μ B ≤ _
    rw [mul_comm A,ENNReal.ofReal_mul (by positivity),mul_assoc]
    refine (mul_le_mul_right hp _).trans_eq ?_
    rw [← ENNReal.ofReal_mul (by positivity),mul_left_comm,← Real.rpow_add hN,
      show γ/2 + -γ = -(γ/2) by ring]

#print axioms mid_markov
#print axioms mid_speed_tail
#print axioms mid_three_tails
#print axioms mid_large

end General
section Powers
variable {N d : ℕ} {s xs e a c₀ c₁ c₂ κ p ξ γ h₀ r q c H L : ℝ}

theorem mid_endpoint_power (hd : 3 ≤ d) (hβ : 0 ≤ beta e) (hk : κ < xStar e)
    (hN : 0 < (N:ℝ)) (hr : r ∈ Ioc (0:ℝ) 1)
    (ha : Acal d e N r ≤ r^(-2*e)) (he : e < 1/2) :
    Real.sqrt N * r^rho d e + Acal d e N r * (bb d e κ N r)^(3/2:ℝ) ≤ 2*r^xStar e := by
  have hr₀ := hr.1
  have hd' : (3:ℝ) ≤ d := by exact_mod_cast hd
  rw [two_mul]
  refine add_le_add ?_ ?_
  · apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,Real.sq_sqrt hN.le,sq (r^rho d e),← mul_assoc (N:ℝ) (r^rho d e) (r^rho d e)]
    change Acal d e N r * r^rho d e ≤ _
    refine (mul_le_mul_of_nonneg_right ha (by positivity)).trans ?_
    rw [← Real.rpow_add hr₀, ← Real.rpow_mul_natCast hr₀.le]
    apply Real.rpow_le_rpow_of_exponent_ge hr₀ hr.2
    unfold xStar rho alpha; push_cast; linarith
  unfold bb
  rcases le_total (r^beta e) (lam d e κ N r ^ (2/3:ℝ)) with h | h
  · have hl : 0 < lam d e κ N r := by unfold lam; positivity
    rw [max_eq_right h,← Real.rpow_mul hl.le,show 2/3*(3/2:ℝ)=1 by norm_num,
      Real.rpow_one,Acal,score_lambda_eq d e κ hN hr₀]
    exact Real.rpow_le_rpow_of_exponent_ge hr₀ hr.2 (by linarith)
  rw [max_eq_left h,← Real.rpow_mul hr₀.le]
  refine (mul_le_mul_of_nonneg_right ha (by positivity)).trans ?_
  rw [← Real.rpow_add hr₀]
  apply Real.rpow_le_rpow_of_exponent_ge hr₀ hr.2
  unfold beta at hβ
  unfold beta xStar
  linarith

theorem mid_source_clip_power {D : ℝ} (hN : 1 ≤ (N:ℝ)) (hr : 0 < r)
    (hrc : r = (N:ℝ)^(-c)) (hD : 0 ≤ D) (hh₀ : h₀ ∈ Ioc (0:ℝ) 1)
    (hL : r^ξ ≤ L) (hp : clipPowsP d e a ξ q c 2 ≤ -γ) :
    ENNReal.ofReal (2/L) *
      ENNReal.ofReal (D*Acal d e N r*r^(rho d e-1)*(h₀*r^a)^2*(N:ℝ)^(-q)) ≤
      ENNReal.ofReal (2*D*(N:ℝ)^(-γ)) := by
  have hN₀ : 0 < (N:ℝ) := by linarith
  have hL' : 0 < L := (Real.rpow_pos_of_pos hr _).trans_le hL
  have hA : 0 < Acal d e N r := by unfold Acal; positivity
  have hhp : h₀*r^a ≤ r^a := mul_le_of_le_one_left (by positivity) hh₀.2
  have hhp₀ := hh₀.1
  have hrate : Acal d e N r*r^(rho d e-1)*(r^a)^2*(N:ℝ)^(-q)/r^ξ ≤ (N:ℝ)^(-γ) := by
    rw [Acal,← Real.rpow_mul_natCast hr.le,hrc,← Real.rpow_mul hN₀.le,← Real.rpow_mul hN₀.le,
      ← Real.rpow_mul hN₀.le,← Real.rpow_mul hN₀.le]
    nth_rw 1 [← Real.rpow_one (N:ℝ)]
    rw [← Real.rpow_add hN₀,← Real.rpow_add hN₀,← Real.rpow_add hN₀,
      ← Real.rpow_add hN₀,← Real.rpow_sub hN₀]
    apply Real.rpow_le_rpow_of_exponent_le hN
    refine le_trans (le_of_eq ?_) hp
    change _ = uExp d e c - vExp d e a c - q + ξ*c
    unfold uExp vExp; push_cast; ring
  rw [← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal (le_trans ?_ (mul_le_mul_of_nonneg_left hrate (by positivity)))
  rw [show 2/L*(D*Acal d e N r*r^(rho d e-1)*(h₀*r^a)^2*(N:ℝ)^(-q)) =
    2*D*(Acal d e N r*r^(rho d e-1)*(h₀*r^a)^2*(N:ℝ)^(-q)/L) by ring]
  gcongr

#print axioms mid_endpoint_power
#print axioms mid_source_clip_power
end Powers

section Fluct
open KineticRiesz.LaneC.Sec2 KineticRiesz.Impl.LaneC.LemPairAux
open KineticRiesz.Impl.LaneB.Vacuum
variable {d N : ℕ} {K : Pos d → Pos d} {w f₀ : Phase d → ℝ}
    {f : ℝ → Phase d → ℝ} {Φ : ℝ → Phase d → Phase d}
    {χ : Pos d → ℝ}

variable {a : ℝ → Phase d → ℝ} {ψ : ℝ → ℝ} {r b R h t : ℝ} {c : Bool}
    {Q : ℝ → Phase d × Phase d → ℝ → Phase d × Phase d}
    {T L LR : ℝ≥0}

variable {M LG : ℝ≥0}


open KineticRiesz.Exponents KineticRiesz.Impl.LaneD.PairParams
open KineticRiesz.Impl.LaneE.Criterion KineticRiesz.Impl.LaneC.LemFieldderAux

open KineticRiesz.Impl.LaneC.ShiftsAux

open KineticRiesz.Impl.LaneB.LemStats

open KineticRiesz.Impl.LaneC.PropGradientAux KineticRiesz.Impl.LaneC.PairFlow
open Metric

variable {s CK e a' c₀ c₁ c₂ κ p ξ γ : ℝ}

theorem mid_force_scale (hd : 2 ≤ d) (hK2 : ContDiffOn ℝ 2 K {0}ᶜ)
    (hs : 0 ≤ s) (hKb : KernelBounds s CK K) (hr : EqRange d s)
    (hw : IsAdmissibleWeight w) (hf₀ : IsLengthAdmissible w f₀)
    {a₀ : Phase d → ℝ} {Ca : ℝ} (ha₀ : IsLengthWitness w f₀ a₀ Ca)
    (hT0 : 0 < (T:ℝ)) (hT : ENNReal.ofReal T < vlasovTStar K w f₀)
    (hsol : IsWeightedCharSol K w f₀ T f Φ)
    {Z : Icc (0 : ℝ) T → Icc (0 : ℝ) T → Phase d → Phase d}
    (hZ : IsVlasovTwoTimeFlowOn K T (fun t : Icc (0 : ℝ) T => f t) Z)
    (hχ : IsRadialCutoff χ) (hψ : IsScoreCutoff ψ) (hpow : FirstPowers d s e a' c₀ c₁ c₂ κ p ξ γ) :
    ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, ∀ r ∈ Ioc (0 : ℝ) (1/2), ∀ t ∈ Icc (0 : ℝ) T,
      Measurable (ustat (N:=N) (fluct (Kr K χ r) (f t))) ∧
      eLpNorm (ustat (fluct (Kr K χ r) (f t))) 2 (prodLaw (f t) N) ≤
        ENNReal.ofReal (2*C*r^(-e)) := by
  obtain ⟨C,hC,hscale⟩ := score_scale hd hK2 hs hKb hr hw hf₀ ha₀ hT0 hT hsol hZ hχ hψ hpow
  obtain ⟨_,_,hK⟩ := kr_bounds hd hs hK2 hKb hχ
  refine ⟨C,hC,?_⟩
  intro N r hrr t ht
  have htμ := isProbabilityMeasure_densMeas_sol hf₀ hsol ht
  have hg := (hsol.regular t ht).1
  have hgp := isProbDensity_of_continuous hg.continuous (hsol.nonneg t ht) htμ
  have hkm := (Kr_continuous hχ hK2.continuousOn hrr.1).measurable
  have hscale' := hscale r hrr t ht
  have hk := fluct_centered_bdd hg hgp hkm (hK r hrr.1 hrr.2).1
    (hscale'.trans_lt ENNReal.ofReal_lt_top)
  have hfm := measurable_fluct hg hkm (measurable_force hg.continuous.measurable hkm)
  refine ⟨measurable_ustat hfm, ((lem_stats (d:=d)).1 N _ _ hk).trans ?_⟩
  rw [mul_assoc, ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 2), ENNReal.ofReal_ofNat]
  exact mul_le_mul_right hscale' _

#print axioms mid_force_scale
end Fluct
end KineticRiesz.Pro.MainC

end
end
