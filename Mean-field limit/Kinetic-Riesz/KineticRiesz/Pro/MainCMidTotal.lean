module
public import KineticRiesz.Pro.MainCMidFubini
public import KineticRiesz.Pro.MainCMidMeasured
public import KineticRiesz.Pro.MainCDeleteFine
public import KineticRiesz.Pro.MainCMidDyadic
public import KineticRiesz.Pro.MainCShiftBounds
public import KineticRiesz.Pro.MainCMidInputs
public import KineticRiesz.Pro.MainCMidLag
public import KineticRiesz.Pro.MainCMidInterpCost

/-! Integration over interpolation parameter and moving window. The
bound keeps the lag integral and the exact two gradient normalizations. -/
set_option autoImplicit false
@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal
namespace KineticRiesz.Pro.MainC
open KineticRiesz.LaneC.Sec2 KineticRiesz.Impl.LaneC.LemFieldderAux
open KineticRiesz.Impl.LaneC.ShiftsAux

open KineticRiesz.Impl.LaneC.LemPairAux Fine
open KineticRiesz.Impl.LaneB.Vacuum KineticRiesz.Impl.LaneE.Criterion
variable {d N : ℕ} {K : Pos d → Pos d} {w f₀ : Phase d → ℝ}
    {f : ℝ → Phase d → ℝ} {Φ : ℝ → Phase d → Phase d}
    {χ : Pos d → ℝ} {r₀ M δ H α t u : ℝ} {T : ℝ≥0}
    {Zf : Icc (0 : ℝ) T → Icc (0 : ℝ) T → Phase d → Phase d}

variable {a₀ : Phase d → ℝ} {ψ : ℝ → ℝ} {r b h : ℝ}
namespace Mid

open KineticRiesz.Impl.LaneC.PropGradientAux KineticRiesz.Exponents

def gradient (K : Pos d → Pos d) (χ : Pos d → ℝ) (ψ : ℝ → ℝ)
    (r₀ M δ H α r b : ℝ) (f : ℝ → Phase d → ℝ) (a₀ : Phase d → ℝ)
    {T : ℝ≥0} (Zf : Icc (0 : ℝ) T → Icc (0 : ℝ) T → Phase d → Phase d)
    {N : ℕ} (h t : ℝ) (G : ℝ≥0∞) : Prop :=
  ∀ ξ : ℝ → ℝ, Measurable ξ → (∀ u, |ξ u| ≤ 1) →
  ∀ P : ℝ → Phase d → Pos d →L[ℝ] Pos d, StronglyMeasurable (Function.uncurry P) →
  (∀ u z, ‖P u z‖ ≤ 1) → ∀ A o : Bool, ∀ ζ ∈ Icc (0:ℝ) 1,
  eLpNorm (Qgrad (N:=N) K χ ψ r₀ M δ H α r b h (max (t-h) 0) t ζ f a₀ Zf Finset.univ ξ P A o o) 2
      (densAtN f t N) ≤ G

def gradCost (C h : ℝ) (B : Bool) (G : ℝ≥0∞) := ENNReal.ofReal (factor C h B / h) * (G+G)
def weightCost (C h H : ℝ) (G J : ℝ≥0∞) (N : ℕ) :=
  ‖H‖ₑ * gradCost C h true G + ENNReal.ofReal (N:ℝ) * (J * ENNReal.ofReal h)

def sumCost (C h H : ℝ) (G J W : ℝ≥0∞) (N : ℕ) :=
  ‖h⁻¹‖ₑ * weightCost C h H G J N +
    (‖H‖ₑ * gradCost C h false G + (gradCost C h true G + W))

theorem interp_joint (hd : 2 ≤ d) (hK2 : ContDiffOn ℝ 2 K {0}ᶜ)
    {s CK : ℝ} (hs : 0 ≤ s) (hKb : KernelBounds s CK K) (hr : EqRange d s)
    (hw : IsAdmissibleWeight w) (hsol : IsWeightedCharSol K w f₀ T f Φ)
    (hZ : IsVlasovTwoTimeFlowOn K T (fun t : Icc (0 : ℝ) T => f t) Zf)
    (hf₀ : IsLengthAdmissible w f₀) (hχ : IsRadialCutoff χ)
    (hr₀ : 0 < r₀) (hM : 0 < M) (δ : ℝ) (hH : 0 < H) (α : ℝ)
    {Ca : ℝ} (ha₀ : IsLengthWitness w f₀ a₀ Ca)
    (hT : ENNReal.ofReal T < vlasovTStar K w f₀)
    (hψ : IsScoreCutoff ψ) (hrpos : 0 < r) (hb : b ∈ Ioc (0:ℝ) 1) (ht : t ∈ Icc (0:ℝ) T)
    (hh : 0 < h) {ξ : ℝ → ℝ} (hξ : Measurable ξ) (N : ℕ) :
    let I := (Finset.univ : Finset (Fin N))
    let P := fun a => principal K χ ψ r₀ M δ H α r b f a₀ Zf h t a I ξ false true
    let R := fun a => interpError K χ ψ r₀ M δ H α r b f a₀ Zf I ξ t a
    let A := fun a z => pairAggr I (fun i j => ∫ u in max (t-h) 0..t, R a z i j u)
    (Measurable fun p : Config d N × ℝ => A p.2 p.1) ∧
    (Measurable fun p : Config d N × ℝ => P p.2 p.1) ∧
    (∀ a, ∀ i j : Fin N, Measurable fun p : Config d N × ℝ => R a p.1 i j (projIcc 0 (T:ℝ) T.2 p.2)) := by
  intro I P R A
  let π := fun u => (projIcc 0 (T:ℝ) T.2 u : ℝ)
  have hπ : Measurable π := (continuous_subtype_val.comp continuous_projIcc).measurable
  have hme (i j : Fin N) := interp_meas hd hK2 hs hKb hr hw hsol hZ hf₀ hχ hr₀ hM δ hH α ha₀ hT hψ hrpos hb ht hξ
    (hπ.comp (show Measurable (fun p : (Config d N × ℝ) × ℝ => p.2) from measurable_snd)) (measurable_fst.comp measurable_fst)
    (fun p => (projIcc 0 (T:ℝ) T.2 p.2).2) (measurable_snd.comp measurable_fst) I i j
  have hA : Measurable fun p : Config d N × ℝ => A p.2 p.1 :=
    measurable_window (E:=fun p : Config d N × ℝ => R p.2 p.1) hh ht (fun i j => (hme i j).1)
  let E := fun (p : Config d N × ℝ) =>
    let D := fun (i j : Fin N) (u : ℝ) => block Zf true u t (p.1 i)
      (Afield K χ r₀ M δ H α f Zf I p.1 i j t false)
    joint K χ ψ r₀ M δ H α r b f a₀ Zf I ξ p.1 t p.2 D
  have hP : Measurable fun p : Config d N × ℝ => P p.2 p.1 :=
    measurable_window (E:=E) hh ht (fun i j => (hme i j).2 false true)
  exact ⟨hA,hP,fun a i j =>
    (hme i j).1.comp ((measurable_fst.prodMk (measurable_const (a:=a))).prodMk measurable_snd)⟩

#print axioms interp_joint

private theorem combine_interp {X : Type} [MeasurableSpace X] {μ : Measure X} [SFinite μ]
    {P A W : ℝ → X → ℝ} {G J : ℝ≥0∞}
    (hA : Measurable fun p : X × ℝ => A p.2 p.1)
    (hP : Measurable fun p : X × ℝ => P p.2 p.1)
    (hw : ∀ z, W 1 z - W 0 z = ∫ a in (0:ℝ)..1, A a z - H * P a z)
    (h₁ : ∀ a ∈ Icc (0:ℝ) 1, ∫⁻ z, ‖P a z‖ₑ ∂μ ≤ G)
    (h₂ : ∀ a ∈ Icc (0:ℝ) 1, ∫⁻ z, ‖A a z‖ₑ ∂μ ≤ J) :
    ∫⁻ z, ‖W 1 z - W 0 z‖ₑ ∂μ ≤ ‖H‖ₑ * G + J := by
  let D := fun z a => (-H) * P a z + A a z
  have he (z) : W 1 z - W 0 z = ∫ a in (0:ℝ)..1, D z a := by
    refine (hw z).trans (intervalIntegral.integral_congr fun a _ => ?_)
    unfold D
    ring
  refine le_trans (b:=∫⁻ z, ‖∫ a in (0:ℝ)..1, D z a‖ₑ ∂μ) ?_ ?_
  · exact lintegral_mono fun z => (congrArg (fun w : ℝ => ‖w‖ₑ) (he z)).le
  refine unit_bound (μ:=μ) (F:=D) (((measurable_const (a:=-H)).mul hP).add hA) (fun a ha => ?_)
  have hpa : Measurable (P a) := hP.comp (measurable_id.prodMk (measurable_const (a:=a)))
  have hf := weighted_add_bound (c := -H) hpa (h₁ a ha) (h₂ a ha)
  rw [enorm_neg] at hf
  exact hf

theorem interp_bound (hd : 2 ≤ d) (hK2 : ContDiffOn ℝ 2 K {0}ᶜ)
    {s CK : ℝ} (hs : 0 ≤ s) (hKb : KernelBounds s CK K) (hr : EqRange d s)
    (hw : IsAdmissibleWeight w) (hsol : IsWeightedCharSol K w f₀ T f Φ)
    (hZ : IsVlasovTwoTimeFlowOn K T (fun t : Icc (0 : ℝ) T => f t) Zf)
    (hf₀ : IsLengthAdmissible w f₀) (hχ : IsRadialCutoff χ)
    (hr₀ : 0 < r₀) (hM : 0 < M) (δ : ℝ) (hH : 0 < H) (α : ℝ)
    {Ca : ℝ} (ha₀ : IsLengthWitness w f₀ a₀ Ca)
    (hT : ENNReal.ofReal T < vlasovTStar K w f₀)
    (hψ : IsScoreCutoff ψ) (hrpos : 0 < r) (hb : b ∈ Ioc (0:ℝ) 1) (ht : t ∈ Icc (0:ℝ) T)
    (hh : 0 < h) (hN : 2 ≤ N) {C : ℝ} (hj : jacControl Zf C) {G J : ℝ≥0∞}
    (hg : gradient (N:=N) K χ ψ r₀ M δ H α r b f a₀ Zf h t G)
    {ξ : ℝ → ℝ} (hξ : Measurable ξ) (hξ1 : ∀ u, |ξ u| ≤ 1) (hc : ContinuousOn ξ (Icc (max (t-h) 0) t))
    (hI : ∀ u ∈ Icc (max (t-h) 0) t, u < t → ∀ ζ ∈ Icc (0:ℝ) 1, ∀ i j : Fin N, i ≠ j →
      ∫⁻ z, ‖interpError K χ ψ r₀ M δ H α r b f a₀ Zf Finset.univ ξ t ζ z i j u‖ₑ ∂densAtN f t N ≤ J) :
    let W := fun a => midW (N:=N) K χ ψ r₀ M δ H α r b h (max (t-h) 0) t a f a₀ Zf
      Finset.univ Finset.univ ξ
    ∫⁻ z, ‖W 1 z - W 0 z‖ₑ ∂densAtN f t N ≤ weightCost C h H G J N := by
  intro W
  let l := max (t-h) 0
  let μ := densAtN f t N
  have : IsProbabilityMeasure (densMeas (f t)) := isProbabilityMeasure_densMeas_sol hf₀ hsol ht
  have : IsProbabilityMeasure μ := by change IsProbabilityMeasure (prodLaw (f t) N); unfold prodLaw; infer_instance
  let I := (Finset.univ : Finset (Fin N))
  let P := fun a => principal K χ ψ r₀ M δ H α r b f a₀ Zf h t a I ξ false true
  let R := fun a => interpError K χ ψ r₀ M δ H α r b f a₀ Zf I ξ t a
  let A := fun a z => pairAggr I (fun i j => ∫ u in l..t, R a z i j u)
  obtain ⟨hA,hP,hme⟩ := interp_joint hd hK2 hs hKb hr hw hsol hZ hf₀ hχ hr₀ hM δ hH α ha₀ hT hψ hrpos hb ht hh hξ N
  refine combine_interp (μ:=μ) (P:=P) (A:=A) (W:=W) (H:=H)
    (G:=gradCost C h true G) (J:=ENNReal.ofReal (N:ℝ) * (J * ENNReal.ofReal h)) hA hP ?_ ?_ ?_
  · exact interpolation hd hK2 hs hKb hr hw hsol hZ hf₀ hχ hr₀ hM δ hH α ha₀ hT hψ hrpos hb ht hh hj hξ hξ1 hc I
  · intro a ha
    exact grad_l1 (μ:=μ) (principal_bound hd hK2 hs hKb hr hw hsol hZ hf₀ hχ hr₀ hM δ hH α ha₀ hT hψ hrpos hb ht hh a I hξ hξ1 hj false true
      (fun P hP hP1 o => hg ξ hξ hξ1 P hP hP1 false o a ha))
  · intro a ha
    refine (window_bound (μ:=μ) (E:=R a) (B:=fun _ => J) hN hh ht (hme a) (fun u hu hut => hI u hu hut a ha)).trans ?_
    rw [setLIntegral_const,Real.volume_Ioc]
    exact mul_le_mul_right (mul_le_mul_right (ENNReal.ofReal_le_ofReal
      (by linarith [le_max_left (t-h) (0:ℝ)])) _) _

theorem material_bound (hd : 2 ≤ d) (hK2 : ContDiffOn ℝ 2 K {0}ᶜ)
    {s CK : ℝ} (hs : 0 ≤ s) (hKb : KernelBounds s CK K) (hr : EqRange d s)
    (hw : IsAdmissibleWeight w) (hsol : IsWeightedCharSol K w f₀ T f Φ)
    (hZ : IsVlasovTwoTimeFlowOn K T (fun t : Icc (0 : ℝ) T => f t) Zf)
    (hf₀ : IsLengthAdmissible w f₀) (hχ : IsRadialCutoff χ)
    (hr₀ : 0 < r₀) (hM : 0 < M) (δ : ℝ) (hH : 0 < H) (α : ℝ)
    {Ca : ℝ} (ha₀ : IsLengthWitness w f₀ a₀ Ca)
    (hT : ENNReal.ofReal T < vlasovTStar K w f₀)
    (hψ : IsScoreCutoff ψ) (hrpos : 0 < r) (hb : b ∈ Ioc (0:ℝ) 1) (hh : 0 < h) (hN : 2 ≤ N)
    {C : ℝ} (hj : jacControl Zf C) {G J : ℝ≥0∞} {B : ℝ → ℝ → ℝ≥0∞}
    (hg : ∀ t ∈ Icc (0:ℝ) T, gradient (N:=N) K χ ψ r₀ M δ H α r b f a₀ Zf h t G)
    (hI : ∀ t ∈ Icc (0:ℝ) T, ∀ u ∈ Icc (max (t-h) 0) t, u < t →
      ∀ ζ ∈ Icc (0:ℝ) 1, ∀ i j : Fin N, i ≠ j →
      ∫⁻ z, ‖interpError K χ ψ r₀ M δ H α r b f a₀ Zf Finset.univ (fun _ => 1) t ζ z i j u‖ₑ
        ∂densAtN f t N ≤ J)
    (hR : ∀ t ∈ Icc (0:ℝ) T, ∀ u ∈ Icc (max (t-h) 0) t, u < t →
      ∀ i j : Fin N, i ≠ j → ∫⁻ z, ‖remPair K χ ψ r₀ M δ H α r b f a₀ Zf
        (clipTriangle t h) t z i j u‖ₑ ∂densAtN f t N ≤ B t u) :
    ∀ᵐ t ∂volume.restrict (Icc (0:ℝ) T),
      ∫⁻ z, ‖material K (Y K χ ψ r₀ M δ H α r b f a₀ Zf h) t z +
        midR K χ ψ r b h f a₀ Zf t z‖ₑ ∂prodLaw (f t) N ≤
        sumCost C h H G J (ENNReal.ofReal (N:ℝ) * ∫⁻ u in Ioc (max (t-h) 0) t, B t u) N := by
  have hY := Y_triangular hd hK2 hs hKb hr hw hsol hZ hf₀ hχ hr₀ hM δ hH α ha₀ hT hψ hrpos hb hh hN hj (fun t => clipTriangle t h)
    (fun t => clipTriangle_meas t h) (fun t => clipTriangle_le t h) (fun t u hu => clipTriangle_eq hh hu)
  filter_upwards [ae_restrict_mem measurableSet_Icc,hY] with t ht htY
  let μ := densAtN f t N
  let ξ := clipTriangle t h
  let I := (Finset.univ : Finset (Fin N))
  let W := fun a => midW K χ ψ r₀ M δ H α r b h (max (t-h) 0) t a f a₀ Zf I I (fun _ => 1)
  let P := fun o => principal K χ ψ r₀ M δ H α r b f a₀ Zf h t 1 I ξ o o
  let R := remPair (N:=N) K χ ψ r₀ M δ H α r b f a₀ Zf ξ t
  let A := fun z => pairAggr I (fun i j => ∫ u in max (t-h) 0..t, R z i j u)
  let π := fun u => (projIcc 0 (T:ℝ) T.2 u : ℝ)
  have hπ : Measurable π := (continuous_subtype_val.comp continuous_projIcc).measurable
  have : IsProbabilityMeasure (densMeas (f t)) := isProbabilityMeasure_densMeas_sol hf₀ hsol ht
  have : IsProbabilityMeasure μ := by change IsProbabilityMeasure (prodLaw (f t) N); unfold prodLaw; infer_instance
  have hξ := clipTriangle_meas t h
  have hξ1 := clipTriangle_le t h
  have hπu : Measurable (fun p : Config d N × ℝ => π p.2) := hπ.comp measurable_snd
  have hπs (p : Config d N × ℝ) : π p.2 ∈ Icc (0:ℝ) T := (projIcc 0 (T:ℝ) T.2 p.2).2
  have hrm (i j : Fin N) : Measurable fun p : Config d N × ℝ => R p.1 i j (π p.2) :=
    rem_meas hd hK2 hs hKb hr hw hsol hZ hf₀ hχ hr₀ hM δ hH α ha₀ hT hψ hrpos hb ht hξ hπu measurable_fst hπs i j
  have hp (o : Bool) : Measurable (P o) := by
    refine measurable_window (N:=N) (E:=fun z i j u =>
      principalPair K χ ψ r₀ M δ H α r b f a₀ Zf ξ t 1 o o z i j u) hh ht ?_
    intro i j
    exact (interp_meas hd hK2 hs hKb hr hw hsol hZ hf₀ hχ hr₀ hM δ hH α ha₀ hT hψ hrpos hb ht hξ hπu measurable_fst hπs (measurable_const (a:=(1:ℝ))) I i j).2 o o
  have hmA : Measurable A := measurable_window (E:=R) hh ht hrm
  have hp' (o : Bool) : ∫⁻ z, ‖P o z‖ₑ ∂μ ≤ gradCost C h o G :=
    grad_l1 (μ:=μ) (principal_bound hd hK2 hs hKb hr hw hsol hZ hf₀ hχ hr₀ hM δ hH α ha₀ hT hψ hrpos hb ht hh 1 I hξ hξ1 hj o o
      (fun P hP hP1 j => hg t ht ξ hξ hξ1 P hP hP1 o j 1 ⟨zero_le_one,le_rfl⟩))
  have hA := window_bound (μ:=μ) (E:=R) (B:=B t) hN hh ht hrm (hR t ht)
  have hW : ∫⁻ z, ‖W 1 z - W 0 z‖ₑ ∂μ ≤ weightCost C h H G J N :=
    interp_bound hd hK2 hs hKb hr hw hsol hZ hf₀ hχ hr₀ hM δ hH α ha₀ hT hψ hrpos hb ht hh hN hj (hg t ht) (measurable_const (a:=(1:ℝ)))
      (fun _ => (abs_one : |(1:ℝ)| = 1).le) continuousOn_const (hI t ht)
  have hPA := weighted_add_bound (c:=1) (hp true) (hp' true) hA
  simp only [one_mul,enorm_one] at hPA
  have hPA' := weighted_add_bound (c:=H) (hp false) (hp' false) hPA
  let F := fun z => H * P false z + (P true z + A z)
  have hF : Measurable F := ((measurable_const (a:=H)).mul (hp false)).add ((hp true).add hmA)
  refine le_trans (b:= ∫⁻ z, ‖h⁻¹‖ₑ * ‖W 1 z - W 0 z‖ₑ + ‖F z‖ₑ ∂μ) ?_ ?_
  · refine lintegral_mono_ae ?_
    filter_upwards [htY] with z hz
    have he : material K (Y K χ ψ r₀ M δ H α r b f a₀ Zf h) t z + midR K χ ψ r b h f a₀ Zf t z =
        -(h⁻¹ * (W 1 z - W 0 z)) + F z := by
      unfold F
      rw [← add_assoc (H * P false z)]
      exact hz.2
    rw [he]
    simpa only [enorm_neg,enorm_mul] using enorm_add_le (-(h⁻¹ * (W 1 z - W 0 z))) (F z)
  · rw [lintegral_add_right _ hF.enorm,lintegral_const_mul' _ _ enorm_ne_top]
    exact add_le_add (mul_le_mul_right hW _) hPA'

#print axioms interp_bound
#print axioms material_bound
end Mid
end KineticRiesz.Pro.MainC

end
end

/-! Common shift choices and scale constants for the middle interval. -/
set_option autoImplicit false
@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal
namespace KineticRiesz.Pro.MainC
open KineticRiesz.LaneC.Sec2 KineticRiesz.Impl.LaneC.LemFieldderAux
open KineticRiesz.Impl.LaneC.ShiftsAux

open KineticRiesz.Impl.LaneC.LemPairAux Fine
open KineticRiesz.Impl.LaneB.Vacuum KineticRiesz.Impl.LaneE.Criterion
variable {d N : ℕ} {K : Pos d → Pos d} {w f₀ : Phase d → ℝ}
    {f : ℝ → Phase d → ℝ} {Φ : ℝ → Phase d → Phase d}
    {χ : Pos d → ℝ} {r₀ M δ H α t u : ℝ} {T : ℝ≥0}
    {Zf : Icc (0 : ℝ) T → Icc (0 : ℝ) T → Phase d → Phase d}

variable {a₀ : Phase d → ℝ} {ψ : ℝ → ℝ} {r b h : ℝ}
namespace Mid

open KineticRiesz.Impl.LaneC.PropGradientAux KineticRiesz.Exponents

variable {s xs e₂ ε e a c₀ c₁ c₂ κ h₀ p ξ γ : ℝ} {n₀ N₀ : ℕ}

theorem gradient_inputs (hd35 : 3 ≤ d ∧ d ≤ 5)
    (hrow : IsTableRow d e₂ xs ε e a c₀ c₁ c₂)
    (hpow : AllPowers d s xs e a c₀ c₁ c₂ κ p ξ γ)
    (hshift : shiftBounds K χ ψ f a₀ T Zf xs e a c₀ c₁ c₂ κ δ h₀ p n₀ N₀) :
    ∃ G g : ℝ, 0 ≤ G ∧ 0 < g ∧
    ∀ N : ℕ, N₀ ≤ N → 2 ≤ N → ∀ n : ℕ, n₀ ≤ n →
      (N:ℝ)^(-c₁) ≤ (2:ℝ)^(-(n:ℝ)) → (2:ℝ)^(-(n:ℝ)) < (N:ℝ)^(-c₀) →
    ∀ t ∈ Icc (0:ℝ) T,
    let r := (2:ℝ)^(-(n:ℝ))
    let c := -Real.log r / Real.log N
    let r₀ := (2:ℝ)^(-(n₀:ℝ))
    let M := (N:ℝ)^(-shiftM d xs c₀ c₁ c)
    let H := (N:ℝ)^(-shiftQ d xs c₀ c₁ c)
    let h := h₀ * r^a
    let b := bb d e κ N r
    gradient (N:=N) K χ ψ r₀ M δ H (alpha d e) r b f a₀ Zf h t (ENNReal.ofReal (G * (N:ℝ)^(-g))) := by
  obtain ⟨_,⟨G,g,hg,hG⟩,_⟩ := hshift hd35
  refine ⟨|G|,g,abs_nonneg _,hg,?_⟩
  intro N hN₀ hN n hn h₁ h₀' t ht r c r₀ M H h b ξ hξ hξ1 P hP hP1 A o ζ hζ
  have hN1 : 1 < (N:ℝ) := by exact_mod_cast (show 1 < N by omega)
  have h₂ := (Real.rpow_le_rpow_of_exponent_le hN1.le (neg_le_neg hpow.hc2)).trans h₁
  have hp := (shift_params_radius hrow hN1 h₂ h₀').2.2
  have hv := (hG N hN₀ hN n hn h₂ h₀' _ _ hp t ht ∅ (by simp) ξ hξ hξ1).1 h₁ P hP hP1 A o o ζ hζ
  have hq := hv.1.trans (ENNReal.ofReal_le_ofReal (hv.2.trans
    (mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity))))
  simpa only [if_pos h₁,Finset.sdiff_empty] using! hq

theorem sumCost_le {C D G g I J L β : ℝ} {W : ℝ≥0∞}
    (hC : 0 ≤ C) (hD : 0 ≤ D) (hG : 0 ≤ G) (hI : 0 ≤ I) (hJ : 0 ≤ J) (hL : 0 ≤ L)
    (hN : 1 ≤ (N:ℝ)) (hh : 0 < h) (hH : 0 ≤ H) (hHh : H ≤ D*h)
    (hj : (N:ℝ) * J ≤ I * (N:ℝ)^(-β)) (hw : W ≤ ENNReal.ofReal (L * (N:ℝ)^(-β))) :
    sumCost C h H (ENNReal.ofReal (G * (N:ℝ)^(-g))) (ENNReal.ofReal J) W N ≤
      ENNReal.ofReal ((2*C*(1+2*D)*G + I + L) * (N:ℝ)^(-min g β)) := by
  let y := (N:ℝ)^(-min g β)
  let x := G * (N:ℝ)^(-g)
  have hx : 0 ≤ x := by unfold x; positivity
  have hy : 0 ≤ y := by unfold y; positivity
  have hx' : x ≤ G * y := mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le hN (neg_le_neg (min_le_left _ _))) hG
  have hy' : (N:ℝ)^(-β) ≤ y := Real.rpow_le_rpow_of_exponent_le hN (neg_le_neg (min_le_right _ _))
  unfold sumCost weightCost gradCost factor
  simp only [Bool.false_eq_true,↓reduceIte,Real.enorm_eq_ofReal hH,
    Real.enorm_eq_ofReal (inv_nonneg.mpr hh.le)]
  refine le_trans (add_le_add le_rfl (add_le_add le_rfl (add_le_add le_rfl hw))) ?_
  repeat first
    | rw [← ENNReal.ofReal_mul (by positivity)]
    | rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  have hH' : H/h ≤ D := (div_le_iff₀ hh).mpr hHh
  calc
    _ = 2*C*(1+2*(H/h))*x + (N:ℝ)*J + L*(N:ℝ)^(-β) := by unfold x; field_simp; ring
    _ ≤ 2*C*(1+2*D)*(G*y) + I*y + L*y := by
      refine add_le_add (add_le_add ?_ (hj.trans (mul_le_mul_of_nonneg_left hy' hI)))
        (mul_le_mul_of_nonneg_left hy' hL)
      gcongr
    _ = _ := by unfold y; ring

#print axioms gradient_inputs
#print axioms sumCost_le
end Mid
end KineticRiesz.Pro.MainC

end
end

/-! Time-integrated absolute material error of the velocity window,
summed on the middle interval. The unprojected force cancels midR. -/
set_option autoImplicit false
@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal
namespace KineticRiesz.Pro.MainC
open KineticRiesz.LaneC.Sec2 KineticRiesz.Impl.LaneC.LemFieldderAux
open KineticRiesz.Impl.LaneC.ShiftsAux

open KineticRiesz.Impl.LaneC.LemPairAux Fine
open KineticRiesz.Impl.LaneB.Vacuum KineticRiesz.Impl.LaneE.Criterion
variable {d N : ℕ} {K : Pos d → Pos d} {w f₀ : Phase d → ℝ}
    {f : ℝ → Phase d → ℝ} {Φ : ℝ → Phase d → Phase d}
    {χ : Pos d → ℝ} {r₀ M δ H α t u : ℝ} {T : ℝ≥0}
    {Zf : Icc (0 : ℝ) T → Icc (0 : ℝ) T → Phase d → Phase d}

variable {a₀ : Phase d → ℝ} {ψ : ℝ → ℝ} {r b h : ℝ}
namespace Mid

open KineticRiesz.Impl.LaneC.PropGradientAux KineticRiesz.Exponents

variable {xs e₂ ε e a c₀ c₁ c₂ κ h₀ p ξ γ : ℝ} {i N₀ : ℕ}

theorem material_sum (hd : 2 ≤ d) (hK2 : ContDiffOn ℝ 2 K {0}ᶜ)
    {s CK : ℝ} (hs : 0 ≤ s) (hKb : KernelBounds s CK K) (hr : EqRange d s)
    (hw : IsAdmissibleWeight w) (hsol : IsWeightedCharSol K w f₀ T f Φ)
    (hZ : IsVlasovTwoTimeFlowOn K T (fun t : Icc (0 : ℝ) T => f t) Zf)
    (hf₀ : IsLengthAdmissible w f₀) (hχ : IsRadialCutoff χ)
    {Ca : ℝ} (ha₀ : IsLengthWitness w f₀ a₀ Ca)
    (hT : ENNReal.ofReal T < vlasovTStar K w f₀) (hψ : IsScoreCutoff ψ)
    (hx : 5 ≤ d → 0 < xs ∧ xs < 1/4 ∧ s ≤ ((d:ℝ)-1)/2-xs)
    (hrow : IsTableRow d e₂ xs ε e a c₀ c₁ c₂) :
    ∃ δ₁ > 0, ∀ δ ∈ Ioo (0:ℝ) δ₁, ∀ h₀ ∈ Ioc (0:ℝ) 1,
    ∀ i : ℕ, (2:ℝ)^(-(i:ℝ)) ≤ 1/2 →
    ∀ {κ p ξ γ : ℝ}, 0 < κ → AllPowers d s xs e a c₀ c₁ c₂ κ p ξ γ →
    ∀ N₀ : ℕ, shiftBounds K χ ψ f a₀ T Zf xs e a c₀ c₁ c₂ κ δ h₀ p i N₀ →
    let r := fun n : ℕ => (2:ℝ)^(-(n:ℝ))
    let c := fun (N n : ℕ) => -Real.log (r n) / Real.log N
    let M := fun (N n : ℕ) => (N:ℝ)^(-shiftM d xs c₀ c₁ (c N n))
    let H := fun (N n : ℕ) => (N:ℝ)^(-shiftQ d xs c₀ c₁ (c N n))
    let b := fun N n => bb d e κ N (r n)
    let h := fun n => h₀ * r n ^ a
    let U := fun (N n : ℕ) => Y (N:=N) K χ ψ (r i) (M N n) δ (H N n) (alpha d e)
      (r n) (b N n) f a₀ Zf (h n)
    Tendsto (fun N => ∫⁻ t in Icc (0:ℝ) T, ∫⁻ z, ∑ n ∈ kept i N₀ N c₁ \ kept i N₀ N c₀,
      ‖material K (U N n) t z + midR K χ ψ (r n) (b N n) (h n) f a₀ Zf t z‖ₑ
        ∂prodLaw (f t) N) atTop (𝓝 0) := by
  by_cases hd35 : 3 ≤ d ∧ d ≤ 5
  case neg =>
    have he : c₁ = c₀ := by
      rcases hrow with ⟨_,_,_,_,h,_⟩|⟨h,_⟩|⟨h,_⟩|⟨h,_⟩|⟨_,_,_,_,h,_⟩ <;> first | exact h | omega
    refine ⟨1,one_pos,?_⟩
    intro δ hδ h₀ hh₀ i hi κ p ξ γ hκ hpow N₀ hshift
    simp [he]
  obtain ⟨δ₁,hδ₁,hmom⟩ := moment_inputs hd35 hK2 hs hKb hr hw hf₀ ha₀ hT hsol hZ hχ hx hrow
  refine ⟨δ₁,hδ₁,?_⟩
  intro δ hδ h₀ hh₀ i hi κ p ξ γ hκ hpow N₀ hshift r c M H b h U
  obtain ⟨C,hj⟩ := jacControl_exists hd hK2 hs hKb hr hw hsol hZ
  obtain ⟨L,P,hL,hP,hrem⟩ := remPair_cost hd hK2 hs hKb hr hw hsol hZ hf₀ hχ ha₀ hT hψ hpow.hα hj
  obtain ⟨V,R,hV,hR,hinterp⟩ := interp_cost hd hK2 hs hKb hr hw hsol hZ hf₀ hχ ha₀ hT hψ hpow.hα hj
  obtain ⟨A,S,hA,hS,hm⟩ := hmom δ hδ h₀ hh₀ i hi hκ hpow
  obtain ⟨E,hE,hext⟩ := extra_inputs hd35 hrow hpow hshift
  obtain ⟨G,g,hG,hg,hgrad⟩ := gradient_inputs hd35 hrow hpow hshift
  obtain ⟨_,he,he1,hα,_,_,_,_,_,_,hc₁,_⟩ := row_facts hd35 hr hx hrow
  have hC := hj.1
  have h₀p := hh₀.1
  have hx' : 0 < xStar e := by unfold xStar; linarith
  have hdec : 0 < decay e γ := lt_min hpow.hγ (lt_min (by norm_num) (by positivity))
  let D := h₀⁻¹
  let I := 2*V*R*C*A*6
  let B := lagConst C L P A S E * (1/xStar e) * 6
  let C₀ := 2*C*(1+2*D)*G + I + B
  let F := fun (N n : ℕ) t z => material K (U N n) t z + midR K χ ψ (r n) (b N n) (h n) f a₀ Zf t z
  have hD : 0 ≤ D := by unfold D; positivity
  have hI : 0 ≤ I := by unfold I; positivity
  have hL' : 0 ≤ lagConst C L P A S E * (1/xStar e) := by unfold lagConst; positivity
  have hB : 0 ≤ B := mul_nonneg hL' (by norm_num)
  have hr₀ : 0 < r i := by unfold r; positivity
  refine dyadic_decay_tendsto (U:=F) (C:=C₀) hc₁ (lt_min hg hdec) (p:=1) le_rfl hf₀ hsol ?_
  filter_upwards [hm,eventually_ge_atTop N₀] with N hm' hN₀
  intro n hn
  obtain ⟨hn₁,hn₀⟩ := Finset.mem_sdiff.mp hn
  obtain ⟨hN,_,hni,h₁⟩ := mem_kept.mp hn₁
  have h₀' : r n < (N:ℝ)^(-c₀) :=
    lt_of_not_ge fun he => hn₀ (mem_kept.mpr ⟨hN,hN₀,hni,he⟩)
  have hN1 : 1 < (N:ℝ) := by exact_mod_cast (show 1 < N by omega)
  have hN0 : 0 < (N:ℝ) := by linarith
  have hrn : r n ∈ Ioc (0:ℝ) (1/2) := ⟨by unfold r; positivity,((dyadic_le_iff _ _).mpr hni).trans hi⟩
  have hm'' := hm' hN n hni h₁ h₀'
  obtain ⟨hM,hH,hh,hb,_,hprice⟩ := hm'' 0 ⟨le_rfl,T.2⟩
  change 0 < M N n at hM
  change H N n ∈ Ioc (0:ℝ) 1 at hH
  change h n ∈ Ioc (0:ℝ) 1 at hh
  change b N n ∈ Ioc (0:ℝ) 1 at hb
  change rate d e (h n) (H N n) (M N n) p N (r n) ≤ _ at hprice
  have hHh : H N n ≤ D * h n := by
    unfold D h
    rw [inv_mul_cancel_left₀ h₀p.ne']
    exact lag_scale (fun h => ⟨(hx h).1,(hx h).2.1⟩) hrow hN1 h₁ h₀'
  let J := interpRate d C V R (h n) (H N n) (r n) e A N
  let α := alpha d e
  let Q := fun t u => ENNReal.ofReal (pairRate d C L P (h n) (H N n) (r n) α (t-u)
    (shiftCost d (H N n) e A (r n) N) (devCost d e (M N n) E (r n) α N (t-u))
    (pushCost d (H N n) E (r n) α N (t-u))
    (scoreCost d p (h n) (H N n) e S (r n) α N (t-u)))
  have htot := material_bound hd hK2 hs hKb hr hw hsol hZ hf₀ hχ hr₀ hM δ hH.1 α ha₀ hT hψ hrn.1 hb hh.1 hN hj
    (J:=ENNReal.ofReal J) (B:=Q) (hgrad N hN₀ hN n hni h₁ h₀')
    (fun t ht u hu hut => hinterp hr₀ hM hH hh hrn hb ht hu hut (fun _ => 1)
      (by simp) N hN A S p hA (hm'' t ht).2.2.2.2.1)
    (fun t ht u hu hut => hrem hr₀ hM hH hh hrn hb ht hu hut (clipTriangle t (h n))
      (clipTriangle_le _ _ _) N hN A S p (devCost d e (M N n) E (r n) α N (t-u)) (pushCost d (H N n) E (r n) α N (t-u)) hA hS
      (by have := hrn.1; have := sub_nonneg.mpr hut.le; unfold devCost; positivity)
      (by have := hrn.1; have := sub_nonneg.mpr hut.le; unfold pushCost; positivity)
      (hm'' t ht).2.2.2.2.1 (hext N hN₀ hN n hni h₁ h₀' t ht u hu))
  refine ⟨h₁,?_⟩
  filter_upwards [ae_restrict_mem measurableSet_Icc,htot] with t ht ht'
  have hf : Measurable (F N n t) := (material_meas hK2 (U N n) t).add
    (midR_meas hd hK2 hs hKb hr hw hsol hZ hf₀ hχ ha₀ hT hψ hrn.1 hb hh.1 ht N)
  rw [ENNReal.ofReal_one,eLpNorm_one_eq_lintegral_enorm hf.aestronglyMeasurable]
  have hj₀ : 0 ≤ J := by
    have := hrn.1
    have := hH.1
    have := hh.1
    unfold J interpRate shiftCost
    dsimp only
    positivity
  refine ht'.trans (sumCost_le hC.le hD hG hI hj₀ hB hN1.le hh.1 hH.1.le hHh ?_ ?_)
  · refine (interp_rate (p:=p) hC.le hV hR hA hH hh.1 hrn.1 he1.le hM hN0).trans ?_
    unfold I
    rw [mul_assoc (2*V*R*C*A)]
    exact mul_le_mul_of_nonneg_left hprice (by positivity)
  · refine (lag_rate (M:=M N n) (p:=p) hC.le hL hP hA hS hE hH hh hrn.1 ht.1 hα.le he he1 hM hN0).trans ?_
    apply ENNReal.ofReal_le_ofReal
    unfold B
    rw [mul_assoc (lagConst C L P A S E * (1/xStar e))]
    exact mul_le_mul_of_nonneg_left hprice hL'

#print axioms material_sum
end Mid
end KineticRiesz.Pro.MainC

end
end
