module
public import KineticRiesz.Pro.MainCMidFubini
public import KineticRiesz.Pro.MainCMidMeasured
public import KineticRiesz.Pro.MainCDeleteFine
public import KineticRiesz.Pro.MainCMidDeleted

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
namespace Mid.Deleted

open KineticRiesz.Impl.LaneC.PropGradientAux KineticRiesz.Exponents

theorem ordered_cost {X : Type*} [MeasurableSpace X] {μ : Measure X} {B : ℝ≥0∞}
    (I : Finset (Fin N)) (hN : 2 ≤ N) {F : Fin N → Fin N → X → ℝ} {G : Fin N → Fin N → X → ℝ≥0∞}
    (hm : ∀ i j, Measurable (G i j)) (hF : ∀ i j x, ‖F i j x‖ₑ ≤ G i j x)
    (hG : ∀ i j, i ≠ j → ∫⁻ x, G i j x ∂μ ≤ B) :
    ∫⁻ x, ‖((N:ℝ)-1)⁻¹ * ∑ i ∈ I, ∑ j ∈ I.filter (fun j => j ≠ i), F i j x‖ₑ ∂μ ≤
      ENNReal.ofReal (N:ℝ) * B := by
  let D (i : Fin N) := Finset.univ.filter fun j => j ≠ i
  have hn : 1 < (N:ℝ) := by exact_mod_cast (show 1 < N by omega)
  have hcoeff : 0 ≤ ((N:ℝ)-1)⁻¹ := inv_nonneg.mpr (by linarith)
  have hrow (i : Fin N) : ∫⁻ x, ∑ j ∈ D i, G i j x ∂μ ≤ ENNReal.ofReal ((N:ℝ)-1) * B := by
    rw [lintegral_finsetSum _ (fun j _ => hm i j)]
    refine (Finset.sum_le_sum (g := fun _ => B) (fun j hj =>
      hG i j (Ne.symm (Finset.mem_filter.mp hj).2))).trans_eq ?_
    rw [Finset.sum_const,nsmul_eq_mul,← ENNReal.ofReal_natCast]
    simp only [D,Finset.filter_ne',Finset.card_erase_of_mem (Finset.mem_univ _),
      Finset.card_univ,Fintype.card_fin,Nat.cast_sub (by omega : 1 ≤ N),Nat.cast_one]
  have hl : ∀ i, Measurable (fun x => ∑ j ∈ D i, G i j x) :=
    fun i => Finset.measurable_fun_sum _ (fun j _ => hm i j)
  refine le_trans (b := ∫⁻ x, ENNReal.ofReal ((N:ℝ)-1)⁻¹ * ∑ i, ∑ j ∈ D i, G i j x ∂μ) ?_ ?_
  · refine lintegral_mono fun x => ?_
    rw [enorm_mul,Real.enorm_of_nonneg hcoeff]
    refine mul_le_mul_right ((enorm_sum_le _ _).trans ?_) _
    refine le_trans (b := ∑ i ∈ I, ∑ j ∈ D i, G i j x) (Finset.sum_le_sum fun i _ => ?_)
      (Finset.sum_le_sum_of_subset (Finset.subset_univ _))
    refine (enorm_sum_le _ _).trans (le_trans (b := ∑ j ∈ I.filter (fun j => j ≠ i), G i j x)
      (Finset.sum_le_sum fun j _ => hF i j x) ?_)
    exact Finset.sum_le_sum_of_subset (Finset.filter_subset_filter _ (Finset.subset_univ _))
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,lintegral_finsetSum _ (fun i _ => hl i)]
  refine (mul_le_mul_right (Finset.sum_le_sum (fun i _ => hrow i)) _).trans_eq ?_
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,← ENNReal.ofReal_natCast,
    mul_left_comm,← mul_assoc (ENNReal.ofReal ((N:ℝ)-1)⁻¹),← ENNReal.ofReal_mul hcoeff,
    inv_mul_cancel₀ (sub_pos.mpr hn).ne',ENNReal.ofReal_one,one_mul]

theorem window_bound (I : Finset (Fin N)) (hN : 2 ≤ N) (hh : 0 < h) (ht : t ∈ Icc (0:ℝ) T)
    {μ : Measure (Config d N)} [SFinite μ] {B : ℝ → ℝ≥0∞}
    {E : Config d N → Fin N → Fin N → ℝ → ℝ}
    (hm : ∀ i j : Fin N, Measurable fun p : Config d N × ℝ =>
      E p.1 i j (projIcc 0 (T:ℝ) T.2 p.2))
    (hb : ∀ u ∈ Icc (max (t-h) 0) t, u < t → ∀ i j : Fin N, i ≠ j →
      ∫⁻ z, ‖E z i j u‖ₑ ∂μ ≤ B u) :
    ∫⁻ z, ‖pairAggr I (fun i j => ∫ u in max (t-h) 0..t, E z i j u)‖ₑ ∂μ ≤
      ENNReal.ofReal (N:ℝ) * ∫⁻ u in Ioc (max (t-h) 0) t, B u := by
  let a := max (t-h) 0
  let F (i j : Fin N) (z : Config d N) (u : ℝ) := ‖E z i j (projIcc 0 (T:ℝ) T.2 u)‖ₑ
  let G (i j : Fin N) (z : Config d N) := ∫⁻ u in Ioc a t, F i j z u
  have he (u) (hu : u ∈ Ioc a t) : (projIcc 0 (T:ℝ) T.2 u : ℝ) = u :=
    congrArg Subtype.val (projIcc_of_mem T.2 (show u ∈ Icc (0:ℝ) T from
      ⟨(le_max_right _ _).trans hu.1.le,hu.2.trans ht.2⟩))
  have hme (i j : Fin N) : Measurable (Function.uncurry (F i j)) := (hm i j).enorm
  refine ordered_cost (G := G) (F := fun i j z => ∫ u in a..t, E z i j u)
    I hN (fun i j => (hme i j).lintegral_prod_right') ?_ ?_
  · intro i j z
    rw [intervalIntegral.integral_of_le (show a ≤ t from max_le (sub_le_self _ hh.le) ht.1)]
    refine (enorm_integral_le_lintegral_enorm _).trans (lintegral_mono_ae ?_)
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
    simp only [F,he u hu,le_refl]
  · intro i j hij
    unfold G
    rw [lintegral_lintegral_swap (hme i j).aemeasurable]
    refine lintegral_mono_ae ?_
    have he' : ∀ᵐ u ∂volume, u ≠ t := by simp [ae_iff]
    filter_upwards [ae_restrict_mem measurableSet_Ioc,ae_restrict_of_ae he'] with u hu hut
    simp only [F,he u hu]
    exact hb u (Ioc_subset_Icc_self hu) (lt_of_le_of_ne hu.2 hut) i j hij

variable {X₀ : Type*} [MeasurableSpace X₀]

theorem measurable_window (I : Finset (Fin N)) (hh : 0 < h) (ht : t ∈ Icc (0:ℝ) T)
    {E : X₀ → Fin N → Fin N → ℝ → ℝ}
    (hm : ∀ i j : Fin N, Measurable fun p : X₀ × ℝ =>
      E p.1 i j (projIcc 0 (T:ℝ) T.2 p.2)) :
    Measurable fun x => pairAggr I (fun i j => ∫ u in max (t-h) 0..t, E x i j u) := by
  refine measurable_const.mul (Finset.measurable_fun_sum _ fun i _ =>
    Finset.measurable_fun_sum _ fun j _ => ?_)
  refine measurable_intervalIntegral_of_eqOn (hm i j) (max_le (sub_le_self _ hh.le) ht.1)
    (fun x u hu => ?_)
  have he : (projIcc 0 (T:ℝ) T.2 u : ℝ) = u := congrArg Subtype.val
    (projIcc_of_mem T.2 ⟨(le_max_right _ _).trans hu.1.le,hu.2.trans ht.2⟩)
  rw [he]


private lemma young_bound {H L : ℝ} (hH : 0 < H) (hL : 0 < L) (X Y : ℝ) :
    ENNReal.ofReal (2/L) * ‖-H * X + Y‖ₑ ≤ 1 +
      (ENNReal.ofReal ((H/L)^2) * ‖X‖ₑ^2 + ENNReal.ofReal (2/L) * ‖Y‖ₑ) := by
  have h := abs_add_le (-H*X) Y
  rw [abs_mul,abs_neg,abs_of_pos hH] at h
  rw [← ofReal_norm,← ofReal_norm,← ofReal_norm,Real.norm_eq_abs,Real.norm_eq_abs,
    Real.norm_eq_abs,← ENNReal.ofReal_pow (abs_nonneg X),
    ← ENNReal.ofReal_mul (by positivity),← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity),← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_one,← ENNReal.ofReal_add (by positivity) (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  refine (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ 2/L)).trans ?_
  simp only [div_eq_mul_inv]
  nlinarith [sq_nonneg (H*L⁻¹*|X|-1)]

/-- Apply Young's inequality only to the principal part before Tonelli.
The remainder is used once in L¹, with the principal part kept in L². -/
theorem tail_bound {X : Type*} [MeasurableSpace X] {μ : Measure X} [SFinite μ]
    {A P : ℝ → X → ℝ} {L H : ℝ} (hL : 0 < L) (hH : 0 < H)
    (hP : Measurable fun p : X × ℝ => P p.2 p.1)
    (hA : Measurable fun p : X × ℝ => A p.2 p.1)
    {G J : ℝ≥0∞}
    (hp : ∀ a ∈ Icc (0:ℝ) 1, eLpNorm (P a) 2 μ ≤ G)
    (ha : ∀ a ∈ Icc (0:ℝ) 1, ∫⁻ x, ‖A a x‖ₑ ∂μ ≤ J) :
    μ {x | L < |∫ a in (0:ℝ)..1, (-H) * P a x + A a x|} ≤
      ENNReal.ofReal ((H/L)^2) * G^2 + ENNReal.ofReal (2/L) * J := by
  let B := ENNReal.ofReal ((H/L)^2) * G^2 + ENNReal.ofReal (2/L) * J
  let F (x : X) (a : ℝ) := ENNReal.ofReal ((H/L)^2) * ‖P a x‖ₑ^2 +
    ENNReal.ofReal (2/L) * ‖A a x‖ₑ
  let ν := volume.restrict (Ioc (0:ℝ) 1)
  have hf : Measurable (Function.uncurry F) :=
    (measurable_const.mul (hP.enorm.pow_const 2)).add (measurable_const.mul hA.enorm)
  have hf' : Measurable fun x => ∫⁻ a, F x a ∂ν := hf.lintegral_prod_right'
  refine le_trans (b := μ {x | 1 ≤ ∫⁻ a, F x a ∂ν}) (measure_mono ?_)
    ((meas_ge_le_lintegral_div hf'.aemeasurable one_ne_zero ENNReal.one_ne_top).trans ?_)
  · intro x hx
    simp only [Set.mem_ofPred_eq,intervalIntegral.integral_of_le zero_le_one] at hx ⊢
    have hle : 1+1 ≤ 1 + (∫⁻ a, F x a ∂ν) := by
      have h2 : (1:ℝ≥0∞)+1 = ENNReal.ofReal (2/L) * ENNReal.ofReal L := by
        rw [← ENNReal.ofReal_mul (by positivity),div_mul_cancel₀ _ hL.ne']
        norm_num
      have h3 : (1:ℝ≥0∞) + (∫⁻ a, F x a ∂ν) = ∫⁻ a, 1 + F x a ∂ν := by
        rw [lintegral_add_left measurable_const]
        simp [ν]
      rw [h2,h3]
      refine le_trans (mul_le_mul_right (ENNReal.ofReal_le_ofReal hx.le) _) ?_
      rw [← Real.norm_eq_abs,ofReal_norm]
      refine le_trans (mul_le_mul_right (enorm_integral_le_lintegral_enorm _) _) ?_
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      exact lintegral_mono fun a => young_bound hH hL _ _
    by_contra! h
    have ht := ne_of_lt (h.trans (ENNReal.one_lt_top))
    have h' := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨ENNReal.one_ne_top,ht⟩) hle
    rw [ENNReal.toReal_add ENNReal.one_ne_top ENNReal.one_ne_top,
      ENNReal.toReal_add ENNReal.one_ne_top ht] at h'
    linarith [(ENNReal.toReal_lt_toReal ht ENNReal.one_ne_top).mpr h]
  · rw [div_one,lintegral_lintegral_swap hf.aemeasurable]
    refine le_trans (b := ∫⁻ _ in Ioc (0:ℝ) 1, B) (lintegral_mono_ae ?_) (by simp [B])
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with a h
    have hm : Measurable (P a) := hP.comp (measurable_id.prodMk (measurable_const (a:=a)))
    unfold F B
    rw [lintegral_add_left (show Measurable fun x => ENNReal.ofReal ((H/L)^2) * ‖P a x‖ₑ^2 from
        measurable_const.mul (hm.enorm.pow_const 2)),
      lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      Impl.LemMom.lintegral_sq_eq_eLpNorm _ _ hm.aestronglyMeasurable]
    exact add_le_add (mul_le_mul_right (pow_le_pow_left₀ bot_le (hp a (Ioc_subset_Icc_self h)) 2) _)
      (mul_le_mul_right (ha a (Ioc_subset_Icc_self h)) _)

def gradient (K : Pos d → Pos d) (χ : Pos d → ℝ) (ψ : ℝ → ℝ)
    (r₀ M δ H α r b : ℝ) (f : ℝ → Phase d → ℝ) (a₀ : Phase d → ℝ)
    {T : ℝ≥0} (Zf : Icc (0 : ℝ) T → Icc (0 : ℝ) T → Phase d → Phase d)
    {N : ℕ} (I : Finset (Fin N)) (h t : ℝ) (G : ℝ≥0∞) : Prop :=
  ∀ ξ : ℝ → ℝ, Measurable ξ → (∀ u, |ξ u| ≤ 1) →
  ∀ P : ℝ → Phase d → Pos d →L[ℝ] Pos d, StronglyMeasurable (Function.uncurry P) →
  (∀ u z, ‖P u z‖ ≤ 1) → ∀ A o : Bool, ∀ ζ ∈ Icc (0:ℝ) 1,
  eLpNorm (Qgrad (N:=N) K χ ψ r₀ M δ H α r b h (max (t-h) 0) t ζ f a₀ Zf I ξ P A o o) 2
      (densAtN f t N) ≤ G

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
    (I : Finset (Fin N)) {L : ℝ} (hL : 0 < L)
    (hg : gradient (N:=N) K χ ψ r₀ M δ H α r b f a₀ Zf I h t G)
    {ξ : ℝ → ℝ} (hξ : Measurable ξ) (hξ1 : ∀ u, |ξ u| ≤ 1) (hc : ContinuousOn ξ (Icc (max (t-h) 0) t))
    (hI : ∀ u ∈ Icc (max (t-h) 0) t, u < t → ∀ ζ ∈ Icc (0:ℝ) 1, ∀ i j : Fin N, i ≠ j →
      ∫⁻ z, ‖interpError K χ ψ r₀ M δ H α r b f a₀ Zf I ξ t ζ z i j u‖ₑ ∂densAtN f t N ≤ J) :
    let W := fun a => midW (N:=N) K χ ψ r₀ M δ H α r b h (max (t-h) 0) t a f a₀ Zf
      I I ξ
    densAtN f t N {z | L < |W 1 z - W 0 z|} ≤ ENNReal.ofReal ((H/L)^2) *
      (ENNReal.ofReal (factor C h true / h) * (G+G))^2 +
      ENNReal.ofReal (2/L) * (ENNReal.ofReal (N:ℝ) * (J * ENNReal.ofReal h)) := by
  intro W
  let l := max (t-h) 0
  let μ := densAtN f t N
  have : IsProbabilityMeasure (densMeas (f t)) := isProbabilityMeasure_densMeas_sol hf₀ hsol ht
  have : IsProbabilityMeasure μ := by change IsProbabilityMeasure (prodLaw (f t) N); unfold prodLaw; infer_instance
  let P := fun a => principal K χ ψ r₀ M δ H α r b f a₀ Zf h t a I ξ false true
  let R := fun a => interpError K χ ψ r₀ M δ H α r b f a₀ Zf I ξ t a
  let A := fun a z => pairAggr I (fun i j => ∫ u in l..t, R a z i j u)
  let D := fun z a => (-H) * P a z + A a z
  let π := fun u => (projIcc 0 (T:ℝ) T.2 u : ℝ)
  have hπ : Measurable π := (continuous_subtype_val.comp continuous_projIcc).measurable
  have hme (i j : Fin N) := interp_meas hd hK2 hs hKb hr hw hsol hZ hf₀ hχ hr₀ hM δ hH α ha₀ hT hψ hrpos hb ht hξ
    (hπ.comp (show Measurable (fun p : (Config d N × ℝ) × ℝ => p.2) from measurable_snd)) (measurable_fst.comp measurable_fst)
    (fun p => (projIcc 0 (T:ℝ) T.2 p.2).2) (measurable_snd.comp measurable_fst) I i j
  have hA : Measurable fun p : Config d N × ℝ => A p.2 p.1 :=
    measurable_window I (E:=fun p : Config d N × ℝ => R p.2 p.1) hh ht (fun i j => (hme i j).1)
  let E := fun (p : Config d N × ℝ) =>
    let D := fun (i j : Fin N) (u : ℝ) => block Zf true u t (p.1 i)
      (Afield K χ r₀ M δ H α f Zf I p.1 i j t false)
    joint K χ ψ r₀ M δ H α r b f a₀ Zf I ξ p.1 t p.2 D
  have hP : Measurable fun p : Config d N × ℝ => P p.2 p.1 :=
    measurable_window I (E:=E) hh ht (fun i j => (hme i j).2 false true)
  have he (z) : W 1 z - W 0 z = ∫ a in (0:ℝ)..1, D z a := by
    refine (interpolation hd hK2 hs hKb hr hw hsol hZ hf₀ hχ hr₀ hM δ hH α ha₀ hT hψ hrpos hb ht hh hj hξ hξ1 hc I z).trans ?_
    refine intervalIntegral.integral_congr fun a _ => ?_
    change A a z - H * P a z = -H * P a z + A a z
    ring
  simp_rw [he]
  refine tail_bound (P:=P) (A:=A) hL hH hP hA (fun a ha => ?_) (fun a ha => ?_)
  · exact principal_bound hd hK2 hs hKb hr hw hsol hZ hf₀ hχ hr₀ hM δ hH α ha₀ hT hψ hrpos hb ht hh a I hξ hξ1 hj false true
      (fun P hP hP1 o => hg ξ hξ hξ1 P hP hP1 false o a ha)
  · have hm (i j : Fin N) : Measurable fun p : Config d N × ℝ => R a p.1 i j (π p.2) :=
      (hme i j).1.comp ((measurable_fst.prodMk (measurable_const (a:=a))).prodMk measurable_snd)
    refine (window_bound I (E:=R a) (B:=fun _ => J) hN hh ht hm (fun u hu hut => hI u hu hut a ha)).trans ?_
    rw [setLIntegral_const,Real.volume_Ioc]
    exact mul_le_mul_right (mul_le_mul_right (ENNReal.ofReal_le_ofReal
      (by linarith [le_max_left (t-h) (0:ℝ)])) _) _

#print axioms tail_bound
#print axioms interp_bound
end Mid.Deleted
end KineticRiesz.Pro.MainC
