module
public import KineticRiesz.Pro.MainCMidBad
public import KineticRiesz.Pro.MainCOmitGeneric
public import KineticRiesz.Impl.LaneC.PropGradientRemove
public import KineticRiesz.Pro.MainPCost
public import KineticRiesz.Pro.MainCShiftBounds

public import KineticRiesz.Pro.MainCMidInterpCost
public import KineticRiesz.Impl.LaneC.PropGradientTwohitOne

set_option autoImplicit false
@[expose] public section
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal
namespace KineticRiesz.Pro.MainC
open KineticRiesz.LaneC.Sec2 KineticRiesz.Impl.LaneC.LemFieldderAux
open KineticRiesz.Exponents KineticRiesz.Impl.LaneC.ShiftsAux
variable {d N : ℕ} {K : Pos d → Pos d} {w f₀ a₀ : Phase d → ℝ}
    {f : ℝ → Phase d → ℝ} {Φ : ℝ → Phase d → Phase d}
    {χ : Pos d → ℝ} {ψ : ℝ → ℝ} {r₀ M δ H α r b h u₀ t ζ : ℝ}
    {T : ℝ≥0} {Zf : Icc (0 : ℝ) T → Icc (0 : ℝ) T → Phase d → Phase d}


open KineticRiesz.Impl.LaneC.PropGradientAux

namespace Mid.Deleted
noncomputable section
open KineticRiesz.Impl.LaneB.Vacuum Fine
open KineticRiesz.Impl.LaneC.LemPairAux KineticRiesz.Impl.LaneE.Criterion

theorem measurable_velocity (hd : 2 ≤ d) {K : Pos d → Pos d} {χ : Pos d → ℝ} {s CK : ℝ}
    (hs : 0 ≤ s) (hK2 : ContDiffOn ℝ 2 K {0}ᶜ) (hKb : KernelBounds s CK K) (hr : EqRange d s)
    (hχ : IsRadialCutoff χ) {w f₀ : Phase d → ℝ} (hw : IsAdmissibleWeight w) {T : ℝ≥0}
    {f : ℝ → Phase d → ℝ} {Φ : ℝ → Phase d → Phase d}
    (hf₀ : IsLengthAdmissible w f₀) (hsol : IsWeightedCharSol K w f₀ T f Φ)
    {Zf : Icc (0 : ℝ) T → Icc (0 : ℝ) T → Phase d → Phase d}
    (hZ : IsVlasovTwoTimeFlowOn K T (fun t : Icc (0 : ℝ) T => f t) Zf)
    {r₀ M : ℝ} (hr₀ : 0 < r₀) (hM : 0 < M) (δ : ℝ) {H : ℝ} (hH : 0 < H) (α : ℝ) {N : ℕ}
    (src : Finset (Fin N)) (ζ : ℝ) (i j : Fin N) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T) (u : ℝ)
    (ρ : ℝ) :
    Measurable fun Z : Config d N =>
      if ‖hitDiff K χ r₀ M δ H α f Zf src (Sum.inr (Sum.inl ζ)) Z i j t u‖ ≤ ρ then (1 : ℝ) else 0 := by
  have hc : Continuous fun Y : Config d N =>
      Xtilde K χ r₀ M δ H α f Zf src Y i j ζ t u - Xtilde K χ r₀ M δ H α f Zf src Y j i ζ t u :=
    ((Xtilde_continuous hd hs hK2 hKb hr hχ hw hf₀ hsol hZ hr₀ hM δ hH α src i j ζ ht).sub
      (Xtilde_continuous hd hs hK2 hKb hr hχ hw hf₀ hsol hZ hr₀ hM δ hH α src j i ζ ht)).comp
      (continuous_const.prodMk continuous_id)
  exact Measurable.ite (measurableSet_le hc.norm.measurable measurable_const)
    measurable_const measurable_const

theorem afield_hit (hd35 : 3 ≤ d ∧ d ≤ 5) (K : Pos d → Pos d) (s : ℝ) (hs0 : 0 ≤ s)
    (hKreg : ContDiffOn ℝ 2 K {0}ᶜ) (CK : ℝ) (hK : KernelBounds s CK K) (hrange : EqRange d s)
    (w f₀ : Phase d → ℝ) (hw : IsAdmissibleWeight w) (hf₀ : IsLengthAdmissible w f₀)
    {a₀ : Phase d → ℝ} {Ca : ℝ} (ha₀ : KineticRiesz.Impl.LaneB.Vacuum.IsLengthWitness w f₀ a₀ Ca)
    (T : ℝ≥0) (hT : ENNReal.ofReal T < vlasovTStar K w f₀)
    (f : ℝ → Phase d → ℝ) (Φ : ℝ → Phase d → Phase d) (hf : IsWeightedCharSol K w f₀ T f Φ)
    (Zf : Icc (0 : ℝ) T → Icc (0 : ℝ) T → Phase d → Phase d)
    (hZ : IsVlasovTwoTimeFlowOn K T (fun t : Icc (0 : ℝ) T => f t) Zf)
    (χ : Pos d → ℝ) (hχ : IsRadialCutoff χ) (r₀ : ℝ) (hr₀ : 0 < r₀) (hr₀2 : r₀ ≤ 1 / 2)
    (hr₀d : ∃ n₀ : ℕ, r₀ = (2 : ℝ) ^ (-(n₀ : ℝ))) (e κ K₀ : ℝ) (hκ : 0 < κ)
    (he : e < 1 / 2) (hα1 : 1 < alpha d e) (hαs : 1 + s ≤ alpha d e) (hαd : alpha d e + 1 < d)
    (δ : ℝ) (hδ0 : 0 < δ) (hδ1 : δ < 1) (Ar Ab : ℝ) (hAr : 0 ≤ Ar) (hAb : 0 ≤ Ab)
    (he0 : 0 < e) :
    ∃ τ₀ : ℝ, 0 < τ₀ ∧ ∃ C : ℝ, 0 ≤ C ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → 2 ≤ N →
      ∀ H M : ℝ, ShiftRegime d e κ K₀ r₀ δ N H M → 
      ∀ t ∈ Icc (0 : ℝ) T,
      ∀ u : ℝ, 0 ≤ u → u ≤ t → t - u ≤ τ₀ → ∀ ζ ∈ Icc (0:ℝ) 1, ∀ src : Finset (Fin N),
      ∀ i j : Fin N, i ≠ j → ∀ r : ℝ, 0 < r → r ≤ 1 → (N : ℝ) ^ (-Ar) ≤ r →
      ∀ b : ℝ, (N : ℝ) ^ (-Ab) ≤ b → b ≤ 1 → ∀ li lj : ℕ, li ≤ 2 → lj ≤ 2 →
      ∀ A : Bool, let α := alpha d e
    ∫⁻ Z, ENNReal.ofReal
            ((if ‖hitDiff K χ r₀ M δ H α f Zf src (Sum.inr (Sum.inl ζ)) Z i j t u‖ ≤ 2 * r then 1 else 0) *
              (aAt a₀ Zf t (Z i) + b)⁻¹ ^ li * (aAt a₀ Zf t (Z j) + b)⁻¹ ^ lj *
              ‖Afield K χ r₀ M δ H α f Zf src Z i j t A‖^2) ∂densAtN f t N ≤
          ENNReal.ofReal (C * r ^ d * ((N:ℝ)^(-(1/2:ℝ)) * H^(-e))^2) := by
  have hd : 2 ≤ d := by omega
  have hα0 : 0 ≤ alpha d e := by linarith
  have hαd' : alpha d e < d := by linarith
  obtain ⟨τh, hτh, C, hC, Nh, hhit⟩ := one_hit hd35 K s hs0 hKreg CK hK hrange w f₀ hw hf₀ T hT
    f Φ hf Zf hZ χ hχ r₀ hr₀ hr₀d e κ K₀ hκ hαs δ hδ0 hδ1
  let Ch := C * 2^d
  have hCh : 0 < Ch := by unfold Ch; positivity
  obtain ⟨Cs, C₂, hCs, hC₂, hsc⟩ := score_facts hd hKreg hs0 hK hrange hw hf₀ ha₀ hT hf hZ
  obtain ⟨CH,hCH,N₂,hhil⟩ := afield_hilbert hd hs0 hKreg hK hrange hχ hw hf₀ hf hZ hr₀ hd35
    hr₀d (K₀ := K₀) hκ hαs he0 he hT δ hδ0 hδ1
  obtain ⟨CA,hCA,hAn⟩ := Afield_norm_le hd hs0 hKreg hK hχ hw hf hαs hr₀
  let U := 2 * CA * (2 + 3 * (max K₀ 0 / Real.log 2 + 1))
  have hU : 0 ≤ U := by unfold U; positivity
  let Y := 2 + max K₀ 0 * (alpha d e + 2)
  have hY : 0 ≤ Y := by unfold Y; positivity
  let D := 1 + d * Ar + 4 * Ab + Y * 2
  obtain ⟨Cg,Ng,hgood⟩ := shift_good hd35 K s hs0 hKreg CK hK hrange w f₀ hw hf₀ T hT f Φ hf
    Zf hZ r₀ hr₀ hr₀d e κ K₀ hκ hαs δ hδ0 hδ1 D
  let S := max Cg 0
  have hS : 0 ≤ S := le_max_right _ _
  refine ⟨min τh 1,lt_min hτh one_pos,
    Cs*Ch*(1+C₂)*CH^2 + U^2*S,by positivity, max (max Nh Ng) N₂,?_⟩
  intro N hN hN2 H M hR t ht u hu0 hut hτ ζ hζ src i j hij r hr0 hr1 hNr b hbN hb1
    li lj hli hlj A
  obtain ⟨hN,hN₂⟩ := max_le_iff.mp hN
  have hτh' := hτ.trans (min_le_left _ _)
  have hN2r : (2 : ℝ) ≤ N := by exact_mod_cast hN2
  have hN0 : (0 : ℝ) < N := by linarith
  have hb0 : 0 < b := lt_of_lt_of_le (Real.rpow_pos_of_pos hN0 _) hbN
  obtain ⟨-, -, -, -, -, hRM, hRMH, -⟩ := id hR
  have hM0 : 0 < M := lt_of_lt_of_le (Real.rpow_pos_of_pos hN0 _) hRM
  have hH0 : 0 < H := lt_of_lt_of_le hM0 hRMH
  obtain ⟨hac, ha0, hsc'⟩ := hsc t ht
  obtain ⟨hsw_i, hmom_i⟩ := hsc' b ⟨hb0, hb1⟩ li hli
  obtain ⟨hsw_j, -⟩ := hsc' b ⟨hb0, hb1⟩ lj hlj
  have := isProbabilityMeasure_densAt hf₀ hf ht
  have hfm : Measurable (f t) := (hf.regular t ht).1.continuous.measurable
  have huT : u ∈ Icc (0 : ℝ) T := ⟨hu0, hut.trans ht.2⟩
  -- the hit indicator, the bad set and the score factors
  set hit : Config d N → ℝ := fun Z =>
    if ‖hitDiff K χ r₀ M δ H (alpha d e) f Zf src (Sum.inr (Sum.inl ζ)) Z i j t u‖ ≤ 2 * r then 1 else 0
    with hhitdef
  have hhitm : Measurable hit := measurable_velocity hd hs0 hKreg hK hrange hχ hw hf₀ hf hZ hr₀ hM0 δ
    hH0 (alpha d e) src ζ i j ht u (2 * r)
  have hhit0 : ∀ Z, 0 ≤ hit Z := fun Z => by simp only [hhitdef]; split_ifs <;> norm_num
  have hhit1 : ∀ Z, hit Z ≤ 1 := fun Z => by simp only [hhitdef]; split_ifs <;> norm_num
  set G : Config d N → Prop := fun Z => GoodEvent 1 e r₀ δ H M Zf t (Finset.univ.erase j) Z
    with hGdef
  set B : Set (Config d N) := toMeasurable (densAtN f t N) {Z | ¬ G Z} with hBdef
  have hB : MeasurableSet B := measurableSet_toMeasurable _ _
  set si : Phase d → ℝ := fun x => (aAt a₀ Zf t x + b)⁻¹ ^ li with hsidef
  set sj : Phase d → ℝ := fun x => (aAt a₀ Zf t x + b)⁻¹ ^ lj with hsjdef
  have hab : ∀ x, aAt a₀ Zf t x + b ≠ 0 := fun x => (by linarith [ha0 x] : 0 < aAt a₀ Zf t x + b).ne'
  have hsi : Measurable si := (((hac.add continuous_const).inv₀ hab).pow li).measurable
  have hsj : Measurable sj := (((hac.add continuous_const).inv₀ hab).pow lj).measurable
  have hsi0 : ∀ x, 0 ≤ si x := fun x => pow_nonneg (inv_nonneg.2 (by linarith [ha0 x])) _
  have hsj0 : ∀ x, 0 ≤ sj x := fun x => pow_nonneg (inv_nonneg.2 (by linarith [ha0 x])) _
  -- the fiber bounds on the good event
  set I : Config d N → ℝ≥0∞ := fun Z => ENNReal.ofReal (hit Z) * Bᶜ.indicator 1 Z with hIdef
  have hIm : Measurable I := (ENNReal.measurable_ofReal.comp hhitm).mul
    (measurable_const.indicator hB.compl)
  have hIle : ∀ Z, I Z ≤ ENNReal.ofReal (hit Z) := fun Z => by
    simp only [hIdef]
    refine mul_le_of_le_one_right' ?_
    by_cases hz : Z ∈ Bᶜ
    · rw [Set.indicator_of_mem hz]; exact le_rfl
    · rw [Set.indicator_of_notMem hz]; exact zero_le_one
  have hI0 : ∀ Z, ¬ G Z → I Z = 0 := fun Z hZ' => by
    simp only [hIdef]
    rw [Set.indicator_of_notMem (fun h => (Set.mem_compl_iff _ _).1 h (subset_toMeasurable _ _ hZ')), mul_zero]
  have hGinv : ∀ Z x, G (Function.update Z j x) ↔ G Z := fun Z x => goodEvent_update_iff Z x
  have hfib1 : ∀ Z, ∫⁻ x, I (Function.update Z j x) * ENNReal.ofReal (shearWeight w t x) ≤
      ENNReal.ofReal (Ch * r ^ d) :=
    fiber_of_good (μ := volume) hIle hI0 hGinv _ fun Z hZg => by
      have hcard : (src \ (Finset.univ.erase j)).card ≤ 10 := by
        have hsub : src \ (Finset.univ.erase j) ⊆ ({j} : Finset (Fin N)) := by
          intro k hk
          simp at hk
          simp [hk.2]
        exact (Finset.card_le_card hsub).trans (by simp)
      have h := hhit N ((le_max_left _ _).trans hN) H M hR t ht _ Z hZg i j hij
        (by simp) src hcard (Sum.inr (Sum.inl ζ)) u (2*r) (by positivity) (by linarith)
        (by simp) (by
          intro a ha
          simp only [Sum.inr.injEq,Sum.inl.injEq] at ha
          exact ⟨ha ▸ hζ, ⟨hu0,hut⟩,hτh'⟩) (by simp)
      rw [mul_pow,←mul_assoc] at h
      refine le_trans (lintegral_mono fun x => ?_) h
      rw [ind_hitDiff_swap src _ _ i j, mul_comm]
      simp only [hhitdef,ofReal_hit_eq,le_refl]
  have hfib : ∀ Z : Config d N, ∫⁻ x, (ENNReal.ofReal (hit (Function.update Z j x)) *
      Bᶜ.indicator 1 (Function.update Z j x)) * ENNReal.ofReal (sj x) ∂(densAt f t) ≤
      ENNReal.ofReal Cs * ENNReal.ofReal (Ch * r ^ d) := fun Z =>
    (lintegral_densAt_le hfm (g := fun x => I (Function.update Z j x))
      (S := fun x => ENNReal.ofReal (sj x)) (sw := fun x => ENNReal.ofReal (shearWeight w t x))
      hsw_j).trans (mul_le_mul' le_rfl (hfib1 Z))
  have hN1 : (1:ℝ) ≤ N := by linarith
  have hprob : IsProbabilityMeasure (densAtN f t N) := by unfold densAtN; infer_instance
  have hm : densAtN f t N B ≤ 1 := prob_le_one
  have hme : densAtN f t N B ≤ ENNReal.ofReal (max Cg 0 * (N:ℝ)^(-D)) := by
    rw [hBdef,measure_toMeasurable]
    exact (hgood N ((le_max_right _ _).trans hN) H M hR t ht _).trans
      (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)))
  let F := fun Z : Config d N => Afield K χ r₀ M δ H (alpha d e) f Zf src Z i j t A
  have hFm : Measurable F :=
    (Afield_continuous hd hs0 hKreg hK hrange hχ hw hf₀ hf hZ hr₀ hM0 δ hH0 (alpha d e)
      src i j ht A).measurable
  let Q := fun x (Z : Config d N) => ‖F (Function.update Z i x)‖ₑ ^ 2
  have hQm : Measurable (Function.uncurry Q) :=
    ((hFm.comp (show Measurable (fun p : Phase d × Config d N => Function.update p.2 i p.1)
      by fun_prop)).enorm).pow_const (2:ℕ)
  have hi (x Z y) : Q x (Function.update Z i y) = Q x Z := by simp [Q]
  have hj (x Z y) : Q x (Function.update Z j y) = Q x Z := by
    have heq : F (Function.update (Function.update Z j y) i x) = F (Function.update Z i x) :=
      Afield_congr K χ r₀ M δ H (alpha d e) f Zf (by simp) (fun k _ hki hkj =>
        by simp [Function.update_of_ne hki,Function.update_of_ne hkj]) t A
    unfold Q
    rw [heq]
  let X := (N:ℝ)^(-(1/2:ℝ)) * H^(-e)
  have hQ (x) : ∫⁻ Z, Q x Z ∂densAtN f t N ≤ ENNReal.ofReal ((CH * X)^2) := by
    have hv := hhil N hN₂ H M hR t ht (src.filter fun k => k ≠ i ∧ k ≠ j) A i j (by simp) (by simp) x
    simp only [Afield_exclude] at hv
    exact hv
  have hv := offpair_good (densAt f t) hij hsi.ennreal_ofReal hsj.ennreal_ofReal hIm Q hQm hi hj hfib hQ
  have hgood' : ∫⁻ Z, I Z * ENNReal.ofReal (si (Z i)) * ENNReal.ofReal (sj (Z j)) *
      ‖F Z‖ₑ ^ 2 ∂densAtN f t N ≤ ENNReal.ofReal (Cs*Ch*(1+C₂)*CH^2 * r^d * X^2) := by
    simp only [Q,Function.update_eq_self] at hv
    have hx := hv.trans (mul_le_mul_left (mul_le_mul_right hmom_i _) _)
    refine hx.trans_eq ?_
    rw [← ENNReal.ofReal_mul hCs,← ENNReal.ofReal_mul (by positivity),← ENNReal.ofReal_mul (by positivity)]
    congr 1
    ring
  have hbad' := mid_bad (d:=d) hN1 he0.le hU hY hS hbN hb1 hH0 (regime_basic hκ hR).2.2.2.2.1 hNr hm hme
    (le_refl 4)
  rw [add_mul,add_mul,ENNReal.ofReal_add (by positivity) (by positivity)]
  refine le_trans ?_ (add_le_add hgood' hbad')
  have hB' : (∫⁻ Z, ENNReal.ofReal (b⁻¹ ^ 4 * (U * (N:ℝ)^Y)^2) * B.indicator 1 Z
      ∂densAtN f t N) = ENNReal.ofReal (b⁻¹ ^ 4 * (U * (N:ℝ)^Y)^2) * densAtN f t N B := by
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,lintegral_indicator hB]
    simp
  rw [← hB',←lintegral_add_right _ (show Measurable (fun Z : Config d N =>
    ENNReal.ofReal (b⁻¹ ^ 4 * (U * (N:ℝ)^Y)^2) * B.indicator 1 Z) from
      measurable_const.mul (measurable_one.indicator hB))]
  refine lintegral_mono fun Z => ?_
  change ENNReal.ofReal (hit Z * si (Z i) * sj (Z j) * ‖F Z‖^2) ≤ _
  have hz := hhit0 Z
  have hsi' := hsi0 (Z i)
  have hsj' := hsj0 (Z j)
  by_cases hb : Z ∈ B
  · rw [Set.indicator_of_mem hb,Pi.one_apply,mul_one]
    refine le_add_left (ENNReal.ofReal_le_ofReal ?_)
    have hF : ‖F Z‖ ≤ U * (N:ℝ)^Y := (hAn κ K₀ δ H M N hκ hR t ht src Z i j A).trans
      (afield_expr_le hCA.le hN2r hM0 hRM hRMH (regime_basic hκ hR).2.2.2.2.1 hα0 hδ0.le)
    have hx : hit Z * si (Z i) * sj (Z j) ≤ b⁻¹ ^ 4 := by
      rw [show b⁻¹ ^ 4 = b⁻¹^2 * b⁻¹^2 by ring]
      exact mul_le_mul ((mul_le_of_le_one_left hsi' (hhit1 Z)).trans
        (score_le_inv_sq (ha0 _) hb0 hb1 hli)) (score_le_inv_sq (ha0 _) hb0 hb1 hlj)
          hsj' (sq_nonneg _)
    exact mul_le_mul hx (pow_le_pow_left₀ (norm_nonneg _) hF _) (sq_nonneg _) (by positivity)
  simp only [hIdef,Set.indicator_of_notMem hb,mul_zero,add_zero,
    Set.indicator_of_mem (show Z ∈ Bᶜ from hb),Pi.one_apply,mul_one,
    ENNReal.ofReal_mul (mul_nonneg (mul_nonneg hz hsi') hsj'),
    ENNReal.ofReal_mul (mul_nonneg hz hsi'),ENNReal.ofReal_mul hz,
    ENNReal.ofReal_pow (norm_nonneg _),ofReal_norm,le_refl]


variable {u : ℝ}
def weight (K : Pos d → Pos d) (χ : Pos d → ℝ) (r₀ M δ H α r b : ℝ)
    (f : ℝ → Phase d → ℝ) (a₀ : Phase d → ℝ) {T : ℝ≥0}
    (Zf : Icc (0 : ℝ) T → Icc (0 : ℝ) T → Phase d → Phase d)
    {N : ℕ} (src : Finset (Fin N)) (kind : HitKind) (i j : Fin N) (t u : ℝ) (li lj : ℕ) (z : Config d N) :=
  (if ‖hitDiff K χ r₀ M δ H α f Zf src kind z i j t u‖ ≤ 2*r then 1 else 0) *
    (aAt a₀ Zf t (z i)+b)⁻¹ ^ li * (aAt a₀ Zf t (z j)+b)⁻¹ ^ lj

theorem weight_flip {src : Finset (Fin N)} (i j : Fin N) (kind : HitKind) (l m : ℕ) :
    weight K χ r₀ M δ H α r b f a₀ Zf src kind j i t u m l =
    weight K χ r₀ M δ H α r b f a₀ Zf src kind i j t u l m := by
  funext z
  have hh : hitDiff K χ r₀ M δ H α f Zf src kind z j i t u =
      -hitDiff K χ r₀ M δ H α f Zf src kind z i j t u := by
    rcases kind with _ | _ | _ <;> simp only [hitDiff,neg_sub]
  rw [weight,weight,hh,norm_neg,mul_right_comm]

def Moments (K : Pos d → Pos d) (χ : Pos d → ℝ) (r₀ M δ H e r b h : ℝ)
    (f : ℝ → Phase d → ℝ) (a₀ : Phase d → ℝ) {T : ℝ≥0}
    (Zf : Icc (0 : ℝ) T → Icc (0 : ℝ) T → Phase d → Phase d)
    (t A : ℝ) {N : ℕ} (src : Finset (Fin N)) : Prop :=
  ∀ u ∈ Icc (max (t-h) 0) t, ∀ ζ ∈ Icc (0:ℝ) 1, ∀ i j : Fin N, i ≠ j →
    ∀ li lj : ℕ, li ≤ 2 → lj ≤ 2 →
      let α := alpha d e
      let W := weight K χ r₀ M δ H α r b f a₀ Zf src (Sum.inr (Sum.inl ζ)) i j t u li lj
      (∀ J : Bool, ∫⁻ z, ENNReal.ofReal (W z *
        ‖Afield K χ r₀ M δ H α f Zf src z i j t J‖^2) ∂densAtN f t N ≤
          ENNReal.ofReal (shiftCost d H e A r N))

theorem interp_cost (hd : 2 ≤ d) (hK2 : ContDiffOn ℝ 2 K {0}ᶜ)
    {s CK : ℝ} (hs : 0 ≤ s) (hKb : KernelBounds s CK K) (hr : EqRange d s)
    (hw : IsAdmissibleWeight w) (hsol : IsWeightedCharSol K w f₀ T f Φ)
    (hZ : IsVlasovTwoTimeFlowOn K T (fun t : Icc (0 : ℝ) T => f t) Zf)
    (hf₀ : IsLengthAdmissible w f₀) (hχ : IsRadialCutoff χ)
    {Ca : ℝ} (ha₀ : IsLengthWitness w f₀ a₀ Ca)
    (hT : ENNReal.ofReal T < vlasovTStar K w f₀) (hψ : IsScoreCutoff ψ)
    {e C : ℝ} (hαs : 1 + s ≤ alpha d e) (hj : jacControl Zf C) :
    ∃ L P : ℝ, 0 ≤ L ∧ 0 ≤ P ∧ ∀ {r₀ M H δ h r b t u : ℝ},
    0 < r₀ → 0 < M → H ∈ Ioc (0:ℝ) 1 → h ∈ Ioc (0:ℝ) 1 → r ∈ Ioc (0:ℝ) (1/2) → b ∈ Ioc (0:ℝ) 1 →
    t ∈ Icc (0:ℝ) T → u ∈ Icc (max (t-h) 0) t → u < t →
    ∀ ξ : ℝ → ℝ, |ξ u| ≤ 1 → ∀ N : ℕ, 2 ≤ N → ∀ A : ℝ, 0 ≤ A →
    ∀ src : Finset (Fin N), Moments K χ r₀ M δ H e r b h f a₀ Zf t A src →
    ∀ ζ ∈ Icc (0:ℝ) 1, ∀ i j : Fin N, i ≠ j →
    ∫⁻ z, ‖interpError K χ ψ r₀ M δ H (alpha d e) r b f a₀ Zf src ξ t ζ z i j u‖ₑ
      ∂densAtN f t N ≤ ENNReal.ofReal (interpRate d C L P h H r e A N) := by
  obtain ⟨L,P,hL,hP,hrm⟩ := interpError_le hd hK2 hs hKb hr hw hsol hZ hf₀ hχ ha₀ hT hψ hαs hj
  obtain ⟨_,_,hG⟩ := glaeser hd hK2 hs hKb hr hw hf₀ ha₀ hT hsol hZ
  refine ⟨L,P,hL,hP,?_⟩
  intro r₀ M H δ h r b t u hr₀ hM hH hh hrr hb ht hu hut ξ hξ N hN A hA src hmom ζ hζ i j hij
  let α := alpha d e
  have hC := hj.1
  have hτ := sub_nonneg.mpr hu.2
  have hH0 := hH.1
  have hh0 := hh.1
  have hr0 := hrr.1
  have hN0 : 0 < (N:ℝ) := by exact_mod_cast (show 0 < N by omega)
  let W := fun ζ (i j : Fin N) => weight K χ r₀ M δ H α r b f a₀ Zf src (Sum.inr (Sum.inl ζ)) i j t u
  have hm (ζ) (k l : Fin N) (m n : ℕ) : Measurable (W ζ k l m n) := by
    have huT : u ∈ Icc (0:ℝ) T := ⟨(le_max_right _ _).trans hu.1,hu.2.trans ht.2⟩
    have hhit := measurable_velocity hd hs hK2 hKb hr hχ hw hf₀ hsol hZ hr₀ hM δ
      hH0 α src ζ k l ht u (2*r)
    have ha (k : Fin N) :=
      (((hG t ht).1.continuous.measurable.comp (show Measurable (fun z : Config d N => z k) from
        measurable_pi_apply k)).add_const b).inv
    exact (hhit.mul ((ha k).pow_const m)).mul ((ha l).pow_const n)
  have hw0 (ζ) (k l : Fin N) (m n : ℕ) (z : Config d N) : 0 ≤ W ζ k l m n z := by
    have ha (k : Fin N) : 0 ≤ aAt a₀ Zf t (z k) := (ha₀.2.1 _).1
    unfold W weight
    exact mul_nonneg (mul_nonneg (by split <;> norm_num)
      (pow_nonneg (inv_nonneg.mpr (add_nonneg (ha _) hb.1.le)) _))
        (pow_nonneg (inv_nonneg.mpr (add_nonneg (ha _) hb.1.le)) _)
  let U := fun (k l : Fin N) z => Ushift K χ r₀ M δ H α f Zf src z k l t
  have hu' (k l) : Continuous (U k l) :=
    Ushift_continuous hd hs hK2 hKb hr hχ hw hf₀ hsol hZ hr₀ hM δ hH0 α src k l ht
  have hu'' (k l : Fin N) (hkl : k ≠ l) (m n : ℕ) (hm' : m ≤ 2) (hn' : n ≤ 2) :
      Cost (densAtN f t N) (fun z => W ζ k l m n z * ‖H⁻¹ • U k l z‖^2)
        (shiftCost d H e A r N) := by
    refine ⟨(hm ζ k l m n).mul (((show Measurable (fun _ : Config d N => H⁻¹) from
        measurable_const).smul (hu' k l).measurable).norm.pow_const 2),
      fun z => mul_nonneg (hw0 ζ k l m n z) (sq_nonneg _),?_,
      (hmom u hu ζ hζ k l hkl m n hm' hn') false⟩
    unfold shiftCost
    positivity
  have hx := ((hu'' i j hij 1 0 (by decide) (by decide)).add
    (hu'' j i hij.symm 0 1 (by decide) (by decide))).scale
    (L*P*C*r^(-(α+1))*h^2*H^2) (by positivity)
  refine le_trans (lintegral_mono fun z => ?_) hx.bd
  rw [←ofReal_norm]
  refine ENNReal.ofReal_le_ofReal ((hrm (δ := δ) (M := M) (r₀ := r₀)
    hH0 hh0 hrr hb ht hu hζ ξ hξ N src z i j).trans_eq ?_)
  change _ = L*P*C*r^(-(α+1))*h^2*H^2 *
      (W ζ i j 1 0 z * ‖H⁻¹ • U i j z‖^2 + W ζ j i 0 1 z * ‖H⁻¹ • U j i z‖^2)
  have he : W ζ j i 0 1 = W ζ i j 1 0 := weight_flip i j _ _ _
  rw [he]
  simp only [W,weight,mark,U,α,pow_zero,pow_one,norm_smul,Real.norm_eq_abs,
    abs_of_pos (inv_pos.mpr hH0)]
  field_simp
  <;> ring


#print axioms afield_hit
#print axioms interp_cost
end
end Mid.Deleted
end KineticRiesz.Pro.MainC
