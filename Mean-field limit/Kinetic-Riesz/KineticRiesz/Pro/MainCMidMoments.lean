module
public import KineticRiesz.Pro.MainCMidBad
public import KineticRiesz.Pro.MainCOmitGeneric
public import KineticRiesz.Impl.LaneC.PropGradientRemove
public import KineticRiesz.Pro.MainPCost
public import KineticRiesz.Pro.MainCShiftBounds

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

namespace Mid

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
      ∀ u : ℝ, 0 ≤ u → u ≤ t → t - u ≤ τ₀ → ∀ kind : HitKind,
      (∀ ζ : ℝ, kind = (Sum.inr (Sum.inl ζ) : HitKind) → ζ ∈ Icc (0 : ℝ) 1) →
      (kind = (Sum.inr (Sum.inr ()) : HitKind) → t - H ≤ u) →
      ∀ i j : Fin N, i ≠ j → ∀ r : ℝ, 0 < r → r ≤ 1 → (N : ℝ) ^ (-Ar) ≤ r →
      ∀ b : ℝ, (N : ℝ) ^ (-Ab) ≤ b → b ≤ 1 → ∀ li lj : ℕ, li ≤ 2 → lj ≤ 2 →
      ∀ A : Bool, let α := alpha d e
    ∫⁻ Z, ENNReal.ofReal
            ((if ‖hitDiff K χ r₀ M δ H α f Zf Finset.univ kind Z i j t u‖ ≤ 2 * r then 1 else 0) *
              (aAt a₀ Zf t (Z i) + b)⁻¹ ^ li * (aAt a₀ Zf t (Z j) + b)⁻¹ ^ lj *
              ‖Afield K χ r₀ M δ H α f Zf Finset.univ Z i j t A‖^2) ∂densAtN f t N ≤
          ENNReal.ofReal (C * r ^ d * ((N:ℝ)^(-(1/2:ℝ)) * H^(-e))^2) := by
  have hd : 2 ≤ d := by omega
  have hα0 : 0 ≤ alpha d e := by linarith
  have hαd' : alpha d e < d := by linarith
  obtain ⟨τh, hτh, Ch, hCh, Nh, hhit⟩ := hit_bounds hd35 K s hs0 hKreg CK hK hrange w f₀ hw hf₀ T hT
    f Φ hf Zf hZ χ hχ r₀ hr₀ hr₀d e κ K₀ hκ hαs hα0 hαd' δ hδ0 hδ1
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
  intro N hN hN2 H M hR t ht u hu0 hut hτ kind hkind hpos i j hij r hr0 hr1 hNr b hbN hb1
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
    if ‖hitDiff K χ r₀ M δ H (alpha d e) f Zf Finset.univ kind Z i j t u‖ ≤ 2 * r then 1 else 0
    with hhitdef
  have hhitm : Measurable hit := measurable_hit hd hs0 hKreg hK hrange hχ hw hf₀ hf hZ hr₀ hM0 δ
    hH0 (alpha d e) kind i j ht huT (2 * r)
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
    fiber_of_good (μ := volume) hIle hI0 hGinv _ fun Z hZg =>
      (hhit N ((le_max_left _ _).trans hN) H M hR t ht Z i j hij hZg kind hkind u hu0 hut hτh'
        hpos r hr0 hr1).1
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
  let F := fun Z : Config d N => Afield K χ r₀ M δ H (alpha d e) f Zf Finset.univ Z i j t A
  have hFm : Measurable F :=
    (Afield_continuous hd hs0 hKreg hK hrange hχ hw hf₀ hf hZ hr₀ hM0 δ hH0 (alpha d e)
      Finset.univ i j ht A).measurable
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
    have hv := hhil N hN₂ H M hR t ht (outsiders i j) A i j (by simp [outsiders]) (by simp [outsiders]) x
    simp only [outsiders,Afield_exclude] at hv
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
    have hF : ‖F Z‖ ≤ U * (N:ℝ)^Y := (hAn κ K₀ δ H M N hκ hR t ht Finset.univ Z i j A).trans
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

#print axioms afield_hit
end Mid
end KineticRiesz.Pro.MainC
end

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


namespace Mid

theorem holder_hit {E : Type*} [MeasurableSpace E] (μ : Measure E)
    {W D v : E → ℝ≥0∞} (hW : Measurable W) (hD : Measurable D) (hv : Measurable v)
    (hv1 : ∀ z, v z ≤ 1) {p : ℝ} (hp : 1 < p) (hp2 : p ≤ 2)
    {A B : ℝ≥0∞} (hA : ∫⁻ z, W z * (D z)^p ∂μ ≤ A)
    (hB : ∫⁻ z, W z * (v z)^2 ∂μ ≤ B) :
    ∫⁻ z, W z * D z * v z ∂μ ≤ A^(1/p) * B^(1-1/p) := by
  have hpq := Real.HolderConjugate.conjExponent hp
  have hp0 := hpq.pos
  have hq0 := hpq.symm.pos
  have eq : 1 / p.conjExponent = 1 - 1 / p := by
    rw [one_div,one_div]; linarith [hpq.inv_add_inv_eq_one]
  have hq2 : 2 ≤ p.conjExponent := by
    have h : 1 / p.conjExponent ≤ 1 / 2 := by
      rw [eq]; linarith [one_div_le_one_div_of_le hp0 hp2]
    rw [div_le_div_iff₀ hq0 (by norm_num)] at h
    simpa using h
  have hx := ENNReal.lintegral_mul_le_Lp_mul_Lq (μ.withDensity W) hpq
    hD.aemeasurable hv.aemeasurable
  erw [lintegral_withDensity_eq_lintegral_mul _ hW (hD.mul hv),
    lintegral_withDensity_eq_lintegral_mul _ hW (hD.pow_const p),
    lintegral_withDensity_eq_lintegral_mul _ hW (hv.pow_const p.conjExponent),eq] at hx
  simp only [mul_assoc]
  refine hx.trans (mul_le_mul' (ENNReal.rpow_le_rpow hA (by positivity))
    (ENNReal.rpow_le_rpow (le_trans ?_ hB) (by rw [← eq]; positivity)))
  exact lintegral_mono fun z => mul_le_mul_right (by
    simpa using ENNReal.rpow_le_rpow_of_exponent_ge (hv1 z) hq2) _

theorem score_split
    (μ : Measure (Phase d)) [IsProbabilityMeasure μ] {i j : Fin N} (hij : i ≠ j)
    {S R : Phase d → ℝ} (hS : Measurable S) (hR : Measurable R)
    (hS0 : ∀ x, 0 ≤ S x) (hR0 : ∀ x, 0 ≤ R x)
    {hit : Config d N → ℝ} (hhit : ∀ Z, 0 ≤ hit Z) (hhit1 : ∀ Z, hit Z ≤ 1)
    (B : Set (Config d N))
    (I : Config d N → ℝ≥0∞)
    (hIm : Measurable I) (hI : ∀ Z, I Z = ENNReal.ofReal (hit Z) * Bᶜ.indicator 1 Z)
    (L : Phase d → Phase d → Pos d) (hL : Measurable (Function.uncurry L))
    (D : Phase d → Config d N → Pos d)
    (hDm : Measurable (Function.uncurry D))
    (hi : ∀ x Z y, D x (Function.update Z i y) = D x Z)
    (hj : ∀ x Z y, D x (Function.update Z j y) = D x Z)
    (X : Config d N → Pos d) (hN : 2 ≤ N)
    (he : ∀ Z, X Z = ((N:ℝ)-1)⁻¹ • (L (Z i) (Z j) + D (Z i) Z))
    {v : Config d N → ℝ} (hv : Measurable v) (hv0 : ∀ z, 0 ≤ v z) (hv1 : ∀ z, v z ≤ 1)
    {p : ℝ} (hp : 1 < p) (hp2 : p ≤ 2)
    {A₀ A₁ A₂ A₃ A₄ A₅ : ℝ≥0∞}
    (h₀ : ∫⁻ Z, B.indicator 1 Z * ENNReal.ofReal (S (Z i)) *
      ENNReal.ofReal (R (Z j)) * ‖X Z‖ₑ ∂Measure.pi (fun _ => μ) ≤ A₀)
    (h₁ : ∀ Z, ∫⁻ y, I (Function.update Z j y) * ENNReal.ofReal (R y) ∂μ ≤ A₁)
    (h₂ : ∀ Z, ∫⁻ y, I (Function.update Z j y) * ENNReal.ofReal (R y) * ‖L (Z i) y‖ₑ ∂μ ≤ A₂)
    (h₃ : ∀ x, ∫⁻ Z, ‖D x Z‖ₑ ^ p ∂Measure.pi (fun _ => μ) ≤ A₃)
    (h₄ : ∫⁻ x, ENNReal.ofReal (S x) ∂μ ≤ A₄)
    (h₅ : ∫⁻ Z, ENNReal.ofReal (hit Z * S (Z i) * R (Z j) * (v Z)^2)
          ∂Measure.pi (fun _ => μ) ≤ A₅) :
    ∫⁻ Z, ENNReal.ofReal (hit Z * S (Z i) * R (Z j) * ‖X Z‖ * v Z) ∂Measure.pi (fun _ => μ) ≤
      A₀ + ENNReal.ofReal ((N:ℝ)-1)⁻¹ * (A₂ * A₄ + (A₁ * A₄ * A₃)^(1/p) * A₅^(1-1/p)) := by
  have hNr : (2:ℝ) ≤ N := by exact_mod_cast hN
  have h1 : 0 < (N:ℝ)-1 := by linarith
  have hP := partner_good μ hij hS.ennreal_ofReal hR.ennreal_ofReal hIm
    (L := fun x y => ‖L x y‖ₑ) hL.enorm h₂
  have hD := offpair_good μ hij hS.ennreal_ofReal hR.ennreal_ofReal hIm
    (fun x Z => ‖D x Z‖ₑ^p) (hDm.enorm.pow_const p) (fun x Z y => congrArg (fun x => ‖x‖ₑ^p) (hi x Z y))
    (fun x Z y => congrArg (fun x => ‖x‖ₑ^p) (hj x Z y)) h₁ h₃
  have hw : Measurable fun Z => I Z * ENNReal.ofReal (S (Z i)) * ENNReal.ofReal (R (Z j)) :=
    (hIm.mul (hS.ennreal_ofReal.comp (measurable_pi_apply i))).mul
      (hR.ennreal_ofReal.comp (measurable_pi_apply j))
  have hm : Measurable fun Z : Config d N => ‖D (Z i) Z‖ₑ :=
    (hDm.comp (show Measurable (fun Z : Config d N => (Z i,Z)) by fun_prop)).enorm
  have hl : Measurable fun Z : Config d N => ‖L (Z i) (Z j)‖ₑ :=
    (hL.comp (show Measurable (fun Z : Config d N => (Z i,Z j)) by fun_prop)).enorm
  have h5 : ∫⁻ Z, I Z * ENNReal.ofReal (S (Z i)) * ENNReal.ofReal (R (Z j)) *
      (ENNReal.ofReal (v Z))^2 ∂Measure.pi (fun _ => μ) ≤ A₅ := by
    refine le_trans (lintegral_mono fun Z => ?_) h₅
    have hz := hhit Z
    have hs := hS0 (Z i)
    have hr := hR0 (Z j)
    rw [ENNReal.ofReal_mul (mul_nonneg (mul_nonneg hz hs) hr),
      ENNReal.ofReal_mul (mul_nonneg hz hs), ENNReal.ofReal_mul hz,
      ENNReal.ofReal_pow (hv0 Z)]
    rw [hI]
    refine mul_le_mul_left (mul_le_mul_left (mul_le_mul_left (mul_le_of_le_one_right' ?_) _) _) _
    by_cases h : Z ∈ Bᶜ
    · rw [Set.indicator_of_mem h]; exact le_rfl
    rw [Set.indicator_of_notMem h]; exact zero_le_one
  have hH := holder_hit (Measure.pi (fun _ => μ)) hw hm hv.ennreal_ofReal
    (fun Z => ENNReal.ofReal_le_one.mpr (hv1 Z)) hp hp2
    (hD.trans (mul_le_mul_left (mul_le_mul_right h₄ _) _)) h5
  refine le_trans ?_ (add_le_add h₀ (mul_le_mul_right
    (add_le_add (hP.trans (mul_le_mul_right h₄ _)) hH) _))
  erw [←lintegral_add_left (hw.mul hl),←lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    ←lintegral_add_right _ (measurable_const.mul ((hw.mul hl).add ((hw.mul hm).mul hv.ennreal_ofReal)))]
  refine lintegral_mono fun Z => ?_
  simp only [Pi.mul_apply,Pi.add_apply]
  have hz := hhit Z
  have hs := hS0 (Z i)
  have hr := hR0 (Z j)
  rw [ENNReal.ofReal_mul (mul_nonneg (mul_nonneg (mul_nonneg hz hs) hr) (norm_nonneg _))]
  simp only [ENNReal.ofReal_mul (mul_nonneg (mul_nonneg hz hs) hr),
    ENNReal.ofReal_mul (mul_nonneg hz hs), ENNReal.ofReal_mul hz, ofReal_norm]
  by_cases hb : Z ∈ B
  · simp only [Set.indicator_of_mem hb,Pi.one_apply]
    refine le_add_right ((mul_le_of_le_one_right' (ENNReal.ofReal_le_one.mpr (hv1 Z))).trans ?_)
    exact ((mul_le_mul_left (mul_le_mul_left (mul_le_mul_left
      (ENNReal.ofReal_le_one.mpr (hhit1 Z)) _) _) _))
  simp only [hI, Set.indicator_of_notMem hb, zero_mul, zero_add, Set.indicator_of_mem
    (show Z ∈ Bᶜ from hb), Pi.one_apply, mul_one]
  rw [he,enorm_smul,Real.enorm_of_nonneg (inv_nonneg.mpr h1.le),mul_left_comm,
    mul_assoc (ENNReal.ofReal _)]
  refine mul_le_mul_right ?_ _
  refine (mul_le_mul_left (mul_le_mul_right (enorm_add_le _ _) _) _).trans ?_
  rw [mul_add,add_mul]
  exact add_le_add (mul_le_of_le_one_right' (ENNReal.ofReal_le_one.mpr (hv1 Z))) le_rfl

#print axioms holder_hit
#print axioms score_split
end Mid
end KineticRiesz.Pro.MainC
end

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


namespace Mid

theorem score_arith {N r Ar α τ Cb CL Ch Cs C₂ C₃ X : ℝ}
    (hN : 2 ≤ N) (hr0 : 0 < r) (hNr : N ^ (-Ar) ≤ r)
    (hτ : 0 < τ) (hτ1 : τ ≤ 2) (hα : 0 ≤ α) (hCb : 0 ≤ Cb) (hCL : 0 ≤ CL)
    (hCh : 0 ≤ Ch) (hCs : 0 ≤ Cs) (hC₂ : 0 ≤ C₂) (hC₃ : 0 ≤ C₃) (hX : 0 ≤ X) :
    ENNReal.ofReal (Cb * N ^ (-(1 + d * Ar))) +
      ENNReal.ofReal (N-1)⁻¹ *
        (ENNReal.ofReal CL * (ENNReal.ofReal Cs * ENNReal.ofReal (Ch * r ^ d * τ ^ (-α))) *
          ENNReal.ofReal (1+C₂) +
         ENNReal.ofReal (r ^ d) *
          ENNReal.ofReal (N*(C₃*X))) ≤
      ENNReal.ofReal ((Cb*2^α + 2*(Cs*Ch*(1+C₂)*CL+C₃))*r^d*
        (X + 1/N * τ^(-α))) := by
  have hn : 0 < N := by linarith
  have hn' : 0 < N-1 := by linarith
  have h1 : N ^ (-(1 + d * Ar)) ≤ r ^ d * (1/N) := by
    have e : N ^ (-(1 + d * Ar)) = (N ^ (-Ar)) ^ d * (1 / N) := by
      rw [show -(1 + d * Ar) = -1 + -Ar * (d : ℕ) by ring, Real.rpow_add hn,
        Real.rpow_mul_natCast hn.le, Real.rpow_neg_one, mul_comm, one_div]
    rw [e]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Real.rpow_nonneg hn.le _) hNr d) (by positivity)
  have h2 : 1 ≤ 2^α * τ^(-α) := by
    rw [Real.rpow_neg hτ.le,←div_eq_mul_inv,one_le_div (by positivity)]
    exact Real.rpow_le_rpow hτ.le hτ1 hα
  have h3 : (N-1)⁻¹ ≤ 2/N := by
    rw [inv_eq_one_div,div_le_div_iff₀ hn' hn];linarith
  have h4 : 0 ≤ τ ^ (-α) := by positivity
  have h5 : 0 ≤ (2:ℝ)^α := by positivity
  repeat first | rw [←ENNReal.ofReal_mul (by positivity)] | rw [←ENNReal.ofReal_add (by positivity) (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  refine (add_le_add (mul_le_mul_of_nonneg_left h1 hCb)
    (mul_le_mul_of_nonneg_right h3 (by positivity))).trans ?_
  have hc := mul_le_mul_of_nonneg_left h2 (show 0 ≤ Cb*r^d/N by positivity)
  have hf : 0 ≤ Cb * 2^α * N * X + 2*(Cs*Ch*(1+C₂)*CL*N*X+C₃*τ^(-α)) := by positivity
  field_simp at hc ⊢
  linarith

theorem holder_cost {R C P V X N p : ℝ} (hR : 0 < R) (hC : 0 ≤ C)
    (hP : 0 ≤ P) (hV : 0 ≤ V) (hX : 0 ≤ X) (hN : 0 < N) (hp : 1 < p) :
    (ENNReal.ofReal (C*R) * ENNReal.ofReal (P*N))^(1/p) *
       ENNReal.ofReal (V*R*X^2)^(1-1/p) =
      ENNReal.ofReal R * ENNReal.ofReal (N*(( (C*P)^(1/p) * V^(1-1/p)) *
        (N^(-(1-p⁻¹)) * X^(2*(1-1/p))))) := by
  have hp0 : 0 < p := by linarith
  have hq : 0 ≤ 1-1/p := sub_nonneg.mpr ((div_le_one hp0).mpr hp.le)
  rw [← ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity),
      ENNReal.ofReal_rpow_of_nonneg (by positivity) hq,
      ← ENNReal.ofReal_mul (by positivity),← ENNReal.ofReal_mul (by positivity)]
  have hn : N * N^(-(1-p⁻¹)) = N^(1/p) := by
    nth_rw 1 [←Real.rpow_one N]
    rw [←Real.rpow_add hN,one_div]; congr 1; ring
  have hr : R^(1/p)*R^(1-1/p) = R := by rw [←Real.rpow_add hR,show 1/p+(1-1/p)=1 by ring,Real.rpow_one]
  rw [show C * R * (P * N) = C * P * (R * N) by ring,Real.mul_rpow (by positivity) (by positivity),
    Real.mul_rpow hR.le hN.le,Real.mul_rpow (mul_nonneg hV hR.le) (sq_nonneg X),
    Real.mul_rpow hV hR.le,Real.rpow_mul hX, Real.rpow_two]
  congr 1
  calc
    _ = R^(1/p)*R^(1-1/p)*(((C*P)^(1/p)*V^(1-1/p)) * (N^(1/p)*(X^2)^(1-1/p))) := by ring
    _ = _ := by rw [hr,←hn]; ring

theorem score_hit (hd35 : 3 ≤ d ∧ d ≤ 5) (K : Pos d → Pos d) (s : ℝ) (hs0 : 0 ≤ s)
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
    (p : ℝ) (hp : 1 < p) (hp2 : p ≤ 2) (hpd : (1+s)*p < d) (V : ℝ) (hV : 0 ≤ V) :
    ∃ τ₀ : ℝ, 0 < τ₀ ∧ ∃ C : ℝ, 0 ≤ C ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → 2 ≤ N →
      ∀ H M : ℝ, ShiftRegime d e κ K₀ r₀ δ N H M → 
      ∀ t ∈ Icc (0 : ℝ) T,
      ∀ u : ℝ, 0 ≤ u → u ≤ t → t - u ≤ τ₀ → ∀ kind : HitKind,
      (∀ ζ : ℝ, kind = (Sum.inr (Sum.inl ζ) : HitKind) → ζ ∈ Icc (0 : ℝ) 1) →
      (kind = (Sum.inr (Sum.inr ()) : HitKind) → t - H ≤ u) →
      ∀ i j : Fin N, i ≠ j → ∀ r : ℝ, 0 < r → r ≤ 1 → (N : ℝ) ^ (-Ar) ≤ r →
      ∀ b : ℝ, (N : ℝ) ^ (-Ab) ≤ b → b ≤ 1 → ∀ li lj : ℕ, li ≤ 2 → lj ≤ 2 →
      let α := alpha d e
    ∀ v : Config d N → ℝ, Measurable v → (∀ Z, 0 ≤ v Z) → (∀ Z, v Z ≤ 1) →
    ∀ X : ℝ, 0 ≤ X →
    (∫⁻ Z, ENNReal.ofReal
            ((if ‖hitDiff K χ r₀ M δ H α f Zf Finset.univ kind Z i j t u‖ ≤ 2 * r then 1 else 0) *
              (aAt a₀ Zf t (Z i) + b)⁻¹ ^ li * (aAt a₀ Zf t (Z j) + b)⁻¹ ^ lj *
              (v Z)^2) ∂densAtN f t N ≤ ENNReal.ofReal (V*r^d*X^2)) →
    (∫⁻ Z, ENNReal.ofReal
            ((if ‖hitDiff K χ r₀ M δ H α f Zf Finset.univ kind Z i j t u‖ ≤ 2 * r then 1 else 0) *
              (aAt a₀ Zf t (Z i) + b)⁻¹ ^ li * (aAt a₀ Zf t (Z j) + b)⁻¹ ^ lj *
              ‖DeltaK K (f t) Z i‖ * v Z) ∂(densAtN f t N) ≤
          ENNReal.ofReal (C * r ^ d * ((N : ℝ) ^ (-(1-p⁻¹)) * X^(2*(1-1/p)) +
            1 / N * (r + (t - u)) ^ (-α)))) := by
  have hd : 2 ≤ d := by omega
  have hα0 : 0 ≤ alpha d e := by linarith
  have hαd' : alpha d e < d := by linarith
  obtain ⟨τh, hτh, Ch, hCh, Nh, hhit⟩ := hit_bounds hd35 K s hs0 hKreg CK hK hrange w f₀ hw hf₀ T hT
    f Φ hf Zf hZ χ hχ r₀ hr₀ hr₀d e κ K₀ hκ hαs hα0 hαd' δ hδ0 hδ1
  obtain ⟨Cs, C₂, hCs, hC₂, hsc⟩ := score_facts hd hKreg hs0 hK hrange hw hf₀ ha₀ hT hf hZ
  obtain ⟨LF, hLF⟩ := force_lip_unif hd hKreg hs0 hK hrange hw hf
  obtain ⟨Cf,hCf,hforce⟩ := enorm_force_le hd hKreg hs0 hK hrange hw hf hZ
  obtain ⟨Cp,hCp,hpair⟩ := pair_bad_le hd hKreg hs0 hK hrange hw hf₀ hf hZ hp hpd
  obtain ⟨P,hP,hpm⟩ := centered_field_pmoment hd hKreg hs0 hK hrange hw hf₀ hf hZ hp.le hp2 hpd
  let A₃ := (Cs*Ch*(1+C₂)*P)^(1/p) * V^(1-1/p)
  have hA₃ : 0 ≤ A₃ := by unfold A₃; positivity
  let C₃ := A₃
  have hC₃ : 0 ≤ C₃ := hA₃
  let Cu := (0:ℝ)
  have hCu : 0 ≤ Cu := le_rfl
  let CL := 2 * max CK 0 + Cf
  have hCL : 0 ≤ CL := by unfold CL;positivity
  let A : ℝ := 1 + d * Ar
  let Y : ℝ := max 0 (K₀ * (alpha d e + 1))
  have hY : 0 ≤ Y := le_max_left _ _
  let q := 1 - 1/p
  have hp0 : 0 < p := by linarith
  have hq : 0 < q := sub_pos.mpr ((div_lt_one hp0).mpr hp)
  have hq1 : q ≤ 1 := sub_le_self _ (by positivity)
  let D := (A + 4*Ab + Y) / q
  have hD : D*q = A + 4*Ab + Y := div_mul_cancel₀ _ hq.ne'
  obtain ⟨Cg,Ng,hgood⟩ := shift_good hd35 K s hs0 hKreg CK hK hrange w f₀ hw hf₀ T hT f Φ hf
    Zf hZ r₀ hr₀ hr₀d e κ K₀ hκ hαs δ hδ0 hδ1 D
  let Cb := (Cp + Cu) * (max Cg 0) ^ q
  have hCb : 0 ≤ Cb := by unfold Cb; positivity
  refine ⟨min τh 1,lt_min hτh one_pos,
    Cb*2^(alpha d e) + 2*(Cs*Ch*(1+C₂)*CL+C₃),by positivity,max Nh Ng,?_⟩
  intro N hN hN2 H M hR t ht u hu0 hut hτ kind hkind hpos i j hij r hr0 hr1 hNr b hbN hb1
    li lj hli hlj α v hv hv0 hv1 X hX h₅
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
    if ‖hitDiff K χ r₀ M δ H (alpha d e) f Zf Finset.univ kind Z i j t u‖ ≤ 2 * r then 1 else 0
    with hhitdef
  have hhitm : Measurable hit := measurable_hit hd hs0 hKreg hK hrange hχ hw hf₀ hf hZ hr₀ hM0 δ
    hH0 (alpha d e) kind i j ht huT (2 * r)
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
  have hLm : Measurable (Function.uncurry fun x y : Phase d =>
      K (x.1 - y.1) - vlasovForce K (f t) x.1) :=
    ((measurable_of_continuousOn_compl_singleton 0 hKreg.continuousOn).comp
      (measurable_fst.fst.sub measurable_snd.fst)).sub
      ((hLF t ht).continuous.measurable.comp measurable_fst.fst)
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
    fiber_of_good (μ := volume) hIle hI0 hGinv _ fun Z hZg =>
      (hhit N ((le_max_left _ _).trans hN) H M hR t ht Z i j hij hZg kind hkind u hu0 hut hτh'
        hpos r hr0 hr1).1
  have hfib2 : ∀ (Z : Config d N) (y : Pos d), ∫⁻ x, I (Function.update Z j x) *
      ENNReal.ofReal (1 + ‖x.1 - y‖ ^ (-alpha d e)) * ENNReal.ofReal (shearWeight w t x) ≤
      ENNReal.ofReal (Ch * r ^ d * (r + (t - u)) ^ (-alpha d e)) := fun Z y => by
    simp only [mul_assoc]
    refine fiber_of_good (μ := volume) hIle hI0 hGinv
      (fun x => ENNReal.ofReal (1 + ‖x.1 - y‖ ^ (-alpha d e)) * ENNReal.ofReal (shearWeight w t x))
      (fun Z' hZg => ?_) Z
    simpa only [mul_assoc] using
      (hhit N ((le_max_left _ _).trans hN) H M hR t ht Z' i j hij hZg kind hkind u hu0 hut hτh'
        hpos r hr0 hr1).2 y
  have hfib : ∀ Z : Config d N, ∫⁻ x, (ENNReal.ofReal (hit (Function.update Z j x)) *
      Bᶜ.indicator 1 (Function.update Z j x)) * ENNReal.ofReal (sj x) ∂(densAt f t) ≤
      ENNReal.ofReal Cs * ENNReal.ofReal (Ch * r ^ d) := fun Z =>
    (lintegral_densAt_le hfm (g := fun x => I (Function.update Z j x))
      (S := fun x => ENNReal.ofReal (sj x)) (sw := fun x => ENNReal.ofReal (shearWeight w t x))
      hsw_j).trans (mul_le_mul' le_rfl (hfib1 Z))
  let L := fun x y : Phase d => K (x.1-y.1) - vlasovForce K (f t) x.1
  let F := Lsharp K χ r₀ M N δ H (alpha d e) (f t)
  let W := fun Z : Config d N => Bfield K χ r₀ M δ H (alpha d e) f Zf Finset.univ Z i j t t
  have hN1 : (1:ℝ) ≤ N := by linarith
  have hprob : IsProbabilityMeasure (densAtN f t N) := by unfold densAtN; infer_instance
  have hb' := delta_event (i := i) hB hN2 hLm (fun k hk => hpair t ht N i k hk B hB)
  have hm : densAtN f t N B ≤ 1 := prob_le_one
  have hme : densAtN f t N B ≤ ENNReal.ofReal (max Cg 0 * (N:ℝ)^(-D)) := by
    rw [hBdef,measure_toMeasurable]
    exact (hgood N ((le_max_right _ _).trans hN) H M hR t ht _).trans
      (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)))
  have hbad (V : Config d N → Pos d)
      (hv : ∀ Z, ‖V Z‖ ≤ Cu * (N:ℝ)^Y) :
      ∫⁻ Z, B.indicator 1 Z * ENNReal.ofReal (si (Z i)) * ENNReal.ofReal (sj (Z j)) *
        ‖DeltaK K (f t) Z i - V Z‖ₑ ∂densAtN f t N ≤ ENNReal.ofReal (Cb * (N:ℝ)^(-A)) :=
    (bad_weight (i := i) (j := j) hB hb' hv ha0 hb0 hb1 hli hlj).trans
      (bad_power hN1 hq hq1 hD hY hbN hCp hCu (le_max_right _ _) hm hme)
  have hbad₀ := hbad (fun _ => 0) (by intro;rw [norm_zero];positivity)
  simp only [sub_zero] at hbad₀
  have hpar (Z : Config d N) : ∫⁻ y, I (Function.update Z j y) * ENNReal.ofReal (sj y) *
      ‖L (Z i) y‖ₑ ∂densAt f t ≤
      ENNReal.ofReal CL * (ENNReal.ofReal Cs * ENNReal.ofReal (Ch * r ^ d * (r+(t-u))^(-alpha d e))) :=
    partner_cost hd hs0 hK hαs hfm hCf (hforce t ht) hsw_j (Z i) (hfib2 Z (Z i).1)
  have hτ0 : 0 < r + (t-u) := by linarith
  have hτ1 : r + (t-u) ≤ 2 := by linarith [hτ.trans (min_le_right _ _)]
  have hY0 : 0 ≤ (N:ℝ)^(-(1-p⁻¹)) * X^(2*(1-1/p)) := by positivity
  have he := fun Z => field_split (M := M) (r₀ := r₀) (χ := χ) (δ := δ) (H := H)
      (α := alpha d e) (t := t) hZ hij Z
  obtain ⟨hD',hi,hj⟩ := outerField_meta i j hLm
  have h₃ (x) : (∫⁻ Z, ‖outerField i j L x Z‖ₑ^p ∂densAtN f t N) ≤ ENNReal.ofReal (P*N) := by
    have hc : (outsiders i j).card ≤ N := (Finset.card_le_univ _).trans_eq (Fintype.card_fin N)
    rw [ENNReal.ofReal_mul hP,ENNReal.ofReal_natCast]
    exact (hpm t ht x N (outsiders i j)).trans (mul_le_mul_right (Nat.cast_le.mpr hc) _)
  refine (score_split (densAt f t) hij hsi hsj hsi0 hsj0 hhit0 hhit1 B I hIm (fun _ => rfl)
    L hLm _ hD' hi hj _ hN2 (fun Z => (he Z).1) hv hv0 hv1 hp hp2
    hbad₀ hfib hpar h₃ hmom_i h₅).trans ?_
  have haux : ENNReal.ofReal Cs * ENNReal.ofReal (Ch*r^d) * ENNReal.ofReal (1+C₂) =
      ENNReal.ofReal (Cs*Ch*(1+C₂)*r^d) := by
    rw [←ENNReal.ofReal_mul hCs,←ENNReal.ofReal_mul (by positivity)]
    congr 1
    ring
  rw [haux,holder_cost (by positivity) (by positivity) hP hV hX hN0 hp]
  exact score_arith (d := d) hN2r hr0 hNr hτ0 hτ1 hα0 hCb hCL hCh hCs hC₂ hA₃ hY0

#print axioms score_hit
end Mid
end KineticRiesz.Pro.MainC
end

set_option autoImplicit false
@[expose] public section
noncomputable section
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

namespace Mid
open Fine KineticRiesz.Impl.LaneB.Vacuum
variable {u : ℝ}

def weight (K : Pos d → Pos d) (χ : Pos d → ℝ) (r₀ M δ H α r b : ℝ)
    (f : ℝ → Phase d → ℝ) (a₀ : Phase d → ℝ) {T : ℝ≥0}
    (Zf : Icc (0 : ℝ) T → Icc (0 : ℝ) T → Phase d → Phase d)
    {N : ℕ} (kind : HitKind) (i j : Fin N) (t u : ℝ) (li lj : ℕ) (z : Config d N) :=
  (if ‖hitDiff K χ r₀ M δ H α f Zf Finset.univ kind z i j t u‖ ≤ 2*r then 1 else 0) *
    (aAt a₀ Zf t (z i)+b)⁻¹ ^ li * (aAt a₀ Zf t (z j)+b)⁻¹ ^ lj

def atten (K : Pos d → Pos d) (χ : Pos d → ℝ) (r₀ M δ H α r h : ℝ)
    (f : ℝ → Phase d → ℝ) {T : ℝ≥0}
    (Zf : Icc (0 : ℝ) T → Icc (0 : ℝ) T → Phase d → Phase d)
    {N : ℕ} (i j : Fin N) (t : ℝ) (z : Config d N) :=
  let U := fun i j => Ushift K χ r₀ M δ H α f Zf Finset.univ z i j t
  min 1 (h/r * (‖U i j‖ + ‖U j i‖))

theorem weight_flip (i j : Fin N) (kind : HitKind) (l m : ℕ) :
    weight K χ r₀ M δ H α r b f a₀ Zf kind j i t u m l =
    weight K χ r₀ M δ H α r b f a₀ Zf kind i j t u l m := by
  funext z
  have hh : hitDiff K χ r₀ M δ H α f Zf Finset.univ kind z j i t u =
      -hitDiff K χ r₀ M δ H α f Zf Finset.univ kind z i j t u := by
    rcases kind with _ | _ | _ <;> simp only [hitDiff,neg_sub]
  rw [weight,weight,hh,norm_neg,mul_right_comm]

theorem atten_cost {W : Config d N → ℝ} {U V : Config d N → Pos d}
    {A Z : ℝ} {μ : Measure (Config d N)} (hU : Measurable U) (hV : Measurable V)
    (hA : 0 ≤ A) (hH : 0 < H) (hh : 0 < h) (hr : 0 < r)
    (hW : Measurable W) (hW0 : ∀ z, 0 ≤ W z)
    (h1 : ∫⁻ z, ENNReal.ofReal (W z * ‖H⁻¹ • U z‖^2) ∂μ ≤ ENNReal.ofReal (A*r^d*Z^2))
    (h2 : ∫⁻ z, ENNReal.ofReal (W z * ‖H⁻¹ • V z‖^2) ∂μ ≤ ENNReal.ofReal (A*r^d*Z^2)) :
    ∫⁻ z, ENNReal.ofReal (W z * (min 1 (h/r * (‖U z‖ + ‖V z‖)))^2) ∂μ ≤
      ENNReal.ofReal (4*A*r^d*(h*H*Z/r)^2) := by
  have hU' : Cost μ (fun z => W z * ‖H⁻¹ • U z‖^2) (A*r^d*Z^2) :=
    ⟨hW.mul (((show Measurable (fun _ : Config d N => H⁻¹) from measurable_const).smul hU).norm.pow_const 2),
      fun z => mul_nonneg (hW0 z) (sq_nonneg _),by positivity,h1⟩
  have hV' : Cost μ (fun z => W z * ‖H⁻¹ • V z‖^2) (A*r^d*Z^2) :=
    ⟨hW.mul (((show Measurable (fun _ : Config d N => H⁻¹) from measurable_const).smul hV).norm.pow_const 2),
      fun z => mul_nonneg (hW0 z) (sq_nonneg _),by positivity,h2⟩
  refine le_trans (lintegral_mono fun z => ?_)
    ((((hU'.add hV').scale (2*(h*H/r)^2) (by positivity)).bd).trans_eq
      (congrArg ENNReal.ofReal (by ring)))
  apply ENNReal.ofReal_le_ofReal
  simp only [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hH)]
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀
    (le_min (by norm_num) (by positivity)) (min_le_right (1:ℝ) (h/r * (‖U z‖ + ‖V z‖))) 2) (hW0 z)).trans ?_
  rw [mul_pow,← mul_add, mul_left_comm _ (W z)]
  refine mul_le_mul_of_nonneg_left ?_ (hW0 z)
  have hd := mul_le_mul_of_nonneg_left (show (‖U z‖ + ‖V z‖)^2 ≤ 2 * (‖U z‖^2 + ‖V z‖^2) by
    nlinarith [sq_nonneg (‖U z‖ - ‖V z‖)]) (sq_nonneg (h/r))
  exact hd.trans_eq (by field_simp)

#print axioms atten_cost
end Mid
end KineticRiesz.Pro.MainC
end
end

set_option autoImplicit false
@[expose] public section
noncomputable section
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

namespace Mid
open Fine KineticRiesz.Impl.LaneB.Vacuum
variable {u : ℝ}


def scoreCost (d : ℕ) (p h H e C r α n τ : ℝ) :=
  let Z := n^(-(1/2:ℝ))*H^(-e)
  C*r^d*(n^(-(1-p⁻¹))*(h*H*Z/r)^(2*(1-1/p)) + 1/n*(r+τ)^(-α))

def shiftCost (d : ℕ) (H e C r n : ℝ) :=
  C*r^d*(n^(-(1/2:ℝ))*H^(-e))^2

def Moments (K : Pos d → Pos d) (χ : Pos d → ℝ) (r₀ M δ H e r b h : ℝ)
    (f : ℝ → Phase d → ℝ) (a₀ : Phase d → ℝ) {T : ℝ≥0}
    (Zf : Icc (0 : ℝ) T → Icc (0 : ℝ) T → Phase d → Phase d)
    (t p A S : ℝ) (N : ℕ) : Prop :=
  ∀ u ∈ Icc (max (t-h) 0) t, ∀ ζ ∈ Icc (0:ℝ) 1, ∀ i j : Fin N, i ≠ j →
    ∀ li lj : ℕ, li ≤ 2 → lj ≤ 2 →
      let α := alpha d e
      let W := weight K χ r₀ M δ H α r b f a₀ Zf (Sum.inr (Sum.inl ζ)) i j t u li lj
      (∀ J : Bool, ∫⁻ z, ENNReal.ofReal (W z *
        ‖Afield K χ r₀ M δ H α f Zf Finset.univ z i j t J‖^2) ∂densAtN f t N ≤
          ENNReal.ofReal (shiftCost d H e A r N)) ∧
      (∫⁻ z, ENNReal.ofReal (W z * ‖DeltaK K (f t) z i‖ *
        atten K χ r₀ M δ H α r h f Zf i j t z) ∂densAtN f t N ≤
          ENNReal.ofReal (scoreCost d p h H e S r α N (t-u)))

theorem moments (hd35 : 3 ≤ d ∧ d ≤ 5) (K : Pos d → Pos d) (s : ℝ) (hs0 : 0 ≤ s)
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
    (he0 : 0 < e) (p : ℝ) (hp : 1 < p) (hp2 : p ≤ 2) (hpd : (1+s)*p < d) :
    ∃ τ : ℝ, 0 < τ ∧ ∃ A S : ℝ, 0 ≤ A ∧ 0 ≤ S ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → 2 ≤ N →
      ∀ H M : ℝ, ShiftRegime d e κ K₀ r₀ δ N H M →
      ∀ t ∈ Icc (0 : ℝ) T, ∀ h ∈ Ioc (0:ℝ) τ,
      ∀ r : ℝ, 0 < r → r ≤ 1 → (N : ℝ)^(-Ar) ≤ r →
      ∀ b : ℝ, (N:ℝ)^(-Ab) ≤ b → b ≤ 1 → Moments K χ r₀ M δ H e r b h f a₀ Zf t p A S N := by
  obtain ⟨τ₁,hτ₁,A,hA,N₁,hA'⟩ := afield_hit hd35 K s hs0 hKreg CK hK hrange w f₀ hw hf₀
    ha₀ T hT f Φ hf Zf hZ χ hχ r₀ hr₀ hr₀2 hr₀d e κ K₀ hκ he hα1 hαs hαd δ hδ0 hδ1 Ar Ab hAr hAb he0
  obtain ⟨τ₂,hτ₂,S,hS,N₂,hS'⟩ := score_hit hd35 K s hs0 hKreg CK hK hrange w f₀ hw hf₀
    ha₀ T hT f Φ hf Zf hZ χ hχ r₀ hr₀ hr₀2 hr₀d e κ K₀ hκ he hα1 hαs hαd δ hδ0 hδ1 Ar Ab hAr hAb
      p hp hp2 hpd (4*A) (by positivity)
  obtain ⟨_,_,_,_,hsc⟩ := score_facts (by omega) hKreg hs0 hK hrange hw hf₀ ha₀ hT hf hZ
  refine ⟨min τ₁ τ₂, lt_min hτ₁ hτ₂,A,S,hA,hS,max N₁ N₂,?_⟩
  intro N hN hN2 H M hR t ht h hh r hr0 hr1 hrN b hbN hb1 u hu ζ hζ i j hij l m hl hm α W
  obtain ⟨hN₁,hN₂⟩ := max_le_iff.mp hN
  have hu0 := (le_max_right _ _).trans hu.1
  have hτ : t-u ≤ min τ₁ τ₂ := (sub_le_comm.mp ((le_max_left _ _).trans hu.1)).trans hh.2
  have hd : 2 ≤ d := by omega
  have hH := KineticRiesz.Impl.LaneC.PropGradientAux.shiftRegime_H_pos hR
  have hM := shiftRegime_M_pos hR
  have hb : 0 < b := (Real.rpow_pos_of_pos (by exact_mod_cast (show 0 < N by omega)) _).trans_le hbN
  let kind : HitKind := Sum.inr (Sum.inl ζ)
  have hk : ∀ ζ' : ℝ, kind = Sum.inr (Sum.inl ζ') → ζ' ∈ Icc (0:ℝ) 1 := by
    intro ζ' h
    simp only [kind,Sum.inr.injEq,Sum.inl.injEq] at h
    exact h ▸ hζ
  have hk' : kind = Sum.inr (Sum.inr ()) → t-H ≤ u := by simp [kind]
  have ha := hA' N hN₁ hN2 H M hR t ht u hu0 hu.2 (le_min_iff.mp hτ).1 kind hk hk'
  refine ⟨ha i j hij r hr0 hr1 hrN b hbN hb1 l m hl hm,?_⟩
  let U := fun i j (z : Config d N) => Ushift K χ r₀ M δ H α f Zf Finset.univ z i j t
  have hU (k l) : Measurable (U k l) :=
    (Ushift_continuous hd hs0 hKreg hK hrange hχ hw hf₀ hf hZ hr₀ hM δ hH α Finset.univ k l ht).measurable
  have hmW : Measurable W := by
    have hw := measurable_hit hd hs0 hKreg hK hrange hχ hw hf₀ hf hZ hr₀ hM δ
      hH α kind i j ht ⟨hu0,hu.2.trans ht.2⟩ (2*r)
    have hx (k : Fin N) := (((hsc t ht).1.measurable.comp
      (show Measurable (fun z : Config d N => z k) from measurable_pi_apply k)).add_const b).inv
    exact (hw.mul ((hx i).pow_const l)).mul ((hx j).pow_const m)
  have hW0 (z) : 0 ≤ W z := by
    have h (k : Fin N) : 0 ≤ aAt a₀ Zf t (z k) := (ha₀.2.1 _).1
    unfold W weight
    exact mul_nonneg (mul_nonneg (by split <;> norm_num)
        (pow_nonneg (inv_nonneg.mpr (add_nonneg (h _) hb.le)) _))
      (pow_nonneg (inv_nonneg.mpr (add_nonneg (h _) hb.le)) _)
  have hh0 := hh.1
  let v := atten K χ r₀ M δ H α r h f Zf i j t
  have hv : Measurable v :=
    measurable_const.min (measurable_const.mul ((hU i j).norm.add (hU j i).norm))
  have hv0 : ∀ z, 0 ≤ v z := by
    intro z
    unfold v atten
    exact le_min zero_le_one (by positivity)
  let Z := (N:ℝ)^(-(1/2:ℝ))*H^(-e)
  refine hS' N hN₂ hN2 H M hR t ht u hu0 hu.2 (le_min_iff.mp hτ).2 kind hk hk'
    i j hij r hr0 hr1 hrN b hbN hb1 l m hl hm v hv hv0 (fun z => min_le_left _ _)
    (h*H*Z/r) (by unfold Z; positivity) ?_
  refine atten_cost (W := W) (hU i j) (hU j i) hA hH hh0 hr0 hmW hW0
    (ha i j hij r hr0 hr1 hrN b hbN hb1 l m hl hm false) ?_
  unfold W
  rw [← weight_flip]
  exact ha j i hij.symm r hr0 hr1 hrN b hbN hb1 m l hm hl false

#print axioms moments
end Mid
end KineticRiesz.Pro.MainC
end
end
