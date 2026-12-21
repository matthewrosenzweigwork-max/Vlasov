module
public import KineticRiesz.Pro.MainCOmitExternal
public import KineticRiesz.Pro.MainCOmitPartner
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

theorem omit_generic (hd35 : 3 ≤ d ∧ d ≤ 5) (K : Pos d → Pos d) (s : ℝ) (hs0 : 0 ≤ s)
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
    (p : ℝ) (hp : 1 < p) (hp2 : p ≤ 2) (hpd : (1+s)*p < d) :
    ∃ τ₀ : ℝ, 0 < τ₀ ∧ ∃ C : ℝ, ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → 2 ≤ N →
      ∀ H M : ℝ, ShiftRegime d e κ K₀ r₀ δ N H M → 
      ∀ t ∈ Icc (0 : ℝ) T,
      ∀ u : ℝ, 0 ≤ u → u ≤ t → t - u ≤ τ₀ → ∀ kind : HitKind,
      (∀ ζ : ℝ, kind = (Sum.inr (Sum.inl ζ) : HitKind) → ζ ∈ Icc (0 : ℝ) 1) →
      (kind = (Sum.inr (Sum.inr ()) : HitKind) → t - H ≤ u) →
      ∀ i j : Fin N, i ≠ j → ∀ r : ℝ, 0 < r → r ≤ 1 → (N : ℝ) ^ (-Ar) ≤ r →
      ∀ b : ℝ, (N : ℝ) ^ (-Ab) ≤ b → b ≤ 1 → ∀ li lj : ℕ, li ≤ 2 → lj ≤ 2 →
      let α := alpha d e
    (∫⁻ Z, ENNReal.ofReal
            ((if ‖hitDiff K χ r₀ M δ H α f Zf Finset.univ kind Z i j t u‖ ≤ 2 * r then 1 else 0) *
              (aAt a₀ Zf t (Z i) + b)⁻¹ ^ li * (aAt a₀ Zf t (Z j) + b)⁻¹ ^ lj *
              ‖DeltaK K (f t) Z i‖) ∂(densAtN f t N) ≤
          ENNReal.ofReal (C * r ^ d * ((N : ℝ) ^ (-(1-p⁻¹)) +
            1 / N * (r + (t - u)) ^ (-α)))) ∧
        (∫⁻ Z, ENNReal.ofReal
            ((if ‖hitDiff K χ r₀ M δ H α f Zf Finset.univ kind Z i j t u‖ ≤ 2 * r then 1 else 0) *
              (aAt a₀ Zf t (Z i) + b)⁻¹ ^ li * (aAt a₀ Zf t (Z j) + b)⁻¹ ^ lj *
              ‖DeltaK K (f t) Z i - Bfield K χ r₀ M δ H α f Zf Finset.univ Z i j t t‖)
                ∂(densAtN f t N) ≤
          ENNReal.ofReal (C * r ^ d * (M ^ (rho d e) +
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
  obtain ⟨Cu,hCu,hsharp⟩ := sharp_poly (Zf := Zf) hd hs0 hKreg hK hχ hαs hr₀ hw hf
  obtain ⟨C₄,hC₄,hpm⟩ := centered_field_L1 hd hKreg hs0 hK hrange hw hf₀ hf hZ hp.le hp2 hpd
  obtain ⟨C₅,hC₅,hdiff⟩ : ∃ C₅ : ℝ, 0 ≤ C₅ ∧ ∀ (N : ℕ) H M,
      ShiftRegime d e κ K₀ r₀ δ N H M → ∀ t ∈ Icc (0:ℝ) T, ∀ z : Phase d,
      ∫⁻ y, ‖K (z.1-y.1) - vlasovForce K (f t) z.1 -
        Lsharp K χ r₀ M N δ H (alpha d e) (f t) z y‖ₑ ∂densAt f t ≤
        ENNReal.ofReal (C₅ * M ^ rho d e) := by
    obtain ⟨n, rfl⟩ := hr₀d
    obtain ⟨C,hC,h⟩ := diff_mean hd hs0 hKreg hK hrange hχ hαs hw hf₀ hf hZ n hκ
    exact ⟨C,hC,fun N H M => h K₀ δ N H M⟩
  let C₃ := C₄ + C₅
  have hC₃ : 0 ≤ C₃ := by unfold C₃; positivity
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
    Cb*2^(alpha d e) + 2*Cs*Ch*(1+C₂)*(CL+C₃),max Nh Ng,?_⟩
  intro N hN hN2 H M hR t ht u hu0 hut hτ kind hkind hpos i j hij r hr0 hr1 hNr b hbN hb1
    li lj hli hlj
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
  haveI := isProbabilityMeasure_densAt hf₀ hf ht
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
  have hbad₁ := hbad W (fun Z => (hsharp κ K₀ δ H M N hκ hR t ht Z i j hij).trans
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hN1 (le_max_right _ _)) hCu))
  have hpar (Z : Config d N) : ∫⁻ y, I (Function.update Z j y) * ENNReal.ofReal (sj y) *
      ‖L (Z i) y‖ₑ ∂densAt f t ≤
      ENNReal.ofReal CL * (ENNReal.ofReal Cs * ENNReal.ofReal (Ch * r ^ d * (r+(t-u))^(-alpha d e))) :=
    partner_cost hd hs0 hK hαs hfm hCf (hforce t ht) hsw_j (Z i) (hfib2 Z (Z i).1)
  have hτ0 : 0 < r + (t-u) := by linarith
  have hτ1 : r + (t-u) ≤ 2 := by linarith [hτ.trans (min_le_right _ _)]
  have har := fun (X : ℝ) (hX : 0 ≤ X) =>
    omit_arith (d := d) hN2r hr0 hNr hτ0 hτ1 hα0 hCb hCL hCh hCs hC₂ hC₃ hX
  have he := fun Z => field_split (M := M) (r₀ := r₀) (χ := χ) (δ := δ) (H := H)
      (α := alpha d e) (t := t) hZ hij Z
  constructor
  · let X := (N:ℝ)^(-(1-p⁻¹))
    obtain ⟨hD,hi,hj⟩ := outerField_meta i j hLm
    have h₃ (x) : (∫⁻ Z, ‖outerField i j L x Z‖ₑ ∂densAtN f t N) ≤ ENNReal.ofReal (N*(C₃*X)) := by
      refine (hpm t ht x N (outsiders i j)).trans (ENNReal.ofReal_le_ofReal ?_)
      have hc : ((outsiders i j).card:ℝ) ≤ N := by
        exact_mod_cast (Finset.card_le_univ (outsiders i j)).trans_eq (Fintype.card_fin N)
      have hv : (N:ℝ) * X = (N:ℝ)^p⁻¹ := by
        unfold X
        rw [show -(1-p⁻¹) = p⁻¹-1 by ring, Real.rpow_sub hN0, Real.rpow_one]; field_simp
      rw [mul_left_comm, hv]
      exact mul_le_mul (show C₄ ≤ C₃ by unfold C₃;linarith)
        (Real.rpow_le_rpow (by positivity) hc (by positivity)) (by positivity) hC₃
    exact (omit_split (densAt f t) hij hsi hsj hsi0 hsj0 hhit0 hhit1 B I hIm (fun _ => rfl)
      L hLm _ hD hi hj _ hN2 (fun Z => (he Z).1) hbad₀ hfib hpar h₃ hmom_i).trans
        (har X (by unfold X; positivity))
  · have hF : Measurable (Function.uncurry F) :=
      ((Lsharp_joint_continuousOn hd hs0 hKreg hK hχ hf₀ hf hr₀ hM0 N δ H (alpha d e)).comp_continuous
        ((continuous_const (y:=t)).prodMk continuous_id) (fun _ => ⟨ht,mem_univ _⟩)).measurable
    have hD' : Measurable (Function.uncurry (fun x y => L x y - F x y)) := hLm.sub hF
    obtain ⟨hD,hi,hj⟩ := outerField_meta i j hD'
    have he' (x) := outerField_cost i j hD' (densAt f t)
      (show 0 ≤ C₃ * M ^ rho d e by positivity)
      (fun y => (hdiff N H M hR t ht y).trans (ENNReal.ofReal_le_ofReal
        (mul_le_mul_of_nonneg_right (show C₅ ≤ C₃ by unfold C₃;linarith) (by positivity)))) x
    exact (omit_split (densAt f t) hij hsi hsj hsi0 hsj0 hhit0 hhit1 B I hIm (fun _ => rfl)
      L hLm _ hD hi hj _ hN2 (fun Z => (he Z).2) hbad₁ hfib hpar he' hmom_i).trans
        (har _ (by positivity))

#print axioms omit_generic
end KineticRiesz.Pro.MainC
