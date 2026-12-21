module

public import KineticRiesz.Impl.LaneC.LemFieldderAssemble
public import KineticRiesz.Impl.LaneC.LemFieldderHitBounds
public import KineticRiesz.Impl.LaneC.LemFieldderScore
public import KineticRiesz.Impl.LaneC.LemFieldderBad
public import KineticRiesz.Impl.LaneC.LemFieldderMeanZero
public import KineticRiesz.Impl.LaneC.LemFieldderA1
public import KineticRiesz.Frozen.LaneC.Sec2.EtaStar

/-!
# lem:fieldder, eq:fieldder for a generic pair kernel (l.2198-2280)

`fieldder_generic`: for any jointly continuous pair kernel `P` with the velocity-derivative majorant, the a.e.
differentiability and the A2 conditional bound `C H² N^{2-η_*}`, and `P_i = (N-1)⁻¹ Σ_{k≠i,j} P(z_i,z_k)`,
`E[1_{hit} S_i S_j |Σ_l (∂_{v_l}P_i)Δ_l|] ≤ C r^d (H² N^{-η_*} + H²/N (r+τ)^{-α} + 1/N)`.
Inputs: `hit_bounds`, `fieldder_A1`, `fieldder_bad`, `score_facts`, `fieldder_assemble`, `fin_arith`.
Consumers: `fieldder_U`, `fieldder_E` (LemFieldderUE).
-/

set_option autoImplicit false

public section
noncomputable section

namespace KineticRiesz.Impl.LaneC.LemFieldderAux

open MeasureTheory Set Filter Metric KineticRiesz KineticRiesz.LaneC.Sec2 KineticRiesz.Exponents
open KineticRiesz.Impl.LaneC.ShiftsAux
open scoped ENNReal NNReal

variable {d : ℕ}
/-- Final bookkeeping of the three contributions (l.2273-2280). -/
theorem fin_arith {N r H τ α η Ar Cb Cm Ca Ch Cs CA2 C₂ : ℝ} (hN : 2 ≤ N) (hr0 : 0 < r)
    (hAr : 0 ≤ Ar) (hNr : N ^ (-Ar) ≤ r) (hτ : 0 < τ) (hCb : 0 ≤ Cb) (hCm : 0 ≤ Cm)
    (hCa : 0 ≤ Ca) (hCh : 0 ≤ Ch) (hCs : 0 ≤ Cs) (hCA2 : 0 ≤ CA2) (hC₂ : 0 ≤ C₂) :
    ENNReal.ofReal (Cb * Cm * N ^ (-(1 + d * Ar))) +
        ENNReal.ofReal (Ca * Cm * (Ch * r ^ d + Ch * r ^ d * τ ^ (-α) * H ^ 2) / N) +
        ENNReal.ofReal (((N - 1)⁻¹) ^ 2) * (ENNReal.ofReal Cs * ENNReal.ofReal (Ch * r ^ d)) *
          ENNReal.ofReal (CA2 * H ^ 2 * N ^ (2 - η)) * ENNReal.ofReal (1 + C₂) ≤
      ENNReal.ofReal ((Cb * Cm + Ca * Cm * Ch + 4 * (Cs * Ch * CA2 * (1 + C₂))) * r ^ d *
        (H ^ 2 * N ^ (-η) + H ^ 2 / N * τ ^ (-α) + 1 / N)) := by
  have hN0 : 0 < N := by linarith
  have hX : 0 ≤ r ^ d := by positivity
  have hY : 0 ≤ H ^ 2 := sq_nonneg H
  have hZ : 0 ≤ τ ^ (-α) := Real.rpow_nonneg hτ.le _
  have hP : 0 ≤ N ^ (-η) := Real.rpow_nonneg hN0.le _
  have hQ : 0 ≤ 1 / N := by positivity
  have h1 : N ^ (-(1 + d * Ar)) ≤ r ^ d * (1 / N) := by
    have e : N ^ (-(1 + d * Ar)) = (N ^ (-Ar)) ^ d * (1 / N) := by
      rw [show -(1 + d * Ar) = -1 + -Ar * (d : ℕ) by ring, Real.rpow_add hN0,
        Real.rpow_mul_natCast hN0.le, Real.rpow_neg_one, mul_comm, one_div]
    rw [e]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Real.rpow_nonneg hN0.le _) hNr d) hQ
  have h2 : ((N - 1)⁻¹) ^ 2 * N ^ (2 - η) ≤ 4 * N ^ (-η) := by
    rw [show (2 : ℝ) - η = (2 : ℕ) + -η by push_cast; ring, Real.rpow_add hN0, Real.rpow_natCast,
      ← mul_assoc, ← mul_pow, inv_mul_eq_div]
    refine mul_le_mul_of_nonneg_right ?_ hP
    have : N / (N - 1) ≤ 2 := by rw [div_le_iff₀ (by linarith)]; linarith
    have h0 : 0 ≤ N / (N - 1) := div_nonneg hN0.le (by linarith)
    nlinarith
  have hNi : 0 ≤ ((N - 1)⁻¹) ^ 2 := sq_nonneg _
  rw [← ENNReal.ofReal_mul hCs, ← ENNReal.ofReal_mul hNi,
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  set K4 := Cs * Ch * CA2 * (1 + C₂) with hK4
  have hK40 : 0 ≤ K4 := by positivity
  have t1 : Cb * Cm * N ^ (-(1 + d * Ar)) ≤ Cb * Cm * (r ^ d * (1 / N)) :=
    mul_le_mul_of_nonneg_left h1 (by positivity)
  have t2 : Ca * Cm * (Ch * r ^ d + Ch * r ^ d * τ ^ (-α) * H ^ 2) / N =
      Ca * Cm * Ch * (r ^ d * (1 / N) + r ^ d * H ^ 2 * (1 / N) * τ ^ (-α)) := by ring
  have t3 : ((N - 1)⁻¹) ^ 2 * (Cs * (Ch * r ^ d)) * (CA2 * H ^ 2 * N ^ (2 - η)) * (1 + C₂) =
      K4 * (r ^ d * H ^ 2) * (((N - 1)⁻¹) ^ 2 * N ^ (2 - η)) := by rw [hK4]; ring
  have t3' : K4 * (r ^ d * H ^ 2) * (((N - 1)⁻¹) ^ 2 * N ^ (2 - η)) ≤
      K4 * (r ^ d * H ^ 2) * (4 * N ^ (-η)) :=
    mul_le_mul_of_nonneg_left h2 (by positivity)
  have tR : (Cb * Cm + Ca * Cm * Ch + 4 * K4) * r ^ d * (H ^ 2 * N ^ (-η) + H ^ 2 / N * τ ^ (-α) +
      1 / N) = Cb * Cm * (r ^ d * (1 / N)) +
        Ca * Cm * Ch * (r ^ d * (1 / N) + r ^ d * H ^ 2 * (1 / N) * τ ^ (-α)) +
        K4 * (r ^ d * H ^ 2) * (4 * N ^ (-η)) +
        (Cb * Cm * (r ^ d * H ^ 2 * N ^ (-η) + r ^ d * H ^ 2 * (1 / N) * τ ^ (-α)) +
          Ca * Cm * Ch * (r ^ d * H ^ 2 * N ^ (-η)) +
          4 * K4 * (r ^ d * H ^ 2 * (1 / N) * τ ^ (-α) + r ^ d * (1 / N))) := by ring
  have hrest : 0 ≤ Cb * Cm * (r ^ d * H ^ 2 * N ^ (-η) + r ^ d * H ^ 2 * (1 / N) * τ ^ (-α)) +
          Ca * Cm * Ch * (r ^ d * H ^ 2 * N ^ (-η)) +
          4 * K4 * (r ^ d * H ^ 2 * (1 / N) * τ ^ (-α) + r ^ d * (1 / N)) := by positivity
  rw [tR, t2, t3]
  linarith


/-- **lem:fieldder, eq:fieldder for a generic pair kernel** (l.2198-2280): `P` is either `P^U` or
`P^E`; the A2 input `hA2` is the conditional-expectation bound at `P_t`-a.e. target. -/
theorem fieldder_generic (hd35 : 3 ≤ d ∧ d ≤ 5) (K : Pos d → Pos d) (s : ℝ) (hs0 : 0 ≤ s)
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
    (Cm CA2 : ℝ) (hCm : 0 ≤ Cm) (hCA2 : 0 ≤ CA2) :
    ∃ τ₀ : ℝ, 0 < τ₀ ∧ ∃ C : ℝ, ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → 2 ≤ N →
      ∀ H M : ℝ, ShiftRegime d e κ K₀ r₀ δ N H M → H ≤ τ₀ →
      (N : ℝ) ^ (-1 + δ) * H ^ (-alpha d e) ≤ 1 → ∀ t ∈ Icc (0 : ℝ) T,
      ∀ u : ℝ, 0 ≤ u → u ≤ t → t - u ≤ τ₀ → ∀ kind : HitKind,
      (∀ ζ : ℝ, kind = (Sum.inr (Sum.inl ζ) : HitKind) → ζ ∈ Icc (0 : ℝ) 1) →
      (kind = (Sum.inr (Sum.inr ()) : HitKind) → t - H ≤ u) →
      ∀ i j : Fin N, i ≠ j → ∀ r : ℝ, 0 < r → r ≤ 1 → (N : ℝ) ^ (-Ar) ≤ r →
      ∀ b : ℝ, (N : ℝ) ^ (-Ab) ≤ b → b ≤ 1 → ∀ li lj : ℕ, li ≤ 2 → lj ≤ 2 →
      ∀ (P : Phase d → Phase d → Pos d) (Pf : Config d N → Pos d),
      Continuous (fun q : Phase d × Phase d => P q.1 q.2) →
      (∀ᵐ Z ∂(densAtN f t N), ∀ k ∈ Finset.univ.filter (fun k => k ≠ i ∧ k ≠ j),
        DifferentiableAt ℝ (fun v => P ((Z i).1, v) (Z k)) (Z i).2 ∧
          DifferentiableAt ℝ (fun v => P (Z i) ((Z k).1, v)) (Z k).2) →
      (∀ a z : Phase d, ‖fderiv ℝ (fun v => P (a.1, v) z) a.2‖ ≤
        Cm * Jprime N δ H (alpha d e) M r₀ Zf t a z + Cm * H ^ 2) →
      (∀ a z : Phase d, ‖fderiv ℝ (fun v => P a (z.1, v)) z.2‖ ≤
        Cm * Jprime N δ H (alpha d e) M r₀ Zf t a z) →
      (∀ᵐ z₀ ∂(densAt f t), ∫⁻ Z, ‖a2Sum K (f t) P (Finset.univ.filter (fun k => k ≠ i ∧ k ≠ j))
          z₀ Z‖ₑ ∂(densAtN f t N) ≤ ENNReal.ofReal (CA2 * H ^ 2 * (N : ℝ) ^ (2 - etaStar d))) →
      (∀ Z, Pf Z = ((N : ℝ) - 1)⁻¹ • ∑ k ∈ Finset.univ.filter (fun k => k ≠ i ∧ k ≠ j),
        P (Z i) (Z k)) →
      ∫⁻ Z, ENNReal.ofReal
          ((if ‖hitDiff K χ r₀ M δ H (alpha d e) f Zf Finset.univ kind Z i j t u‖ ≤ 2 * r
              then 1 else 0) *
            (aAt a₀ Zf t (Z i) + b)⁻¹ ^ li * (aAt a₀ Zf t (Z j) + b)⁻¹ ^ lj *
            ‖∑ k : Fin N, vDeriv Pf Z k (DeltaK K (f t) Z k)‖) ∂(densAtN f t N) ≤
        ENNReal.ofReal (C * r ^ d * (H ^ 2 * (N : ℝ) ^ (-etaStar d) +
          H ^ 2 / N * (r + (t - u)) ^ (-alpha d e) + 1 / N)) := by
  have hd : 2 ≤ d := by omega
  have hα0 : 0 ≤ alpha d e := by linarith
  have hαd' : alpha d e < d := by linarith
  obtain ⟨τh, hτh, Ch, hCh, Nh, hhit⟩ := hit_bounds hd35 K s hs0 hKreg CK hK hrange w f₀ hw hf₀ T hT
    f Φ hf Zf hZ χ hχ r₀ hr₀ hr₀d e κ K₀ hκ hαs hα0 hαd' δ hδ0 hδ1
  obtain ⟨τa, hτa, Ca1, hCa1, hA1⟩ := fieldder_A1 hd35 hKreg hs0 hK hrange hw hf₀ ha₀ hT hf hZ
    (κ := κ) (K₀ := K₀) he hα1 hκ hr₀2 hαs hαd
  obtain ⟨Cb, hCb, Nb, hbad⟩ := fieldder_bad hd35 K s hs0 hKreg CK hK hrange w f₀ hw hf₀ T hT f Φ hf
    Zf hZ r₀ hr₀ hr₀d e κ K₀ hκ hαs δ hδ0 hδ1 (1 + d * Ar) Ab hAb
  obtain ⟨Cs, C₂, hCs, hC₂, hsc⟩ := score_facts hd hKreg hs0 hK hrange hw hf₀ ha₀ hT hf hZ
  obtain ⟨LF, hLF⟩ := force_lip_unif hd hKreg hs0 hK hrange hw hf
  refine ⟨min τh τa, lt_min hτh hτa,
    Cb * Cm + Ca1 * Cm * Ch + 4 * (Cs * Ch * CA2 * (1 + C₂)), max Nh Nb,
    fun N hN hN2 H M hR hHτ hN4 t ht u hu0 hut hτ kind hkind hpos i j hij r hr0 hr1 hNr b hbN hb1
      li lj hli hlj P Pf hP hdiff hmaj1 hmaj2 hA2 hPf => ?_⟩
  have hHτa : H ≤ τa := hHτ.trans (min_le_right _ _)
  have hτh' : t - u ≤ τh := hτ.trans (min_le_left _ _)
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
  have hA₂0 : 0 ≤ Ch * r ^ d * (r + (t - u)) ^ (-alpha d e) := by
    have : 0 < r + (t - u) := by linarith
    positivity
  -- the three contributions
  have hbad' := hbad N ((le_max_right _ _).trans hN) H M hR t ht i j (aAt a₀ Zf t) ha0 b hbN hb1
    li lj hli hlj Cm hCm
    (fun k Z => ‖fderiv ℝ (fun v => P ((Z i).1, v) (Z k)) (Z i).2‖)
    (fun k Z => ‖fderiv ℝ (fun v => P (Z i) ((Z k).1, v)) (Z k).2‖)
    (fun k Z => ⟨norm_nonneg _, hmaj1 (Z i) (Z k)⟩) (fun k Z => ⟨norm_nonneg _, hmaj2 (Z i) (Z k)⟩)
  have hA1' := hA1 δ H M N hR hHτa hN4 t ht b ⟨hb0, hb1⟩ i j hij li lj hli hlj I hIm
    (Ch * r ^ d) (Ch * r ^ d * (r + (t - u)) ^ (-alpha d e)) (by positivity) hA₂0 hfib1 hfib2
    P Cm hCm hmaj1 hmaj2
  have hfib : ∀ Z : Config d N, ∫⁻ x, (ENNReal.ofReal (hit (Function.update Z j x)) *
      Bᶜ.indicator 1 (Function.update Z j x)) * ENNReal.ofReal (sj x) ∂(densAt f t) ≤
      ENNReal.ofReal Cs * ENNReal.ofReal (Ch * r ^ d) := fun Z =>
    (lintegral_densAt_le hfm (g := fun x => I (Function.update Z j x))
      (S := fun x => ENNReal.ofReal (sj x)) (sw := fun x => ENNReal.ofReal (shearWeight w t x))
      hsw_j).trans (mul_le_mul' le_rfl (hfib1 Z))
  have hPfe : Pf = fun Z' : Config d N => ((N : ℝ) - 1)⁻¹ •
      ∑ k ∈ Finset.univ.filter (fun k => k ≠ i ∧ k ≠ j), P (Z' i) (Z' k) := funext hPf
  subst hPfe
  have key := fieldder_assemble hij (densAt f t) K (f t) hLm P hP hdiff hit hhitm hhit0 hhit1 B hB
    si sj hsi hsj hsi0 hsj0 hbad' hA1' hfib hA2
  refine (key.trans (add_le_add (add_le_add le_rfl le_rfl)
    (mul_le_mul' le_rfl hmom_i))).trans ?_
  exact fin_arith (by exact_mod_cast hN2) hr0 hAr hNr (by linarith) hCb hCm hCa1 hCh hCs hCA2 hC₂

end KineticRiesz.Impl.LaneC.LemFieldderAux
