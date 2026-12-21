module
public import KineticRiesz.Impl.LaneC.PropGradientFinePair
public import KineticRiesz.Impl.LaneC.PropGradientPairs
public import KineticRiesz.Impl.LaneC.PropGradientSquare
public import KineticRiesz.Impl.LaneC.ShiftsGoodChernoff

/-! # The second-range pair mean as a time integral
Source lines 2637–2736. Only the time argument of the score density is clamped to [0,T].
We use the measurable shape and score projection of PropGradientMeas and
the pointwise majorant in the proof of PropGradientPairs.qPair_abs_le. -/

set_option autoImplicit false
@[expose] public section
noncomputable section
namespace KineticRiesz.Pro.GradPair

open MeasureTheory Set Filter Topology KineticRiesz KineticRiesz.LaneC.Sec2 KineticRiesz.Exponents
open KineticRiesz.Impl.LaneC.LemFieldderAux KineticRiesz.Impl.LaneC.ShiftsAux
open KineticRiesz.Impl.LaneC.PropGradientAux KineticRiesz.Impl.LaneB.Vacuum
open scoped ENNReal NNReal InnerProductSpace

variable {d N : ℕ} {K : Pos d → Pos d} {χ : Pos d → ℝ} {ψ : ℝ → ℝ}
  {s CK Ca : ℝ} {w f₀ a₀ : Phase d → ℝ} {T : ℝ≥0}
  {f : ℝ → Phase d → ℝ} {Φ : ℝ → Phase d → Phase d}
  {Zf : Icc (0 : ℝ) T → Icc (0 : ℝ) T → Phase d → Phase d}

/-- Commutation of time integration and resampling over a fixed finite label set. -/
theorem cmean_integral {ι E : Type*} [DecidableEq ι] [Fintype ι] [MeasurableSpace E]
    (μ : ι → Measure E) [∀ i, IsProbabilityMeasure (μ i)] (S : Finset ι)
    {G : ℝ → (ι → E) → ℝ} {D : ℝ} (hG : Measurable (Function.uncurry G))
    (hD : ∀ u Z, |G u Z| ≤ D) (a b c : ℝ) (Z : ι → E) :
    cmean μ S (fun Y => c * ∫ u in Ioc a b, G u Y) Z =
      c * ∫ u in Ioc a b, cmean μ S (G u) Z := by
  have hν : IsFiniteMeasure (volume.restrict (Ioc a b)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_Ioc_lt_top⟩
  have hF : Measurable (fun p : (ι → E) × ℝ => G p.2 (resample S Z p.1)) :=
    hG.comp (measurable_snd.prodMk ((measurable_resample S).comp
      (measurable_const.prodMk measurable_fst)))
  have hi : Integrable (Function.uncurry fun Y u => G u (resample S Z Y))
      ((Measure.pi μ).prod (volume.restrict (Ioc a b))) :=
    Integrable.of_bound hF.aestronglyMeasurable D
      (Eventually.of_forall fun p => by rw [Real.norm_eq_abs]; exact hD p.2 (resample S Z p.1))
  simp_rw [cmean_eq]
  rw [integral_const_mul, integral_integral_swap hi]

theorem q_time_exchange (hd : 2 ≤ d) (hs : 0 ≤ s) (hK2 : ContDiffOn ℝ 2 K {0}ᶜ)
    (hKb : KernelBounds s CK K) (hr : EqRange d s) (hχ : IsRadialCutoff χ)
    (hw : IsAdmissibleWeight w) (hf₀ : IsLengthAdmissible w f₀) (ha₀ : IsLengthWitness w f₀ a₀ Ca)
    (hT : ENNReal.ofReal T < vlasovTStar K w f₀) (hsol : IsWeightedCharSol K w f₀ T f Φ)
    (hZ : IsVlasovTwoTimeFlowOn K T (fun t : Icc (0 : ℝ) T => f t) Zf) (hψ : IsScoreCutoff ψ)
    {e r₀ κ K₀ δ H M : ℝ} (hαs : 1 + s ≤ alpha d e) (hr₀ : 0 < r₀)
    (hκ : 0 < κ) (hR : ShiftRegime d e κ K₀ r₀ δ N H M)
    {t b r u₀ : ℝ} (ht : t ∈ Icc (0 : ℝ) T) (hb : 0 < b) (hrr : r ∈ Ioc (0 : ℝ) (1/2))
    (hu₀ : 0 ≤ u₀) (hu₀t : u₀ ≤ t) (h ζ : ℝ) (keep I₂ : Finset (Fin N))
    {ξ : ℝ → ℝ} (hξ : Measurable ξ) (hξ' : ∀ u, |ξ u| ≤ 1)
    {P : ℝ → Phase d → Pos d →L[ℝ] Pos d} (hP : StronglyMeasurable (Function.uncurry P))
    (hP' : ∀ u z, ‖P u z‖ ≤ 1) (Achoice scoreAt orient : Bool) (i j : Fin N) :
    ∃ (G : ℝ → Config d N → ℝ) (D : ℝ), Measurable (Function.uncurry G) ∧ (∀ u Z, |G u Z| ≤ D) ∧
      (∀ u ∈ Icc (0 : ℝ) T, ∀ Z, G u Z = qIntegrand K χ ψ r₀ M δ H (alpha d e) r b t ζ f a₀ Zf
        keep ξ P scoreAt orient Z i j (Afield K χ r₀ M δ H (alpha d e) f Zf I₂ Z i j t Achoice) u) ∧
      ∀ Z, cmean (fun _ : Fin N => densAt f t) (pairSet (i,j))
        (fun Y => qPair K χ ψ r₀ M δ H (alpha d e) r b h u₀ t ζ f a₀ Zf keep ξ P Achoice scoreAt orient I₂ Y i j) Z =
        h / ((N : ℝ) - 1) * ∫ u in Ioc u₀ t, cmean (fun _ : Fin N => densAt f t) (pairSet (i,j)) (G u) Z := by
  obtain ⟨-,hM,hH,-⟩ := regime_basic hκ hR
  let α := alpha d e
  obtain ⟨-, hfc, -, -⟩ := flowAt_regular hd hK2 hs hKb hr hw hsol hZ
  have hfl : Continuous (Function.uncurry fun (u : ℝ) (z : Phase d) => flowAt Zf u t z) :=
    hfc.comp (continuous_fst.prodMk (continuous_const.prodMk continuous_snd))
  have hX := fun (a c : Fin N) =>
    Xtilde_continuous hd hs hK2 hKb hr hχ hw hf₀ hsol hZ hr₀ hM δ hH α keep a c ζ ht
  set Xd : ℝ × Config d N → Pos d := fun q =>
    if orient then
      Xtilde K χ r₀ M δ H α f Zf keep q.2 i j ζ t q.1 - Xtilde K χ r₀ M δ H α f Zf keep q.2 j i ζ t q.1
    else
      Xtilde K χ r₀ M δ H α f Zf keep q.2 j i ζ t q.1 - Xtilde K χ r₀ M δ H α f Zf keep q.2 i j ζ t q.1
    with hXd
  have hXdc : Continuous Xd := by
    cases orient
    · exact (hX j i).sub (hX i j)
    · exact (hX i j).sub (hX j i)
  have hG := measurable_qShape
    (S := fun u z => ψ (aAt a₀ Zf u z / b) • velScore (f (projIcc 0 (T : ℝ) T.2 u)) z)
    (regScore_proj_measurable hd hs hK2 hKb hr hw hf₀ hsol hZ ha₀.1 ha₀.2.1
      hψ hb) hfl hXdc
    (Afield_continuous hd hs hK2 hKb hr hχ hw hf₀ hsol hZ hr₀ hM δ hH α I₂ i j ht Achoice).measurable
    hP hξ (Kr K χ r) (if scoreAt then i else j) i
  let V := fun Z => Afield K χ r₀ M δ H α f Zf I₂ Z i j t Achoice
  let m := if scoreAt then i else j
  let G := fun (u : ℝ) (Z : Config d N) => ξ u *
    inner ℝ (ψ (aAt a₀ Zf u (flowAt Zf u t (Z m)) / b) •
      velScore (f (projIcc 0 (T : ℝ) T.2 u)) (flowAt Zf u t (Z m)))
      ((fderiv ℝ (Kr K χ r) (Xd (u,Z))) (P u (Z i) (V Z)))
  have hGm : Measurable (Function.uncurry G) := hG.comp measurable_swap
  have he : ∀ u ∈ Icc (0 : ℝ) T, ∀ Z, G u Z = qIntegrand K χ ψ r₀ M δ H α r b t ζ f a₀ Zf
      keep ξ P scoreAt orient Z i j (V Z) u := by
    intro u hu Z
    have he' : ((projIcc 0 (T : ℝ) T.2 u : Icc (0 : ℝ) T) : ℝ) = u :=
      congrArg Subtype.val (projIcc_of_mem _ hu)
    simp only [G,qIntegrand,he',hXd,m]
  obtain ⟨Cs,hCs0,hCs⟩ := regScore_le_inv hd hs hK2 hKb hr hw hf₀ hsol hZ ha₀ hT hψ
  obtain ⟨A,hA0,hA⟩ := Kr_quant hd hs hK2 hKb hχ (α := 1 + s) (r₀ := 1 / 2)
    le_rfl (by norm_num)
  obtain ⟨C,-,hC⟩ := Afield_norm_le hd hs hK2 hKb hχ hw hsol hαs hr₀
  let B := 2 * C * (1 + (H + (max K₀ 0 / Real.log 2 * Real.log N + 1) *
    (H * M ^ (-α - 1) + ((N : ℝ) ^ (-1 + δ) * H)⁻¹)) +
    (max K₀ 0 / Real.log 2 * Real.log N + 1) * H ^ (-α))
  have hV : ∀ Z, ‖V Z‖ ≤ B := fun Z => hC κ K₀ δ H M N hκ hR t ht I₂ Z i j Achoice
  let D := Cs * b⁻¹ * (A * r ^ (-(1 + s + 1)) * B)
  have hD : ∀ u Z, |G u Z| ≤ D := by
    intro u Z
    set w' := projIcc 0 (T : ℝ) T.2 u
    have hS := hCs b hb w' w'.2 (flowAt Zf u t (Z m))
    rw [aAt_projIcc] at hS
    unfold G
    rw [abs_mul]
    refine (mul_le_mul (hξ' u) ((abs_real_inner_le_norm _ _).trans ?_) (abs_nonneg _)
      zero_le_one).trans (le_of_eq (one_mul _))
    refine mul_le_mul hS ?_ (norm_nonneg _) (mul_nonneg hCs0 (inv_nonneg.2 hb.le))
    refine ((fderiv ℝ (Kr K χ r) _).le_opNorm _).trans ?_
    refine mul_le_mul (hA r hrr.1 hrr.2 _).2.1 (((P u (Z i)).le_opNorm (V Z)).trans ?_)
      (norm_nonneg _) (mul_nonneg hA0 (Real.rpow_nonneg hrr.1.le _))
    exact (mul_le_mul_of_nonneg_right (hP' u (Z i)) (norm_nonneg _)).trans
      ((one_mul _).le.trans (hV Z))
  refine ⟨G,D,hGm,hD,he,fun Z => ?_⟩
  have hprob : IsProbabilityMeasure (densAt f t) := isProbabilityMeasure_densAt hf₀ hsol ht
  rw [← cmean_integral _ _ hGm hD]
  congr 2
  funext Y
  unfold qPair
  rw [intervalIntegral.integral_of_le hu₀t]
  congr 1
  exact setIntegral_congr_fun measurableSet_Ioc fun u hu =>
    (he u ⟨hu₀.trans hu.1.le,hu.2.trans ht.2⟩ Y).symm

#print axioms q_time_exchange
end KineticRiesz.Pro.GradPair
end
