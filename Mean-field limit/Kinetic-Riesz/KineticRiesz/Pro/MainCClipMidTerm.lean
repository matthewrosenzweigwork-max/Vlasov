module
public import KineticRiesz.Pro.MainCDeleteFineHit
public import KineticRiesz.Pro.MainCDeleteHitRate
public import KineticRiesz.Pro.MainCMidDiff

/-! The velocity-shifted contribution to the weighted deletion estimate.
At the upper endpoint the hit does not depend on the shift (lines 3044–3057). -/
set_option autoImplicit false
@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal
namespace KineticRiesz.Pro.MainC
open KineticRiesz.LaneC.Sec2 KineticRiesz.Impl.LaneC.PropGradientAux
open KineticRiesz.Impl.LaneB.Vacuum
open KineticRiesz.Impl.LaneE.Criterion KineticRiesz.Exponents
open KineticRiesz.Impl.LaneC.LemFieldderAux KineticRiesz.Impl.LaneC.LemPairAux
variable {d N : ℕ} {K : Pos d → Pos d} {w f₀ : Phase d → ℝ}
    {f : ℝ → Phase d → ℝ} {Φ : ℝ → Phase d → Phase d}
    {χ : Pos d → ℝ} {a₀ : Phase d → ℝ} {ψ : ℝ → ℝ}
    {r₀ M δ H α r b h t u s CK Ca e ζ : ℝ} {T : ℝ≥0}
    {Zf : Icc (0 : ℝ) T → Icc (0 : ℝ) T → Phase d → Phase d}

def midTerm (K : Pos d → Pos d) (χ : Pos d → ℝ) (ψ : ℝ → ℝ)
    (r₀ M δ H α r b h t ζ : ℝ) (f : ℝ → Phase d → ℝ) (a₀ : Phase d → ℝ)
    (Zf : Icc (0 : ℝ) T → Icc (0 : ℝ) T → Phase d → Phase d)
    (src : Finset (Fin N)) (Z : Config d N) (i j : Fin N) :=
  ((N:ℝ)-1)⁻¹ * ∫ u in max (t-h) 0..t, (1-(t-u)/h) *
    inner ℝ (midScore ψ b t f a₀ Zf (Z i) u)
      (Kr K χ r (hitDiff K χ r₀ M δ H α f Zf src (Sum.inr (Sum.inl ζ)) Z i j t u))

theorem midTerm_sum (keep src : Finset (Fin N)) (Z : Config d N) :
    orderedField (midTerm K χ ψ r₀ M δ H α r b h t ζ f a₀ Zf src) keep Z =
      midW K χ ψ r₀ M δ H α r b h (max (t-h) 0) t ζ f a₀ Zf keep src
        (fun u => 1-(t-u)/h) Z := by
  simp only [orderedField,midTerm,midW,Finset.mul_sum]
  rfl

theorem midTerm_meas (hd : 2 ≤ d) (hK2 : ContDiffOn ℝ 2 K {0}ᶜ)
    (hs : 0 ≤ s) (hKb : KernelBounds s CK K) (hr : EqRange d s)
    (hw : IsAdmissibleWeight w) (hf₀ : IsLengthAdmissible w f₀)
    (ha₀ : IsLengthWitness w f₀ a₀ Ca)
    (hT : ENNReal.ofReal T < vlasovTStar K w f₀)
    (hsol : IsWeightedCharSol K w f₀ T f Φ)
    (hZ : IsVlasovTwoTimeFlowOn K T (fun t : Icc (0 : ℝ) T => f t) Zf)
    (hχ : IsRadialCutoff χ) (hψ : IsScoreCutoff ψ) (hr₀ : 0 < r₀) (hM : 0 < M)
    (hH : 0 < H) (hrp : 0 < r) (hb : 0 < b) (hh : 0 < h) (ht : t ∈ Icc (0:ℝ) T)
    (src : Finset (Fin N)) (i j : Fin N) :
    Measurable (fun Z => midTerm K χ ψ r₀ M δ H α r b h t ζ f a₀ Zf src Z i j) := by
  have hX := fun i j => Xtilde_continuous hd hs hK2 hKb hr hχ hw hf₀ hsol hZ hr₀ hM δ hH α src i j ζ ht
  obtain ⟨_,hF,_,_⟩ := flowAt_regular hd hK2 hs hKb hr hw hsol hZ
  have hc : Continuous fun q : ℝ × Config d N => flowAt Zf q.1 t (q.2 i) :=
    hF.comp (continuous_fst.prodMk (continuous_const.prodMk ((continuous_apply i).comp continuous_snd)))
  have hR := regScore_joint_continuous hd hs hK2 hKb hr hw hf₀ ha₀ hT hψ hsol hZ hb
  have hS : ContinuousOn (fun q : ℝ × Config d N => midScore ψ b t f a₀ Zf (q.2 i) q.1)
      (Icc (0:ℝ) T ×ˢ univ) := by
    refine (hR.comp (continuous_fst.prodMk hc)).continuousOn.congr fun q hq => ?_
    have he : (projIcc 0 (T:ℝ) T.2 q.1 : ℝ) = q.1 :=
      congrArg Subtype.val (projIcc_of_mem T.2 hq.1)
    simp only [Function.comp_apply,midScore,he]
  have hk := (Kr_continuous hχ hK2.continuousOn hrp).comp ((hX i j).sub (hX j i))
  have hf : ContinuousOn (fun q : ℝ × Config d N =>
      inner ℝ (midScore ψ b t f a₀ Zf (q.2 i) q.1)
        (Kr K χ r (hitDiff K χ r₀ M δ H α f Zf src (Sum.inr (Sum.inl ζ)) q.2 i j t q.1)))
      (Icc (0:ℝ) T ×ˢ univ) := hS.inner hk.continuousOn
  unfold midTerm
  refine measurable_const.mul ?_
  exact (intervalIntegral_continuous_of_continuousOn hf
    (le_max_right (t-h) 0) (max_le (by linarith) ht.1) ht.2
    (show Continuous (fun u => 1-(t-u)/h) by fun_prop)).measurable

theorem midTerm_hit (hd : 2 ≤ d) (hK2 : ContDiffOn ℝ 2 K {0}ᶜ)
    (hs : 0 ≤ s) (hKb : KernelBounds s CK K) (hr : EqRange d s)
    (hw : IsAdmissibleWeight w)
    (hsol : IsWeightedCharSol K w f₀ T f Φ)
    (hZ : IsVlasovTwoTimeFlowOn K T (fun t : Icc (0 : ℝ) T => f t) Zf)
    {Cσ : ℝ}
    (hpair : ∀ u ∈ Icc (0:ℝ) T, ∀ x y : Phase d,
      ‖markedPair K χ ψ r b f a₀ Zf u x y‖ₑ ≤ ENNReal.ofReal (markScale Cσ CK s r) *
        (ENNReal.ofReal (regSigma b (aAt a₀ Zf u) x) *
          (Metric.closedBall (0 : Pos d) (2*r)).indicator (1 : Pos d → ℝ≥0∞) (x.1-y.1)))
    (hN : 2 ≤ N) (ht : t ∈ Icc (0:ℝ) T) (hh : 0 < h)
    (src : Finset (Fin N)) (p : Tag N) (Z : Config d N) :
    ‖midTerm K χ ψ r₀ M δ H α r b h t ζ f a₀ Zf src Z p.1 p.2‖ₑ ≤
    ENNReal.ofReal (((N:ℝ)-1)⁻¹ * markScale Cσ CK s r) * ∫⁻ u in Ioc (max (t-h) 0) t,
      ENNReal.ofReal (markedSig b (aAt a₀ Zf t) p Z) *
      markedHit K χ r₀ M δ H α r f Zf src (Sum.inr (Sum.inl ζ)) t p u Z := by
  have hN' : 1 < (N:ℝ) := by exact_mod_cast (show 1 < N by omega)
  have ha : 0 ≤ ((N:ℝ)-1)⁻¹ := inv_nonneg.mpr (sub_nonneg.mpr hN'.le)
  have hm : max (t-h) 0 ≤ t := max_le (by linarith) ht.1
  rw [midTerm,enorm_mul,Real.enorm_of_nonneg ha,intervalIntegral.integral_of_le hm,
    ENNReal.ofReal_mul ha,mul_assoc]
  refine mul_le_mul_right ((enorm_integral_le_lintegral_enorm _).trans ?_) _
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono_ae ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
  have huT : u ∈ Icc (0:ℝ) T := ⟨(le_max_right _ _).trans hu.1.le,hu.2.trans ht.2⟩
  let Y := hitDiff K χ r₀ M δ H α f Zf src (Sum.inr (Sum.inl ζ)) Z p.1 p.2 t u
  let x := flowAt Zf u t (Z p.1)
  have hp := hpair u huT x (x.1-Y,0)
  have he : x.1 - (x.1-Y) = Y := sub_sub_cancel _ _
  simp only [markedPair,rawPair,he] at hp
  unfold regSigma x at hp
  rw [aAt_flowAt hd hs hK2 hKb hr hw hsol hZ huT ht] at hp
  rw [enorm_mul,Real.enorm_eq_ofReal_abs,← clipTriangle_eq hh (Ioc_subset_Icc_self hu)]
  have hle : ENNReal.ofReal |clipTriangle t h u| ≤ 1 := by
    simpa using ENNReal.ofReal_le_ofReal (clipTriangle_le t h u)
  exact (mul_le_of_le_one_left zero_le hle).trans hp

#print axioms midTerm_hit
end KineticRiesz.Pro.MainC
