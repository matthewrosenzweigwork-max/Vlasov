module
public import KineticRiesz.Pro.MainCClipVelFixed
public import KineticRiesz.Pro.MainCClipMidTerm
public import KineticRiesz.Pro.MainCDeleteBad
public import KineticRiesz.Impl.LaneC.PropGradientRemoveH

/-! Velocity analogue of PropGradientRemovePt.tPair_sub_le_hit. The triangular
weight is already bounded by one, and the primitive has only the particle
normalization. -/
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
section
variable {d N : ℕ} {K : Pos d → Pos d} {w f₀ : Phase d → ℝ}
    {f : ℝ → Phase d → ℝ} {Φ : ℝ → Phase d → Phase d}
    {χ : Pos d → ℝ} {a₀ : Phase d → ℝ} {ψ : ℝ → ℝ}
    {r₀ M δ H α r b h t u s CK Ca e ζ : ℝ} {T : ℝ≥0}
    {Zf : Icc (0 : ℝ) T → Icc (0 : ℝ) T → Phase d → Phase d}

theorem midTerm_interval (hd : 2 ≤ d) (hK2 : ContDiffOn ℝ 2 K {0}ᶜ)
    (hs : 0 ≤ s) (hKb : KernelBounds s CK K) (hr : EqRange d s)
    (hw : IsAdmissibleWeight w) (hf₀ : IsLengthAdmissible w f₀)
    (ha₀ : IsLengthWitness w f₀ a₀ Ca)
    (hT : ENNReal.ofReal T < vlasovTStar K w f₀)
    (hsol : IsWeightedCharSol K w f₀ T f Φ)
    (hZ : IsVlasovTwoTimeFlowOn K T (fun t : Icc (0 : ℝ) T => f t) Zf)
    (hχ : IsRadialCutoff χ) (hψ : IsScoreCutoff ψ) (hr₀ : 0 < r₀) (hM : 0 < M)
    (hH : 0 < H) (hrp : 0 < r) (hb : 0 < b) (hh : 0 < h) (ht : t ∈ Icc (0:ℝ) T)
    (src : Finset (Fin N)) (Z : Config d N) (i j : Fin N) :
    IntervalIntegrable (fun u => (1-(t-u)/h) *
      inner ℝ (midScore ψ b t f a₀ Zf (Z i) u)
        (Kr K χ r (hitDiff K χ r₀ M δ H α f Zf src (Sum.inr (Sum.inl ζ)) Z i j t u)))
      volume (max (t-h) 0) t := by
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
  have hm : max (t-h) 0 ≤ t := max_le (by linarith) ht.1
  have hsub : uIcc (max (t-h) 0) t ⊆ Icc 0 (T:ℝ) := by
    rw [uIcc_of_le hm]; exact Icc_subset_Icc (le_max_right _ _) ht.2
  have ht' : Continuous (fun u => 1-(t-u)/h) := by fun_prop
  exact (ht'.continuousOn.mul ((continuousOn_section hf Z).mono hsub)).intervalIntegrable

theorem midTerm_sub_le_hit (hd : 2 ≤ d) (hK2 : ContDiffOn ℝ 2 K {0}ᶜ)
    (hs : 0 ≤ s) (hKb : KernelBounds s CK K) (hr : EqRange d s)
    (hw : IsAdmissibleWeight w) (hf₀ : IsLengthAdmissible w f₀)
    (ha₀ : IsLengthWitness w f₀ a₀ Ca)
    (hT : ENNReal.ofReal T < vlasovTStar K w f₀)
    (hsol : IsWeightedCharSol K w f₀ T f Φ)
    (hZ : IsVlasovTwoTimeFlowOn K T (fun t : Icc (0 : ℝ) T => f t) Zf)
    (hχ : IsRadialCutoff χ) (hψ : IsScoreCutoff ψ) (hr₀ : 0 < r₀) :
    ∃ Cσ : ℝ, 0 ≤ Cσ ∧ ∃ CL : ℝ, 0 ≤ CL ∧ ∀ (M : ℝ), 0 < M → ∀ (δ H α r b h t : ℝ) (N : ℕ)
      (src src' : Finset (Fin N)) (Z : Config d N) (i j : Fin N), 0 < r → r ≤ 1 / 2 →
      b ∈ Ioc (0:ℝ) 1 → 0 < h → 0 < H → 1 < (N : ℝ) → t ∈ Icc (0 : ℝ) T →
      ENNReal.ofReal |midTerm K χ ψ r₀ M δ H α r b h t 1 f a₀ Zf src Z i j -
          midTerm K χ ψ r₀ M δ H α r b h t 1 f a₀ Zf src' Z i j| ≤
        ENNReal.ofReal (((N : ℝ) - 1)⁻¹ * (Cσ * (CL * r ^ (-(2 + s))))) *
          ∫⁻ u in Ioc (max (t-h) 0) t,
            ENNReal.ofReal (KineticRiesz.Impl.LaneB.Vacuum.regSigma b (aAt a₀ Zf u)
                (flowAt Zf u t (Z i))) *
              ENNReal.ofReal ‖hitDiff K χ r₀ M δ H α f Zf src (Sum.inr (Sum.inl (1:ℝ))) Z i j t u -
                hitDiff K χ r₀ M δ H α f Zf src' (Sum.inr (Sum.inl (1:ℝ))) Z i j t u‖ *
              ((Metric.closedBall (0 : Pos d) (2 * r)).indicator 1
                  (hitDiff K χ r₀ M δ H α f Zf src (Sum.inr (Sum.inl (1:ℝ))) Z i j t u) +
                (Metric.closedBall (0 : Pos d) (2 * r)).indicator 1
                  (hitDiff K χ r₀ M δ H α f Zf src' (Sum.inr (Sum.inl (1:ℝ))) Z i j t u)) := by
  have ha01 : ∀ u z, aAt a₀ Zf u z ∈ Icc (0 : ℝ) 1 := fun u z => ha₀.2.1 _
  obtain ⟨C, hC⟩ := KineticRiesz.Impl.LaneB.Vacuum.scorebounds hd hK2 hs hKb hr hw hf₀ ha₀ hT hsol
    hZ hψ
  obtain ⟨CL, hCL0, hKd⟩ := Kr_sub_le_hit hd hs hK2 hKb hχ
  refine ⟨max C 0, le_max_right _ _, CL, hCL0, fun M hM δ H α r b h t N src src' Z i j hrpos hr1 hb hh
    hH hN ht => ?_⟩
  have hb₀ := hb.1
  have hu₀ := le_max_right (t-h) 0
  have hu₀t : max (t-h) 0 ≤ t := max_le (by linarith) ht.1
  set Kc : ℝ := CL * r ^ (-(2 + s)) with hKc
  have hKc0 : 0 ≤ Kc := mul_nonneg hCL0 (Real.rpow_nonneg hrpos.le _)
  have hN0 : (0 : ℝ) ≤ ((N : ℝ) - 1)⁻¹ := inv_nonneg.2 (by linarith)

  have hsc : ∀ u ∈ Icc (0 : ℝ) T, ∀ z,
      ‖ψ (aAt a₀ Zf u z / b) • velScore (f u) z‖ ≤
        max C 0 * KineticRiesz.Impl.LaneB.Vacuum.regSigma b (aAt a₀ Zf u) z := by
    intro u hu z
    have hσ0 : 0 ≤ KineticRiesz.Impl.LaneB.Vacuum.regSigma b (aAt a₀ Zf u) z := by
      unfold KineticRiesz.Impl.LaneB.Vacuum.regSigma
      exact inv_nonneg.2 (by linarith [(ha01 u z).1])
    exact ((hC b hb u hu).2.1 z).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hσ0)
  unfold midTerm
  rw [← mul_sub, ← intervalIntegral.integral_sub
      (midTerm_interval (ζ:=1) hd hK2 hs hKb hr hw hf₀ ha₀ hT hsol hZ hχ hψ hr₀ hM hH hrpos hb.1 hh ht src Z i j)
      (midTerm_interval (ζ:=1) hd hK2 hs hKb hr hw hf₀ ha₀ hT hsol hZ hχ hψ hr₀ hM hH hrpos hb.1 hh ht src' Z i j),
    abs_mul, abs_of_nonneg hN0, ENNReal.ofReal_mul hN0, intervalIntegral.integral_of_le hu₀t,
    ENNReal.ofReal_mul hN0, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ zero_le
  rw [← Real.enorm_eq_ofReal_abs, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine (enorm_integral_le_lintegral_enorm _).trans (lintegral_mono_ae ?_)
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
  have huT : u ∈ Icc (0 : ℝ) T := ⟨hu₀.trans hu.1.le, hu.2.trans ht.2⟩
  set σ := KineticRiesz.Impl.LaneB.Vacuum.regSigma b (aAt a₀ Zf u) (flowAt Zf u t (Z i)) with hσ
  set Y := hitDiff K χ r₀ M δ H α f Zf src (Sum.inr (Sum.inl (1:ℝ))) Z i j t u with hY
  set Y' := hitDiff K χ r₀ M δ H α f Zf src' (Sum.inr (Sum.inl (1:ℝ))) Z i j t u with hY'
  have hσ0 : 0 ≤ σ := by
    rw [hσ]; unfold KineticRiesz.Impl.LaneB.Vacuum.regSigma
    exact inv_nonneg.2 (by linarith [(ha01 u (flowAt Zf u t (Z i))).1])
  have hi0 : ∀ y : Pos d, 0 ≤ (Metric.closedBall (0 : Pos d) (2 * r)).indicator (1 : Pos d → ℝ) y :=
    fun y => indicator_nonneg (fun _ _ => zero_le_one) _
  have hξ1 : |1-(t-u)/h| ≤ 1 := by
    rw [← clipTriangle_eq hh (Ioc_subset_Icc_self hu)]
    exact clipTriangle_le _ _ _
  rw [← mul_sub, ← inner_sub_right, Real.enorm_eq_ofReal_abs]
  have hreal : |(1-(t-u)/h) * inner ℝ (ψ (aAt a₀ Zf u (flowAt Zf u t (Z i)) / b) •
        velScore (f u) (flowAt Zf u t (Z i))) (Kr K χ r Y - Kr K χ r Y')| ≤
      max C 0 * σ * (Kc * ‖Y - Y'‖ * ((Metric.closedBall (0 : Pos d) (2 * r)).indicator 1 Y +
        (Metric.closedBall (0 : Pos d) (2 * r)).indicator 1 Y')) := by
    rw [abs_mul]
    refine (mul_le_mul hξ1 ((abs_real_inner_le_norm _ _).trans ?_) (abs_nonneg _)
      zero_le_one).trans (le_of_eq (one_mul _))
    exact mul_le_mul (hsc u huT _) (hKd r hrpos hr1 Y Y') (norm_nonneg _)
      (mul_nonneg (le_max_right _ _) hσ0)
  refine (ENNReal.ofReal_le_ofReal hreal).trans (le_of_eq ?_)
  rw [← ofReal_indicator_one_gen, ← ofReal_indicator_one_gen, ← ENNReal.ofReal_add (hi0 _) (hi0 _),
    ← ENNReal.ofReal_mul hσ0, ← ENNReal.ofReal_mul (mul_nonneg hσ0 (norm_nonneg _)),
    ← ENNReal.ofReal_mul (mul_nonneg (le_max_right _ _) hKc0)]
  congr 1
  ring

theorem mid_hit_factor {a b c x y σ I T₂ : ℝ≥0∞} {τ D J E : ℝ → ℝ≥0∞}
    {S R : Set ℝ} (hS : MeasurableSet S) (ha : a ≠ ⊤) (hb : b ≠ ⊤) (hc : c ≠ ⊤)
    (hσ : σ ≠ ⊤) (hI : I ≠ ⊤) (hT₂ : T₂ ≠ ⊤) (hJ : ∀ u, J u ≠ ⊤)
    (hx : x ≤ a * (σ * I)) (hy : y ≤ b * ∫⁻ u in S, τ u * D u * J u)
    (ht : ∀ u ∈ S, τ u * σ ≤ T₂)
    (hd : ∀ u ∈ S, D u ≤ c * ∫⁻ v in R, E v) :
    x*y ≤ a*b*c * ∫⁻ u in S, ∫⁻ v in R, T₂ * (J u * I * E v) := by
  refine (mul_le_mul' hx hy).trans ?_
  rw [← mul_assoc (a*(σ*I)) b,← lintegral_const_mul' _ _ (by finiteness),
    ← lintegral_const_mul' _ _ (by finiteness)]
  refine setLIntegral_mono' hS fun u hu => ?_
  rw [lintegral_const_mul' _ _ hT₂,lintegral_const_mul' _ _ (ENNReal.mul_ne_top (hJ u) hI)]
  calc
    _ = a*b*(τ u*σ)*D u*(J u*I) := by ring
    _ ≤ a*b*T₂*(c*∫⁻ v in R, E v)*(J u*I) := by gcongr; exact ht u hu; exact hd u hu
    _ = _ := by ring

open KineticRiesz.Impl.LaneC.ShiftsAux

theorem mid_weighted_source (hd : 2 ≤ d) (hK2 : ContDiffOn ℝ 2 K {0}ᶜ)
    (hs : 0 ≤ s) (hKb : KernelBounds s CK K) (hr : EqRange d s)
    (hw : IsAdmissibleWeight w) (hf₀ : IsLengthAdmissible w f₀)
    (ha₀ : IsLengthWitness w f₀ a₀ Ca)
    (hT : ENNReal.ofReal T < vlasovTStar K w f₀)
    (hsol : IsWeightedCharSol K w f₀ T f Φ)
    (hZ : IsVlasovTwoTimeFlowOn K T (fun t : Icc (0 : ℝ) T => f t) Zf)
    (hχ : IsRadialCutoff χ) (hψ : IsScoreCutoff ψ) (hr₀ : 0 < r₀)
    (hαs : 1 + s ≤ alpha d e) :
    ∃ Cσ CL Cq B A W : ℝ, 0 ≤ Cσ ∧ 0 ≤ CL ∧ 0 ≤ Cq ∧ 0 ≤ B ∧ 0 ≤ A ∧ 0 ≤ W ∧
    ∀ (M : ℝ), 0 < M → ∀ (κ δ H : ℝ) (N : ℕ), ShiftRegime d e κ 1 r₀ δ (N : ℝ) H M →
    ∀ n : ℕ, (∀ m : ℕ, n ≤ m → (2 : ℝ) ^ (-(m : ℝ)) < M) →
    ∀ r ∈ Ioc (0:ℝ) (1/2), ∀ b ∈ Ioc (0:ℝ) 1, ∀ h : ℝ, 0 < h → ∀ t ∈ Icc (0:ℝ) T,
    ∀ (Z : Config d N) (i j k l : Fin N), i ≠ j →
    let V := fun src => midTerm K χ ψ r₀ M δ H (alpha d e) r b h t 1 f a₀ Zf src Z i j
    let I := fun src : Finset (Fin N) => markedHit K χ r₀ M δ H (alpha d e) r f Zf src (Sum.inr (Sum.inl 1)) t
    let σ := fun i => regSigma b (aAt a₀ Zf t) (Z i)
    let η := (Finset.univ : Finset (Fin N)) \ {k,l}
    tagW (markedPair K χ ψ r b f a₀ Zf t) (k,l) Z * ‖V Finset.univ - V η‖ₑ ≤
      ENNReal.ofReal (markScale W CK s r) *
      ENNReal.ofReal (((N:ℝ)-1)⁻¹ * (Cσ * (CL * r^(-(2+s))))) *
      ENNReal.ofReal (Cq * (t-max (t-h) 0) * ((N:ℝ)-1)⁻¹) *
      ∫⁻ u in Ioc (max (t-h) 0) t, ∫⁻ v in Ioc (max (t-H) 0) t,
        (ENNReal.ofReal ((σ i)^2) + ENNReal.ofReal ((σ k)^2)) *
        ((I Finset.univ (i,j) u Z + I η (i,j) u Z) * I Finset.univ (k,l) t Z *
        ∑ a ∈ ({i,j} : Finset (Fin N)), ∑ m ∈ ({k,l} : Finset (Fin N)),
          (ENNReal.ofReal B + ∑ mm ∈ (Finset.range n).filter
            (fun mm : ℕ => M ≤ (2:ℝ)^(-(mm:ℝ)) ∧ (2:ℝ)^(-(mm:ℝ)) ≤ r₀),
             ENNReal.ofReal (A*((2:ℝ)^(-(mm:ℝ)))^(-alpha d e)) *
             (Metric.closedBall (0 : Pos d) (2*(2:ℝ)^(-(mm:ℝ)))).indicator 1
               (hitDiff K χ r₀ M δ H (alpha d e) f Zf (∅ : Finset (Fin N)) (Sum.inl ()) Z a m t v))) := by
  obtain ⟨Cσ,hCσ,CL,hCL,hV⟩ := midTerm_sub_le_hit hd hK2 hs hKb hr hw hf₀ ha₀ hT hsol hZ hχ hψ hr₀
  obtain ⟨Cq,hCq,B,A,hB,hA,hD⟩ := mid_hitDiff_sub_le hd hs hK2 hKb hr hχ hw hf₀ hsol hZ hr₀ hαs
  obtain ⟨W,_,hW,_,hw'⟩ := marked_pair_bounds hd hK2 hs hKb hr hw hf₀ ha₀ hT hsol hZ hχ hψ hαs
  refine ⟨Cσ,CL,Cq,B,A,W,hCσ,hCL,hCq,hB,hA,hW,?_⟩
  intro M hM κ δ H N hR n hn r hrr b hb h hh t ht Z i j k l hij V I σ η
  have hN1 : 1 < (N:ℝ) := by linarith [hR.1]
  have hH := KineticRiesz.Impl.LaneC.PropGradientAux.shiftRegime_H_pos hR
  have hY := hV M hM δ H (alpha d e) r b h t N Finset.univ η Z i j hrr.1 hrr.2 hb hh hH hN1 ht
  have hX : tagW (markedPair K χ ψ r b f a₀ Zf t) (k,l) Z ≤
      ENNReal.ofReal (markScale W CK s r) * (ENNReal.ofReal (σ k) * I Finset.univ (k,l) t Z) := by
    unfold I
    rw [hit_at_anchor hZ]
    exact (hw' r hrr b hb t ht).2.2 (Z k) (Z l)
  have hI (S : Finset (Fin N)) (p : Tag N) (u : ℝ) : I S p u Z ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.one_ne_top (indicator_one_le _ _)
  rw [Real.enorm_eq_ofReal_abs]
  refine mid_hit_factor (J:=fun u => I Finset.univ (i,j) u Z + I η (i,j) u Z)
    measurableSet_Ioc ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
    ENNReal.ofReal_ne_top (hI _ _ _) (by finiteness)
    (fun u => ENNReal.add_ne_top.mpr ⟨hI _ _ _,hI _ _ _⟩) hX hY ?_ ?_
  · intro u hu
    have huT : u ∈ Icc (0:ℝ) T := ⟨(le_max_right _ _).trans hu.1.le,hu.2.trans ht.2⟩
    unfold σ regSigma
    rw [aAt_flowAt hd hs hK2 hKb hr hw hsol hZ huT ht]
    exact ofReal_mul_le_sq_add_sq (inv_nonneg.mpr (add_nonneg (ha₀.2.1 _).1 hb.1.le)) _
  · intro u hu
    exact hD M hM κ 1 δ H N hR n hn Finset.univ {k,l} Z i j hij t _ u ht (le_max_right _ _) hu.1.le hu.2

#print axioms midTerm_sub_le_hit
#print axioms mid_weighted_source
end

open KineticRiesz.Impl.LaneC.ShiftsAux
section
variable {d N : ℕ} {A B Cb Cd G e M r r₀ : ℝ} {D : ℝ≥0∞}

def midBridgeCoef (d : ℕ) (A B Cb Cd G e r₀ : ℝ) :=
  16*((Cd+G)*B*(2^d)^2 + A*(Cb+G)*2^(3*d) * |r₀^rho d e/(1-(2:ℝ)^(-rho d e))|)

theorem mid_bridge_cost (hρ : 0 < rho d e) (hr : 0 < r) (hr₀ : 0 < r₀)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hCb : 0 ≤ Cb) (hCd : 0 ≤ Cd)
    (hG : 0 ≤ G) (hM : M ∈ Ioc (0:ℝ) 1)
    (hD : D ≤ ENNReal.ofReal (G * (r^d)^2 * M^d))
    (S : Finset ℕ) (hS : ∀ m ∈ S, (2:ℝ)^(-(m:ℝ)) ∈ Icc M r₀) :
    4*((2*2:ℝ≥0∞) *
      ((ENNReal.ofReal (Cd*((2*r)^d*(2*r)^d))+D)*ENNReal.ofReal B +
        ∑ mm ∈ S, ENNReal.ofReal (A*((2:ℝ)^(-(mm:ℝ)))^(-alpha d e)) *
        (ENNReal.ofReal (Cb * ((2*r)^d*(2*(2:ℝ)^(-(mm:ℝ)))^d*(2*r)^d)) + D))) ≤
      ENNReal.ofReal (midBridgeCoef d A B Cb Cd G e r₀ * (r^d)^2) := by
  have hM0 := hM.1
  have hrr : r^d ≤ (2*r)^d := pow_le_pow_left₀ hr.le (by linarith) _
  have hd₀ : G*(r^d)^2*M^d ≤ G*((2*r)^d*(2*r)^d) := by
    refine (mul_le_of_le_one_right (by positivity) (pow_le_one₀ hM.1.le hM.2)).trans ?_
    rw [sq]
    gcongr
  have h₀ : ENNReal.ofReal (Cd*((2*r)^d*(2*r)^d))+D ≤
      ENNReal.ofReal ((Cd+G)*((2*r)^d*(2*r)^d)) := by
    refine (add_le_add le_rfl (hD.trans (ENNReal.ofReal_le_ofReal hd₀))).trans_eq ?_
    rw [← ENNReal.ofReal_add (by positivity) (by positivity),add_mul]
  let L := fun m : ℕ => (2:ℝ)^(-(m:ℝ))
  have h₁ (m : ℕ) (hm : m ∈ S) :
      ENNReal.ofReal (Cb*((2*r)^d*(2*L m)^d*(2*r)^d))+D ≤
      ENNReal.ofReal ((Cb+G)*((2*r)^d*(2*L m)^d*(2*r)^d)) := by
    have hℓ : M ≤ 2*L m := by unfold L; linarith [(hS m hm).1]
    have hp : 0 < L m := by unfold L; positivity
    have ht : G*(r^d)^2*M^d ≤ G*((2*r)^d*(2*L m)^d*(2*r)^d) := by
      rw [show G*(r^d)^2*M^d = G*(r^d*M^d*r^d) by ring]
      gcongr
    refine (add_le_add le_rfl (hD.trans (ENNReal.ofReal_le_ofReal ht))).trans_eq ?_
    rw [← ENNReal.ofReal_add (by positivity) (by positivity),add_mul]
  have hsum := scale_sum_main hρ hr hr₀ hA (add_nonneg hCb hG) S (fun m hm => (hS m hm).2)
  have hsum' : (∑ m ∈ S, ENNReal.ofReal (A*(L m)^(-alpha d e)) *
      (ENNReal.ofReal (Cb*((2*r)^d*(2*L m)^d*(2*r)^d))+D)) ≤
      ENNReal.ofReal (A*(Cb+G)*2^(3*d)*(r^d)^2*|r₀^rho d e/(1-(2:ℝ)^(-rho d e))|) := by
    have hx := hsum.trans (mul_le_mul_of_nonneg_left (le_abs_self _) (by positivity))
    refine le_trans ?_ (ENNReal.ofReal_le_ofReal hx)
    rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ => by positivity)]
    refine Finset.sum_le_sum fun m hm => ?_
    rw [ENNReal.ofReal_mul (by positivity : 0 ≤ A*((2:ℝ)^(-(m:ℝ)))^(-alpha d e))]
    exact mul_le_mul_right (h₁ m hm) _
  refine (mul_le_mul_right (mul_le_mul_right
    (add_le_add (mul_le_mul_left h₀ _) hsum') _) _).trans_eq ?_
  rw [← ENNReal.ofReal_mul (by positivity),← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_ofNat 2,← ENNReal.ofReal_ofNat 4,← ENNReal.ofReal_mul (by norm_num),
    ← ENNReal.ofReal_mul (by positivity),← ENNReal.ofReal_mul (by positivity)]
  unfold midBridgeCoef
  rw [mul_pow]
  congr 1
  ring

end

variable {d N : ℕ} {K : Pos d → Pos d} {w f₀ : Phase d → ℝ}
    {f : ℝ → Phase d → ℝ} {Φ : ℝ → Phase d → Phase d}
    {χ : Pos d → ℝ} {a₀ : Phase d → ℝ} {ψ : ℝ → ℝ}
    {r₀ M δ α r b h t u s CK Ca e : ℝ} {T : ℝ≥0}
    {Zf : Icc (0 : ℝ) T → Icc (0 : ℝ) T → Phase d → Phase d}

open KineticRiesz.Impl.LaneC.ShiftsAux

theorem mid_bad_bound (hK2 : ContDiffOn ℝ 2 K {0}ᶜ)
    (hs : 0 ≤ s) (hKb : KernelBounds s CK K) (hr : EqRange d s)
    (hw : IsAdmissibleWeight w) (hf₀ : IsLengthAdmissible w f₀)
    (hT : ENNReal.ofReal T < vlasovTStar K w f₀)
    (hsol : IsWeightedCharSol K w f₀ T f Φ)
    (hZ : IsVlasovTwoTimeFlowOn K T (fun t : Icc (0 : ℝ) T => f t) Zf)
    (hr₀ : 0 < r₀)
    (hd35 : 3 ≤ d ∧ d ≤ 5) (hr₀d : ∃ n₀ : ℕ, r₀ = (2 : ℝ) ^ (-(n₀ : ℝ)))
    {κ : ℝ} (hκ : 0 < κ) (hαs : 1 + s ≤ alpha d e)
    (δ : ℝ) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (c₂ : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∀ H M : ℝ,
    ShiftRegime d e κ 1 r₀ δ N H M → ∀ t ∈ Icc (0:ℝ) T,
    ∀ r b : ℝ, (N:ℝ)^(-c₂) ≤ r → (N:ℝ)^(-(c₂ * beta e)) ≤ b →
    ∀ ext : Finset (Fin N), ENNReal.ofReal (b⁻¹^2) *
      densAtN f t N {Z | ¬ GoodEvent 1 e r₀ δ H M Zf t ext Z} ≤ ENNReal.ofReal (C * (r^d)^2 * M^d) := by
  obtain ⟨C, N₀, hg⟩ := shift_good hd35 K s hs hK2 CK hKb hr w f₀ hw hf₀ T hT f Φ hsol Zf hZ
    _ hr₀ hr₀d e κ 1 hκ hαs δ hδ0 hδ1 (2 * c₂ * beta e + c₂ * (2*d) + d)
  refine ⟨|C|,abs_nonneg _,N₀,?_⟩
  intro N hN H M hR t ht r b hrb hbb ext
  have hN0 : (0:ℝ) < N := by linarith [hR.1]
  have hm : (N:ℝ)^(-(1:ℝ)) ≤ M := hR.2.2.2.2.2.1
  have hb : 0 < (N:ℝ)^(-(c₂ * beta e)) := by positivity
  have hr0 : 0 < (N:ℝ)^(-c₂) := by positivity
  refine le_trans (mul_le_mul_right (hg N hN H M hR t ht ext) _) ?_
  rw [← ENNReal.ofReal_mul (sq_nonneg _)]
  apply ENNReal.ofReal_le_ofReal
  calc
    _ ≤ ((N:ℝ)^(-(c₂ * beta e)))⁻¹ ^ 2 *
        (|C| * (N:ℝ)^(-(2 * c₂ * beta e + c₂ * (2*d) + d))) := by
      refine le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (le_abs_self _)
        (by positivity)) (sq_nonneg _)) ?_
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀
        (inv_nonneg.mpr (hb.le.trans hbb)) (by simpa only [one_div] using one_div_le_one_div_of_le hb hbb) _) (by positivity)
    _ = |C| * (((N:ℝ)^(-c₂))^d)^2 * ((N:ℝ)^(-(1:ℝ)))^d := by
      rw [← Real.rpow_neg hN0.le,← Real.rpow_mul_natCast hN0.le,
        ← Real.rpow_mul_natCast hN0.le]
      rw [← Real.rpow_mul_natCast hN0.le,← Real.rpow_mul_natCast hN0.le]
      rw [mul_left_comm,← Real.rpow_add hN0,mul_assoc (|C|),← Real.rpow_add hN0]
      push_cast
      congr 2; ring
    _ ≤ _ := mul_le_mul
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (pow_le_pow_left₀ hr0.le hrb _) _) (abs_nonneg _))
      (pow_le_pow_left₀ (by positivity) hm _) (by positivity) (by have := hr0.trans_le hrb; positivity)

#print axioms mid_bad_bound
#print axioms mid_bridge_cost
end KineticRiesz.Pro.MainC

