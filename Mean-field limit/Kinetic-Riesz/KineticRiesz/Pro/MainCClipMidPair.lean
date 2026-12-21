module
public import KineticRiesz.Pro.MainCClipMidDelete

/-! Unshifted raw pair and bounds for the one-label contact. -/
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
variable {d N : ℕ} {K : Pos d → Pos d} {w f₀ : Phase d → ℝ}
    {f : ℝ → Phase d → ℝ} {Φ : ℝ → Phase d → Phase d}
    {χ : Pos d → ℝ} {a₀ : Phase d → ℝ} {ψ : ℝ → ℝ}
    {r₀ M δ H α r b h t u s CK Ca e ζ l : ℝ} {T : ℝ≥0}
    {Zf : Icc (0 : ℝ) T → Icc (0 : ℝ) T → Phase d → Phase d}
    {P : ℝ → Phase d × Phase d → ℝ}
    {Q : ℝ → Phase d × Phase d → ℝ → Phase d × Phase d}

theorem mid_raw_hit (hd : 2 ≤ d) (hK2 : ContDiffOn ℝ 2 K {0}ᶜ)
    (hs : 0 ≤ s) (hKb : KernelBounds s CK K) (hr : EqRange d s)
    (hw : IsAdmissibleWeight w)
    (hsol : IsWeightedCharSol K w f₀ T f Φ)
    (hZ : IsVlasovTwoTimeFlowOn K T (fun t : Icc (0 : ℝ) T => f t) Zf)
    (hN : 2 ≤ N) (ht : t ∈ Icc (0:ℝ) T) (hh : 0 < h)
    (hQ : ∀ p u, u ∈ Icc (max (t-h) 0) t → Q t p u = (flowAt Zf u t p.1,flowAt Zf u t p.2))
    {Cσ : ℝ}
    (hpair : ∀ u ∈ Icc (0:ℝ) T, ∀ x y : Phase d,
      ‖markedPair K χ ψ r b f a₀ Zf u x y‖ₑ ≤ ENNReal.ofReal (markScale Cσ CK s r) *
        (ENNReal.ofReal (regSigma b (aAt a₀ Zf u) x) *
          (Metric.closedBall (0 : Pos d) (2*r)).indicator (1 : Pos d → ℝ≥0∞) (x.1-y.1)))
    (p : Tag N) (Z : Config d N) (l : ℝ) :
    ‖B K χ ψ f (aAt a₀ Zf) r b l h false Q (t,Z p.1,Z p.2)‖ₑ ≤
    ENNReal.ofReal (markScale Cσ CK s r) * ∫⁻ u in Ioc (max (t-h) 0) t,
      ENNReal.ofReal (markedSig b (aAt a₀ Zf t) p Z) *
      markedHit K χ r₀ M δ H α r f Zf ∅ (Sum.inr (Sum.inl 0)) t p u Z := by
  have hN' : 1 < (N:ℝ) := by exact_mod_cast (show 1 < N by omega)
  have ha : 0 < ((N:ℝ)-1)⁻¹ := inv_pos.mpr (sub_pos.mpr hN')
  have he : midTerm K χ ψ r₀ M δ H α r b h t 0 f a₀ Zf ∅ Z p.1 p.2 =
      ((N:ℝ)-1)⁻¹ * B K χ ψ f (aAt a₀ Zf) r b l h false Q (t,Z p.1,Z p.2) := by
    unfold midTerm B pairB
    congr 1
    refine intervalIntegral.integral_congr fun u hu => ?_
    rw [uIcc_of_le (max_le (by linarith) ht.1)] at hu
    simp only [hQ _ u hu,pairG,midScore,hitDiff,Xtilde,zero_smul,sub_zero,Prod.mk.eta,
      Bool.false_eq_true,ite_false,mul_one]
    rw [real_inner_comm]
  have hmk := midTerm_hit (r₀:=r₀) (M:=M) (δ:=δ) (H:=H) (α:=α) (ζ:=0)
    hd hK2 hs hKb hr hw hsol hZ hpair hN ht hh ∅ p Z
  rw [he,enorm_mul,Real.enorm_of_nonneg ha.le,ENNReal.ofReal_mul ha.le,mul_assoc] at hmk
  exact (ENNReal.mul_le_mul_iff_right (ENNReal.ofReal_pos.mpr ha).ne' ENNReal.ofReal_ne_top).mp hmk

#print axioms mid_raw_hit
end KineticRiesz.Pro.MainC
