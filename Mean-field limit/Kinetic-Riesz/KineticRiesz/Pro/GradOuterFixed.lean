module
public import KineticRiesz.Pro.GradOuterRate
public import KineticRiesz.Pro.GradOuterPoint
public import KineticRiesz.Pro.GradShift
public import KineticRiesz.Pro.GradB10
public import KineticRiesz.Pro.GradEnergy
public import KineticRiesz.Pro.GradOuter

/-! # Exterior averaging in the second range
The pointwise estimate on the good set gives the two required integrals.
The first uses the fourth moments of the field, shift and derivative
and the second uses centering. Both are uniform over the exterior choices.
-/

set_option autoImplicit false
@[expose] public section
noncomputable section
namespace KineticRiesz.Impl.LaneC.PropGradientAux
open MeasureTheory Set Filter Topology KineticRiesz KineticRiesz.LaneC.Sec2 KineticRiesz.Exponents
open KineticRiesz.Impl.LaneC.ShiftsAux KineticRiesz.Impl.LaneB.Vacuum
open KineticRiesz.Impl.LaneC.LemFieldderAux
open scoped ENNReal NNReal InnerProductSpace

variable {d : ℕ} {K : Pos d → Pos d} {s CK : ℝ} {w f₀ : Phase d → ℝ} {T : ℝ≥0} {f : ℝ → Phase d → ℝ}
  {Φ : ℝ → Phase d → Phase d} {Zf : Icc (0 : ℝ) T → Icc (0 : ℝ) T → Phase d → Phase d}
  {a₀ : Phase d → ℝ} {C₀ : ℝ} {ψ : ℝ → ℝ} {χ : Pos d → ℝ}

theorem qasm_fixed_of_pointwise (hd : 2 ≤ d) (hs : 0 ≤ s) (hK2 : ContDiffOn ℝ 2 K {0}ᶜ)
    (hKb : KernelBounds s CK K) (hr : EqRange d s) (hχ : IsRadialCutoff χ)
    (hw : IsAdmissibleWeight w) (hf₀ : IsLengthAdmissible w f₀)
    (hsol : IsWeightedCharSol K w f₀ T f Φ)
    (hZ : IsVlasovTwoTimeFlowOn K T (fun t : Icc (0 : ℝ) T => f t) Zf)

    (hd35 : 3 ≤ d ∧ d ≤ 5) (hT : ENNReal.ofReal T < vlasovTStar K w f₀)
    (hpoint : QPointwise s K χ ψ f w a₀ Zf) :
    QFixed s K χ ψ f a₀ Zf := by
  obtain ⟨τ₀,hτ₀,hpt⟩ := hpoint
  refine ⟨τ₀,hτ₀,?_⟩
  intro r₀ hr₀ hr₀d e κ K₀ hκ hαs he he2 δ hδ0 hδ1
  obtain ⟨D,hD,Nd,hd'⟩ := hpt r₀ hr₀ hr₀d e κ K₀ hκ hαs he he2 δ hδ0 hδ1
  obtain ⟨A,hA,Na,ha⟩ := q_field_fourth hd hs hK2 hKb hr hχ hw hf₀ hsol hZ hr₀ hd35 hr₀d
    (K₀ := K₀) hκ hαs he he2 hT δ hδ0 hδ1
  obtain ⟨L,hL,Nl,hl⟩ := q_shift_fourth hd hs hK2 hKb hr hχ hw hf₀ hsol hZ hr₀ hd35 hr₀d
    (K₀ := K₀) hκ hαs he he2 hT δ hδ0 hδ1
  obtain ⟨J,hJ,Nj,hj⟩ := q_field_centered hd hs hK2 hKb hr hχ hw hf₀ hsol hZ hr₀
    (K₀ := K₀) hκ hαs he he2 δ hδ0 hδ1
  refine ⟨2*D*A*L+D^2*J,by positivity,max (max Nd Na) (max Nl Nj),?_⟩
  intro N hN H M hR t ht b hb keep I₂ p q hp hp1 hp2 hpq hIp hIq ζ hζ r hrr ξ
    hξ hξ' P hP hP' Achoice scoreAt orient u hu
  obtain ⟨a,ham,hab,hbound⟩ := hd' N (by omega) H M hR t ht b hb keep I₂ p q hp hp1 hp2 hpq
    hIp hIq ζ hζ r hrr ξ hξ hξ' P hP hP' Achoice scoreAt orient u hu
  have hH := shiftRegime_H_pos hR
  have hM := shiftRegime_M_pos hR
  have hN0 : 0 < (N : ℝ) := by linarith [(regime_basic hκ hR).1]
  have hA4 := (ha N (by omega) H M hR t ht I₂ Achoice p.1 p.2).1
  have hU4 := (hl N (by omega) H M hR t ht (keep \ pairSet q) p.1 p.2).1
  have hV4 := hl N (by omega) H M hR t ht (keep \ pairSet q) p.2 p.1
  have hY := hj N (by omega) H M hR t ht I₂ Achoice p.1 p.2
    (D * r ^ (rho d e)) a ham hab
  have hA' := (q_energies hd hs hK2 hKb hr hχ hw hf₀ hsol hZ hr₀ hM δ hH (alpha d e)
    I₂ p.1 p.2 ht Achoice).1
  have hU' := (q_energies hd hs hK2 hKb hr hχ hw hf₀ hsol hZ hr₀ hM δ hH (alpha d e)
    (keep \ pairSet q) p.1 p.2 ht Achoice).2.1
  have hV' := (q_energies hd hs hK2 hKb hr hχ hw hf₀ hsol hZ hr₀ hM δ hH (alpha d e)
    (keep \ pairSet q) p.2 p.1 ht Achoice).2
  refine le_trans (qasm_exterior_moment hA' hU' hV'.1 hV'.2 hA4 hU4 hV4.1 hV4.2 hY
    (by positivity) (L := D*r^(rho d e - 1)) (D := D) hbound) ?_
  exact ENNReal.ofReal_le_ofReal
    (qasm_fixed_rate hD hL.le hJ.le hA.le (by positivity) hrr.1 hH hN0 _ _)

#print axioms qasm_fixed_of_pointwise
end KineticRiesz.Impl.LaneC.PropGradientAux
