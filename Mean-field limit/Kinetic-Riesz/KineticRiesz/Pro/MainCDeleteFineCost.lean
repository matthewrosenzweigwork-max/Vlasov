module
public import KineticRiesz.Pro.MainCDeleteHitRate
public import KineticRiesz.Pro.MainCDeleteFineHit
public import KineticRiesz.Pro.MainCDeleteClip

/-! The fine-range weighted clipping bound before substitution of powers. -/

set_option autoImplicit false
@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal
namespace KineticRiesz.Pro.MainC
open KineticRiesz.LaneC.Sec2 KineticRiesz.Impl.LaneC.PropGradientAux
open KineticRiesz.Impl.LaneM.Grad KineticRiesz.Impl.LaneB.Vacuum

open KineticRiesz.Impl.LaneE.Criterion KineticRiesz.Exponents
open KineticRiesz.Impl.LaneC.LemFieldderAux KineticRiesz.Impl.LaneC.LemPairAux
variable {d N : ℕ} {K : Pos d → Pos d} {w f₀ : Phase d → ℝ}
    {f : ℝ → Phase d → ℝ} {Φ : ℝ → Phase d → Phase d}
    {χ : Pos d → ℝ} {a₀ : Phase d → ℝ} {ψ : ℝ → ℝ}
    {r₀ M δ α r b h t u s CK Ca e : ℝ} {T : ℝ≥0}
    {Zf : Icc (0 : ℝ) T → Icc (0 : ℝ) T → Phase d → Phase d}


open KineticRiesz.Impl.LaneC.ShiftsAux

def fineClipRate (N d : ℕ) (A B C₀ C₁ L r b h e : ℝ) (P D W : ℝ≥0∞) :=
  ENNReal.ofReal (C₀ * (Real.sqrt N * r^rho d e + Acal d e N r * b^(3/2:ℝ))) +
    (N : ℝ≥0∞) * (ENNReal.ofReal (C₁ * r^rho d e) *
      (ENNReal.ofReal (2/L)^2 * (‖h‖ₑ * P)^2) +
      ENNReal.ofReal (2/L) * hitCost N d A B r h D W)

theorem fine_clip_rate (hd : 2 ≤ d) (hK2 : ContDiffOn ℝ 2 K {0}ᶜ)
    (hs : 0 ≤ s) (hKb : KernelBounds s CK K) (hr : EqRange d s)
    (hw : IsAdmissibleWeight w) (hf₀ : IsLengthAdmissible w f₀)
    (ha₀ : IsLengthWitness w f₀ a₀ Ca)
    (hT : ENNReal.ofReal T < vlasovTStar K w f₀)
    (hsol : IsWeightedCharSol K w f₀ T f Φ)
    (hZ : IsVlasovTwoTimeFlowOn K T (fun t : Icc (0 : ℝ) T => f t) Zf)
    (hχ : IsRadialCutoff χ) (hr₀ : 0 < r₀)
    (hd35 : 3 ≤ d ∧ d ≤ 5) (hr₀d : ∃ n₀ : ℕ, r₀ = (2 : ℝ) ^ (-(n₀ : ℝ)))
    {κ : ℝ} (hκ : 0 < κ) (hαs : 1 + s ≤ alpha d e)
    (δ : ℝ) (hδ0 : 0 < δ) (hδ1 : δ < 1) (hψ : IsScoreCutoff ψ) :
    ∃ A B C₀ C₁ C₂ C₃ : ℝ,
    0 ≤ A ∧ 0 ≤ B ∧ 0 ≤ C₀ ∧ 0 ≤ C₁ ∧ 0 ≤ C₂ ∧ 0 ≤ C₃ ∧ ∃ N₀ : ℕ,
    ∀ N : ℕ, N₀ ≤ N → ∀ h M : ℝ, ShiftRegime d e κ 1 r₀ δ N h M →
    ∀ t ∈ Icc (0:ℝ) T, ∀ b ∈ Ioc (0:ℝ) 1, ∀ r ∈ Ioc (0:ℝ) (1/2),
    ∀ L > (0:ℝ), ∀ P : ℝ≥0∞,
    (∀ del : Finset (Fin N), del.card ≤ 2 → ∀ x : Config d N, eLpNorm
      (fun y => Tfine K χ ψ r₀ M δ h (alpha d e) r b h (max (t-h) 0) t f a₀ Zf
        (Finset.univ \ del) Finset.univ (clipTriangle t h) (zdMap del x y)) 2 (densAtN f t N) ≤ P) →
    ∫⁻ Z, clipCostAt L (fine K χ ψ r₀ M δ (alpha d e) r b h f a₀ Zf (t,Z))
      (ustat (fluct (Kr K χ r) (f t)) Z) ∂prodLaw (f t) N ≤
    fineClipRate N d A B C₀ C₁ L r b h e P (markBad e r₀ δ h M f Zf t b N)
      (markCoef N C₂ C₃ CK s r) := by
  obtain ⟨A,B,hA,hB,N₀,hc⟩ := pos_contacts hd hK2 hs hKb hr hw hf₀ ha₀ hT hsol hZ hχ hr₀
    hd35 hr₀d hκ hαs δ hδ0 hδ1
  obtain ⟨C₀,hC₀,herr⟩ := fine_C_error hd hK2 hs hKb hr hw hf₀ ha₀ hT hsol hZ hχ hψ hαs
  obtain ⟨C₂,C₁,hC₂,hC₁,hpair⟩ := marked_pair_bounds hd hK2 hs hKb hr hw hf₀ ha₀ hT hsol hZ
    hχ hψ hαs
  obtain ⟨C₃,hC₃,hterm⟩ := fineTerm_bound hd hK2 hs hKb hr hw hf₀ ha₀ hT hsol hZ hχ hψ
  refine ⟨A,B,C₀,C₁,C₂,C₃,hA,hB,hC₀,hC₁,hC₂,hC₃,N₀,?_⟩
  intro N hN h M hR t ht b hb r hrr L hL P hP
  have hN2 : 2 ≤ N := by exact_mod_cast hR.1
  have hh := KineticRiesz.Impl.LaneC.PropGradientAux.shiftRegime_H_pos hR
  have hm := shiftRegime_M_pos hR
  have hp := isProbabilityMeasure_densMeas_sol hf₀ hsol ht
  have hp' := isProbabilityMeasure_densAt hf₀ hsol ht
  have : IsProbabilityMeasure (densAtN f t N) := by unfold densAtN; infer_instance
  let V : Config d N → Fin N → Fin N → ℝ := fineTerm K χ ψ r₀ M δ (alpha d e) r b h f a₀ Zf t
  have hV : ∀ i j, Measurable (fun Z => V Z i j) :=
    fineTerm_meas hd hK2 hs hKb hr hw hf₀ ha₀ hsol hZ hχ hψ hr₀ hm ht hrr.1 hb.1 hh
  have hS := orderedField_meas hV
  have hc' := hc N hN h M hR t ht b hb.1 Finset.univ r ⟨hrr.1,hrr.2.trans (by norm_num)⟩
  obtain ⟨hu,hum,huw⟩ := hpair r hrr b hb t ht
  have hE := herr N hN2 r hrr b hb t ht
  simp_rw [fineC_ustat] at hE
  simp_rw [← fineTerm_all hh ht.1]
  refine clipCost_error L _ (hS _) hu hE (clip_ustat_delete hN2 (densMeas (f t)) hu hS hL hum
    (fun p _ x => fine_deleted_lp hP p x) ?_)
  intro p hpp
  let D := markBad e r₀ δ h M f Zf t b N
  let W := markCoef N C₂ C₃ CK s r
  have hw' (p : Tag N) (Z : Config d N) :
      tagW (markedPair K χ ψ r b f a₀ Zf t) p Z ≤ ENNReal.ofReal (markScale C₂ CK s r) *
      (ENNReal.ofReal (markedSig b (aAt a₀ Zf t) p Z) *
       markedHit K χ r₀ M δ h (alpha d e) r f Zf Finset.univ (Sum.inr (Sum.inr ())) t p t Z) := by
    rw [hit_at_anchor hZ]; exact huw (Z p.1) (Z p.2)
  have hT' := hterm r₀ M δ (alpha d e) N hN2 t ht b hb.1 h hh r hrr
  have hut := max_le (show t-h ≤ t by linarith) ht.1
  have hD' := deleted_ordered hd hrr.1 hB hut hc' hu hV ENNReal.ofReal_ne_top
    ENNReal.ofReal_ne_top hw' (fun q _ Z => hT' q Z) p hpp
  refine hD'.trans ?_
  have hsub : t - max (t-h) 0 ≤ h := by linarith [le_max_left (t-h) 0]
  unfold hitCost singleCost doubleCost markCoef
  gcongr

#print axioms fine_clip_rate

end KineticRiesz.Pro.MainC
