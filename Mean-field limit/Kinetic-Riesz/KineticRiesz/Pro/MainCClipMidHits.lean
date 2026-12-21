module
public import KineticRiesz.Pro.MainCClipMidTerm
public import KineticRiesz.Pro.MainCDeleteBad

/-! Weighted deletion of both orders of a marked pair and the pairs sharing
one label, before removing sources from the shifts (lines 3044–3057). -/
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
open KineticRiesz.Impl.LaneC.ShiftsAux
variable {d N : ℕ} {K : Pos d → Pos d} {w f₀ : Phase d → ℝ}
    {f : ℝ → Phase d → ℝ} {Φ : ℝ → Phase d → Phase d}
    {χ : Pos d → ℝ} {a₀ : Phase d → ℝ} {ψ : ℝ → ℝ}
    {r₀ s CK Ca e : ℝ} {T : ℝ≥0}
    {Zf : Icc (0 : ℝ) T → Icc (0 : ℝ) T → Phase d → Phase d}

theorem midW_contact (hd : 2 ≤ d) (hK2 : ContDiffOn ℝ 2 K {0}ᶜ)
    (hs : 0 ≤ s) (hKb : KernelBounds s CK K) (hr : EqRange d s)
    (hw : IsAdmissibleWeight w) (hf₀ : IsLengthAdmissible w f₀)
    (ha₀ : IsLengthWitness w f₀ a₀ Ca)
    (hT : ENNReal.ofReal T < vlasovTStar K w f₀)
    (hsol : IsWeightedCharSol K w f₀ T f Φ)
    (hZ : IsVlasovTwoTimeFlowOn K T (fun t : Icc (0 : ℝ) T => f t) Zf)
    (hχ : IsRadialCutoff χ) (hr₀ : 0 < r₀)
    (hd35 : 3 ≤ d ∧ d ≤ 5) (hr₀d : ∃ n₀ : ℕ, r₀ = (2 : ℝ) ^ (-(n₀ : ℝ)))
    {κ : ℝ} (hκ : 0 < κ) (hαs : 1 + s ≤ alpha d e)
    (δ : ℝ) (hδ0 : 0 < δ) (hδ1 : δ < 1) (hψ : IsScoreCutoff ψ) (c₂ : ℝ) :
    ∃ τ > 0, ∃ A B : ℝ, 0 ≤ A ∧ 0 ≤ B ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
    ∀ H M : ℝ, ShiftRegime d e κ 1 r₀ δ N H M →
    ∀ t ∈ Icc (0:ℝ) T, ∀ b ∈ Ioc (0:ℝ) 1, ∀ r ∈ Ioc (0:ℝ) (1/2),
    (N:ℝ)^(-c₂) ≤ r → (N:ℝ)^(-(c₂ * beta e)) ≤ b → ∀ h ∈ Ioc (0:ℝ) τ,
    ∀ ζ ∈ Icc (0:ℝ) 1, ∀ src : Finset (Fin N), ∀ p : Tag N, p.1 ≠ p.2 →
    let W := fun keep => midW K χ ψ r₀ M δ H (alpha d e) r b h (max (t-h) 0) t ζ f a₀ Zf
      keep src (fun u => 1-(t-u)/h)
    (N:ℝ≥0∞) * (∫⁻ Z, tagW (markedPair K χ ψ r b f a₀ Zf t) p Z *
      ‖W Finset.univ Z - W (afterTag p) Z‖ₑ ∂prodLaw (f t) N) ≤
        ENNReal.ofReal (A * N * (r^rho d e)^2 * h + B * r^(2*xStar e)) := by
  obtain ⟨τ,hτ,A,B,hA,hB,N₀,hc⟩ := vel_contacts hd hK2 hs hKb hr hw hf₀ ha₀ hT hsol hZ hχ hr₀
    hd35 hr₀d hκ hαs δ hδ0 hδ1
  obtain ⟨G,hG,N₁,hbad⟩ := markBad_bound hK2 hs hKb hr hw hf₀ hT hsol hZ hr₀ hd35 hr₀d
    hκ hαs δ hδ0 hδ1 c₂
  obtain ⟨C,C',hC,hC',hpair⟩ := marked_pair_bounds hd hK2 hs hKb hr hw hf₀ ha₀ hT hsol hZ hχ hψ hαs
  let U := 2 * markC C CK s * markC C CK s
  have hU : 0 ≤ U := by unfold U markC; positivity
  refine ⟨min τ 1,lt_min hτ one_pos,singleCoef A G U,doubleCoef B G U,?_,?_,max N₀ N₁,?_⟩
  · unfold singleCoef; positivity
  · unfold doubleCoef; positivity
  intro N hN H M hR t ht b hb r hrr hrb hbb h hh ζ hζ src p hpp W
  have hN2 : 2 ≤ N := by exact_mod_cast hR.1
  have hH := KineticRiesz.Impl.LaneC.PropGradientAux.shiftRegime_H_pos hR
  have hM := shiftRegime_M_pos hR
  have hp' := isProbabilityMeasure_densAt hf₀ hsol ht
  have : IsProbabilityMeasure (densAtN f t N) := by unfold densAtN; infer_instance
  have hrs : r ∈ Ioc (0:ℝ) 1 := ⟨hrr.1,hrr.2.trans (by norm_num)⟩
  obtain ⟨hhτ,hh1⟩ := le_min_iff.mp hh.2
  have hct := hc N ((le_max_left _ _).trans hN) H M hR t ht b hb.1 src ζ hζ h hhτ r hrs
  have hD := hbad N ((le_max_right _ _).trans hN) H M hR t ht r b hrb hbb
  let V := midTerm K χ ψ r₀ M δ H (alpha d e) r b h t ζ f a₀ Zf src
  have hV : ∀ i j, Measurable (fun Z => V Z i j) :=
    midTerm_meas hd hK2 hs hKb hr hw hf₀ ha₀ hT hsol hZ hχ hψ hr₀ hM hH hrr.1 hb.1 hh.1 ht src
  obtain ⟨hu,_,huw⟩ := hpair r hrr b hb t ht
  have hw' (p : Tag N) (Z : Config d N) :
      tagW (markedPair K χ ψ r b f a₀ Zf t) p Z ≤ ENNReal.ofReal (markScale C CK s r) *
      (ENNReal.ofReal (markedSig b (aAt a₀ Zf t) p Z) *
       markedHit K χ r₀ M δ H (alpha d e) r f Zf src (Sum.inr (Sum.inl ζ)) t p t Z) := by
    rw [hit_at_anchor hZ]; exact huw (Z p.1) (Z p.2)
  have ht' := max_le (show t-h ≤ t by linarith [hh.1]) ht.1
  have hdelete := deleted_ordered hd hrr.1 hB ht' hct hu hV ENNReal.ofReal_ne_top
    ENNReal.ofReal_ne_top hw' (fun q _ Z =>
      midTerm_hit hd hK2 hs hKb hr hw hsol hZ (Cσ := C)
        (fun u hu => (hpair r hrr b hb u hu).2.2) hN2 ht hh.1 src q Z) p hpp
  unfold V at hdelete
  simp_rw [midTerm_sum] at hdelete
  refine (mul_le_mul_right hdelete (N:ℝ≥0∞)).trans (le_trans ?_
    (hitCost_le hd hA hB hU hG hrs ⟨hh.1,hh1⟩ hD (markCoef_le hN2 C C CK hαs hrs)))
  have hsub : t - max (t-h) 0 ≤ h := by linarith [le_max_left (t-h) 0]
  unfold hitCost singleCost doubleCost markCoef
  gcongr

#print axioms midW_contact
end KineticRiesz.Pro.MainC
